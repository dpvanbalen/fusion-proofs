module Fusion.Internal.ShapeSound where

import Data.List

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (false)
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.Decoration using (↦; _◅◅◅_)
import Relation.Binary.HeterogeneousEquality as H
open import Data.Star.Environment using (lookup)
open import Data.Star.List using (List; [])
open import Data.Star.Pointer using (done; step)
open import Data.Unit using (tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Internal.Core using (lookupOp; lookupOpWithInputs)
open import Fusion.Constraint
open import Fusion.Internal.Dataflow
open import Fusion.Internal.Optimize
open import Fusion.Internal.Sound
open import Fusion.Internal.CodegenSound using (AllLen; Uniform; UnifK; GatherK; EqL; afunEq)
open import Fusion.Internal.CodeGeneration using (codegen)

-- the length of the first array of a list of values
firstLen : {τs : List ATy'} → fromATy'L τs → ℕ
firstLen {ε} tt = 0
firstLen {arr a ◅ xs} (A , _) = proj₁ A

lenOf : {a : ATy'} → fromATy' a → ℕ
lenOf {arr b} A = proj₁ A

-- the length of the array at a position of an environment
lengthAtPos : {Γ : ctxt} → Environment Γ → ℕ → ℕ
lengthAtPos {ε} ε _ = 0
lengthAtPos {arr a ◅ Γ} (↦ r ◅ rs) zero = proj₁ r
lengthAtPos {arr a ◅ Γ} (↦ r ◅ rs) (suc k) = lengthAtPos rs k

lengthAtPosPtr : {Γ : ctxt} (env : Environment Γ) {a : ETy} (p : arr a ∈ Γ) →
  lengthAtPos env (ptrPos p) ≡ proj₁ (lookup ATy' env p)
lengthAtPosPtr {arr a' ◅ Γ} (↦ r ◅ rs) (done refl ◅ ε) = refl
lengthAtPosPtr {arr a' ◅ Γ} (↦ r ◅ rs) (step _ ◅ p) = lengthAtPosPtr rs p

-- the length a shape denotes
shapeVal : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) → Environment Γ → Shape n → ℕ
shapeVal l env (shExt k) = lengthAtPos env k
shapeVal l env (shConst k) = k
shapeVal l env (shOp ix) = firstLen (operationOutputValue l env ix)

-- every operation has exactly one output array
valueAtFirst : {Δ : ctxt} {ty : ATy} (op : Op Δ ty) {a : ATy'}
  (out : fromATy'L (AOut ty)) (member : a ∈ AOut ty) →
  lenOf (valueAt out member) ≡ firstLen out
valueAtFirst (Map _) (A , tt) (done refl ◅ ε) = refl
valueAtFirst (Map _) (A , tt) (step _ ◅ (() ◅ _))
valueAtFirst (Generate _ _) (A , tt) (done refl ◅ ε) = refl
valueAtFirst (Generate _ _) (A , tt) (step _ ◅ (() ◅ _))
valueAtFirst Gather (A , tt) (done refl ◅ ε) = refl
valueAtFirst Gather (A , tt) (step _ ◅ (() ◅ _))

srcLen : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (env : Environment Γ) (k : ℕ) →
  ((ix : Fin n) → firstLen (operationOutputValue l env ix) ≡ shapeVal l env (opShape l k ix)) →
  {a : ATy'} (src : ValueSource l a) →
  lenOf (sourceValue env (evaluateProgram l env) src) ≡ shapeVal l env (sourceShape k src)
srcLen l env k ih {arr b} (externalSource p) = sym (lengthAtPosPtr env p)
srcLen l env k ih (operationSource ix outputs member refl) =
  trans (valueAtFirst (proj₂ (proj₂ (lookupOp l ix))) (operationOutputValue l env ix) member)
        (ih ix)

entryLen : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (env : Environment Γ) (k : ℕ) →
  ((ix : Fin n) → firstLen (operationOutputValue l env ix) ≡ shapeVal l env (opShape l k ix)) →
  (ix : Fin n) (entry : Σ ctxt λ Δ → Σ ATy λ ty → Op Δ ty × AllIn Δ (AIn ty))
  (srcs : Sources l (proj₁ entry)) (ev : OperationEvaluation entry) →
  ({a : ATy'} (member : a ∈ proj₁ entry) →
     lookup ATy' (OperationEvaluation.environment ev) member ≡
     sourceValue env (evaluateProgram l env) (sourceAt srcs member)) →
  firstLen (OperationEvaluation.output ev) ≡ firstLen (operationOutputValue l env ix) →
  firstLen (OperationEvaluation.output ev) ≡ shapeVal l env (entryShape l k ix entry srcs)
entryLen l env k ih ix (Δ , _ , Map f , all∷ p all[]) srcs ev ctx self =
  trans (cong firstLen (OperationEvaluation.correct ev))
        (trans (cong lenOf (ctx p)) (srcLen l env k ih (sourceAt srcs p)))
entryLen l env k ih ix (Δ , _ , Generate (prim m) f , all[]) srcs ev ctx self =
  cong firstLen (OperationEvaluation.correct ev)
entryLen l env k ih ix (Δ , _ , Generate (idx _ _) f , all[]) srcs ev ctx self = self
entryLen l env k ih ix (Δ , _ , Gather , all∷ indices (all∷ _ all[])) srcs ev ctx self =
  trans (cong firstLen (OperationEvaluation.correct ev))
        (trans (cong lenOf (ctx indices)) (srcLen l env k ih (sourceAt srcs indices)))

-- the length of every operation output is its shape
lenEq : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (env : Environment Γ) (k : ℕ)
  (ix : Fin n) → firstLen (operationOutputValue l env ix) ≡ shapeVal l env (opShape l k ix)
lenEq l env zero ix = refl
lenEq l env (suc k) ix =
  entryLen l env k (lenEq l env k) ix (lookupOpWithInputs l ix)
    (DataflowGraph.operationContexts (dataflowGraph l) ix)
    (canonicalOperationEvaluation l env ix)
    (canonicalOperationContextSound l env ix) refl

-- the shape constraint inside Constraint
constraintShapes : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l} →
  Constraint l s → ShapeConstraint l s
constraintShapes (_ , (_ , (_ , ((_ , (_ , (_ , (_ , sh)))) , _)))) = sh

-- a single array of the right length makes the output list uniform
outAllLen : {Δ : ctxt} {ty : ATy} (op : Op Δ ty) (ws : fromATy'L (AOut ty)) (N : ℕ) →
  firstLen ws ≡ N → AllLen N (AOut ty) ws
outAllLen (Map _) (A , tt) N eq = eq , tt
outAllLen (Generate _ _) (A , tt) N eq = eq , tt
outAllLen Gather (A , tt) N eq = eq , tt

allLenAppend : {xs ys : List ATy'} (N : ℕ) (vs : fromATy'L xs) (ws : fromATy'L ys) →
  AllLen N xs vs → AllLen N ys ws → AllLen N (xs ◅◅ ys) (appendValues vs ws)
allLenAppend {ε} N tt ws hv hw = hw
allLenAppend {arr a ◅ xs} N (A , vs) ws (h , hv) hw = h , allLenAppend N vs ws hv hw

clusterLen : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} (l : L Γ τ n) (env : Environment Γ)
  (f : Fin n → Fin m) (cl : Fin m) (N : ℕ) →
  ((ix : Fin n) → f ix ≡ cl → firstLen (operationOutputValue l env ix) ≡ N) →
  (indices : Data.List.List (Fin n)) {prefix : ctxt} (pv : fromATy'L prefix) →
  AllLen N prefix pv →
  AllLen N (clusterOutputFold l f cl indices prefix) (clusterOutputValues l env f cl indices pv)
clusterLen l env f cl N h Data.List.[] pv a = a
clusterLen l env f cl N h (ix Data.List.∷ indices) pv a with f ix Data.Fin.≟ cl
... | yes refl =
  clusterLen l env f cl N h indices (appendValues pv (operationOutputValue l env ix))
    (allLenAppend N pv (operationOutputValue l env ix) a
      (outAllLen (proj₂ (proj₂ (lookupOp l ix))) (operationOutputValue l env ix) N (h ix refl)))
... | no _ = clusterLen l env f cl N h indices pv a

-- what the shape constraint gives: a materialized (not fused away) operation output has the
-- length denoted by its cluster's shape
nonFusedLen : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (env : Environment Γ)
  (s : Solution l) → ShapeConstraint l s → (ix : Fin n) → Solution.fusedAway s ix ≡ false →
  firstLen (operationOutputValue l env ix)
  ≡ shapeVal l env (clusterShape l s (Solution.clusterOf s ix))
nonFusedLen {n = n} l env s sh ix away = trans (lenEq l env n ix) (cong (shapeVal l env) (sh ix away))

-- the K cluster is uniform when its values are
unifBuilt : {Γ : ctxt} {outs : ctxt} (b : BuiltCluster Γ outs) (E : Environment Γ) (V : fromATy'L outs) →
  ⟦ builtClusterToK b ⟧ₖ E ≡ V → Uniform outs V → UnifK (builtClusterToK b) E
unifBuilt noCluster E V eq uni = tt
unifBuilt (hasCluster {τ} c inputs) E V eq uni =
  subst (Uniform (AOut τ))
        (sym (trans (sym (afunEq {τ} (⟦ c ⟧ₓ E) (idxAll E inputs))) eq))
        uni

buildScheduledUnif : {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) (env : Environment Γ) (s : Solution l) (plan : BuildSolution l s)
  {clusters : Data.List.List (Fin (Solution.m s))} {environment final : ctxt}
  (sched : ClusterSchedule (clusterEnvironment l s)
             (outputsForCluster l (Solution.clusterOf s)) clusters environment final)
  (E : Environment environment) →
  SchedInv (clusterEnvironmentValue l env s)
    (outputsForClusterValues l env (Solution.clusterOf s)) sched E →
  (results : AllIn final τ) →
  ((cl : Fin (Solution.m s)) →
     Uniform (outputsForCluster l (Solution.clusterOf s) cl)
             (outputsForClusterValues l env (Solution.clusterOf s) cl)) →
  UnifK (buildScheduled l s plan sched results) E
buildScheduledUnif l env s plan scheduleDone E tt results uni = tt
buildScheduledUnif l env s plan (scheduleStep {cl = cl} refl rest) E (sameEnvironment , inv) results uni =
  let clusterValue =
        subst
          (λ X →
            ⟦ builtClusterToK
                (buildClusterScan l s plan cl
                  (BuildSolution.clusterEvidence plan cl) noCluster) ⟧ₖ X ≡
            outputsForClusterValues l env (Solution.clusterOf s) cl)
          (sym (H.≅-to-≡ sameEnvironment))
          (buildClusterValuesSound l env s plan cl)
  in
  subst
    (λ X → UnifK (builtClusterToK
                   (buildClusterScan l s plan cl
                     (BuildSolution.clusterEvidence plan cl) noCluster)) X)
    (sym (H.≅-to-≡ sameEnvironment))
    (unifBuilt
      (buildClusterScan l s plan cl (BuildSolution.clusterEvidence plan cl) noCluster)
      (clusterEnvironmentValue l env s cl)
      (outputsForClusterValues l env (Solution.clusterOf s) cl)
      (buildClusterValuesSound l env s plan cl) (uni cl))
  ,
  subst
    (λ values → UnifK (buildScheduled l s plan rest results) (toEnv values ◅◅◅ E))
    (sym clusterValue)
    (buildScheduledUnif l env s plan rest
      (toEnv (outputsForClusterValues l env (Solution.clusterOf s) cl) ◅◅◅ E)
      inv results uni)

-- K programs built from a solution are uniform when the output values of every cluster are
unifFromBuildSolution : {τ : List ATy'} {n : ℕ}
  (p : L [] τ n) (s : Solution p) (plan : BuildSolution p s) (env : Environment []) →
  ((cl : Fin (Solution.m s)) →
     Uniform (outputsForCluster p (Solution.clusterOf s) cl)
             (outputsForClusterValues p env (Solution.clusterOf s) cl)) →
  UnifK (buildScheduled p s plan (BuildSolution.schedule plan) (BuildSolution.resultSelection plan)) env
unifFromBuildSolution p s plan env uni =
  let schedule = BuildSolution.schedule plan
      values = outputsForClusterValues p env (Solution.clusterOf s)
      scheduleInv =
        subst
          (λ sched → SchedInv (clusterEnvironmentValue p env s) values sched env)
          (sym (BuildSolution.scheduleMatch plan))
          (chainScheduleInv
            (clusterEnvironmentValue p env s) values
            (clusterEnvironmentChain p s) env
            (clusterEnvironmentChainValues p env s))
  in buildScheduledUnif p env s plan schedule env scheduleInv
       (BuildSolution.resultSelection plan) uni

-- Codegen of an optimized program is sound. optimize still outputs the fused-away arrays of
-- a cluster, while the shape constraint only equates the lengths of the materialized ones,
-- so uniform output lengths (UnifK) are a hypothesis here until Optimize drops fused-away
-- outputs. The gather range is a hypothesis as well.
codegenOptimizeSound : {τ : List ATy'} {n : ℕ}
  (p : L [] τ n) (s : Solution p) (corr : Constraint p s) (env : Environment []) →
  UnifK (optimize p s corr) env → GatherK (optimize p s corr) env →
  EqL τ (⟦ optimize p s corr ⟧ₖ env)
    (idxAll {τ} (⟦ proj₁ (proj₂ (codegen (optimize p s corr))) ⟧ᵢ env ∅ᵥ)
                (proj₂ (proj₂ (codegen (optimize p s corr)))))
codegenOptimizeSound p s corr env unif gather =
  codegenSound (optimize p s corr) env (unif , gather)

-- the generated imperative program computes the original program's result (within ranges)
pipelineSound : {τ : List ATy'} {n : ℕ}
  (p : L [] τ n) (s : Solution p) (corr : Constraint p s) →
  UnifK (optimize p s corr) ε → GatherK (optimize p s corr) ε →
  EqL τ (⟦ p ⟧ₗ ε)
    (idxAll {τ} (⟦ proj₁ (proj₂ (codegen (optimize p s corr))) ⟧ᵢ ε ∅ᵥ)
                (proj₂ (proj₂ (codegen (optimize p s corr)))))
pipelineSound p s corr unif gather =
  subst (λ v → EqL _ v (idxAll {_} (⟦ proj₁ (proj₂ (codegen (optimize p s corr))) ⟧ᵢ ε ∅ᵥ)
                                   (proj₂ (proj₂ (codegen (optimize p s corr))))))
        (sym (sound p s corr)) (codegenOptimizeSound p s corr ε unif gather)
