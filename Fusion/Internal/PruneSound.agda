module Fusion.Internal.PruneSound where

import Data.List
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; true; false)
open import Function.Base using (case_of_)
open import Data.Empty using (⊥)
open import Data.Maybe using (just; nothing; _>>=_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.Decoration using (_◅◅◅_)
open import Data.Star.List using (List)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Internal.Liveness
open import Fusion.Internal.LivenessSound
open import Fusion.Internal.CodegenSound using (AllLen; Uniform; UnifK; GatherK; EqL; afunEq)
open import Fusion.Internal.CodeGeneration using (codegen)
open import Fusion.Internal.Core using (lookupOp)
open import Fusion.Constraint
open import Fusion.Internal.Dataflow
open import Fusion.Internal.Optimize
open import Fusion.Internal.Sound
open import Fusion.Internal.ShapeSound
open import Data.Fin using (Fin)
open import Relation.Nullary.Decidable using (yes; no)
import Data.List.Properties as LP
import Relation.Binary.HeterogeneousEquality as H

-- the arrays that are not flagged (flags list: true = fused away) have length N
FlagLen : ℕ → (σ : List ATy') → Data.List.List Bool → fromATy'L σ → Set
FlagLen N ε fs tt = ⊤
FlagLen N (arr a ◅ xs) Data.List.[] ((m , _) , vs) = m ≡ N × FlagLen N xs Data.List.[] vs
FlagLen N (arr a ◅ xs) (true Data.List.∷ bs) (_ , vs) = FlagLen N xs bs vs
FlagLen N (arr a ◅ xs) (false Data.List.∷ bs) ((m , _) , vs) = m ≡ N × FlagLen N xs bs vs

firstFlaggedNil : (σ : List ATy') → firstFlagged σ Data.List.[] ≡ nothing
firstFlaggedNil ε = refl
firstFlaggedNil (x ◅ xs) = refl

-- when no flagged entry is left, all remaining arrays have length N
flNothing : {N : ℕ} (σ : List ATy') (fs : Data.List.List Bool) (vs : fromATy'L σ) →
  firstFlagged σ fs ≡ nothing → FlagLen N σ fs vs → AllLen N σ vs
flNothing ε fs tt eq h = tt
flNothing (arr a ◅ xs) Data.List.[] (A , vs) eq (h , hs) = h , flNothing xs Data.List.[] vs (firstFlaggedNil xs) hs
flNothing (arr a ◅ xs) (true Data.List.∷ bs) vs ()
flNothing (arr a ◅ xs) (false Data.List.∷ bs) (A , vs) eq (h , hs)
  with firstFlagged xs bs in e
flNothing (arr a ◅ xs) (false Data.List.∷ bs) (A , vs) refl (h , hs) | nothing =
  h , flNothing xs bs vs e hs

-- deleting the first flagged entry keeps the invariant
flStep : {N : ℕ} (σ : List ATy') (fs : Data.List.List Bool) (vs : fromATy'L σ)
  {y : ATy'} {σ' : List ATy'} (d : Del y σ σ') {fs' : Data.List.List Bool} →
  firstFlagged σ fs ≡ just ((y , σ' , d) , fs') → FlagLen N σ fs vs →
  FlagLen N σ' fs' (delValues d vs)
flStep ε fs tt d () h
flStep (arr a ◅ xs) Data.List.[] vs d () h
flStep (arr a ◅ xs) (true Data.List.∷ bs) (A , vs) delHere refl h = h
flStep (arr a ◅ xs) (true Data.List.∷ bs) vs (delThere d) () h
flStep (arr a ◅ xs) (false Data.List.∷ bs) (A , vs) d eq (h , hs)
  with firstFlagged xs bs in e
flStep (arr a ◅ xs) (false Data.List.∷ bs) (A , vs) d () (h , hs) | nothing
flStep (arr a ◅ xs) (false Data.List.∷ bs) (A , vs) .(delThere d') refl (h , hs)
  | just ((y' , ys , d') , bs') = h , flStep xs bs vs d' e hs

-- a binding that is not itself a let
IsLeaf : {Γ : ctxt} {σ : List ATy'} → K Γ σ → Set
IsLeaf (alet _ _) = ⊥
IsLeaf _ = ⊤

-- a leaf whose outputs are uniform is uniform
leafUnif : {Γ : ctxt} {σ : List ATy'} (b : K Γ σ) (env : Environment Γ) →
  IsLeaf b → Uniform σ (⟦ b ⟧ₖ env) → UnifK b env
leafUnif (var _) env _ _ = tt
leafUnif unit env _ _ = tt
leafUnif (select _) env _ _ = tt
leafUnif (cluster {_} {τ} c ixs) env _ u = subst (Uniform (AOut τ)) (afunEq {τ} (⟦ c ⟧ₓ env) (idxAll env ixs)) u
leafUnif (alet _ _) env () _

strKLeaf : {y : ATy'} {Δ Δ' : ctxt} {σ : List ATy'} (d : Del y Δ Δ') (b : K Δ σ) (b' : K Δ' σ) →
  IsLeaf b → strK d b ≡ just b' → IsLeaf b'
strKLeaf d (alet _ _) b' () eq
strKLeaf d (var p) b' _ eq with mapJust var (delPtr d p) eq
... | _ , _ , refl = tt
strKLeaf d unit .unit _ refl = tt
strKLeaf d (select ixs) b' _ eq with mapJust select (strAll d ixs) eq
... | _ , _ , refl = tt
strKLeaf d (cluster c ixs) b' _ eq
  with bindJust (strCluster d c) (λ c' → strAll d ixs >>= λ ixs' → just (cluster c' ixs')) eq
... | c' , e1 , eq2 with bindJust (strAll d ixs) (λ ixs' → just (cluster c' ixs')) eq2
...   | ixs' , e2 , refl = tt

-- what remains to be known about the lets of a program, given one flag list per let
PK : {Γ : ctxt} {τ : List ATy'} → Data.List.List (Data.List.List Bool) → K Γ τ → Environment Γ → Set
PK Data.List.[] k env = UnifK k env
PK (fs Data.List.∷ fss) (alet {σ = σ} b s) env =
  IsLeaf b × Σ ℕ (λ N → FlagLen N σ fs (⟦ b ⟧ₖ env)) × PK fss s (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env)
PK (fs Data.List.∷ fss) (var p) env = UnifK (var p) env
PK (fs Data.List.∷ fss) unit env = UnifK unit env
PK (fs Data.List.∷ fss) (select ixs) env = UnifK (select ixs) env
PK (fs Data.List.∷ fss) (cluster c ixs) env = UnifK (cluster c ixs) env

strKAlet : {y : ATy'} {Δ Δ' : ctxt} {σ τ : List ATy'} (d : Del y Δ Δ') (b : K Δ σ) (s : K (σ ◅◅ Δ) τ)
  (k' : K Δ' τ) → strK d (alet b s) ≡ just k' →
  Σ (K Δ' σ) λ b' → Σ (K (σ ◅◅ Δ') τ) λ s' →
    strK d b ≡ just b' × strK (delPrefix σ d) s ≡ just s' × k' ≡ alet b' s'
strKAlet {σ = σ} d b s k' eq
  with bindJust (strK d b) (λ b' → strK (delPrefix σ d) s >>= λ s' → just (alet b' s')) eq
... | b' , e1 , eq2 with bindJust (strK (delPrefix σ d) s) (λ s' → just (alet b' s')) eq2
...   | s' , e2 , refl = b' , s' , e1 , e2 , refl

-- the environment of a strengthened scope
strScope : {y : ATy'} {Δ Δ' : ctxt} {σ : List ATy'} (d : Del y Δ Δ') (env : Environment Δ)
  (b : K Δ σ) (b' : K Δ' σ) → ⟦ b' ⟧ₖ (delEnv d env) ≡ ⟦ b ⟧ₖ env →
  toEnv (⟦ b' ⟧ₖ (delEnv d env)) ◅◅◅ delEnv d env
  ≡ delEnv (delPrefix σ d) (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env)
strScope {σ = σ} d env b b' eq =
  trans (cong (λ vs → toEnv vs ◅◅◅ delEnv d env) eq)
        (sym (delEnvPrefix σ d (⟦ b ⟧ₖ env) env))

strKUnif : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} (d : Del y Δ Δ') (env : Environment Δ)
  (k : K Δ τ) (k' : K Δ' τ) → strK d k ≡ just k' → UnifK k env → UnifK k' (delEnv d env)
strKUnif d env (var p) k' eq u with mapJust var (delPtr d p) eq
... | _ , _ , refl = tt
strKUnif d env unit .unit refl u = tt
strKUnif d env (select ixs) k' eq u with mapJust select (strAll d ixs) eq
... | _ , _ , refl = tt
strKUnif d env (cluster {_} {τ} c ixs) k' eq u =
  leafUnif k' (delEnv d env) (strKLeaf d (cluster c ixs) k' tt eq)
    (subst (Uniform (AOut τ))
       (sym (trans (strKSound d env (cluster c ixs) k' eq) (afunEq {τ} (⟦ c ⟧ₓ env) (idxAll env ixs))))
       u)
strKUnif d env (alet {σ = σ} b s) k' eq (ub , us) with strKAlet d b s k' eq
... | b' , s' , e1 , e2 , refl =
  strKUnif d env b b' e1 ub ,
  subst (UnifK s') (sym (strScope d env b b' (strKSound d env b b' e1)))
    (strKUnif (delPrefix σ d) (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env) s s' e2 us)

strKP : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} (fss : Data.List.List (Data.List.List Bool))
  (d : Del y Δ Δ') (env : Environment Δ) (k : K Δ τ) (k' : K Δ' τ) →
  strK d k ≡ just k' → PK fss k env → PK fss k' (delEnv d env)
strKP Data.List.[] d env k k' eq p = strKUnif d env k k' eq p
strKP (fs Data.List.∷ fss) d env (var q) k' eq p with mapJust var (delPtr d q) eq
... | _ , _ , refl = tt
strKP (fs Data.List.∷ fss) d env unit .unit refl p = tt
strKP (fs Data.List.∷ fss) d env (select ixs) k' eq p with mapJust select (strAll d ixs) eq
... | _ , _ , refl = tt
strKP (fs Data.List.∷ fss) d env (cluster c ixs) k' eq p
  with bindJust (strCluster d c) (λ c' → strAll d ixs >>= λ ixs' → just (cluster c' ixs')) eq
... | c' , e1 , eq2 with bindJust (strAll d ixs) (λ ixs' → just (cluster c' ixs')) eq2
...   | ixs' , e2 , refl = strKUnif d env (cluster c ixs) (cluster c' ixs') eq p
strKP (fs Data.List.∷ fss) d env (alet {σ = σ} b s) k' eq (lf , (N , fl) , rest)
  with strKAlet d b s k' eq
... | b' , s' , e1 , e2 , refl =
  strKLeaf d b b' lf e1
  , (N , subst (FlagLen N σ fs) (sym (strKSound d env b b' e1)) fl)
  , subst (PK fss s') (sym (strScope d env b b' (strKSound d env b b' e1)))
      (strKP fss (delPrefix σ d) (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env) s s' e2 rest)

pruneAletP : {Γ : ctxt} {σ τ : List ATy'} (f : ℕ) (fs : Data.List.List Bool)
  (fss : Data.List.List (Data.List.List Bool)) (N : ℕ)
  (env : Environment Γ) (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) (r : Pruned Γ τ) →
  pruneAlet f fs b s ≡ just r → IsLeaf b → FlagLen N σ fs (⟦ b ⟧ₖ env) →
  PK fss s (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env) →
  IsLeaf (proj₁ (proj₂ r)) × AllLen N (proj₁ r) (⟦ proj₁ (proj₂ r) ⟧ₖ env)
  × PK fss (proj₂ (proj₂ r)) (toEnv (⟦ proj₁ (proj₂ r) ⟧ₖ env) ◅◅◅ env)
pruneAletP {σ = σ} f fs fss N env b s r eq lf fl pk with firstFlagged σ fs in ff
pruneAletP f fs fss N env b s .(_ , b , s) refl lf fl pk | nothing = lf , flNothing _ fs _ ff fl , pk
pruneAletP zero fs fss N env b s r () lf fl pk | just _
pruneAletP (suc f) fs fss N env (cluster {_} {τc} c ixs) s r eq lf fl pk | just ((y , σ' , d) , fs')
  with dropCluster d c in e1 | strK (delAppendRight d) s in e2
... | nothing | _ = case eq of λ ()
... | just c' | nothing = case eq of λ ()
... | just c' | just s' =
  pruneAletP f fs' fss N env (cluster c' ixs) s' r eq tt
    (subst (FlagLen N σ' fs') (sym (clusterDrop d env c c' ixs e1)) (flStep _ fs _ d ff fl))
    (subst (PK fss s')
      (trans
        (delEnvAppendRight d (⟦ cluster c ixs ⟧ₖ env) env)
        (cong (λ vs → toEnv vs ◅◅◅ env) (sym (clusterDrop d env c c' ixs e1))))
      (strKP fss (delAppendRight d) (toEnv (⟦ cluster c ixs ⟧ₖ env) ◅◅◅ env) s s' e2 pk))
pruneAletP (suc f) fs fss N env (var _) s r () lf fl pk | just _
pruneAletP (suc f) fs fss N env (alet _ _) s r () lf fl pk | just _
pruneAletP (suc f) fs fss N env unit s r () lf fl pk | just _
pruneAletP (suc f) fs fss N env (select _) s r () lf fl pk | just _

dropFusedAwayWithUnif : {Γ : ctxt} {τ : List ATy'}
  (fss : Data.List.List (Data.List.List Bool)) (env : Environment Γ) (k k' : K Γ τ) →
  dropFusedAwayWith fss k ≡ just k' → PK fss k env → UnifK k' env
dropFusedAwayWithUnif Data.List.[] env k .k refl p = p
dropFusedAwayWithUnif (fs Data.List.∷ fss) env (alet {σ = σ} b s) k' eq (lf , (N , fl) , rest)
  with bindJust (pruneAlet (listLen σ) fs b s)
         (λ { (σ'' , b'' , s'') → dropFusedAwayWith fss s'' >>= λ s''' → just (alet b'' s''') }) eq
... | (σ'' , b'' , s'') , e1 , eq2
  with bindJust (dropFusedAwayWith fss s'')
         (λ s''' → just (alet b'' s''')) eq2
... | s''' , e2 , refl with pruneAletP (listLen σ) fs fss N env b s (σ'' , b'' , s'') e1 lf fl rest
... | lf'' , al , rest'' =
  leafUnif b'' env lf'' (N , al) ,
  dropFusedAwayWithUnif fss (toEnv (⟦ b'' ⟧ₖ env) ◅◅◅ env) s'' s''' e2 rest''
dropFusedAwayWithUnif (fs Data.List.∷ fss) env (var p) .(var p) refl q = q
dropFusedAwayWithUnif (fs Data.List.∷ fss) env unit .unit refl q = q
dropFusedAwayWithUnif (fs Data.List.∷ fss) env (select ixs) .(select ixs) refl q = q
dropFusedAwayWithUnif (fs Data.List.∷ fss) env (cluster c ixs) .(cluster c ixs) refl q = q

-- one output array: flagged arrays may have any length
outFlagLen : {Δ : ctxt} {ty : ATy} (op : Op Δ ty) (ws : fromATy'L (AOut ty)) (N : ℕ) (b : Bool) →
  (b ≡ false → firstLen ws ≡ N) → FlagLen N (AOut ty) (b Data.List.∷ Data.List.[]) ws
outFlagLen (Map _) (A , tt) N true h = tt
outFlagLen (Map _) (A , tt) N false h = h refl , tt
outFlagLen (Generate _ _) (A , tt) N true h = tt
outFlagLen (Generate _ _) (A , tt) N false h = h refl , tt
outFlagLen Gather (A , tt) N true h = tt
outFlagLen Gather (A , tt) N false h = h refl , tt

outListLen : {Δ : ctxt} {ty : ATy} (op : Op Δ ty) → listLen (AOut ty) ≡ 1
outListLen (Map _) = refl
outListLen (Generate _ _) = refl
outListLen Gather = refl

listLenAppend : (xs ys : List ATy') → listLen (xs ◅◅ ys) ≡ listLen xs Data.Nat.+ listLen ys
listLenAppend ε ys = refl
listLenAppend (x ◅ xs) ys = cong suc (listLenAppend xs ys)

flAppend : {N : ℕ} (xs ys : List ATy') (fp fq : Data.List.List Bool) (vs : fromATy'L xs) (ws : fromATy'L ys) →
  Data.List.length fp ≡ listLen xs → FlagLen N xs fp vs → FlagLen N ys fq ws →
  FlagLen N (xs ◅◅ ys) (fp Data.List.++ fq) (appendValues vs ws)
flAppend ε ys Data.List.[] fq tt ws eq hv hw = hw
flAppend ε ys (x Data.List.∷ fp) fq tt ws () hv hw
flAppend (arr a ◅ xs) ys Data.List.[] fq vs ws () hv hw
flAppend (arr a ◅ xs) ys (true Data.List.∷ fp) fq (A , vs) ws eq hv hw =
  flAppend xs ys fp fq vs ws (cong Data.Nat.pred eq) hv hw
flAppend (arr a ◅ xs) ys (false Data.List.∷ fp) fq ((m , g) , vs) ws eq (h , hv) hw =
  h , flAppend xs ys fp fq vs ws (cong Data.Nat.pred eq) hv hw

flCast : (N : ℕ) (σ : List ATy') (vs : fromATy'L σ) {fs gs : Data.List.List Bool} →
  fs ≡ gs → FlagLen N σ fs vs → FlagLen N σ gs vs
flCast N σ vs refl h = h

clusterFlagLen : {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) (env : Environment Γ) (s : Solution l) (cl : Fin (Solution.m s)) (N : ℕ) →
  ((ix : Fin n) → Solution.clusterOf s ix ≡ cl → Solution.fusedAway s ix ≡ false →
     firstLen (operationOutputValue l env ix) ≡ N) →
  (indices : Data.List.List (Fin n)) {prefix : ctxt} (pv : fromATy'L prefix)
  (fp : Data.List.List Bool) → Data.List.length fp ≡ listLen prefix → FlagLen N prefix fp pv →
  FlagLen N (clusterOutputFold l (Solution.clusterOf s) cl indices prefix)
    (fp Data.List.++ clusterFlagsScan l s cl indices)
    (clusterOutputValues l env (Solution.clusterOf s) cl indices pv)
clusterFlagLen l env s cl N h Data.List.[] pv fp hl fl =
  flCast N _ pv (sym (LP.++-identityʳ fp)) fl
clusterFlagLen l env s cl N h (ix Data.List.∷ indices) {prefix} pv fp hl fl
  with Solution.clusterOf s ix Data.Fin.≟ cl
... | no _ = clusterFlagLen l env s cl N h indices pv fp hl fl
... | yes refl =
  flCast N
    (clusterOutputFold l (Solution.clusterOf s) (Solution.clusterOf s ix) indices
      (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix)))))
    (clusterOutputValues l env (Solution.clusterOf s) (Solution.clusterOf s ix) indices
      (appendValues pv (operationOutputValue l env ix)))
    (LP.++-assoc fp (Solution.fusedAway s ix Data.List.∷ Data.List.[]) _)
    (clusterFlagLen l env s cl N h indices
      (appendValues pv (operationOutputValue l env ix))
      (fp Data.List.++ (Solution.fusedAway s ix Data.List.∷ Data.List.[]))
      (trans (LP.length-++ fp)
        (trans (cong (Data.List.length fp Data.Nat.+_) (sym (outListLen (proj₂ (proj₂ (lookupOp l ix))))))
          (trans (cong (Data.Nat._+ listLen (AOut (proj₁ (proj₂ (lookupOp l ix))))) hl)
            (sym (listLenAppend _ (AOut (proj₁ (proj₂ (lookupOp l ix)))))))))
      (flAppend _ _ fp _ pv (operationOutputValue l env ix) hl fl
        (outFlagLen (proj₂ (proj₂ (lookupOp l ix))) (operationOutputValue l env ix) N
          (Solution.fusedAway s ix) (h ix refl))))

builtLeaf : {Γ outs : ctxt} (b : BuiltCluster Γ outs) → IsLeaf (builtClusterToK b)
builtLeaf noCluster = tt
builtLeaf (hasCluster c inputs) = tt

buildScheduledPK : {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) (env : Environment Γ) (s : Solution l) (plan : BuildSolution l s)
  {clusters : Data.List.List (Fin (Solution.m s))} {environment final : ctxt}
  (sched : ClusterSchedule (clusterEnvironment l s)
             (outputsForCluster l (Solution.clusterOf s)) clusters environment final)
  (E : Environment environment) →
  SchedInv (clusterEnvironmentValue l env s)
    (outputsForClusterValues l env (Solution.clusterOf s)) sched E →
  (results : AllIn final τ) →
  ((cl : Fin (Solution.m s)) →
     Σ ℕ (λ N → FlagLen N (outputsForCluster l (Solution.clusterOf s) cl)
                  (clusterFlagsScan l s cl (Data.List.allFin n))
                  (outputsForClusterValues l env (Solution.clusterOf s) cl))) →
  PK (Data.List.map (λ cl → clusterFlagsScan l s cl (Data.List.allFin n)) clusters)
     (buildScheduled l s plan sched results) E
buildScheduledPK {n = n} l env s plan scheduleDone E tt results hyp = tt
buildScheduledPK {n = n} l env s plan (scheduleStep {cl = cl} {rest = rs} refl rest) E (sameEnvironment , inv) results hyp =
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
  builtLeaf (buildClusterScan l s plan cl (BuildSolution.clusterEvidence plan cl) noCluster)
  , (proj₁ (hyp cl) , subst (FlagLen (proj₁ (hyp cl)) _ _) (sym clusterValue) (proj₂ (hyp cl)))
  , subst
      (λ values → PK (Data.List.map (λ c → clusterFlagsScan l s c (Data.List.allFin n)) rs)
                     (buildScheduled l s plan rest results) (toEnv values ◅◅◅ E))
      (sym clusterValue)
      (buildScheduledPK l env s plan rest
        (toEnv (outputsForClusterValues l env (Solution.clusterOf s) cl) ◅◅◅ E)
        inv results hyp)

-- every cluster has flag-aware uniform lengths, by the shape constraint
clusterFlagHyp : {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) (env : Environment Γ) (s : Solution l) (corr : Constraint l s)
  (cl : Fin (Solution.m s)) →
  Σ ℕ (λ N → FlagLen N (outputsForCluster l (Solution.clusterOf s) cl)
               (clusterFlagsScan l s cl (Data.List.allFin n))
               (outputsForClusterValues l env (Solution.clusterOf s) cl))
clusterFlagHyp l env s corr cl =
  let N = shapeVal l env (clusterShape l s cl)
  in N , clusterFlagLen l env s cl N
       (λ ix same away → subst (λ c → firstLen (operationOutputValue l env ix) ≡ shapeVal l env (clusterShape l s c))
                           same (nonFusedLen l env s (constraintShapes corr) ix away))
       (Data.List.allFin _) tt Data.List.[] refl tt

-- the pruned program has uniform output lengths in every cluster
prunedUnif : {τ : List ATy'} {n : ℕ}
  (p : L ε τ n) (s : Solution p) (corr : Constraint p s) (k' : K ε τ) →
  dropFusedAway p s (optimize p s corr) ≡ just k' → UnifK k' ε
prunedUnif {n = n} p s corr k' eq =
  let plan = deriveBuildSolution p s corr
      env = ε
      schedule = BuildSolution.schedule plan
      values = outputsForClusterValues p env (Solution.clusterOf s)
      scheduleInv =
        subst
          (λ sched → SchedInv (clusterEnvironmentValue p env s) values sched env)
          (sym (BuildSolution.scheduleMatch plan))
          (chainScheduleInv
            (clusterEnvironmentValue p env s) values
            (clusterEnvironmentChain p s) env
            (clusterEnvironmentChainValues p env s))
  in dropFusedAwayWithUnif
       (Data.List.map (λ c → clusterFlagsScan p s c (Data.List.allFin n)) (Data.List.allFin (Solution.m s)))
       env (optimize p s corr) k' eq
       (buildScheduledPK p env s plan schedule env scheduleInv
         (BuildSolution.resultSelection plan) (clusterFlagHyp p env s corr))

-- the pass is sound, and codegen of the pruned program is sound, with no length hypothesis
prunedPipelineSound : {τ : List ATy'} {n : ℕ}
  (p : L ε τ n) (s : Solution p) (corr : Constraint p s) (k' : K ε τ) →
  dropFusedAway p s (optimize p s corr) ≡ just k' → GatherK k' ε →
  EqL τ (⟦ p ⟧ₗ ε)
    (idxAll {τ} (⟦ proj₁ (proj₂ (codegen k')) ⟧ᵢ ε ∅ᵥ) (proj₂ (proj₂ (codegen k'))))
prunedPipelineSound {n = n} p s corr k' eq gather =
  subst (λ v → EqL _ v (idxAll {_} (⟦ proj₁ (proj₂ (codegen k')) ⟧ᵢ ε ∅ᵥ) (proj₂ (proj₂ (codegen k')))))
    (trans (dropFusedAwayWithSound
              (Data.List.map (λ c → clusterFlagsScan p s c (Data.List.allFin n)) (Data.List.allFin (Solution.m s)))
              ε (optimize p s corr) k' eq)
           (sym (sound p s corr)))
    (codegenSound k' ε (prunedUnif p s corr k' eq , gather))

-- The pass succeeds: a decidable condition on the solution (it can be checked by computing
-- the pass). Later it should be replaced by structural conditions on the solution.
PassSucceeds : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) → Constraint p s → Set
PassSucceeds {τ = τ} p s corr = Σ (K ε τ) (λ k' → dropFusedAway p s (optimize p s corr) ≡ just k')

-- the pruned program that the checked solution yields
prunedProgram : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  PassSucceeds p s corr → K ε τ
prunedProgram p s corr ok = proj₁ ok

-- the final theorem for a solution whose pass succeeds: no further hypothesis on lengths
fullPipelineSound : {τ : List ATy'} {n : ℕ}
  (p : L ε τ n) (s : Solution p) (corr : Constraint p s) (ok : PassSucceeds p s corr) →
  GatherK (prunedProgram p s corr ok) ε →
  EqL τ (⟦ p ⟧ₗ ε)
    (idxAll {τ} (⟦ proj₁ (proj₂ (codegen (prunedProgram p s corr ok))) ⟧ᵢ ε ∅ᵥ)
                (proj₂ (proj₂ (codegen (prunedProgram p s corr ok)))))
fullPipelineSound p s corr (k' , eq) gather = prunedPipelineSound p s corr k' eq gather
