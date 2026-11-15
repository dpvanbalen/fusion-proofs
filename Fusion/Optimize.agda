{-# OPTIONS --allow-unsolved-metas #-}

module Fusion.Optimize where

open import Agda.Builtin.Sigma
open import Data.Bool
open import Data.Fin
open import Data.List using (filter; allFin; _++_)
import      Data.List.NonEmpty
open import Data.Nat
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.Decoration
open import Data.Star.Environment
open import Data.Star.List
open import Data.Star.Pointer using (step; done; result)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit
open import Function.Base using (_∘_)
open import Level
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable using (no; yes; does; _×?_; Dec)

open import Fusion.Utils
open import Fusion.Language
open import Fusion.Internal
open import Fusion.Analyze

data MergePlan (Γ : ctxt) :
     List ATy' → List ATy' → List ATy' → Set where
  plan[] : MergePlan Γ ε ε ε

  passOutput :
    ∀ {x outputs envInputs inputs} →
    MergePlan Γ outputs envInputs inputs →
    MergePlan Γ (x ∷ outputs) envInputs inputs

  useOutput :
    ∀ {x outputs envInputs inputs} →
    MergePlan Γ outputs envInputs inputs →
    MergePlan Γ (x ∷ outputs) envInputs (x ∷ inputs)

  useEnvironment :
    ∀ {x outputs envInputs inputs} →
    x ∈ Γ →
    MergePlan Γ outputs envInputs inputs →
    MergePlan Γ outputs (x ∷ envInputs) (x ∷ inputs)

mergePlanToFusion :
  {Γ : ctxt} {outputs envInputs inputs rightOutputs : List ATy'} →
  MergePlan Γ outputs envInputs inputs →
  Fusion ε outputs inputs rightOutputs envInputs (outputs ◃◃ rightOutputs)
mergePlanToFusion {rightOutputs = rightOutputs} plan[] =
  rightOutsExact rightOutputs Base
mergePlanToFusion (passOutput plan) = leftOut (mergePlanToFusion plan)
mergePlanToFusion (useOutput plan) = Diagonal (mergePlanToFusion plan)
mergePlanToFusion (useEnvironment _ plan) = rightIn (mergePlanToFusion plan)

allSelf : {Γ : ctxt} → AllIn Γ Γ
allSelf {ε} = all[]
allSelf {x ◅ Γ} =
  all∷ (done refl ◅ ε)
       (weakenAllIn (allSelf {Γ = Γ}) (wno wid))

mergePlanInputs :
  {Γ outputs envInputs inputs : List ATy'} →
  (plan : MergePlan Γ outputs envInputs inputs) →
  AllIn (outputs ◃◃ Γ) inputs
mergePlanInputs plan[] = all[]
mergePlanInputs {Γ = Γ} {outputs = x ◅ outputs}
                (passOutput plan) =
  weakenAllIn (mergePlanInputs plan) (wno wid)
mergePlanInputs {Γ = Γ} {outputs = x ◅ outputs}
                (useOutput plan) =
  all∷ (weakenIdx (done refl ◅ ε) (proj₁ (wappend' {τ = x ◅ outputs} {σ = Γ})))
       (weakenAllIn (mergePlanInputs plan) (wno wid))
mergePlanInputs {Γ = Γ} {outputs = outputs}
                (useEnvironment {x = x} ix plan) =
  all∷ (weakenIdx ix (proj₂ (wappend' {τ = outputs} {σ = Γ})))
       (mergePlanInputs plan)

mergePlanEnvironmentInputs :
  {Γ outputs envInputs inputs : List ATy'} →
  MergePlan Γ outputs envInputs inputs →
  AllIn Γ envInputs
mergePlanEnvironmentInputs plan[] = all[]
mergePlanEnvironmentInputs (passOutput plan) =
  mergePlanEnvironmentInputs plan
mergePlanEnvironmentInputs (useOutput plan) =
  mergePlanEnvironmentInputs plan
mergePlanEnvironmentInputs (useEnvironment ix plan) =
  all∷ ix (mergePlanEnvironmentInputs plan)

appendAllIn :
  {Γ : ctxt} {xs ys : List ATy'} →
  AllIn Γ xs → AllIn Γ ys → AllIn Γ (xs ◃◃ ys)
appendAllIn all[] ys = ys
appendAllIn (all∷ ix xs) ys = all∷ ix (appendAllIn xs ys)

unpermuteAllIn :
  {Γ : ctxt} {xs ys : List ATy'} →
  Permutation xs ys → AllIn Γ ys → AllIn Γ xs
unpermuteAllIn perm-empty all[] = all[]
unpermuteAllIn (perm-keep p) (all∷ ix inputs) =
  all∷ ix (unpermuteAllIn p inputs)
unpermuteAllIn perm-swap (all∷ iy (all∷ ix inputs)) =
  all∷ ix (all∷ iy inputs)
unpermuteAllIn (perm-trans p q) inputs =
  unpermuteAllIn p (unpermuteAllIn q inputs)

record SplitAllIn (clusterΓ prevOut : ctxt)
                  (fromCluster routedInputs allIn : List ATy')
                  : Set where
  field
    routing : MergePlan clusterΓ prevOut fromCluster routedInputs
    reorder : Permutation allIn routedInputs

mergeInToFusion : {Γ γ ρ : ctxt} {τ σ : ATy} →
  SplitAllIn Γ (AOut τ) γ ρ (AIn σ) →
  Σ ctxt λ σ₁ → Permutation (AIn σ) σ₁ × Fusion (AIn τ) (AOut τ) σ₁ (AOut σ) (AIn τ ◃◃ γ) (AOut τ ◃◃ AOut σ)
mergeInToFusion {γ = γ} {τ = τ} {σ = σ} split =
  _ , SplitAllIn.reorder split ,
  leftInsExact (AIn τ)
    (mergePlanToFusion {rightOutputs = AOut σ} (SplitAllIn.routing split))

consCluster : {Γ γ ρ : ctxt} {τ σ : ATy} → Cluster Γ τ → Op Γ σ → SplitAllIn Γ (AOut τ) γ ρ (AIn σ) → Cluster Γ ((AIn τ ◃◃ γ) ≡> (AOut τ ◃◃ AOut σ))
consCluster {_} {_} {_} {τ} {σ} c o split with mergeInToFusion {_} {_} {_} {τ} {σ} split
consCluster c o split | _ , a , b = fuse a b c (sop o)


-- todo:
-- mkCluster: combine some ops into a cluster.
-- Every operation in a cluster has the same external environment Γ. After
-- strengthening an operation to its minimal environment, that environment must
-- weaken into Γ. Its array inputs are routed separately: each comes either
-- from Γ or from an output of an earlier operation in this same cluster.

-- we don't need sorting of arguments, because of the combination of:
-- - Fusion having separate in and output argument lists
-- - Each combinator (currently) having at most 1 input and at most 1 output
-- - type system (hopefully) helping us prove this stuff

-- an equivalent to mkFused in Accelerate needs the argument lists where the inputs are tagged with source op id's,
-- as well as the id of the ops themselves (for the outputs).
-- opContextAt : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Fin n → ctxt

clusterOutputFold :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  Data.List.List (Fin n) → ctxt → ctxt
clusterOutputFold l f c Data.List.[] prefix = prefix
clusterOutputFold l f c (ix Data.List.∷ indices) prefix
  with f ix Data.Fin.≟ c
... | yes refl =
  clusterOutputFold l f c indices
    (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
... | no _ = clusterOutputFold l f c indices prefix

outputsForCluster :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (Fin n → Fin m) → Fin m → ctxt
outputsForCluster l f c =
  clusterOutputFold l f c (allFin _) ε

outputsBeforeCluster :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → Fin m → ctxt
outputsBeforeCluster l f c =
  concat
    (map (outputsForCluster l f)
      (listToStar
        (Data.List.reverse
          (filter (λ earlier → earlier Data.Fin.<? c) (allFin _)))))

allClusterOutputs :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → ctxt
allClusterOutputs l f =
  concat
    (map (outputsForCluster l f)
      (listToStar (Data.List.reverse (allFin _))))

data ClusterSchedule {m : ℕ}
                     (gamma : Fin m → ctxt)
                     (outputs : Fin m → ctxt)
                     : Data.List.List (Fin m) → ctxt → ctxt → Set where
  scheduleDone :
    ∀ {environment} →
    ClusterSchedule gamma outputs Data.List.[] environment environment

  scheduleStep :
    ∀ {cl rest environment final} →
    gamma cl ≡ environment →
    ClusterSchedule gamma outputs rest (outputs cl ◃◃ environment) final →
    ClusterSchedule gamma outputs (cl Data.List.∷ rest) environment final

--------------
-- proofs
--------------

-- output of ILP solver: assignment of ops to clusters
data ClusterEvidence {Γ : ctxt} {τ : List ATy'} {n m : ℕ}
                     (l : L Γ τ n)
                     (clusterOf : Fin n → Fin m)
                     (gamma : Fin m → ctxt)
                     (cl : Fin m)
                     : Data.List.List (Fin n) → ctxt → ctxt → Set where
  clusterDone :
    ∀ {prefix} →
    ClusterEvidence l clusterOf gamma cl Data.List.[] prefix prefix

  clusterSkip :
    ∀ {ix indices prefix final} →
    clusterOf ix ≢ cl →
    ClusterEvidence l clusterOf gamma cl indices prefix final →
    ClusterEvidence l clusterOf gamma cl (ix Data.List.∷ indices) prefix final

  clusterAdd :
    ∀ {ix indices prefix final α β} →
    clusterOf ix ≡ cl →
    (split : SplitAllIn
      (gamma cl)
      prefix
      α
      β
      (AIn (proj₁ (proj₂ (lookupOpWithInputs l ix))))) →
    (inputEnvironment :
      Weakening
        (proj₁ (lookupOpWithInputs l ix))
        (prefix ◃◃ gamma cl)) →
    weakenAllIn
      (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l ix))))
      inputEnvironment
    ≡
    unpermuteAllIn
      (SplitAllIn.reorder split)
      (mergePlanInputs (SplitAllIn.routing split)) →
    ClusterEvidence l clusterOf gamma cl indices
      (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
      final →
    ClusterEvidence l clusterOf gamma cl (ix Data.List.∷ indices) prefix final

-- Proof-carrying construction data derived from a valid solver assignment.
-- These fields are implementation evidence, not part of the solver output.
record BuildSolution {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                     (l : L Γ τ n) (s : Solution l) : Set where
  field
    gamma : Fin (Solution.m s) → ctxt -- the environment of each cluster
    -- Scalar/operator environments are shared by the whole cluster. Array
    -- inputs are handled independently by splitAllIn below.
    schedule :
      ClusterSchedule gamma (outputsForCluster l (Solution.clusterOf s))
        (allFin (Solution.m s)) Γ
        (allClusterOutputs l (Solution.clusterOf s) ◃◃ Γ)
    resultSelection :
      AllIn (allClusterOutputs l (Solution.clusterOf s) ◃◃ Γ) τ
    operationEnvironment :
      (ix : Fin n) →
      Weakening
        (proj₁ (strongestOp (proj₂ (proj₂ (lookupOp l ix)))))
        (gamma (Solution.clusterOf s ix))
    clusterEvidence :
      (cl : Fin (Solution.m s)) →
      ClusterEvidence l (Solution.clusterOf s) gamma cl (allFin n) ε
        (outputsForCluster l (Solution.clusterOf s) cl)

-- Subgoal: reconstruct schedules, environments, and routing evidence from
-- the raw assignment and the proof that it satisfies the ILP constraints.
deriveBuildSolution :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  analyze l s → BuildSolution l s
deriveBuildSolution l s valid = {!!}

weakenedOpAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (plan : BuildSolution l s) →
  (ix : Fin n) →
  Op (BuildSolution.gamma plan (Solution.clusterOf s ix))
     (proj₁ (proj₂ (lookupOp l ix)))
weakenedOpAt l s plan ix =
  weakenOp
    (proj₁ (proj₂ (strongestOp (proj₂ (proj₂ (lookupOp l ix))))))
    (BuildSolution.operationEnvironment plan ix)

weakenedOpAtCluster :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (plan : BuildSolution l s) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  Solution.clusterOf s ix ≡ cl →
  Op (BuildSolution.gamma plan cl) (proj₁ (proj₂ (lookupOp l ix)))
weakenedOpAtCluster l s plan .(Solution.clusterOf s ix) ix refl =
  weakenedOpAt l s plan ix

data BuiltCluster (Γ : ctxt) : ctxt → Set where
  noCluster :
    BuiltCluster Γ ε
  hasCluster :
    {τ : ATy} →
    Cluster Γ τ →
    AllIn Γ (AIn τ) →
    BuiltCluster Γ (AOut τ)

buildClusterScan :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  (plan : BuildSolution l s) → (cl : Fin (Solution.m s)) →
  {indices : Data.List.List (Fin n)} →
  {prefix final : ctxt} →
  ClusterEvidence l (Solution.clusterOf s) (BuildSolution.gamma plan) cl
    indices prefix final →
  BuiltCluster (BuildSolution.gamma plan cl) prefix →
  BuiltCluster (BuildSolution.gamma plan cl) final
buildClusterScan l s plan cl clusterDone built = built
buildClusterScan l s plan cl (clusterSkip _ rest) built =
  buildClusterScan l s plan cl rest built
buildClusterScan l s plan cl
  (clusterAdd {ix = ix} sameCluster split _ _ rest) noCluster =
  buildClusterScan l s plan cl rest
    (hasCluster
      (sop (weakenedOpAtCluster l s plan cl ix sameCluster))
      (unpermuteAllIn
        (SplitAllIn.reorder split)
        (mergePlanInputs (SplitAllIn.routing split))))
buildClusterScan l s plan cl
  (clusterAdd {ix = ix} sameCluster split _ _ rest) (hasCluster built inputs) =
  buildClusterScan l s plan cl rest
    (hasCluster
      (consCluster built (weakenedOpAtCluster l s plan cl ix sameCluster) split)
      (appendAllIn inputs
        (mergePlanEnvironmentInputs (SplitAllIn.routing split))))

builtClusterToK : {Γ outputs : ctxt} → BuiltCluster Γ outputs → K Γ outputs
builtClusterToK noCluster = unit
builtClusterToK (hasCluster c inputs) = cluster c inputs

buildScheduled :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (plan : BuildSolution l s) →
  {clusters : Data.List.List (Fin (Solution.m s))}
  {environment final : ctxt} →
  ClusterSchedule
    (BuildSolution.gamma plan)
    (outputsForCluster l (Solution.clusterOf s))
    clusters environment final →
  AllIn final τ →
  K environment τ
buildScheduled l s plan scheduleDone results = select results
buildScheduled l s plan
  (scheduleStep {cl = cl} {environment = environment} env rest)
  results =
  let built = buildClusterScan l s plan cl
                (BuildSolution.clusterEvidence plan cl) noCluster
      clusterCode =
        subst
          (λ Δ → K Δ (outputsForCluster l (Solution.clusterOf s) cl))
          env
          (builtClusterToK built)
  in alet clusterCode (buildScheduled l s plan rest results)

-- Clustering.hs
-- Derive the construction evidence from a validated solver assignment, then
-- build the fused program.
optimize :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (p : L Γ τ n) → (s : Solution p) → analyze p s → K Γ τ
optimize l s valid =
  let plan = deriveBuildSolution l s valid
  in buildScheduled l s plan
       (BuildSolution.schedule plan)
       (BuildSolution.resultSelection plan)
