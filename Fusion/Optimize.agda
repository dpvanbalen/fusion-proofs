{-# OPTIONS --allow-unsolved-metas #-}

module Fusion.Optimize where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; inject₁; zero; suc)
open import Data.List using (allFin)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List; _∷_)
open import Data.Star.Pointer using (done; step)
open import Data.Unit using (tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (concat; ε; map; _◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; cong; refl; subst; sym; trans)
open import Relation.Nullary.Decidable using (no; yes)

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

contextAppendAssoc :
  (xs ys zs : ctxt) →
  (xs ◃◃ ys) ◃◃ zs ≡ xs ◃◃ (ys ◃◃ zs)
contextAppendAssoc ε ys zs = refl
contextAppendAssoc (x ◅ xs) ys zs =
  cong (x ◅_) (contextAppendAssoc xs ys zs)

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

appendLeftMember :
  {Γ Δ : ctxt} {a : ATy'} →
  a ∈ Γ → a ∈ (Γ ◃◃ Δ)
appendLeftMember (done refl ◅ _) = done refl ◅ ε
appendLeftMember (step _ ◅ ix) = step _ ◅ appendLeftMember ix

appendRightMember :
  {Γ Δ : ctxt} {a : ATy'} →
  a ∈ Δ → a ∈ (Γ ◃◃ Δ)
appendRightMember {Γ = ε} ix = ix
appendRightMember {Γ = _ ◅ Γ} ix = step _ ◅ appendRightMember ix

concatMapMember :
  {m : ℕ} {a : ATy'} →
  (outputs : Fin m → ctxt) →
  (clusters : Data.List.List (Fin m)) →
  (cl : Fin m) →
  FinInList cl clusters →
  a ∈ outputs cl →
  a ∈ concat (map outputs (listToStar clusters))
concatMapMember outputs Data.List.[] cl () member
concatMapMember outputs (head Data.List.∷ rest) .head
  (finHere refl) member = appendLeftMember member
concatMapMember outputs (head Data.List.∷ rest) cl
  (finThere occurrence) member =
  appendRightMember (concatMapMember outputs rest cl occurrence member)

clusterOutputPrefix :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) → (prefix : ctxt) →
  a ∈ prefix → a ∈ clusterOutputFold l f c indices prefix
clusterOutputPrefix l f c Data.List.[] prefix member = member
clusterOutputPrefix l f c (ix Data.List.∷ indices) prefix member
  with f ix Data.Fin.≟ c
... | yes refl =
  clusterOutputPrefix l f c indices
    (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
    (appendLeftMember member)
... | no _ = clusterOutputPrefix l f c indices prefix member

clusterOutputFoldContains :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) → (prefix : ctxt) →
  (ix : Fin n) → FinInList ix indices →
  a ∈ AOut (proj₁ (proj₂ (lookupOp l ix))) → f ix ≡ c →
  a ∈ clusterOutputFold l f c indices prefix
clusterOutputFoldContains l f c Data.List.[] prefix ix () _ sameCluster
clusterOutputFoldContains l f c (head Data.List.∷ indices) prefix
  .head (finHere refl) member sameCluster
  with f head Data.Fin.≟ c
... | yes refl =
  clusterOutputPrefix l f c indices
    (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l head))))
    (appendRightMember member)
... | no ¬same = ⊥-elim (¬same sameCluster)
clusterOutputFoldContains l f c (head Data.List.∷ indices) prefix ix
  (finThere occurrence) member sameCluster
  with f head Data.Fin.≟ c
... | yes refl =
  clusterOutputFoldContains l f c indices
    (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l head))))
    ix occurrence member sameCluster
... | no _ = clusterOutputFoldContains l f c indices prefix ix occurrence member sameCluster

clustersBeforeInject₁ :
  {m : ℕ} → (c : Fin m) →
  clustersBefore (inject₁ c) ≡ Data.List.map inject₁ (clustersBefore c)
clustersBeforeInject₁ {m = Data.Nat.zero} ()
clustersBeforeInject₁ {m = Data.Nat.suc m} zero = refl
clustersBeforeInject₁ {m = Data.Nat.suc m} (suc c) =
  cong
    (λ prefix →
      inject₁ (inject₁ c) Data.List.∷ Data.List.map inject₁ prefix)
    (clustersBeforeInject₁ c)

outputsBeforeCluster :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → Fin m → ctxt
outputsBeforeCluster l f c =
  concat
    (map (outputsForCluster l f)
      (listToStar (clustersBefore c)))

outputsBeforeClusterSuc :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin (Data.Nat.suc m)) →
  (c : Fin m) →
  outputsBeforeCluster l f (suc c) ≡
  outputsForCluster l f (inject₁ c) ◃◃
  concat
    (map (outputsForCluster l f)
      (listToStar (Data.List.map inject₁ (clustersBefore c))))
outputsBeforeClusterSuc l f c = refl

clusterOutputsFrom :
  {m : ℕ} → (Fin m → ctxt) → Data.List.List (Fin m) → ctxt
clusterOutputsFrom outputs Data.List.[] = ε
clusterOutputsFrom outputs (cl Data.List.∷ rest) =
  clusterOutputsFrom outputs rest ◃◃ outputs cl

clusterOutputsFromMap :
  {m : ℕ} → (outputs : Fin (Data.Nat.suc m) → ctxt) →
  (clusters : Data.List.List (Fin m)) →
  clusterOutputsFrom outputs (Data.List.map suc clusters) ≡
  clusterOutputsFrom (λ c → outputs (suc c)) clusters
clusterOutputsFromMap outputs Data.List.[] = refl
clusterOutputsFromMap outputs (cl Data.List.∷ rest) =
  cong
    (λ prefix → prefix ◃◃ outputs (suc cl))
    (clusterOutputsFromMap outputs rest)

finInListMapSuc :
  {n : ℕ} {ix : Fin n} {indices : Data.List.List (Fin n)} →
  FinInList ix indices →
  FinInList (suc ix) (Data.List.map suc indices)
finInListMapSuc (finHere refl) = finHere refl
finInListMapSuc (finThere member) = finThere (finInListMapSuc member)

finInAllFin : {n : ℕ} → (ix : Fin n) → FinInList ix (allFin n)
finInAllFin {Data.Nat.zero} ()
finInAllFin {Data.Nat.suc n} zero =
  subst (FinInList zero) (sym (allFinSuccessor n)) (finHere refl)
finInAllFin {Data.Nat.suc n} (suc ix) =
  subst (FinInList (suc ix)) (sym (allFinSuccessor n))
    (finThere (finInListMapSuc (finInAllFin ix)))

operationOutputBeforeCluster :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) →
  (consumer producer : Fin n) →
  FinInList (f producer) (clustersBefore (f consumer)) →
  a ∈ AOut (proj₁ (proj₂ (lookupOp l producer))) →
  a ∈ outputsBeforeCluster l f (f consumer)
operationOutputBeforeCluster l f consumer producer clusterMember outputMember =
  concatMapMember (outputsForCluster l f)
    (clustersBefore (f consumer)) (f producer) clusterMember
    (clusterOutputFoldContains l f (f producer) (allFin _) ε producer
      (finInAllFin producer) outputMember refl)

clusterOutputsFromSuccessor :
  {m : ℕ} → (outputs : Fin (Data.Nat.suc m) → ctxt) →
  clusterOutputsFrom outputs (allFin (Data.Nat.suc m)) ≡
  clusterOutputsFrom (λ c → outputs (suc c)) (allFin m) ◃◃ outputs zero
clusterOutputsFromSuccessor {m} outputs =
  trans
    (cong (clusterOutputsFrom outputs) (allFinSuccessor m))
    (cong
      (λ prefix → prefix ◃◃ outputs zero)
      (clusterOutputsFromMap outputs (allFin m)))

allClusterOutputs :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → ctxt
allClusterOutputs l f =
  clusterOutputsFrom (outputsForCluster l f) (allFin _)

clusterOutputsFromContains :
  {m : ℕ} {a : ATy'} →
  (outputs : Fin m → ctxt) → (clusters : Data.List.List (Fin m)) →
  (cl : Fin m) → FinInList cl clusters → a ∈ outputs cl →
  a ∈ clusterOutputsFrom outputs clusters
clusterOutputsFromContains outputs Data.List.[] cl () member
clusterOutputsFromContains outputs (head Data.List.∷ rest) .head
  (finHere refl) member =
  appendRightMember member
clusterOutputsFromContains outputs (head Data.List.∷ rest) cl
  (finThere occurrence) member =
  appendLeftMember
    (clusterOutputsFromContains outputs rest cl occurrence member)

operationOutputInAllClusters :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (ix : Fin n) →
  a ∈ AOut (proj₁ (proj₂ (lookupOp l ix))) →
  a ∈ allClusterOutputs l f
operationOutputInAllClusters l f ix member =
  clusterOutputsFromContains
    (outputsForCluster l f) (allFin _) (f ix) (finInAllFin (f ix))
    (clusterOutputFoldContains l f (f ix) (allFin _) ε ix
      (finInAllFin ix) member refl)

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

data ClusterChain :
     {m : ℕ} →
     (gamma : Fin m → ctxt) →
     (outputs : Fin m → ctxt) →
     ctxt → Set where
  chainEmpty :
    {gamma : Fin Data.Nat.zero → ctxt} →
    {outputs : Fin Data.Nat.zero → ctxt} →
    {environment : ctxt} →
    ClusterChain gamma outputs environment

  chainStep :
    {m : ℕ} →
    {gamma : Fin (Data.Nat.suc m) → ctxt} →
    {outputs : Fin (Data.Nat.suc m) → ctxt} →
    {environment : ctxt} →
    gamma zero ≡ environment →
    ((c : Fin m) →
      gamma (suc c) ≡ outputs (inject₁ c) ◃◃ gamma (inject₁ c)) →
    ClusterChain gamma outputs environment

shiftClusterChain :
  {m : ℕ}
  {gamma : Fin (Data.Nat.suc m) → ctxt}
  {outputs : Fin (Data.Nat.suc m) → ctxt}
  {environment : ctxt} →
  ClusterChain gamma outputs environment →
  ClusterChain
    (λ c → gamma (suc c))
    (λ c → outputs (suc c))
    (outputs zero ◃◃ environment)
shiftClusterChain {m = Data.Nat.zero} (chainStep _ _) = chainEmpty
shiftClusterChain {m = Data.Nat.suc m} {outputs = outputs}
  (chainStep head next) =
  chainStep
    (trans (next zero) (cong (λ env → outputs zero ◃◃ env) head))
    (λ c → next (suc c))

shiftClusterSchedule :
  {m : ℕ}
  {gamma : Fin (Data.Nat.suc m) → ctxt}
  {outputs : Fin (Data.Nat.suc m) → ctxt}
  {clusters : Data.List.List (Fin m)}
  {environment final : ctxt} →
  ClusterSchedule
    (λ c → gamma (suc c))
    (λ c → outputs (suc c))
    clusters environment final →
  ClusterSchedule gamma outputs (Data.List.map suc clusters) environment final
shiftClusterSchedule scheduleDone = scheduleDone
shiftClusterSchedule (scheduleStep env rest) =
  scheduleStep env (shiftClusterSchedule rest)

scheduleFromChain :
  {m : ℕ} {gamma : Fin m → ctxt} {outputs : Fin m → ctxt}
  {environment : ctxt} →
  ClusterChain gamma outputs environment →
  ClusterSchedule gamma outputs (allFin m) environment
    (clusterOutputsFrom outputs (allFin m) ◃◃ environment)
scheduleFromChain {m = Data.Nat.zero} chainEmpty = scheduleDone
scheduleFromChain
  {m = Data.Nat.suc m} {gamma = gamma} {outputs = outputs}
  {environment = environment} chain@(chainStep first next) =
  let shiftedOutputs =
        clusterOutputsFrom (λ c → outputs (suc c)) (allFin m)
      finalContextEquality =
        trans
          (sym (contextAppendAssoc shiftedOutputs (outputs zero) environment))
          (cong
            (λ prefix → prefix ◃◃ environment)
            (sym (clusterOutputsFromSuccessor outputs)))
  in
  subst
    (λ final →
      ClusterSchedule gamma outputs (allFin (Data.Nat.suc m))
        environment final)
    finalContextEquality
    (subst
      (λ clusters →
        ClusterSchedule gamma outputs clusters
          environment
          (shiftedOutputs ◃◃ (outputs zero ◃◃ environment)))
      (sym (allFinSuccessor m))
      (scheduleStep first
        (shiftClusterSchedule
          (scheduleFromChain (shiftClusterChain chain)))))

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
      (AIn (proj₁ (proj₂ (lookupStrongOpWithInputs l ix))))) →
    (inputEnvironment :
      Weakening
        (proj₁ (lookupStrongOpWithInputs l ix))
        (prefix ◃◃ gamma cl)) →
    weakenAllIn
      (proj₁ (proj₂ (proj₂ (proj₂ (lookupStrongOpWithInputs l ix)))))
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
clusterEnvironment :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  Fin (Solution.m s) → ctxt
clusterEnvironment {Γ = Γ} l s cl =
  outputsBeforeCluster l (Solution.clusterOf s) cl ◃◃ Γ

clusterEnvironmentStep :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin (Data.Nat.suc m)) →
  (c : Fin m) →
  (outputsBeforeCluster l f (suc c) ◃◃ Γ) ≡
  outputsForCluster l f (inject₁ c) ◃◃
    (outputsBeforeCluster l f (inject₁ c) ◃◃ Γ)
clusterEnvironmentStep {Γ = Γ} l f c =
  let
    clusterOutput = outputsForCluster l f (inject₁ c)
    previousOutputs =
      concat
        (map (outputsForCluster l f)
          (listToStar (Data.List.map inject₁ (clustersBefore c))))
    previousOutputsMatch :
      previousOutputs ≡ outputsBeforeCluster l f (inject₁ c)
    previousOutputsMatch =
      cong
        (λ labels →
          concat (map (outputsForCluster l f) (listToStar labels)))
        (sym (clustersBeforeInject₁ c))
  in
  trans
    (cong (λ prefix → prefix ◃◃ Γ)
      (outputsBeforeClusterSuc l f c))
    (trans
      (contextAppendAssoc clusterOutput previousOutputs Γ)
      (cong
        (λ prefix → clusterOutput ◃◃ (prefix ◃◃ Γ))
        previousOutputsMatch))

clusterEnvironmentChain :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  ClusterChain
    (clusterEnvironment l s)
    (outputsForCluster l (Solution.clusterOf s))
    Γ
clusterEnvironmentChain l record
  { m = Data.Nat.zero
  ; clusterOf = clusterOf
  } = chainEmpty
clusterEnvironmentChain l record
  { m = Data.Nat.suc m
  ; clusterOf = clusterOf
  } =
  chainStep refl
    (clusterEnvironmentStep l clusterOf)

record BuildSolution {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                     (l : L Γ τ n) (s : Solution l) : Set where
  field
    schedule :
      ClusterSchedule (clusterEnvironment l s)
        (outputsForCluster l (Solution.clusterOf s))
        (allFin (Solution.m s)) Γ
        (allClusterOutputs l (Solution.clusterOf s) ◃◃ Γ)
    resultSelection :
      AllIn (allClusterOutputs l (Solution.clusterOf s) ◃◃ Γ) τ
    operationEnvironment :
      (ix : Fin n) →
      Op
        (clusterEnvironment l s (Solution.clusterOf s ix))
        (proj₁ (proj₂ (lookupOp l ix)))
    clusterEvidence :
      (cl : Fin (Solution.m s)) →
      ClusterEvidence l (Solution.clusterOf s)
        (clusterEnvironment l s) cl (allFin n) ε
        (outputsForCluster l (Solution.clusterOf s) cl)

deriveClusterSchedule :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  ClusterSchedule (clusterEnvironment l s)
    (outputsForCluster l (Solution.clusterOf s))
    (allFin (Solution.m s)) Γ
    (allClusterOutputs l (Solution.clusterOf s) ◃◃ Γ)
deriveClusterSchedule l s =
  scheduleFromChain (clusterEnvironmentChain l s)

sourceInBuildContext :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (s : Solution l) → ValueSource l a →
  a ∈ (allClusterOutputs l (Solution.clusterOf s) ◃◃ Γ)
sourceInBuildContext l s (externalSource ix) =
  weakenIdx ix (wnos wid)
sourceInBuildContext l s (operationSource ix outputs member outputsMatch) =
  appendLeftMember
    (operationOutputInAllClusters l (Solution.clusterOf s) ix
      (subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member))

sourcesInBuildContext :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt} →
  (l : L Γ τ n) → (s : Solution l) → Sources l Δ →
  AllIn (allClusterOutputs l (Solution.clusterOf s) ◃◃ Γ) Δ
sourcesInBuildContext l s sources[] = all[]
sourcesInBuildContext l s (sources∷ source rest) =
  all∷ (sourceInBuildContext l s source)
    (sourcesInBuildContext l s rest)

deriveResultSelection :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  AllIn (allClusterOutputs l (Solution.clusterOf s) ◃◃ Γ) τ
deriveResultSelection l s valid =
  sourcesInBuildContext l s
    (DataflowGraph.resultSources (dataflowGraph l))

splitInfusibleOrderAppend :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) →
  (edges₁ edges₂ : Data.List.List (Fin n × Fin n)) →
  InfusibleOrder s (edges₁ Data.List.++ edges₂) →
  InfusibleOrder s edges₁ × InfusibleOrder s edges₂
splitInfusibleOrderAppend s Data.List.[] edges₂ order = tt , order
splitInfusibleOrderAppend s
  ((producer , consumer) Data.List.∷ edges₁) edges₂ (head , rest)
  with splitInfusibleOrderAppend s edges₁ edges₂ rest
... | order₁ , order₂ = (head , order₁) , order₂

renameEOpAt :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} (s : Solution l) (consumer : Fin n) →
  {Δ : ctxt} {ty : ETy} →
  (e : EOp Δ ty) → (sources : Sources l Δ) →
  InfusibleOrder s (scalarInfusibleEdges e sources consumer) →
  EOp (clusterEnvironment l s (Solution.clusterOf s consumer)) ty
renameEOpAt s consumer (prim x) sources order = prim x
renameEOpAt {l = l} s consumer (idx ix e) sources order
  with sourceAt sources ix
... | externalSource external =
  idx (appendRightMember external)
    (renameEOpAt s consumer e sources order)
... | operationSource producer outputs member outputsMatch
  with order
... | clusterMember , restOrder =
  idx
    (appendLeftMember
      (operationOutputBeforeCluster l (Solution.clusterOf s)
        consumer producer clusterMember
        (subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member)))
    (renameEOpAt s consumer e sources restOrder)

renameOpAt :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} (s : Solution l) (consumer : Fin n) →
  {Δ : ctxt} {ty : ATy} →
  (operation : Op Δ ty) → (sources : Sources l Δ) →
  InfusibleOrder s
    (operationScalarInfusibleEdges operation sources consumer) →
  Op (clusterEnvironment l s (Solution.clusterOf s consumer)) ty
renameOpAt s consumer (Map f) sources order =
  Map (renameEOpAt s consumer f sources order)
renameOpAt s consumer (Generate size f) sources order
  with splitInfusibleOrderAppend s
    (scalarInfusibleEdges size sources consumer)
    (scalarInfusibleEdges f sources consumer)
    order
... | sizeOrder , functionOrder =
  Generate
    (renameEOpAt s consumer size sources sizeOrder)
    (renameEOpAt s consumer f sources functionOrder)

deriveOperationEnvironment :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (ix : Fin n) →
  Op
    (clusterEnvironment l s (Solution.clusterOf s ix))
    (proj₁ (proj₂ (lookupOp l ix)))
deriveOperationEnvironment l s (_ , (_ , scalarOrders)) ix =
  renameOpAt {l = l} s ix
    (proj₂ (proj₂ (lookupOp l ix)))
    (DataflowGraph.operationContexts (dataflowGraph l) ix)
    (scalarOrders ix)

deriveClusterEvidenceScan :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  (cl : Fin (Solution.m s)) →
  (indices : Data.List.List (Fin n)) → (prefix : ctxt) →
  ClusterEvidence l (Solution.clusterOf s) (clusterEnvironment l s) cl
    indices prefix
    (clusterOutputFold l (Solution.clusterOf s) cl indices prefix)
deriveClusterEvidenceScan l s cl Data.List.[] prefix = clusterDone
deriveClusterEvidenceScan l s cl (ix Data.List.∷ indices) prefix
  with Solution.clusterOf s ix Data.Fin.≟ cl
... | yes refl =
  clusterAdd refl {!!} {!!} {!!}
    (deriveClusterEvidenceScan l s cl indices
      (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix)))))
... | no differentCluster =
  clusterSkip differentCluster
    (deriveClusterEvidenceScan l s cl indices prefix)

deriveClusterEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (cl : Fin (Solution.m s)) →
  ClusterEvidence l (Solution.clusterOf s) (clusterEnvironment l s) cl
    (allFin n) ε (outputsForCluster l (Solution.clusterOf s) cl)
deriveClusterEvidence l s valid cl =
  deriveClusterEvidenceScan l s cl (allFin _) ε

-- Assemble the separately derived schedule, selection, and per-operation
-- evidence into the data consumed by the AST builder.
deriveBuildSolution :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  Constraint l s → BuildSolution l s
deriveBuildSolution l s valid = record
  { schedule = deriveClusterSchedule l s
  ; resultSelection = deriveResultSelection l s valid
  ; operationEnvironment = deriveOperationEnvironment l s valid
  ; clusterEvidence = deriveClusterEvidence l s valid
  }

renamedOpAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (plan : BuildSolution l s) →
  (ix : Fin n) →
  Op (clusterEnvironment l s (Solution.clusterOf s ix))
     (proj₁ (proj₂ (lookupOp l ix)))
renamedOpAt l s plan ix = BuildSolution.operationEnvironment plan ix

weakenedOpAtCluster :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (plan : BuildSolution l s) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  Solution.clusterOf s ix ≡ cl →
  Op (clusterEnvironment l s cl) (proj₁ (proj₂ (lookupOp l ix)))
weakenedOpAtCluster l s plan .(Solution.clusterOf s ix) ix refl =
  renamedOpAt l s plan ix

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
  ClusterEvidence l (Solution.clusterOf s) (clusterEnvironment l s) cl
    indices prefix final →
  BuiltCluster (clusterEnvironment l s cl) prefix →
  BuiltCluster (clusterEnvironment l s cl) final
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
    (clusterEnvironment l s)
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
  (p : L Γ τ n) → (s : Solution p) → Constraint p s → K Γ τ
optimize l s valid =
  let plan = deriveBuildSolution l s valid
  in buildScheduled l s plan
       (BuildSolution.schedule plan)
       (BuildSolution.resultSelection plan)
