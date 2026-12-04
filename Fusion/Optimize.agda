module Fusion.Optimize where

import Data.Nat.Properties as NatP

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; inject₁; lower₁; zero; suc; toℕ; _≟_; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (inject₁-lower₁; toℕ-inject₁; toℕ-lower₁; toℕ<n)
open import Data.List using (allFin)
open import Data.List.Properties using (map-tabulate)
open import Data.Nat using (ℕ; _≤_; _<_; z≤n; s≤s; z<s; s<s)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List; _∷_)
open import Data.Star.Pointer using (done; step)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (concat; ε; map; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; cong₂; refl; subst; sym; trans)
open import Relation.Nullary.Decidable using (Dec; no; yes)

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
    ℕ → -- traversal order of the fused array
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
  Fusion ε outputs inputs rightOutputs envInputs (outputs ◅◅ rightOutputs)
mergePlanToFusion {rightOutputs = rightOutputs} plan[] =
  rightOutsExact rightOutputs Base
mergePlanToFusion (passOutput plan) = leftOut (mergePlanToFusion plan)
mergePlanToFusion (useOutput o plan) = Diagonal o (mergePlanToFusion plan)
mergePlanToFusion (useEnvironment _ plan) = rightIn (mergePlanToFusion plan)

mergePlanInputs :
  {Γ outputs envInputs inputs : List ATy'} →
  (plan : MergePlan Γ outputs envInputs inputs) →
  AllIn (outputs ◅◅ Γ) inputs
mergePlanInputs plan[] = all[]
mergePlanInputs {Γ = Γ} {outputs = x ◅ outputs}
                (passOutput plan) =
  weakenAllIn (mergePlanInputs plan) (wno wid)
mergePlanInputs {Γ = Γ} {outputs = x ◅ outputs}
                (useOutput _ plan) =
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
mergePlanEnvironmentInputs (useOutput _ plan) =
  mergePlanEnvironmentInputs plan
mergePlanEnvironmentInputs (useEnvironment ix plan) =
  all∷ ix (mergePlanEnvironmentInputs plan)

selectedMember :
  {Γ Δ : ctxt} {a : ATy'} → AllIn Γ Δ → a ∈ Δ → a ∈ Γ
selectedMember (all∷ ix rest) (done refl ◅ _) = ix
selectedMember (all∷ ix rest) (step _ ◅ member) =
  selectedMember rest member

composeAllIn :
  {Γ Δ inputs : ctxt} → AllIn Γ Δ → AllIn Δ inputs → AllIn Γ inputs
composeAllIn environment all[] = all[]
composeAllIn environment (all∷ ix inputs) =
  all∷ (selectedMember environment ix) (composeAllIn environment inputs)

composeAllInTwoIdentity :
  {Γ : ctxt} {a b : ATy'} →
  (inputs : AllIn Γ (a ◅ b ◅ ε)) →
  composeAllIn inputs
    (all∷ (done refl ◅ ε)
      (all∷ (step _ ◅ done refl ◅ ε) all[])) ≡ inputs
composeAllInTwoIdentity (all∷ _ (all∷ _ all[])) = refl

appendAllIn :
  {Γ : ctxt} {xs ys : List ATy'} →
  AllIn Γ xs → AllIn Γ ys → AllIn Γ (xs ◅◅ ys)
appendAllIn all[] ys = ys
appendAllIn (all∷ ix xs) ys = all∷ ix (appendAllIn xs ys)

contextAppendAssoc :
  (xs ys zs : ctxt) →
  (xs ◅◅ ys) ◅◅ zs ≡ xs ◅◅ (ys ◅◅ zs)
contextAppendAssoc ε ys zs = refl
contextAppendAssoc (x ◅ xs) ys zs =
  cong (x ◅_) (contextAppendAssoc xs ys zs)

contextAppendRightIdentity :
  (xs : ctxt) → xs ◅◅ ε ≡ xs
contextAppendRightIdentity ε = refl
contextAppendRightIdentity (x ◅ xs) =
  cong (x ◅_) (contextAppendRightIdentity xs)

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

passOutputs :
  {Γ outputs : ctxt} →
  MergePlan Γ outputs ε ε
passOutputs {outputs = ε} = plan[]
passOutputs {outputs = x ◅ outputs} =
  passOutput (passOutputs {outputs = outputs})

passOutputsNoInputs :
  {Γ outputs : ctxt} →
  mergePlanInputs (passOutputs {Γ = Γ} {outputs = outputs}) ≡ all[]
passOutputsNoInputs {outputs = ε} = refl
passOutputsNoInputs {Γ = Γ} {outputs = x ◅ outputs} =
  cong (λ selected → weakenAllIn selected (wno wid))
    (passOutputsNoInputs {Γ = Γ} {outputs = outputs})

routeEnvironmentInput :
  {Γ prefix : ctxt} {a : ATy'} →
  a ∈ Γ →
  MergePlan Γ prefix (a ◅ ε) (a ◅ ε)
routeEnvironmentInput {prefix = ε} member =
  useEnvironment member plan[]
routeEnvironmentInput {prefix = x ◅ prefix} member =
  passOutput (routeEnvironmentInput {prefix = prefix} member)

routePrefixInput :
  {Γ prefix : ctxt} {a : ATy'} →
  ℕ →
  a ∈ prefix →
  MergePlan Γ prefix ε (a ◅ ε)
routePrefixInput {prefix = x ◅ prefix} o (done refl ◅ _) =
  useOutput o (passOutputs {outputs = prefix})
routePrefixInput {prefix = x ◅ prefix} o (step _ ◅ member) =
  passOutput (routePrefixInput {prefix = prefix} o member)

appendMergePlan :
  {Γ : ctxt}
  {leftOutputs rightOutputs leftEnvironment rightEnvironment : ctxt}
  {leftInputs rightInputs : List ATy'} →
  MergePlan Γ leftOutputs leftEnvironment leftInputs →
  MergePlan Γ rightOutputs rightEnvironment rightInputs →
  MergePlan Γ (leftOutputs ◅◅ rightOutputs)
    (leftEnvironment ◅◅ rightEnvironment)
    (leftInputs ◅◅ rightInputs)
appendMergePlan plan[] right = right
appendMergePlan (passOutput plan) right =
  passOutput (appendMergePlan plan right)
appendMergePlan (useOutput o plan) right =
  useOutput o (appendMergePlan plan right)
appendMergePlan (useEnvironment member plan) right =
  useEnvironment member (appendMergePlan plan right)

routeEnvironmentInputs :
  {Γ inputs : ctxt} →
  AllIn Γ inputs → MergePlan Γ ε inputs inputs
routeEnvironmentInputs all[] = plan[]
routeEnvironmentInputs (all∷ member rest) =
  useEnvironment member (routeEnvironmentInputs rest)

addEnvironmentInputs :
  {Γ outputs : ctxt}
  {leftEnvironment environmentInputs : ctxt}
  {leftInputs : List ATy'} →
  MergePlan Γ outputs leftEnvironment leftInputs →
  AllIn Γ environmentInputs →
  MergePlan Γ outputs (leftEnvironment ◅◅ environmentInputs)
    (leftInputs ◅◅ environmentInputs)
addEnvironmentInputs plan[] inputs = routeEnvironmentInputs inputs
addEnvironmentInputs (passOutput plan) inputs =
  passOutput (addEnvironmentInputs plan inputs)
addEnvironmentInputs (useOutput o plan) inputs =
  useOutput o (addEnvironmentInputs plan inputs)
addEnvironmentInputs (useEnvironment member plan) inputs =
  useEnvironment member (addEnvironmentInputs plan inputs)

mergeInToFusion : {Γ γ ρ : ctxt} {τ σ : ATy} →
  SplitAllIn Γ (AOut τ) γ ρ (AIn σ) →
  Σ ctxt λ σ₁ → Permutation (AIn σ) σ₁ × Fusion (AIn τ) (AOut τ) σ₁ (AOut σ) (AIn τ ◅◅ γ) (AOut τ ◅◅ AOut σ)
mergeInToFusion {γ = γ} {τ = τ} {σ = σ} split =
  _ , SplitAllIn.reorder split ,
  leftInsExact (AIn τ)
    (mergePlanToFusion {rightOutputs = AOut σ} (SplitAllIn.routing split))

consCluster : {Γ γ ρ : ctxt} {τ σ : ATy} → Cluster Γ τ → Op Γ σ → SplitAllIn Γ (AOut τ) γ ρ (AIn σ) → Cluster Γ ((AIn τ ◅◅ γ) ≡> (AOut τ ◅◅ AOut σ))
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
    (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix))))
... | no _ = clusterOutputFold l f c indices prefix

clusterOutputFoldAppend :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (left right : Data.List.List (Fin n)) → (prefix : ctxt) →
  clusterOutputFold l f c (left Data.List.++ right) prefix ≡
  clusterOutputFold l f c right (clusterOutputFold l f c left prefix)
clusterOutputFoldAppend l f c Data.List.[] right prefix = refl
clusterOutputFoldAppend l f c (ix Data.List.∷ left) right prefix
  with f ix Data.Fin.≟ c
... | yes refl =
  clusterOutputFoldAppend l f c left right
    (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix))))
... | no _ = clusterOutputFoldAppend l f c left right prefix

data ClusterChoices {n m : ℕ}
                    (f : Fin n → Fin m) (cl : Fin m) :
                    Data.List.List (Fin n) → Set where
  choices[] : ClusterChoices f cl Data.List.[]
  choices∷ :
    ∀ {head indices} →
    Dec (f head ≡ cl) →
    (choices : ClusterChoices f cl indices) →
    ClusterChoices f cl (head Data.List.∷ indices)

clusterChoices :
  {n m : ℕ} (f : Fin n → Fin m) (cl : Fin m) →
  (indices : Data.List.List (Fin n)) →
  ClusterChoices f cl indices
clusterChoices f cl Data.List.[] = choices[]
clusterChoices f cl (head Data.List.∷ indices) =
  choices∷ (f head Data.Fin.≟ cl) (clusterChoices f cl indices)

clusterOutputsInOrderChoice :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  {indices : Data.List.List (Fin n)} →
  ClusterChoices f c indices → ctxt
clusterOutputsInOrderChoice l f c choices[] = ε
clusterOutputsInOrderChoice l f c
  (choices∷ {head = ix} choice rest)
  with choice
... | yes refl =
  AOut (proj₁ (proj₂ (lookupOp l ix))) ◅◅
  clusterOutputsInOrderChoice l f c rest
... | no _ = clusterOutputsInOrderChoice l f c rest

clusterOutputsInOrder :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  Data.List.List (Fin n) → ctxt
clusterOutputsInOrder l f c indices =
  clusterOutputsInOrderChoice l f c (clusterChoices f c indices)

clusterOutputFoldShift :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) → (prefix : ctxt) →
  clusterOutputFold l f c indices prefix ≡
  prefix ◅◅ clusterOutputFold l f c indices ε
clusterOutputFoldShift l f c Data.List.[] prefix =
  sym (contextAppendRightIdentity prefix)
clusterOutputFoldShift l f c (ix Data.List.∷ indices) prefix
  with f ix Data.Fin.≟ c
... | yes refl =
  trans
    (clusterOutputFoldShift l f c indices
      (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix)))))
    (trans
      (contextAppendAssoc prefix
        (AOut (proj₁ (proj₂ (lookupOp l ix))))
        (clusterOutputFold l f c indices ε))
      (cong (prefix ◅◅_)
        (sym
          (clusterOutputFoldShift l f c indices
            (AOut (proj₁ (proj₂ (lookupOp l ix))))))))
... | no _ = clusterOutputFoldShift l f c indices prefix

clusterOutputFoldInOrder :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) →
  clusterOutputFold l f c indices ε ≡
  clusterOutputsInOrder l f c indices
clusterOutputFoldInOrder l f c Data.List.[] = refl
clusterOutputFoldInOrder l f c (ix Data.List.∷ indices)
  with f ix Data.Fin.≟ c
... | yes refl =
  trans
    (clusterOutputFoldShift l f c indices
      (AOut (proj₁ (proj₂ (lookupOp l ix)))))
    (cong (AOut (proj₁ (proj₂ (lookupOp l ix))) ◅◅_)
      (clusterOutputFoldInOrder l f c indices))
... | no _ = clusterOutputFoldInOrder l f c indices

routeOperationOutputChoice :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} {a : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) →
  (producer : Fin n) → (outputs : List ATy') →
  a ∈ outputs →
  outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer))) →
  f producer ≡ cl →
  {indices : Data.List.List (Fin n)} →
  (choices : ClusterChoices f cl indices) →
  FinInList producer indices →
  MergePlan environment
    (clusterOutputsInOrderChoice l f cl
      choices)
    ε (a ◅ ε)
routeOperationOutputChoice f order cl producer outputs member outputsMatch sameCluster
  choices[] ()
routeOperationOutputChoice {l = l} f order cl producer outputs member
  outputsMatch sameCluster
  (choices∷ {head = head} choice rest) (finHere refl)
  with choice
... | yes refl =
  appendMergePlan
    (routePrefixInput (order producer)
      (subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member))
    (passOutputs
      {outputs = clusterOutputsInOrderChoice l f cl rest})
... | no different = ⊥-elim (different sameCluster)
routeOperationOutputChoice {l = l} f order cl producer outputs member
  outputsMatch sameCluster
  (choices∷ {head = head} choice rest) (finThere occurrence)
  with choice
... | yes refl =
  appendMergePlan
    (passOutputs {outputs = AOut (proj₁ (proj₂ (lookupOp l head)))})
    (routeOperationOutputChoice f order cl producer outputs member
      outputsMatch sameCluster rest occurrence)
... | no _ =
  routeOperationOutputChoice f order cl producer outputs member
    outputsMatch sameCluster rest occurrence

routeOperationOutput :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} {a : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) →
  (producer : Fin n) → (outputs : List ATy') →
  a ∈ outputs →
  outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer))) →
  f producer ≡ cl →
  (indices : Data.List.List (Fin n)) →
  FinInList producer indices →
  MergePlan environment (clusterOutputsInOrder l f cl indices) ε (a ◅ ε)
routeOperationOutput f order cl producer outputs member outputsMatch sameCluster
  indices occurrence =
  routeOperationOutputChoice f order cl producer outputs member
    outputsMatch sameCluster (clusterChoices f cl indices) occurrence

prependRouted :
  {environment : ctxt} {a b : ATy'} (O : ctxt) {O2 : ctxt} →
  Σ (List ATy') (λ routed →
    Permutation (a ◅ b ◅ ε) routed × MergePlan environment O2 ε routed) →
  Σ (List ATy') (λ routed →
    Permutation (a ◅ b ◅ ε) routed × MergePlan environment (O ◅◅ O2) ε routed)
prependRouted O (routed , reorder , plan) =
  routed , reorder , appendMergePlan (passOutputs {outputs = O}) plan

prependProj :
  {environment : ctxt} {a b : ATy'} (O : ctxt) {O2 : ctxt} →
  (t : Σ (List ATy') (λ routed →
    Permutation (a ◅ b ◅ ε) routed × MergePlan environment O2 ε routed)) →
  prependRouted {environment = environment} {a = a} {b = b} O t
  ≡ (proj₁ t , proj₁ (proj₂ t) ,
     appendMergePlan (passOutputs {outputs = O}) (proj₂ (proj₂ t)))
prependProj O (routed , reorder , plan) = refl

routeOperationOutputsChoice :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n}
  {a b : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) →
  (firstProducer : Fin n) → (firstOutputs : List ATy') →
  a ∈ firstOutputs →
  firstOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l firstProducer))) →
  f firstProducer ≡ cl →
  (secondProducer : Fin n) → (secondOutputs : List ATy') →
  b ∈ secondOutputs →
  secondOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l secondProducer))) →
  f secondProducer ≡ cl →
  firstProducer ≢ secondProducer →
  {indices : Data.List.List (Fin n)} →
  (choices : ClusterChoices f cl indices) →
  FinInList firstProducer indices →
  FinInList secondProducer indices →
  Σ (List ATy') λ routedInputs →
    Permutation (a ◅ b ◅ ε) routedInputs ×
    MergePlan environment
      (clusterOutputsInOrderChoice l f cl
        choices)
      ε routedInputs
routeOperationOutputsChoice f order cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember
  secondMatch secondSame different choices[] () secondOccurrence
routeOperationOutputsChoice {l = l} f order cl firstProducer firstOutputs
  firstMember firstMatch firstSame secondProducer secondOutputs
  secondMember secondMatch secondSame different
  (choices∷ _ _) (finHere refl) (finHere refl) =
  ⊥-elim (different refl)
routeOperationOutputsChoice {l = l} f order cl firstProducer firstOutputs
  firstMember firstMatch firstSame secondProducer secondOutputs
  secondMember secondMatch secondSame different
  (choices∷ choice rest) (finHere refl) (finThere secondOccurrence)
  with choice
... | yes refl =
  _ , perm-keep (perm-keep perm-empty) ,
  appendMergePlan
    (routePrefixInput (order firstProducer)
      (subst (λ outputTypes → _ ∈ outputTypes) firstMatch firstMember))
    (routeOperationOutputChoice f order cl secondProducer
      secondOutputs secondMember secondMatch secondSame
      rest secondOccurrence)
... | no notSame = ⊥-elim (notSame firstSame)
routeOperationOutputsChoice {l = l} f order cl firstProducer firstOutputs
  firstMember firstMatch firstSame secondProducer secondOutputs
  secondMember secondMatch secondSame different
  (choices∷ choice rest) (finThere firstOccurrence) (finHere refl)
  with choice
... | yes refl =
  _ , perm-swap ,
  appendMergePlan
    (routePrefixInput (order secondProducer)
      (subst (λ outputTypes → _ ∈ outputTypes) secondMatch secondMember))
    (routeOperationOutputChoice f order cl firstProducer
      firstOutputs firstMember firstMatch firstSame
      rest firstOccurrence)
... | no notSame = ⊥-elim (notSame secondSame)
routeOperationOutputsChoice {l = l} f order cl firstProducer firstOutputs
  firstMember firstMatch firstSame secondProducer secondOutputs
  secondMember secondMatch secondSame different
  (choices∷ {head = head} choice rest)
  (finThere firstOccurrence) (finThere secondOccurrence)
  with choice
... | yes refl =
  prependRouted (AOut (proj₁ (proj₂ (lookupOp l head))))
    (routeOperationOutputsChoice f order cl firstProducer firstOutputs
      firstMember firstMatch firstSame
      secondProducer secondOutputs secondMember
      secondMatch secondSame different rest
      firstOccurrence secondOccurrence)
... | no _ =
  routeOperationOutputsChoice f order cl firstProducer firstOutputs
    firstMember firstMatch firstSame secondProducer secondOutputs
    secondMember secondMatch secondSame different rest
    firstOccurrence secondOccurrence

routeOperationOutputs :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n}
  {a b : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) →
  (firstProducer : Fin n) → (firstOutputs : List ATy') →
  a ∈ firstOutputs →
  firstOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l firstProducer))) →
  f firstProducer ≡ cl →
  (secondProducer : Fin n) → (secondOutputs : List ATy') →
  b ∈ secondOutputs →
  secondOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l secondProducer))) →
  f secondProducer ≡ cl →
  firstProducer ≢ secondProducer →
  (indices : Data.List.List (Fin n)) →
  FinInList firstProducer indices →
  FinInList secondProducer indices →
  Σ (List ATy') λ routedInputs →
    Permutation (a ◅ b ◅ ε) routedInputs ×
    MergePlan environment (clusterOutputsInOrder l f cl indices) ε routedInputs
routeOperationOutputs f order cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember
  secondMatch secondSame different indices
  firstOccurrence secondOccurrence =
  routeOperationOutputsChoice f order cl firstProducer firstOutputs
    firstMember firstMatch firstSame
    secondProducer secondOutputs secondMember
    secondMatch secondSame different
    (clusterChoices f cl indices)
    firstOccurrence secondOccurrence

clusterOutputFoldSingletonAdd :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (ix : Fin n) → (prefix : ctxt) →
  f ix ≡ c →
  clusterOutputFold l f c Data.List.[ ix ] prefix ≡
  prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix)))
clusterOutputFoldSingletonAdd l f c ix prefix same
  with f ix Data.Fin.≟ c
... | yes refl = refl
... | no different = ⊥-elim (different same)

clusterOutputFoldSingletonSkip :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (ix : Fin n) → (prefix : ctxt) →
  f ix ≢ c →
  clusterOutputFold l f c Data.List.[ ix ] prefix ≡ prefix
clusterOutputFoldSingletonSkip l f c ix prefix different
  with f ix Data.Fin.≟ c
... | yes same = ⊥-elim (different same)
... | no _ = refl

outputsForCluster :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (Fin n → Fin m) → Fin m → ctxt
outputsForCluster l f c =
  clusterOutputFold l f c (allFin _) ε

appendLeftMember :
  {Γ Δ : ctxt} {a : ATy'} →
  a ∈ Γ → a ∈ (Γ ◅◅ Δ)
appendLeftMember (done refl ◅ _) = done refl ◅ ε
appendLeftMember (step _ ◅ ix) = step _ ◅ appendLeftMember ix

appendRightMember :
  {Γ Δ : ctxt} {a : ATy'} →
  a ∈ Δ → a ∈ (Γ ◅◅ Δ)
appendRightMember {Γ = ε} ix = ix
appendRightMember {Γ = _ ◅ Γ} ix = step _ ◅ appendRightMember ix

weakenIdxIdentity :
  {Γ : ctxt} {a : ATy'} → (member : a ∈ Γ) →
  weakenIdx member (wid {Γ = Γ}) ≡ member
weakenIdxIdentity (done refl ◅ ε) = refl
weakenIdxIdentity (step _ ◅ member) =
  cong (λ selected → step _ ◅ selected) (weakenIdxIdentity member)

weakenIdxUnderHead :
  {Γ : ctxt} {a x : ATy'} → (member : a ∈ Γ) →
  weakenIdx member (wno {a = x} (wid {Γ = Γ})) ≡ step _ ◅ member
weakenIdxUnderHead (done refl ◅ ε) = refl
weakenIdxUnderHead (step _ ◅ member) =
  cong (λ selected → step _ ◅ step _ ◅ selected)
    (weakenIdxIdentity member)

routeEnvironmentInputInputs :
  {Γ prefix : ctxt} {a : ATy'} →
  (member : a ∈ Γ) →
  mergePlanInputs (routeEnvironmentInput {prefix = prefix} member) ≡
  all∷ (appendRightMember {Γ = prefix} member) all[]
routeEnvironmentInputInputs {prefix = ε} member =
  cong (λ selected → all∷ selected all[]) (weakenIdxIdentity member)
routeEnvironmentInputInputs {Γ = Γ} {prefix = x ◅ prefix} member =
  trans
    (cong (λ selected → weakenAllIn selected (wno wid))
      (routeEnvironmentInputInputs {Γ = Γ} {prefix = prefix} member))
    (cong (λ selected → all∷ selected all[])
      (weakenIdxUnderHead {Γ = prefix ◅◅ Γ} {x = x}
        (appendRightMember {Γ = prefix} member)))

liftAllIn :
  {Γ E : ctxt} → (O : ctxt) → AllIn Γ E → AllIn (O ◅◅ Γ) E
liftAllIn O all[] = all[]
liftAllIn O (all∷ member rest) =
  all∷ (appendRightMember {Γ = O} member) (liftAllIn O rest)

weakenIdxAppendRightMember :
  {left right : ctxt} {a : ATy'} →
  (member : a ∈ right) →
  weakenIdx member (proj₂ (wappend' {τ = left} {σ = right})) ≡
  appendRightMember {Γ = left} member
weakenIdxAppendRightMember {left = ε} member
  rewrite weakenIdxIdentity member = refl
weakenIdxAppendRightMember {left = _ ◅ left} (done refl ◅ ε) =
  cong (λ selected → step _ ◅ selected)
    (weakenIdxAppendRightMember {left = left} (done refl ◅ ε))
weakenIdxAppendRightMember {left = _ ◅ left} (step _ ◅ member) =
  cong (λ selected → step _ ◅ selected)
    (weakenIdxAppendRightMember {left = left} (step _ ◅ member))

routeEnvironmentInputsLift :
  {Γ E : ctxt} → (inputs : AllIn Γ E) →
  mergePlanInputs (routeEnvironmentInputs inputs) ≡ liftAllIn ε inputs
routeEnvironmentInputsLift all[] = refl
routeEnvironmentInputsLift (all∷ member rest) =
  cong₂ (λ selected remaining → all∷ selected remaining)
    (weakenIdxAppendRightMember {left = ε} member)
    (routeEnvironmentInputsLift rest)

weakenLiftAllIn :
  {Γ E : ctxt} → (x : ATy') → (O : ctxt) → (inputs : AllIn Γ E) →
  weakenAllIn (liftAllIn O inputs) (wno {a = x} wid) ≡
  liftAllIn (x ◅ O) inputs
weakenLiftAllIn x O all[] = refl
weakenLiftAllIn x O (all∷ member rest) =
  cong₂ (λ selected remaining → all∷ selected remaining)
    (weakenIdxUnderHead {x = x} (appendRightMember {Γ = O} member))
    (weakenLiftAllIn x O rest)

weakenAppendAllIn :
  {Γ Δ : ctxt} {xs ys : List ATy'} →
  (w : Weakening Γ Δ) →
  (left : AllIn Γ xs) → (right : AllIn Γ ys) →
  weakenAllIn (appendAllIn left right) w ≡
  appendAllIn (weakenAllIn left w) (weakenAllIn right w)
weakenAppendAllIn w all[] right = refl
weakenAppendAllIn w (all∷ ix left) right =
  cong (λ remaining → all∷ (weakenIdx ix w) remaining)
    (weakenAppendAllIn w left right)

weakenAppendLift :
  {Γ : ctxt} {xs envs : List ATy'} →
  (x : ATy') → (O : ctxt) →
  (left : AllIn (O ◅◅ Γ) xs) → (inputs : AllIn Γ envs) →
  weakenAllIn (appendAllIn left (liftAllIn O inputs)) (wno {a = x} wid) ≡
  appendAllIn (weakenAllIn left (wno {a = x} wid)) (liftAllIn (x ◅ O) inputs)
weakenAppendLift x O left inputs =
  trans
    (weakenAppendAllIn (wno {a = x} wid) left (liftAllIn O inputs))
    (cong (λ lifted → appendAllIn (weakenAllIn left (wno {a = x} wid)) lifted)
      (weakenLiftAllIn x O inputs))

addEnvironmentInputsInputs :
  {Γ outputs leftEnvironment environmentInputs : ctxt} {leftInputs : List ATy'} →
  (plan : MergePlan Γ outputs leftEnvironment leftInputs) →
  (inputs : AllIn Γ environmentInputs) →
  mergePlanInputs (addEnvironmentInputs plan inputs) ≡
  appendAllIn (mergePlanInputs plan) (liftAllIn outputs inputs)
addEnvironmentInputsInputs plan[] inputs = routeEnvironmentInputsLift inputs
addEnvironmentInputsInputs (passOutput {x = x} plan) inputs =
  trans
    (cong (λ weakened → weakenAllIn weakened (wno {a = x} wid))
      (addEnvironmentInputsInputs plan inputs))
    (weakenAppendLift x _ (mergePlanInputs plan) inputs)
addEnvironmentInputsInputs (useOutput {x = x} _ plan) inputs =
  cong (λ remaining → all∷ _ remaining)
    (trans
      (cong (λ weakened → weakenAllIn weakened (wno {a = x} wid))
        (addEnvironmentInputsInputs plan inputs))
      (weakenAppendLift x _ (mergePlanInputs plan) inputs))
addEnvironmentInputsInputs (useEnvironment ix plan) inputs =
  cong (λ remaining → all∷ _ remaining)
    (addEnvironmentInputsInputs plan inputs)

passOutputsEnvironmentInputs :
  {Γ E : ctxt} → (O : ctxt) → (inputs : AllIn Γ E) →
  mergePlanInputs
    (addEnvironmentInputs (passOutputs {Γ = Γ} {outputs = O}) inputs) ≡
  liftAllIn O inputs
passOutputsEnvironmentInputs ε inputs = routeEnvironmentInputsLift inputs
passOutputsEnvironmentInputs {Γ = Γ} (x ◅ O) inputs =
  trans
    (cong (λ selected → weakenAllIn selected (wno {a = x} wid))
      (passOutputsEnvironmentInputs {Γ = Γ} O inputs))
    (weakenLiftAllIn x O inputs)

routePrefixInputInputs :
  {Γ prefix : ctxt} {a : ATy'} →
  (o : ℕ) → (member : a ∈ prefix) →
  mergePlanInputs (routePrefixInput {Γ = Γ} o member) ≡
  all∷ (appendLeftMember {Δ = Γ} member) all[]
routePrefixInputInputs {Γ = Γ} {prefix = x ◅ prefix} o (done refl ◅ _) =
  cong (all∷ (done refl ◅ ε))
    (cong (λ selected → weakenAllIn selected (wno wid))
      (passOutputsNoInputs {Γ = Γ} {outputs = prefix}))
routePrefixInputInputs {Γ = Γ} {prefix = x ◅ prefix} o
  (step _ ◅ member) =
  trans
    (cong (λ selected → weakenAllIn selected (wno wid))
      (routePrefixInputInputs {Γ = Γ} {prefix = prefix} o member))
    (cong (λ selected → all∷ selected all[])
      (weakenIdxUnderHead {Γ = prefix ◅◅ Γ} {x = x}
        (appendLeftMember {Δ = Γ} member)))

allInWeakenEmpty :
  {Γ Δ : ctxt} → (inputs : AllIn Γ ε) → (w : Weakening Γ Δ) →
  weakenAllIn inputs w ≡ all[]
allInWeakenEmpty all[] _ = refl

routePrefixAppendInputs :
  {Γ prefix outputs : ctxt} {a : ATy'} →
  (o : ℕ) → (member : a ∈ prefix) →
  mergePlanInputs
    (appendMergePlan (routePrefixInput {Γ = Γ} o member)
      (passOutputs {Γ = Γ} {outputs = outputs})) ≡
  all∷ (appendLeftMember {Δ = Γ} (appendLeftMember {Δ = outputs} member))
    all[]
routePrefixAppendInputs {Γ = Γ} {prefix = x ◅ prefix} {outputs = outputs}
  o (done refl ◅ _) =
  cong₂ (λ w rest → all∷ w rest) refl
    (allInWeakenEmpty
      (mergePlanInputs
        (appendMergePlan (passOutputs {Γ = Γ} {outputs = prefix})
          (passOutputs {Γ = Γ} {outputs = outputs})))
      (wno wid))
routePrefixAppendInputs {Γ = Γ} {prefix = x ◅ prefix} {outputs = outputs}
  o (step _ ◅ member) =
  trans
    (cong (λ selected → weakenAllIn selected (wno wid))
      (routePrefixAppendInputs {Γ = Γ} {prefix = prefix} {outputs = outputs}
        o member))
    (cong (λ selected → all∷ selected all[])
      (weakenIdxUnderHead {Γ = (prefix ◅◅ outputs) ◅◅ Γ} {x = x}
        (appendLeftMember {Δ = Γ}
          (appendLeftMember {Δ = outputs} member))))

memberAssoc :
  (O1 O2 : ctxt) {Γ : ctxt} {a : ATy'} →
  a ∈ (O1 ◅◅ (O2 ◅◅ Γ)) → a ∈ ((O1 ◅◅ O2) ◅◅ Γ)
memberAssoc ε O2 ix = ix
memberAssoc (x ◅ O1) O2 (done refl ◅ _) = done refl ◅ ε
memberAssoc (x ◅ O1) O2 (step _ ◅ ix) = step _ ◅ memberAssoc O1 O2 ix

reassocAllIn :
  (O1 O2 : ctxt) {Γ E : ctxt} →
  AllIn (O1 ◅◅ (O2 ◅◅ Γ)) E → AllIn ((O1 ◅◅ O2) ◅◅ Γ) E
reassocAllIn O1 O2 all[] = all[]
reassocAllIn O1 O2 (all∷ ix inputs) =
  all∷ (memberAssoc O1 O2 ix) (reassocAllIn O1 O2 inputs)

liftAllInEpsilon :
  {Γ E : ctxt} → (inputs : AllIn Γ E) → liftAllIn ε inputs ≡ inputs
liftAllInEpsilon all[] = refl
liftAllInEpsilon (all∷ ix inputs) =
  cong (λ selected → all∷ ix selected) (liftAllInEpsilon inputs)

reassocEpsilon :
  {Γ E : ctxt} (O2 : ctxt) → (inputs : AllIn (O2 ◅◅ Γ) E) →
  reassocAllIn ε O2 inputs ≡ inputs
reassocEpsilon O2 all[] = refl
reassocEpsilon O2 (all∷ ix inputs) =
  cong (λ selected → all∷ ix selected) (reassocEpsilon O2 inputs)

reassocWeaken :
  {Γ E : ctxt} {y : ATy'} (O1 O2 : ctxt) →
  (inputs : AllIn (O1 ◅◅ (O2 ◅◅ Γ)) E) →
  reassocAllIn (y ◅ O1) O2 (weakenAllIn inputs (wno {a = y} wid)) ≡
  weakenAllIn (reassocAllIn O1 O2 inputs) (wno {a = y} wid)
reassocWeaken O1 O2 all[] = refl
reassocWeaken {y = y} O1 O2 (all∷ ix inputs) =
  cong₂ (λ selected remaining → all∷ selected remaining)
    (trans
      (cong (λ z → memberAssoc (y ◅ O1) O2 z) (weakenIdxUnderHead {x = y} ix))
      (sym (weakenIdxUnderHead {x = y} (memberAssoc O1 O2 ix))))
    (reassocWeaken {y = y} O1 O2 inputs)

passAppendInputs :
  {Γ O1 O2 E I : ctxt} →
  (Q : MergePlan Γ O2 E I) →
  mergePlanInputs
    (appendMergePlan (passOutputs {Γ = Γ} {outputs = O1}) Q) ≡
  reassocAllIn O1 O2 (liftAllIn O1 (mergePlanInputs Q))
passAppendInputs {O1 = ε} {O2 = O2} Q =
  sym (trans
    (cong (λ selected → reassocAllIn ε O2 selected)
      (liftAllInEpsilon (mergePlanInputs Q)))
    (reassocEpsilon O2 (mergePlanInputs Q)))
passAppendInputs {O1 = y ◅ O1} {O2 = O2} Q =
  trans
    (cong (λ selected → weakenAllIn selected (wno {a = y} wid))
      (passAppendInputs {O1 = O1} Q))
    (sym (trans
      (cong (λ selected → reassocAllIn (y ◅ O1) O2 selected)
        (sym (weakenLiftAllIn y O1 (mergePlanInputs Q))))
      (reassocWeaken {y = y} O1 O2 (liftAllIn O1 (mergePlanInputs Q)))))

memberAssocAppendRight :
  (O1 O2 : ctxt) {Γ : ctxt} {a : ATy'} → (x : a ∈ O2) →
  memberAssoc O1 O2 (appendRightMember {Γ = O1} (appendLeftMember {Δ = Γ} x)) ≡
  appendLeftMember {Δ = Γ} (appendRightMember {Γ = O1} x)
memberAssocAppendRight ε O2 x = refl
memberAssocAppendRight (y ◅ O1) O2 x =
  cong (λ selected → step _ ◅ selected)
    (memberAssocAppendRight O1 O2 x)

clusterOutputMemberInOrder :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} {a : ATy'} →
  (f : Fin n → Fin m) → (cl : Fin m) →
  (producer : Fin n) → (outputs : List ATy') →
  (member : a ∈ outputs) →
  (outputsMatch : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ cl) →
  {indices : Data.List.List (Fin n)} →
  (choices : ClusterChoices f cl indices) →
  (occurrence : FinInList producer indices) →
  a ∈ clusterOutputsInOrderChoice l f cl choices
clusterOutputMemberInOrder f cl producer outputs member outputsMatch
  sameCluster choices[] ()
clusterOutputMemberInOrder {l = l} f cl producer outputs member outputsMatch
  sameCluster (choices∷ {head = head} (yes refl) rest) (finHere refl) =
  appendLeftMember
    (subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member)
clusterOutputMemberInOrder {l = l} f cl producer outputs member outputsMatch
  sameCluster (choices∷ {head = head} (no different) rest) (finHere refl) =
  ⊥-elim (different sameCluster)
clusterOutputMemberInOrder {l = l} f cl producer outputs member outputsMatch
  sameCluster (choices∷ {head = head} (yes refl) rest) (finThere occurrence) =
  appendRightMember
    (clusterOutputMemberInOrder f cl producer outputs member outputsMatch
      sameCluster rest occurrence)
clusterOutputMemberInOrder {l = l} f cl producer outputs member outputsMatch
  sameCluster (choices∷ {head = head} (no _) rest) (finThere occurrence) =
  clusterOutputMemberInOrder f cl producer outputs member outputsMatch
    sameCluster rest occurrence

routeOperationOutputChoiceInputs :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} {a : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) →
  (producer : Fin n) → (outputs : List ATy') →
  (member : a ∈ outputs) →
  (outputsMatch : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ cl) →
  {indices : Data.List.List (Fin n)} →
  (choices : ClusterChoices f cl indices) →
  (occurrence : FinInList producer indices) →
  mergePlanInputs
    (routeOperationOutputChoice {environment = environment} {l = l} f order cl
      producer outputs member outputsMatch sameCluster choices occurrence) ≡
  all∷ (appendLeftMember {Δ = environment}
         (clusterOutputMemberInOrder {l = l} f cl producer outputs member
           outputsMatch sameCluster choices occurrence))
    all[]
routeOperationOutputChoiceInputs f order cl producer outputs member outputsMatch
  sameCluster choices[] ()
routeOperationOutputChoiceInputs {environment = environment} {l = l} f order cl
  producer outputs member
  outputsMatch sameCluster (choices∷ {head = head} (yes refl) rest) (finHere refl) =
  routePrefixAppendInputs {Γ = environment}
    {outputs = clusterOutputsInOrderChoice l f cl rest}
    (order producer)
    (subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member)
routeOperationOutputChoiceInputs {l = l} f order cl producer outputs member
  outputsMatch sameCluster (choices∷ {head = head} (no different) rest) (finHere refl) =
  ⊥-elim (different sameCluster)
routeOperationOutputChoiceInputs {environment = environment} {l = l} f order cl
  producer outputs member outputsMatch sameCluster
  (choices∷ {head = head} (yes refl) rest) (finThere occurrence) =
  trans
    (passAppendInputs {O1 = AOut (proj₁ (proj₂ (lookupOp l head)))}
      (routeOperationOutputChoice {environment = environment} {l = l} f order cl
        producer outputs member outputsMatch sameCluster rest occurrence))
    (trans
      (cong
        (λ selected →
          reassocAllIn (AOut (proj₁ (proj₂ (lookupOp l head))))
            (clusterOutputsInOrderChoice l f cl rest)
            (liftAllIn (AOut (proj₁ (proj₂ (lookupOp l head)))) selected))
        (routeOperationOutputChoiceInputs {environment = environment} {l = l}
          f order cl producer outputs member outputsMatch sameCluster rest occurrence))
      (cong (λ selected → all∷ selected all[])
        (memberAssocAppendRight
          (AOut (proj₁ (proj₂ (lookupOp l head))))
          (clusterOutputsInOrderChoice l f cl rest) {Γ = environment}
          (clusterOutputMemberInOrder {l = l} f cl producer outputs member
            outputsMatch sameCluster rest occurrence))))
routeOperationOutputChoiceInputs {environment = environment} {l = l} f order cl
  producer outputs member outputsMatch sameCluster
  (choices∷ {head = head} (no _) rest) (finThere occurrence) =
  routeOperationOutputChoiceInputs {environment = environment} {l = l} f order cl
    producer outputs member outputsMatch sameCluster rest occurrence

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
    (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix))))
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
    (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l head))))
    (appendRightMember member)
... | no ¬same = ⊥-elim (¬same sameCluster)
clusterOutputFoldContains l f c (head Data.List.∷ indices) prefix ix
  (finThere occurrence) member sameCluster
  with f head Data.Fin.≟ c
... | yes refl =
  clusterOutputFoldContains l f c indices
    (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l head))))
    ix occurrence member sameCluster
... | no _ = clusterOutputFoldContains l f c indices prefix ix occurrence member sameCluster

ctxtLength : ctxt → ℕ
ctxtLength ε = Data.Nat.zero
ctxtLength (_ ◅ xs) = Data.Nat.suc (ctxtLength xs)

memberPosition : {Γ : ctxt} {a : ATy'} → a ∈ Γ → ℕ
memberPosition (done _ ◅ _) = Data.Nat.zero
memberPosition (step _ ◅ ix) = Data.Nat.suc (memberPosition ix)

memberPositionSubst :
  {Γ Δ : ctxt} {a : ATy'} → (eq : Γ ≡ Δ) → (ix : a ∈ Γ) →
  memberPosition (subst (λ context → _ ∈ context) eq ix) ≡ memberPosition ix
memberPositionSubst refl ix = refl

ctxtLengthAppend :
  (P O : ctxt) → ctxtLength (P ◅◅ O) ≡ ctxtLength P Data.Nat.+ ctxtLength O
ctxtLengthAppend ε O = refl
ctxtLengthAppend (_ ◅ P) O = cong Data.Nat.suc (ctxtLengthAppend P O)

memberPositionAppendLeft :
  {Γ Δ : ctxt} {a : ATy'} → (x : a ∈ Γ) →
  memberPosition (appendLeftMember {Δ = Δ} x) ≡ memberPosition x
memberPositionAppendLeft (done refl ◅ _) = refl
memberPositionAppendLeft (step _ ◅ ix) =
  cong Data.Nat.suc (memberPositionAppendLeft ix)

memberPositionAppendRight :
  {Γ Δ : ctxt} {a : ATy'} → (y : a ∈ Δ) →
  memberPosition (appendRightMember {Γ = Γ} y) ≡
  ctxtLength Γ Data.Nat.+ memberPosition y
memberPositionAppendRight {Γ = ε} y = refl
memberPositionAppendRight {Γ = _ ◅ Γ} y =
  cong Data.Nat.suc (memberPositionAppendRight {Γ = Γ} y)

memberPositionPrefix :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) → (prefix : ctxt) →
  (x : a ∈ prefix) →
  memberPosition (clusterOutputPrefix l f c indices prefix x) ≡
  memberPosition x
memberPositionPrefix l f c Data.List.[] prefix x = refl
memberPositionPrefix l f c (ix Data.List.∷ indices) prefix x
  with f ix Data.Fin.≟ c
... | yes refl =
  trans
    (memberPositionPrefix l f c indices
      (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix))))
      (appendLeftMember x))
    (memberPositionAppendLeft {Δ = AOut (proj₁ (proj₂ (lookupOp l ix)))} x)
... | no _ = memberPositionPrefix l f c indices prefix x

suc-injective-ℕ : {m n : ℕ} → Data.Nat.suc m ≡ Data.Nat.suc n → m ≡ n
suc-injective-ℕ refl = refl

memberPositionInjective :
  {Γ : ctxt} {a : ATy'} → (x y : a ∈ Γ) →
  memberPosition x ≡ memberPosition y → x ≡ y
memberPositionInjective (done refl ◅ ε) (done refl ◅ ε) _ = refl
memberPositionInjective (done refl ◅ ε) (step _ ◅ _) ()
memberPositionInjective (step _ ◅ _) (done refl ◅ ε) ()
memberPositionInjective (step p ◅ x) (step q ◅ y) eq =
  cong₂ (λ edge selected → step edge ◅ selected) refl
    (memberPositionInjective x y (suc-injective-ℕ eq))

memberPositionFoldShift :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) → (prefix : ctxt) →
  (ix : Fin n) → (occurrence : FinInList ix indices) →
  (member : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) →
  (sameCluster : f ix ≡ c) →
  memberPosition
    (clusterOutputFoldContains l f c indices prefix ix occurrence member
      sameCluster) ≡
  ctxtLength prefix Data.Nat.+
  memberPosition
    (clusterOutputFoldContains l f c indices ε ix occurrence member
      sameCluster)
memberPositionFoldShift l f c Data.List.[] prefix ix () _ _
memberPositionFoldShift {a = a} l f c (head Data.List.∷ indices) prefix
  .head (finHere refl) member sameCluster
  with f head Data.Fin.≟ c
... | yes refl =
  trans
    (trans
      (memberPositionPrefix l f c indices
        (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l head))))
        (appendRightMember member))
      (memberPositionAppendRight {Γ = prefix} member))
    (cong (λ t → ctxtLength prefix Data.Nat.+ t)
      (sym (memberPositionPrefix l f c indices
        (ε ◅◅ AOut (proj₁ (proj₂ (lookupOp l head))))
        (appendRightMember member))))
... | no ¬same = ⊥-elim (¬same sameCluster)
memberPositionFoldShift {a = a} l f c (head Data.List.∷ indices) prefix
  ix (finThere occurrence) member sameCluster
  with f head Data.Fin.≟ c
... | yes refl =
  trans
    (memberPositionFoldShift l f c indices
      (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l head))))
      ix occurrence member sameCluster)
    (trans
      (cong
        (λ t → t Data.Nat.+
          memberPosition
            (clusterOutputFoldContains l f c indices ε ix occurrence member
              sameCluster))
        (ctxtLengthAppend prefix (AOut (proj₁ (proj₂ (lookupOp l head))))))
      (trans
        (NatP.+-assoc (ctxtLength prefix)
          (ctxtLength (AOut (proj₁ (proj₂ (lookupOp l head)))))
          (memberPosition
            (clusterOutputFoldContains l f c indices ε ix occurrence member
              sameCluster)))
        (cong (λ t → ctxtLength prefix Data.Nat.+ t)
          (sym (memberPositionFoldShift l f c indices
            (ε ◅◅ AOut (proj₁ (proj₂ (lookupOp l head))))
            ix occurrence member sameCluster)))))
... | no _ =
  memberPositionFoldShift l f c indices prefix ix occurrence member sameCluster

memberPositionInOrder :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) → (producer : Fin n) →
  (occurrence : FinInList producer indices) →
  (outputs : List ATy') → (member : a ∈ outputs) →
  (outputsMatch : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ c) →
  memberPosition
    (clusterOutputFoldContains l f c indices ε producer occurrence
      (subst (λ context → _ ∈ context) outputsMatch member) sameCluster) ≡
  memberPosition
    (clusterOutputMemberInOrder {l = l} f c producer outputs member
      outputsMatch sameCluster (clusterChoices f c indices) occurrence)
memberPositionInOrder l f c Data.List.[] producer () outputs member
  outputsMatch sameCluster
memberPositionInOrder {a = a} l f c (head Data.List.∷ indices) .head
  (finHere refl) outputs member outputsMatch sameCluster
  with f head Data.Fin.≟ c
... | yes refl =
  trans
    (memberPositionPrefix l f c indices
      (ε ◅◅ AOut (proj₁ (proj₂ (lookupOp l head))))
      (appendRightMember
        (subst (λ context → _ ∈ context) outputsMatch member)))
    (sym (memberPositionAppendLeft
      {Δ = clusterOutputsInOrder l f c indices}
      (subst (λ context → _ ∈ context) outputsMatch member)))
... | no ¬same = ⊥-elim (¬same sameCluster)
memberPositionInOrder {a = a} l f c (head Data.List.∷ indices) producer
  (finThere occurrence) outputs member outputsMatch sameCluster
  with f head Data.Fin.≟ c
... | yes refl =
  trans
    (memberPositionFoldShift l f c indices
      (ε ◅◅ AOut (proj₁ (proj₂ (lookupOp l head))))
      producer occurrence
      (subst (λ context → _ ∈ context) outputsMatch member) sameCluster)
    (trans
      (cong
        (λ t → ctxtLength (ε ◅◅ AOut (proj₁ (proj₂ (lookupOp l head)))) Data.Nat.+ t)
        (memberPositionInOrder l f c indices producer occurrence outputs member
          outputsMatch sameCluster))
      (sym (memberPositionAppendRight
        {Γ = AOut (proj₁ (proj₂ (lookupOp l head)))}
        (clusterOutputMemberInOrder {l = l} f c producer outputs member
          outputsMatch sameCluster (clusterChoices f c indices) occurrence))))
... | no _ =
  memberPositionInOrder l f c indices producer occurrence outputs member
    outputsMatch sameCluster

clusterOutputFoldInOrderMember :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) → (producer : Fin n) →
  (occurrence : FinInList producer indices) →
  (outputs : List ATy') → (member : a ∈ outputs) →
  (outputsMatch : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ c) →
  subst (λ context → _ ∈ context) (clusterOutputFoldInOrder l f c indices)
    (clusterOutputFoldContains l f c indices ε producer occurrence
      (subst (λ context → _ ∈ context) outputsMatch member) sameCluster) ≡
  clusterOutputMemberInOrder {l = l} f c producer outputs member
    outputsMatch sameCluster (clusterChoices f c indices) occurrence
clusterOutputFoldInOrderMember l f c indices producer occurrence outputs
  member outputsMatch sameCluster =
  memberPositionInjective _ _
    (trans
      (memberPositionSubst (clusterOutputFoldInOrder l f c indices) _)
      (memberPositionInOrder l f c indices producer occurrence outputs member
        outputsMatch sameCluster))

operationOutputInScannedPrefix :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (cl : Fin m) →
  (prior : Data.List.List (Fin n)) → (prefix : ctxt) →
  clusterOutputFold l f cl prior ε ≡ prefix →
  (producer : Fin n) → FinInList producer prior →
  a ∈ AOut (proj₁ (proj₂ (lookupOp l producer))) →
  f producer ≡ cl →
  a ∈ prefix
operationOutputInScannedPrefix l f cl prior prefix prefixMatch
  producer priorMember outputMember sameCluster =
  subst (λ context → _ ∈ context) prefixMatch
    (clusterOutputFoldContains l f cl prior ε producer priorMember
      outputMember sameCluster)

operationSourceInScannedPrefix :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (cl : Fin m) →
  (current : Fin n) → (prior : Data.List.List (Fin n)) →
  (prefix : ctxt) →
  clusterOutputFold l f cl prior ε ≡ prefix →
  (∀ {producer} → FinBefore producer current → FinInList producer prior) →
  {producer : Fin n} {outputs : List ATy'} →
  (member : a ∈ outputs) →
  outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer))) →
  FinBefore producer current →
  f producer ≡ cl →
  a ∈ prefix
operationSourceInScannedPrefix l f cl current prior prefix prefixMatch
  earlier member outputsMatch before sameCluster =
  operationOutputInScannedPrefix l f cl prior prefix prefixMatch _ 
    (earlier before)
    (subst (λ outputs → _ ∈ outputs) outputsMatch member)
    sameCluster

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
  outputsForCluster l f (inject₁ c) ◅◅
  concat
    (map (outputsForCluster l f)
      (listToStar (Data.List.map inject₁ (clustersBefore c))))
outputsBeforeClusterSuc l f c = refl

clusterOutputsFrom :
  {m : ℕ} → (Fin m → ctxt) → Data.List.List (Fin m) → ctxt
clusterOutputsFrom outputs Data.List.[] = ε
clusterOutputsFrom outputs (cl Data.List.∷ rest) =
  clusterOutputsFrom outputs rest ◅◅ outputs cl

clusterOutputsFromMap :
  {m : ℕ} → (outputs : Fin (Data.Nat.suc m) → ctxt) →
  (clusters : Data.List.List (Fin m)) →
  clusterOutputsFrom outputs (Data.List.map suc clusters) ≡
  clusterOutputsFrom (λ c → outputs (suc c)) clusters
clusterOutputsFromMap outputs Data.List.[] = refl
clusterOutputsFromMap outputs (cl Data.List.∷ rest) =
  cong
    (λ prefix → prefix ◅◅ outputs (suc cl))
    (clusterOutputsFromMap outputs rest)

finInListMapSuc :
  {n : ℕ} {ix : Fin n} {indices : Data.List.List (Fin n)} →
  FinInList ix indices →
  FinInList (suc ix) (Data.List.map suc indices)
finInListMapSuc (finHere refl) = finHere refl
finInListMapSuc (finThere member) = finThere (finInListMapSuc member)

finBeforeFromNatLE :
  {n : ℕ} {ix iy : Fin n} →
  toℕ ix ≤ toℕ iy → ix ≢ iy → FinBefore ix iy
finBeforeFromNatLE {ix = zero} {iy = zero} z≤n different =
  ⊥-elim (different refl)
finBeforeFromNatLE {ix = zero} {iy = suc iy} z≤n different =
  beforeZero
finBeforeFromNatLE {ix = suc ix} {iy = zero} () different
finBeforeFromNatLE {ix = suc ix} {iy = suc iy} (s≤s order) different =
  beforeSuc
    (finBeforeFromNatLE order (λ same → different (cong suc same)))

finBeforeToNatLT :
  {n : ℕ} {ix iy : Fin n} →
  toℕ ix < toℕ iy → FinBefore ix iy
finBeforeToNatLT {ix = zero} {iy = zero} ()
finBeforeToNatLT {ix = zero} {iy = suc iy} z<s = beforeZero
finBeforeToNatLT {ix = suc ix} {iy = zero} ()
finBeforeToNatLT {ix = suc ix} {iy = suc iy} (s<s order) =
  beforeSuc (finBeforeToNatLT order)

finBeforeToNatLTFrom :
  {n : ℕ} {ix iy : Fin n} →
  FinBefore ix iy → toℕ ix < toℕ iy
finBeforeToNatLTFrom beforeZero = z<s
finBeforeToNatLTFrom (beforeSuc before) =
  s<s (finBeforeToNatLTFrom before)

finInListMapInject₁ :
  {n : ℕ} {ix : Fin n} {indices : Data.List.List (Fin n)} →
  FinInList ix indices →
  FinInList (inject₁ ix) (Data.List.map inject₁ indices)
finInListMapInject₁ (finHere refl) = finHere refl
finInListMapInject₁ (finThere member) =
  finThere (finInListMapInject₁ member)

finNextInjectSuc :
  {n : ℕ} (ix : Fin n) → FinNext (inject₁ ix) (suc ix)
finNextInjectSuc zero = nextZero
finNextInjectSuc (suc ix) = nextSuc (finNextInjectSuc ix)

finBeforeClusterMember :
  {n : ℕ} {ix iy : Fin n} →
  FinBefore ix iy →
  FinInList ix (clustersBefore iy)
finBeforeClusterMember {iy = zero} ()
finBeforeClusterMember {n = Data.Nat.suc n} {ix = producer} {iy = suc iy} before
  with beforeNextSplit (finNextInjectSuc iy) before
... | inj₂ refl = finHere refl
... | inj₁ earlier =
  let
    beforeCluster :
      toℕ producer < toℕ iy
    beforeCluster =
      subst (λ value → toℕ producer < value)
        (toℕ-inject₁ iy)
        (finBeforeToNatLTFrom earlier)

    notLast : n ≢ toℕ producer
    notLast same =
      NatP.<-irrefl refl
        (subst (λ value → value < n) (sym same)
          (NatP.<-trans beforeCluster (toℕ<n iy)))

    lowered : Fin n
    lowered = lower₁ producer notLast

    loweredBeforeCluster :
      toℕ lowered < toℕ iy
    loweredBeforeCluster =
      subst (λ value → value < toℕ iy)
        (sym (toℕ-lower₁ producer notLast))
        beforeCluster
  in
  finThere
    (subst (λ value → FinInList value
        (Data.List.map inject₁ (clustersBefore iy)))
      (inject₁-lower₁ producer notLast)
      (finInListMapInject₁
        (finBeforeClusterMember (finBeforeToNatLT loweredBeforeCluster))))
finInListAppendLeft :
  {n : ℕ} {ix : Fin n} {left right : Data.List.List (Fin n)} →
  FinInList ix left →
  FinInList ix (left Data.List.++ right)
finInListAppendLeft (finHere same) = finHere same
finInListAppendLeft (finThere member) =
  finThere (finInListAppendLeft member)

finInListAppendRight :
  {n : ℕ} {ix : Fin n} {left right : Data.List.List (Fin n)} →
  FinInList ix right →
  FinInList ix (left Data.List.++ right)
finInListAppendRight {left = Data.List.[]} member = member
finInListAppendRight {left = _ Data.List.∷ _} member =
  finThere (finInListAppendRight member)

advanceFinBefore :
  {n : ℕ} {current next : Fin n}
  {prior : Data.List.List (Fin n)} →
  FinNext current next →
  (∀ {producer} → FinBefore producer current → FinInList producer prior) →
  ∀ {producer} → FinBefore producer next →
  FinInList producer (prior Data.List.++ Data.List.[ current ])
advanceFinBefore adjacent earlier before
  with beforeNextSplit adjacent before
... | inj₁ beforeCurrent =
  finInListAppendLeft (earlier beforeCurrent)
... | inj₂ refl = finInListAppendRight (finHere refl)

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
  clusterOutputsFrom (λ c → outputs (suc c)) (allFin m) ◅◅ outputs zero
clusterOutputsFromSuccessor {m} outputs =
  trans
    (cong (clusterOutputsFrom outputs) (allFinSuccessor m))
    (cong
      (λ prefix → prefix ◅◅ outputs zero)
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
    ClusterSchedule gamma outputs rest (outputs cl ◅◅ environment) final →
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
      gamma (suc c) ≡ outputs (inject₁ c) ◅◅ gamma (inject₁ c)) →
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
    (outputs zero ◅◅ environment)
shiftClusterChain {m = Data.Nat.zero} (chainStep _ _) = chainEmpty
shiftClusterChain {m = Data.Nat.suc m} {outputs = outputs}
  (chainStep head next) =
  chainStep
    (trans (next zero) (cong (λ env → outputs zero ◅◅ env) head))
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
    (clusterOutputsFrom outputs (allFin m) ◅◅ environment)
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
            (λ prefix → prefix ◅◅ environment)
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
          (shiftedOutputs ◅◅ (outputs zero ◅◅ environment)))
      (sym (allFinSuccessor m))
      (scheduleStep first
        (shiftClusterSchedule
          (scheduleFromChain (shiftClusterChain chain)))))

--------------
-- proofs
--------------

fusibleOrderEdge :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (producer consumer : Fin n) →
  (edges : Data.List.List (Fin n × Fin n)) →
  OperationEdgeInList (producer , consumer) edges →
  FusibleOrder s edges →
  toℕ (Solution.clusterOf s producer) ≤
  toℕ (Solution.clusterOf s consumer)
fusibleOrderEdge s producer consumer
  ((headProducer , headConsumer) Data.List.∷ edges)
  (operationEdgeHere refl) (headOrder , _) = headOrder
fusibleOrderEdge s producer consumer
  ((headProducer , headConsumer) Data.List.∷ edges)
  (operationEdgeThere member) (_ , restOrder) =
    fusibleOrderEdge s producer consumer edges member restOrder

-- Proof-carrying construction data derived from a valid solver assignment.
-- These fields are implementation evidence, not part of the solver output.
clusterEnvironment :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  Fin (Solution.m s) → ctxt
clusterEnvironment {Γ = Γ} l s cl =
  outputsBeforeCluster l (Solution.clusterOf s) cl ◅◅ Γ

clusterEnvironmentStep :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin (Data.Nat.suc m)) →
  (c : Fin m) →
  (outputsBeforeCluster l f (suc c) ◅◅ Γ) ≡
  outputsForCluster l f (inject₁ c) ◅◅
    (outputsBeforeCluster l f (inject₁ c) ◅◅ Γ)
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
    (cong (λ prefix → prefix ◅◅ Γ)
      (outputsBeforeClusterSuc l f c))
    (trans
      (contextAppendAssoc clusterOutput previousOutputs Γ)
      (cong
        (λ prefix → clusterOutput ◅◅ (prefix ◅◅ Γ))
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

deriveClusterSchedule :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  ClusterSchedule (clusterEnvironment l s)
    (outputsForCluster l (Solution.clusterOf s))
    (allFin (Solution.m s)) Γ
    (allClusterOutputs l (Solution.clusterOf s) ◅◅ Γ)
deriveClusterSchedule l s =
  scheduleFromChain (clusterEnvironmentChain l s)

sourceInBuildContext :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (s : Solution l) → ValueSource l a →
  a ∈ (allClusterOutputs l (Solution.clusterOf s) ◅◅ Γ)
{-# INLINE sourceInBuildContext #-}
sourceInBuildContext l s (externalSource ix) =
  weakenIdx ix (wnos wid)
sourceInBuildContext l s (operationSource ix outputs member outputsMatch) =
  appendLeftMember
    (operationOutputInAllClusters l (Solution.clusterOf s) ix
      (subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member))

sourceInBuildContextExternal :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (s : Solution l) → (member : a ∈ Γ) →
  sourceInBuildContext l s (externalSource member) ≡
  weakenIdx member (wnos wid)
sourceInBuildContextExternal l s member = refl

sourcesInBuildContext :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt} →
  (l : L Γ τ n) → (s : Solution l) → Sources l Δ →
  AllIn (allClusterOutputs l (Solution.clusterOf s) ◅◅ Γ) Δ
sourcesInBuildContext l s sources[] = all[]
sourcesInBuildContext l s (sources∷ source rest) =
  all∷ (sourceInBuildContext l s source)
    (sourcesInBuildContext l s rest)

deriveResultSelection :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (valid : Constraint l s) →
  AllIn (allClusterOutputs l (Solution.clusterOf s) ◅◅ Γ) τ
deriveResultSelection l s valid =
  sourcesInBuildContext l s
    (DataflowGraph.resultSources (dataflowGraph l))

deriveResultSelectionDefinition :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (valid : Constraint l s) →
  deriveResultSelection l s valid ≡
  sourcesInBuildContext l s
    (DataflowGraph.resultSources (dataflowGraph l))
deriveResultSelectionDefinition l s valid = refl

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
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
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
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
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
renameOpAt s consumer Gather sources order = Gather

deriveOperationEnvironment :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (ix : Fin n) →
  Op
    (clusterEnvironment l s (Solution.clusterOf s ix))
    (proj₁ (proj₂ (lookupOp l ix)))
deriveOperationEnvironment l s (_ , (_ , (scalarOrders , _))) ix =
  renameOpAt {l = l} s ix
    (proj₂ (proj₂ (lookupOp l ix)))
    (DataflowGraph.operationContexts (dataflowGraph l) ix)
    (scalarOrders ix)

selectSources :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ inputs : ctxt} →
  AllIn Δ inputs → Sources l Δ → Sources l inputs
selectSources all[] sources = sources[]
selectSources (all∷ member rest) sources =
  sources∷ (sourceAt sources member) (selectSources rest sources)

data InputSourceLocation
     {Γ : ctxt} {τ : List ATy'} {n : ℕ}
     (l : L Γ τ n) (s : Solution l)
     (cl : Fin (Solution.m s)) (consumer : Fin n)
     (prior : Data.List.List (Fin n)) (prefix : ctxt)
     (prefixMatch :
       clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
     (earlier :
       ∀ {producer} →
       FinBefore producer consumer → FinInList producer prior)
     {a : ATy'} :
     a ∈ (prefix ◅◅ clusterEnvironment l s cl) →
     ValueSource l a → Set where
  externalInput :
    (external : a ∈ Γ) →
    (source : ValueSource l a) →
    source ≡ externalSource external →
    InputSourceLocation l s cl consumer prior prefix prefixMatch earlier
    (appendRightMember
      {Γ = prefix}
      {Δ = clusterEnvironment l s cl}
      (appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
        {Δ = Γ}
        external))
      source

  prefixInputSource :
    (producer : Fin n) → (outputs : List ATy') →
    (member : a ∈ outputs) →
    (outputsMatch :
      outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
    (producerBefore : FinBefore producer consumer) →
    (producerSame : Solution.clusterOf s producer ≡ cl) →
    (source : ValueSource l a) →
    source ≡ operationSource producer outputs member outputsMatch →
    InputSourceLocation l s cl consumer prior prefix prefixMatch earlier
      (appendLeftMember
        {Γ = prefix}
        {Δ = clusterEnvironment l s cl}
        (operationSourceInScannedPrefix l (Solution.clusterOf s)
          cl consumer prior prefix prefixMatch earlier
          member outputsMatch
          producerBefore producerSame))
      source

  priorClusterInputSource :
    (producer : Fin n) → (outputs : List ATy') →
    (member : a ∈ outputs) →
    (outputsMatch :
      outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
    (clusterMember :
      FinInList (Solution.clusterOf s producer)
        (clustersBefore (Solution.clusterOf s consumer))) →
    (consumerSame : Solution.clusterOf s consumer ≡ cl) →
    (source : ValueSource l a) →
    source ≡ operationSource producer outputs member outputsMatch →
    InputSourceLocation l s cl consumer prior prefix prefixMatch earlier
      (appendRightMember
        {Γ = prefix}
        {Δ = clusterEnvironment l s cl}
        (appendLeftMember
          {Γ =
            outputsBeforeCluster l (Solution.clusterOf s) cl}
          {Δ = Γ}
          (subst
            (λ consumerCluster →
              a ∈ outputsBeforeCluster l (Solution.clusterOf s)
                consumerCluster)
            consumerSame
            (operationOutputBeforeCluster l (Solution.clusterOf s)
              consumer producer clusterMember
              (subst (λ outputTypes → a ∈ outputTypes)
                outputsMatch member)))))
      source

data InputSourceLocations
     {Γ : ctxt} {τ : List ATy'} {n : ℕ}
     (l : L Γ τ n) (s : Solution l)
     (cl : Fin (Solution.m s)) (consumer : Fin n)
     (prior : Data.List.List (Fin n)) (prefix : ctxt)
     (prefixMatch :
       clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
     (earlier :
       ∀ {producer} →
       FinBefore producer consumer → FinInList producer prior) :
     {inputs : ctxt} →
     AllIn (prefix ◅◅ clusterEnvironment l s cl) inputs →
     Sources l inputs → Set where
  inputSources[] :
    InputSourceLocations l s cl consumer prior prefix prefixMatch earlier
      {inputs = ε}
      all[] sources[]

  inputSources∷ :
    ∀ {a inputs member rest source sources} →
    InputSourceLocation l s cl consumer prior prefix prefixMatch earlier
      member source →
    InputSourceLocations l s cl consumer prior prefix prefixMatch earlier
      rest sources →
    InputSourceLocations l s cl consumer prior prefix prefixMatch earlier
      {inputs = a ◅ inputs}
      (all∷ member rest) (sources∷ source sources)

record OperationInputEvidence
       {Γ : ctxt} {τ : List ATy'} {n : ℕ}
       (l : L Γ τ n) (s : Solution l)
       (cl : Fin (Solution.m s))
       (ix : Fin n) (prefix : ctxt)
       (prior : Data.List.List (Fin n))
       (prefixMatch :
         clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
       (earlier :
         ∀ {producer} →
         FinBefore producer ix → FinInList producer prior)
       (sameCluster : Solution.clusterOf s ix ≡ cl)
       (entry : Σ ctxt λ Δ →
         Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ))
       (strong : StrongOpWithInputs
         (proj₁ entry) (proj₁ (proj₂ entry))) : Set where
  constructor operationInputEvidence
  field
    inputsFromCluster : ctxt
    routedInputs : List ATy'
    inputSplit :
      SplitAllIn (clusterEnvironment l s cl) prefix
        inputsFromCluster routedInputs
        (AIn (proj₁ (proj₂ entry)))
    inputEnvironment :
      AllIn (prefix ◅◅ clusterEnvironment l s cl)
        (StrongOpWithInputs.inputContext strong)
    inputRoutingAgreement :
      composeAllIn inputEnvironment (StrongOpWithInputs.inputs strong)
      ≡
      unpermuteAllIn
        (SplitAllIn.reorder inputSplit)
        (mergePlanInputs (SplitAllIn.routing inputSplit))
    entryMatch : lookupOpWithInputs l ix ≡ entry
    operationSources : Sources l (proj₁ entry)
    operationSourcesMatch :
      operationSources ≡
      subst (λ context → Sources l context)
        (cong proj₁ entryMatch)
        (DataflowGraph.operationContexts (dataflowGraph l) ix)
    inputSourceLocations :
      InputSourceLocations l s cl ix prior prefix prefixMatch earlier
        (composeAllIn inputEnvironment
          (StrongOpWithInputs.inputs strong))
        (selectSources
          (proj₂ (proj₂ (proj₂ entry)))
          operationSources)

data ClusterEvidence
     {Γ : ctxt} {τ : List ATy'} {n : ℕ}
     (l : L Γ τ n) (s : Solution l)
     (cl : Fin (Solution.m s))
     (prior : Data.List.List (Fin n))
     : Data.List.List (Fin n) → ctxt → ctxt → Set where
  clusterDone :
    ∀ {prefix} →
    ClusterEvidence l s cl prior Data.List.[] prefix prefix

  clusterSkip :
    ∀ {ix indices prefix final} →
    Solution.clusterOf s ix ≢ cl →
    ClusterEvidence l s cl
      (prior Data.List.++ Data.List.[ ix ])
      indices prefix final →
    ClusterEvidence l s cl prior
      (ix Data.List.∷ indices) prefix final

  clusterAdd :
    ∀ {ix indices prefix final}
      {prefixMatch :
        clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix}
      {earlier :
        ∀ {producer} →
        FinBefore producer ix → FinInList producer prior} →
    (sameCluster : Solution.clusterOf s ix ≡ cl) →
    (evidence :
      OperationInputEvidence l s cl ix prefix
        prior prefixMatch earlier sameCluster
        (lookupOpWithInputs l ix)
        (proj₂ (proj₂ (lookupStrongOpWithInputs l ix)))) →
    ClusterEvidence l s cl
      (prior Data.List.++ Data.List.[ ix ])
      indices
      (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix))))
      final →
    ClusterEvidence l s cl prior
      (ix Data.List.∷ indices) prefix final

record BuildSolution {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                     (l : L Γ τ n) (s : Solution l) : Set where
  field
    constraint : Constraint l s
    schedule :
      ClusterSchedule (clusterEnvironment l s)
        (outputsForCluster l (Solution.clusterOf s))
        (allFin (Solution.m s)) Γ
        (allClusterOutputs l (Solution.clusterOf s) ◅◅ Γ)
    scheduleMatch : schedule ≡ deriveClusterSchedule l s
    resultSelection :
      AllIn (allClusterOutputs l (Solution.clusterOf s) ◅◅ Γ) τ
    resultSelectionMatch :
      resultSelection ≡ deriveResultSelection l s constraint
    operationEnvironment :
      (ix : Fin n) →
      Op
        (clusterEnvironment l s (Solution.clusterOf s ix))
        (proj₁ (proj₂ (lookupOp l ix)))
    operationEnvironmentMatch :
      (ix : Fin n) →
      operationEnvironment ix ≡
      deriveOperationEnvironment l s constraint ix
    clusterEvidence :
      (cl : Fin (Solution.m s)) →
      ClusterEvidence l s cl Data.List.[] (allFin n) ε
        (outputsForCluster l (Solution.clusterOf s) cl)

mapInputEvidenceExternal :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) →
  (external : arr a ∈ Γ) →
  (sources : Sources l Δ) →
  sourceAt sources inputIndex ≡ externalSource external →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
        Map function , all∷ inputIndex all[])) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
      Map function , all∷ inputIndex all[])
    (strongOpWithInputs (Map function) (all∷ inputIndex all[]))
mapInputEvidenceExternal {Γ = Γ} {l = l} {s = s} {a = a}
  cl ix prefix Δ function inputIndex external
  sources sourceMatch entryMatch operationSourcesMatch
  prior prefixMatch earlier sameCluster =
  let
    gammaMember =
      appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl} external
    combinedMember = appendRightMember {Γ = prefix} gammaMember
  in
  operationInputEvidence (arr _ ◅ ε) (arr _ ◅ ε)
    (record
      { routing = routeEnvironmentInput gammaMember
      ; reorder = perm-keep perm-empty
      })
    (all∷ combinedMember all[])
    (sym
      (cong (unpermuteAllIn (perm-keep perm-empty))
        (routeEnvironmentInputInputs
          {Γ = clusterEnvironment l s cl} {prefix = prefix} gammaMember)))
    entryMatch sources operationSourcesMatch
    (inputSources∷
      {a = arr a} {inputs = ε}
      {member = combinedMember} {rest = all[]}
      {source = sourceAt sources inputIndex} {sources = sources[]}
      (externalInput external (sourceAt sources inputIndex) sourceMatch)
      inputSources[])

mapInputEvidenceOperationChoice :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (producer : Fin n) → (outputs : List ATy') →
  (member : arr a ∈ outputs) →
  (outputsMatch :
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sourceMatch :
    sourceAt sources inputIndex ≡
      operationSource producer outputs member outputsMatch) →
  FinBefore producer ix →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
        Map function , all∷ inputIndex all[])) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  Dec (Solution.clusterOf s producer ≡ cl) →
  OperationEdgeInList (producer , ix)
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix) →
  ((consumer : Fin n) →
    FusibleOrder s
      (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {operation} →
    FinBefore operation ix → FinInList operation prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
      Map function , all∷ inputIndex all[])
    (strongOpWithInputs (Map function) (all∷ inputIndex all[]))
mapInputEvidenceOperationChoice {Γ = Γ} {l = l} {s = s} {a = a}
  cl ix prefix Δ function inputIndex
  sources producer outputs member outputsMatch sourceMatch producerBefore
  entryMatch operationSourcesMatch
  choice edgeMember
  fusibleOrders prior prefixMatch earlier sameCluster
  with choice
... | yes producerSame =
  let
    prefixMember =
      operationSourceInScannedPrefix l (Solution.clusterOf s) cl ix
        prior prefix prefixMatch earlier member outputsMatch
        producerBefore producerSame
    combinedMember =
      appendLeftMember {Δ = clusterEnvironment l s cl} prefixMember
  in
  operationInputEvidence ε (arr _ ◅ ε)
    (record
      { routing = routePrefixInput (Solution.outputOrder s producer) prefixMember
      ; reorder = perm-keep perm-empty
      })
    (all∷ combinedMember all[])
    (sym
      (cong (unpermuteAllIn (perm-keep perm-empty))
        (routePrefixInputInputs {Γ = clusterEnvironment l s cl}
          (Solution.outputOrder s producer)
          prefixMember)))
    entryMatch sources operationSourcesMatch
    (inputSources∷
      {a = arr a} {inputs = ε}
      {member = combinedMember} {rest = all[]}
      {source = sourceAt sources inputIndex} {sources = sources[]}
      (prefixInputSource
        producer outputs member outputsMatch producerBefore producerSame
        (sourceAt sources inputIndex) sourceMatch)
      inputSources[])
... | no different =
  let
    sourceMember =
      subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member
    order =
      fusibleOrderEdge s producer ix
        (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)
        edgeMember (fusibleOrders ix)
    clusterMember =
      finBeforeClusterMember
        (finBeforeFromNatLE order
          (λ same → different (trans same sameCluster)))
    priorMember =
      subst
        (λ consumerCluster →
          _ ∈ outputsBeforeCluster l (Solution.clusterOf s) consumerCluster)
        sameCluster
        (operationOutputBeforeCluster l (Solution.clusterOf s)
          ix producer clusterMember sourceMember)
    gammaMember = appendLeftMember {Δ = Γ} priorMember
    combinedMember = appendRightMember {Γ = prefix} gammaMember
  in
  operationInputEvidence (arr _ ◅ ε) (arr _ ◅ ε)
    (record
      { routing = routeEnvironmentInput gammaMember
      ; reorder = perm-keep perm-empty
      })
    (all∷ combinedMember all[])
    (sym
      (cong (unpermuteAllIn (perm-keep perm-empty))
        (routeEnvironmentInputInputs
          {Γ = clusterEnvironment l s cl} {prefix = prefix} gammaMember)))
    entryMatch sources operationSourcesMatch
    (inputSources∷
      {a = arr a} {inputs = ε}
      {member = combinedMember} {rest = all[]}
      {source = sourceAt sources inputIndex} {sources = sources[]}
      (priorClusterInputSource
        producer outputs member outputsMatch clusterMember sameCluster
        (sourceAt sources inputIndex) sourceMatch)
      inputSources[])

mapInputEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
        Map function , all∷ inputIndex all[])) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (edgeListMatch :
    strongInputDependencies
      (StrongOpWithInputs.inputs
        (strongOpWithInputs (Map function) (all∷ inputIndex all[])))
      (StrongOpWithInputs.inputWeakening
        (strongOpWithInputs (Map function) (all∷ inputIndex all[])))
      sources ix ≡
    DataflowGraph.operationFusibleEdges (dataflowGraph l) ix) →
  SourcesBefore ix sources →
  ((consumer : Fin n) →
    FusibleOrder s
      (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
      Map function , all∷ inputIndex all[])
    (strongOpWithInputs (Map function) (all∷ inputIndex all[]))
mapInputEvidence {Γ = Γ} {l = l} {s = s} cl ix prefix Δ function inputIndex
  sources entryMatch operationSourcesMatch
  edgeListMatch sourcesBefore fusibleOrders
  prior prefixMatch earlier sameCluster
  with sourceAt sources inputIndex in sourceMatch
   | sourceBeforeAt sources sourcesBefore inputIndex
... | externalSource external | externalBefore =
  mapInputEvidenceExternal cl ix prefix Δ function inputIndex external
    sources sourceMatch entryMatch operationSourcesMatch
    prior prefixMatch earlier sameCluster
... | operationSource producer outputs member outputsMatch
  | operationBefore .member .outputsMatch producerBefore
  with Solution.clusterOf s producer Data.Fin.≟ cl
... | choice =
  mapInputEvidenceOperationChoice
    cl ix prefix Δ function inputIndex
    sources producer outputs member outputsMatch sourceMatch producerBefore
    entryMatch operationSourcesMatch
    choice
    (subst (OperationEdgeInList (producer , ix))
      edgeListMatch (operationEdgeHere refl))
    fusibleOrders prior prefixMatch earlier sameCluster

data EnvironmentKind : Set where
  externalEnv : EnvironmentKind
  priorEnv : EnvironmentKind

data InputLocation
     {Γ : ctxt} {τ : List ATy'} {n : ℕ}
     (l : L Γ τ n) (s : Solution l)
     (cl : Fin (Solution.m s))
     (prior : Data.List.List (Fin n)) (a : ATy') : Set where
  prefixInput :
    (producer : Fin n) → (outputs : List ATy') →
    a ∈ outputs →
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer))) →
    Solution.clusterOf s producer ≡ cl →
    FinInList producer prior →
    InputLocation l s cl prior a

  environmentInput :
    (kind : EnvironmentKind) →
    a ∈ clusterEnvironment l s cl →
    InputLocation l s cl prior a

operationInputLocation :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'}
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (consumer : Fin n) → (prior : Data.List.List (Fin n)) →
  (producer : Fin n) → (outputs : List ATy') →
  (member : a ∈ outputs) →
  (outputsMatch :
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  FinBefore producer consumer →
  (earlier : ∀ {operation} → FinBefore operation consumer →
    FinInList operation prior) →
  Solution.clusterOf s consumer ≡ cl →
  OperationEdgeInList (producer , consumer)
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer) →
  FusibleOrder s
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer) →
  InputLocation l s cl prior a
operationInputLocation {Γ = Γ} {l = l} s cl consumer prior
  producer outputs member outputsMatch producerBefore earlier
  sameCluster edgeMember fusibleOrder
  with Solution.clusterOf s producer Data.Fin.≟ cl
... | yes sameProducer =
  prefixInput producer outputs member outputsMatch sameProducer
    (earlier producerBefore)
... | no different =
  let
    sourceMember =
      subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member
    order =
      fusibleOrderEdge s producer consumer
        (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)
        edgeMember fusibleOrder
    clusterMember =
      finBeforeClusterMember
        (finBeforeFromNatLE order
          (λ same → different (trans same sameCluster)))
    priorMember =
      subst
        (λ consumerCluster →
          _ ∈ outputsBeforeCluster l (Solution.clusterOf s) consumerCluster)
        sameCluster
        (operationOutputBeforeCluster l (Solution.clusterOf s)
          consumer producer clusterMember sourceMember)
    gammaMember = appendLeftMember {Δ = Γ} priorMember
  in environmentInput priorEnv gammaMember

InputLocationsCompatible :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {cl : Fin (Solution.m s)}
  {prior : Data.List.List (Fin n)} {a b : ATy'} →
  InputLocation l s cl prior a →
  InputLocation l s cl prior b → Set
InputLocationsCompatible (environmentInput _ _) _ = ⊤
InputLocationsCompatible (prefixInput _ _ _ _ _ _)
  (environmentInput _ _) = ⊤
InputLocationsCompatible
  (prefixInput firstProducer _ _ _ _ _)
  (prefixInput secondProducer _ _ _ _ _) =
  firstProducer ≢ secondProducer

compatibleWithEnvironment :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {cl : Fin (Solution.m s)}
  {prior : Data.List.List (Fin n)} {a b : ATy'} →
  (first : InputLocation l s cl prior a) →
  (kind : EnvironmentKind) →
  (member : b ∈ clusterEnvironment l s cl) →
  InputLocationsCompatible first (environmentInput kind member)
compatibleWithEnvironment (environmentInput _ _) _ _ = tt
compatibleWithEnvironment (prefixInput _ _ _ _ _ _) _ _ = tt

inputTraversalAtSameCluster :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'} →
  (s : Solution l) → (consumer producer : Fin n) → (required : ℕ) →
  (outputs : List ATy') → (member : a ∈ outputs) →
  (outputsMatch :
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  inputTraversal s consumer required
    (operationSource producer outputs member outputsMatch) →
  Solution.clusterOf s producer ≡ Solution.clusterOf s consumer →
  Solution.outputOrder s producer ≡ required
inputTraversalAtSameCluster s consumer producer required
  outputs member outputsMatch traversal sameCluster
  with Solution.clusterOf s producer Data.Fin.≟
       Solution.clusterOf s consumer
... | yes _ = traversal
... | no different = ⊥-elim (different sameCluster)

operationInputLocationsCompatible :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ATy'} →
  (cl : Fin (Solution.m s)) → (consumer : Fin n) →
  (prior : Data.List.List (Fin n)) →
  (firstProducer : Fin n) → (firstOutputs : List ATy') →
  (firstMember : a ∈ firstOutputs) →
  (firstMatch :
    firstOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l firstProducer)))) →
  (firstTraversal : inputTraversal s consumer
    (Solution.outputOrder s consumer)
    (operationSource firstProducer firstOutputs firstMember firstMatch)) →
  (firstBefore : FinBefore firstProducer consumer) →
  (earlier : ∀ {producer} → FinBefore producer consumer →
    FinInList producer prior) →
  (sameCluster : Solution.clusterOf s consumer ≡ cl) →
  (firstEdge : OperationEdgeInList (firstProducer , consumer)
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)) →
  (fusibleOrder : FusibleOrder s
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)) →
  (secondProducer : Fin n) → (secondOutputs : List ATy') →
  (secondMember : b ∈ secondOutputs) →
  (secondMatch :
    secondOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l secondProducer)))) →
  (secondTraversal : inputTraversal s consumer (gatherLabel l consumer)
    (operationSource secondProducer secondOutputs secondMember secondMatch)) →
  (secondBefore : FinBefore secondProducer consumer) →
  (secondEdge : OperationEdgeInList (secondProducer , consumer)
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)) →
  Solution.outputOrder s consumer ≢ gatherLabel l consumer →
  InputLocationsCompatible
    (operationInputLocation s cl consumer prior
      firstProducer firstOutputs firstMember firstMatch firstBefore earlier
      sameCluster firstEdge fusibleOrder)
    (operationInputLocation s cl consumer prior
      secondProducer secondOutputs secondMember secondMatch secondBefore
      earlier sameCluster secondEdge fusibleOrder)
operationInputLocationsCompatible {l = l} {s = s}
  cl consumer prior
  firstProducer firstOutputs firstMember firstMatch firstTraversal
  firstBefore earlier sameCluster firstEdge fusibleOrder
  secondProducer secondOutputs secondMember secondMatch secondTraversal
  secondBefore secondEdge ordersDistinct
  with Solution.clusterOf s firstProducer Data.Fin.≟ cl
     | Solution.clusterOf s secondProducer Data.Fin.≟ cl
... | yes firstSame | yes secondSame = λ sameProducer →
  let firstOrder =
        inputTraversalAtSameCluster s consumer firstProducer
          (Solution.outputOrder s consumer)
          firstOutputs firstMember firstMatch firstTraversal
          (trans firstSame (sym sameCluster))
      secondOrder =
        inputTraversalAtSameCluster s consumer secondProducer
          (gatherLabel l consumer)
          secondOutputs secondMember secondMatch secondTraversal
          (trans secondSame (sym sameCluster))
  in ordersDistinct
       (trans (sym firstOrder)
         (trans
           (cong (Solution.outputOrder s) sameProducer)
           secondOrder))
... | yes _ | no _ = tt
... | no _ | yes _ = tt
... | no _ | no _ = tt

transportMergePlan :
  {Γ outputs prefix : ctxt}
  {environmentInputs inputs : List ATy'} →
  outputs ≡ prefix →
  MergePlan Γ outputs environmentInputs inputs →
  MergePlan Γ prefix environmentInputs inputs
transportMergePlan match plan =
  subst (λ context → MergePlan _ context _ _) match plan

transportMergePlanInputs :
  {Γ outputs prefix : ctxt}
  {environmentInputs inputs : List ATy'} →
  (match : outputs ≡ prefix) →
  (plan : MergePlan Γ outputs environmentInputs inputs) →
  mergePlanInputs (transportMergePlan match plan) ≡
  subst (λ context → AllIn (context ◅◅ Γ) inputs) match
    (mergePlanInputs plan)
transportMergePlanInputs refl plan = refl

liftAllInTransport :
  {Γ E outputs prefix : ctxt} →
  (match : outputs ≡ prefix) → (inputs : AllIn Γ E) →
  subst (λ context → AllIn (context ◅◅ Γ) E) match
    (liftAllIn outputs inputs) ≡
  liftAllIn prefix inputs
liftAllInTransport refl inputs = refl

splitInputLocations :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {cl : Fin (Solution.m s)}
  {a b : ATy'} →
  (prefix : ctxt) → (prior : Data.List.List (Fin n)) →
  clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix →
  (first : InputLocation l s cl prior a) →
  (second : InputLocation l s cl prior b) →
  InputLocationsCompatible first second →
  Σ ctxt λ inputsFromCluster →
  Σ (List ATy') λ routedInputs →
    SplitAllIn (clusterEnvironment l s cl) prefix
      inputsFromCluster routedInputs (a ◅ b ◅ ε)
splitInputLocations {l = l} {s = s} {cl = cl}
  prefix prior prefixMatch
  (environmentInput _ first) (environmentInput _ second) compatible =
  _ , _ , record
    { routing =
        transportMergePlan
          (trans
            (sym
              (clusterOutputFoldInOrder l (Solution.clusterOf s) cl prior))
            prefixMatch)
          (addEnvironmentInputs
            (passOutputs
              {outputs = clusterOutputsInOrder l (Solution.clusterOf s) cl prior})
            (all∷ first (all∷ second all[])))
    ; reorder = perm-keep (perm-keep perm-empty)
    }
splitInputLocations {l = l} {s = s} {cl = cl}
  prefix prior prefixMatch
  (prefixInput producer outputs member outputsMatch sameCluster occurrence)
  (environmentInput _ second) compatible =
  _ , _ , record
    { routing =
        transportMergePlan
          (trans
            (sym
              (clusterOutputFoldInOrder l (Solution.clusterOf s) cl prior))
            prefixMatch)
          (addEnvironmentInputs
            (routeOperationOutput (Solution.clusterOf s) (Solution.outputOrder s) cl producer outputs
              member outputsMatch sameCluster prior occurrence)
            (all∷ second all[]))
    ; reorder = perm-keep (perm-keep perm-empty)
    }
splitInputLocations {l = l} {s = s} {cl = cl}
  prefix prior prefixMatch
  (environmentInput _ first)
  (prefixInput producer outputs member outputsMatch sameCluster occurrence)
  compatible =
  _ , _ , record
    { routing =
        transportMergePlan
          (trans
            (sym
              (clusterOutputFoldInOrder l (Solution.clusterOf s) cl prior))
            prefixMatch)
          (addEnvironmentInputs
            (routeOperationOutput (Solution.clusterOf s) (Solution.outputOrder s) cl producer outputs
              member outputsMatch sameCluster prior occurrence)
            (all∷ first all[]))
    ; reorder = perm-swap
    }
splitInputLocations {l = l} {s = s} {cl = cl}
  prefix prior prefixMatch
  (prefixInput firstProducer firstOutputs firstMember firstMatch
    firstSame firstOccurrence)
  (prefixInput secondProducer secondOutputs secondMember secondMatch
    secondSame secondOccurrence)
  different =
  let routed , reorder , plan =
        routeOperationOutputs (Solution.clusterOf s) (Solution.outputOrder s) cl
          firstProducer firstOutputs firstMember firstMatch firstSame
          secondProducer secondOutputs secondMember secondMatch secondSame
          different prior firstOccurrence secondOccurrence
  in
  ε , routed , record
    { routing =
        transportMergePlan
          (trans
            (sym
              (clusterOutputFoldInOrder l (Solution.clusterOf s) cl prior))
            prefixMatch)
          plan
    ; reorder = reorder
    }

operationInputEdges :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (ix : Fin n) →
  (entry : Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  Sources l (proj₁ entry) → Data.List.List (Fin n × Fin n)
operationInputEdges ix (Δ , σ , operation , inputs) sources =
  strongInputDependencies
    (StrongOpWithInputs.inputs (strongOpWithInputs operation inputs))
    (StrongOpWithInputs.inputWeakening (strongOpWithInputs operation inputs))
    sources ix

operationInputEdgesTransport :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {ix : Fin n} →
  {left right :
    Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)} →
  (match : left ≡ right) →
  (sources : Sources l (proj₁ left)) →
  operationInputEdges ix right
    (subst (λ context → Sources l context)
      (cong proj₁ match) sources) ≡
  operationInputEdges ix left sources
operationInputEdgesTransport refl sources = refl

constraintFusibleOrders :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} →
  Constraint l s →
  (ix : Fin n) →
  FusibleOrder s
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)
constraintFusibleOrders (_ , (orders , _)) = orders

constraintOperationTraversals :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} →
  Constraint l s → (ix : Fin n) → operationTraversalAt l s ix
constraintOperationTraversals
  (_ , (_ , (_ , (_ , (_ , (traversals , _)))))) =
  traversals

sourcesBeforeTransport :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {ix : Fin n} →
  {left right : ctxt} → (match : left ≡ right) →
  (sources : Sources l left) → SourcesBefore ix sources →
  SourcesBefore ix (subst (Sources l) match sources)
sourcesBeforeTransport refl sources before = before

operationTraversalAtTransport :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {ix : Fin n} →
  {entry : Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)} →
  (match : lookupOpWithInputs l ix ≡ entry) →
  operationTraversalAt l s ix →
  operationTraversal s ix
    (proj₁ (proj₂ (proj₂ entry)))
    (proj₂ (proj₂ (proj₂ entry)))
    (subst (λ context → Sources l context)
      (cong proj₁ match)
      (DataflowGraph.operationContexts (dataflowGraph l) ix))
operationTraversalAtTransport refl traversal = traversal

mapEdgeListMatch :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a b : ETy} →
  (ix : Fin n) → (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) →
  (lookupMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
        Map function , all∷ inputIndex all[])) →
  strongInputDependencies
    (StrongOpWithInputs.inputs
      (strongOpWithInputs (Map function) (all∷ inputIndex all[])))
    (StrongOpWithInputs.inputWeakening
      (strongOpWithInputs (Map function) (all∷ inputIndex all[])))
    (subst (λ context → Sources l context)
      (cong proj₁ lookupMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) ix ≡
  DataflowGraph.operationFusibleEdges (dataflowGraph l) ix
mapEdgeListMatch {l = l} ix Δ function inputIndex lookupMatch =
  operationInputEdgesTransport {ix = ix} lookupMatch
    (DataflowGraph.operationContexts (dataflowGraph l) ix)

envEnvTransport :
  {Γ outputs prefix : ctxt} {a b : ATy'} →
  (match : outputs ≡ prefix) →
  (first : a ∈ Γ) → (second : b ∈ Γ) →
  unpermuteAllIn (perm-keep (perm-keep perm-empty))
    (mergePlanInputs
      (transportMergePlan match
        (addEnvironmentInputs
          (passOutputs {Γ = Γ} {outputs = outputs})
          (all∷ first (all∷ second all[]))))) ≡
  liftAllIn prefix (all∷ first (all∷ second all[]))
envEnvTransport {Γ = Γ} {outputs = outputs} {a = a} {b = b} match first second =
  cong (unpermuteAllIn (perm-keep (perm-keep perm-empty)))
    (trans (transportMergePlanInputs match
        (addEnvironmentInputs
          (passOutputs {Γ = Γ} {outputs = outputs})
          (all∷ first (all∷ second all[]))))
      (trans
        (cong (subst (λ context → AllIn (context ◅◅ Γ) (a ◅ b ◅ ε)) match)
          (passOutputsEnvironmentInputs {Γ = Γ} {E = a ◅ b ◅ ε} outputs
            (all∷ first (all∷ second all[])))) 
        (liftAllInTransport match (all∷ first (all∷ second all[])))))

gatherExternalEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (Δ : ctxt) →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
        Gather , all∷ indicesIndex (all∷ valuesIndex all[]))) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (indicesExternal : arr int ∈ Γ) →
  (valuesExternal : arr a ∈ Γ) →
  (indicesSourceMatch :
    sourceAt sources indicesIndex ≡ externalSource indicesExternal) →
  (valuesSourceMatch :
    sourceAt sources valuesIndex ≡ externalSource valuesExternal) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ ,
      ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
      Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
    (strongOpWithInputs Gather
      (all∷ indicesIndex (all∷ valuesIndex all[])))
gatherExternalEvidence {l = l} {s = s} cl ix prefix prior prefixMatch
  Δ indicesIndex valuesIndex sources entryMatch operationSourcesMatch
  indicesExternal valuesExternal indicesSourceMatch valuesSourceMatch
  earlier sameCluster =
  let mi = appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl} indicesExternal
      mv = appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl} valuesExternal
      _ , _ , split =
        splitInputLocations {l = l} {s = s} {cl = cl} prefix prior prefixMatch
          (environmentInput externalEnv mi)
          (environmentInput externalEnv mv) tt
  in operationInputEvidence _ _ split
       (liftAllIn prefix (all∷ mi (all∷ mv all[])))
       (sym (envEnvTransport
         (trans (sym (clusterOutputFoldInOrder l (Solution.clusterOf s) cl prior))
           prefixMatch) mi mv))
       entryMatch sources operationSourcesMatch
       (inputSources∷
         (externalInput indicesExternal (sourceAt sources indicesIndex)
           indicesSourceMatch)
         (inputSources∷
           (externalInput valuesExternal (sourceAt sources valuesIndex)
             valuesSourceMatch)
           inputSources[]))

substTrans :
  {A : Set} {P : A → Set} {x y z : A} →
  (p : x ≡ y) → (q : y ≡ z) → (v : P x) →
  subst P (trans p q) v ≡ subst P q (subst P p v)
substTrans refl q v = refl

substSymOf :
  {A : Set} {P : A → Set} {x y : A} {v : P x} {w : P y} →
  (e : x ≡ y) → subst P e v ≡ w → v ≡ subst P (sym e) w
substSymOf refl eq = eq

substConsTwo :
  {Γ O P : ctxt} {a b : ATy'} →
  (M : O ≡ P) →
  (x : a ∈ (O ◅◅ Γ)) → (y : b ∈ (O ◅◅ Γ)) →
  subst (λ c → AllIn (c ◅◅ Γ) (a ◅ b ◅ ε)) M (all∷ x (all∷ y all[]))
  ≡ all∷ (subst (λ c → a ∈ (c ◅◅ Γ)) M x)
         (all∷ (subst (λ c → b ∈ (c ◅◅ Γ)) M y) all[])
substConsTwo refl x y = refl

substLeftMember :
  {O P Δ : ctxt} {a : ATy'} →
  (M : O ≡ P) → (x : a ∈ O) →
  subst (λ c → a ∈ (c ◅◅ Δ)) M (appendLeftMember {Γ = O} {Δ = Δ} x)
  ≡ appendLeftMember {Γ = P} {Δ = Δ} (subst (λ c → a ∈ c) M x)
substLeftMember refl x = refl

substRightMember :
  {O P Δ : ctxt} {a : ATy'} →
  (M : O ≡ P) → (y : a ∈ Δ) →
  subst (λ c → a ∈ (c ◅◅ Δ)) M (appendRightMember {Γ = O} {Δ = Δ} y)
  ≡ appendRightMember {Γ = P} {Δ = Δ} y
substRightMember refl y = refl

unpermuteSubst :
  {Γ O P : ctxt} {xs ys : List ATy'} →
  (p : Permutation xs ys) → (M : O ≡ P) →
  (X : AllIn (O ◅◅ Γ) ys) →
  unpermuteAllIn p (subst (λ c → AllIn (c ◅◅ Γ) ys) M X)
  ≡ subst (λ c → AllIn (c ◅◅ Γ) xs) M (unpermuteAllIn p X)
unpermuteSubst p refl X = refl

mapAllIn :
  {Γ Γ' E : ctxt} →
  ({x : ATy'} → x ∈ Γ → x ∈ Γ') →
  AllIn Γ E → AllIn Γ' E
mapAllIn f all[] = all[]
mapAllIn f (all∷ ix inputs) = all∷ (f ix) (mapAllIn f inputs)

unpermuteMap :
  {Γ Γ' : ctxt} {xs ys : List ATy'} →
  (f : {x : ATy'} → x ∈ Γ → x ∈ Γ') →
  (p : Permutation xs ys) → (X : AllIn Γ ys) →
  unpermuteAllIn p (mapAllIn f X) ≡ mapAllIn f (unpermuteAllIn p X)
unpermuteMap f perm-empty all[] = refl
unpermuteMap f (perm-keep p) (all∷ ix inputs) =
  cong (all∷ (f ix)) (unpermuteMap f p inputs)
unpermuteMap f perm-swap (all∷ iy (all∷ ix inputs)) = refl
unpermuteMap f (perm-trans p q) X =
  trans (cong (unpermuteAllIn p) (unpermuteMap f q X))
    (unpermuteMap f p (unpermuteAllIn q X))

liftReassocMap :
  (O1 O2 : ctxt) {Γ E : ctxt} → (X : AllIn (O2 ◅◅ Γ) E) →
  reassocAllIn O1 O2 (liftAllIn O1 X)
  ≡ mapAllIn {Γ' = (O1 ◅◅ O2) ◅◅ Γ}
      (λ m → memberAssoc O1 O2 (appendRightMember {Γ = O1} m)) X
liftReassocMap O1 O2 all[] = refl
liftReassocMap O1 O2 (all∷ ix X) =
  cong (all∷ (memberAssoc O1 O2 (appendRightMember {Γ = O1} ix)))
    (liftReassocMap O1 O2 X)

weakenReassocLift :
  {Γ E : ctxt} (x : ATy') (O1 O2 : ctxt) (Y : AllIn (O2 ◅◅ Γ) E) →
  weakenAllIn (reassocAllIn O1 O2 (liftAllIn O1 Y)) (wno {a = x} wid)
  ≡ reassocAllIn (x ◅ O1) O2 (liftAllIn (x ◅ O1) Y)
weakenReassocLift x O1 O2 Y =
  trans (sym (reassocWeaken {y = x} O1 O2 (liftAllIn O1 Y)))
    (cong (reassocAllIn (x ◅ O1) O2) (weakenLiftAllIn x O1 Y))

routePrefixAppendMerge :
  {Γ O1 O2 E I : ctxt} {a : ATy'} →
  (o : ℕ) → (m : a ∈ O1) → (Q : MergePlan Γ O2 E I) →
  mergePlanInputs (appendMergePlan (routePrefixInput {Γ = Γ} o m) Q) ≡
  all∷ (appendLeftMember {Δ = Γ} (appendLeftMember {Δ = O2} m))
    (reassocAllIn O1 O2 (liftAllIn O1 (mergePlanInputs Q)))
routePrefixAppendMerge {Γ = Γ} {O1 = x ◅ O1} {O2 = O2} o (done refl ◅ _) Q =
  cong₂ (λ w rest → all∷ w rest) refl
    (trans
      (cong (λ selected → weakenAllIn selected (wno {a = x} wid))
        (passAppendInputs {O1 = O1} Q))
      (weakenReassocLift x O1 O2 (mergePlanInputs Q)))
routePrefixAppendMerge {Γ = Γ} {O1 = x ◅ O1} {O2 = O2} o (step _ ◅ m) Q =
  trans
    (cong (λ selected → weakenAllIn selected (wno {a = x} wid))
      (routePrefixAppendMerge {Γ = Γ} {O1 = O1} {O2 = O2} o m Q))
    (cong₂ (λ w rest → all∷ w rest)
      (weakenIdxUnderHead {Γ = (O1 ◅◅ O2) ◅◅ Γ} {x = x}
        (appendLeftMember {Δ = Γ} (appendLeftMember {Δ = O2} m)))
      (weakenReassocLift x O1 O2 (mergePlanInputs Q)))

prependInputs :
  {environment : ctxt} {a b : ATy'} {O2 : ctxt} {routed : List ATy'}
  (O : ctxt) →
  (p : Permutation (a ◅ b ◅ ε) routed) →
  (plan : MergePlan environment O2 ε routed) →
  unpermuteAllIn p
    (mergePlanInputs (appendMergePlan (passOutputs {outputs = O}) plan))
  ≡ mapAllIn (λ m → memberAssoc O O2 (appendRightMember {Γ = O} m))
      (unpermuteAllIn p (mergePlanInputs plan))
prependInputs {O2 = O2} O p plan =
  trans (cong (unpermuteAllIn p) (passAppendInputs {O1 = O} {O2 = O2} plan))
    (trans (cong (unpermuteAllIn p) (liftReassocMap O O2 (mergePlanInputs plan)))
      (unpermuteMap (λ m → memberAssoc O O2 (appendRightMember {Γ = O} m))
        p (mergePlanInputs plan)))

routeTwoMergeInputs :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n}
  {a b : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) →
  (firstProducer : Fin n) → (firstOutputs : List ATy') →
  (firstMember : a ∈ firstOutputs) →
  (firstMatch :
    firstOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l firstProducer)))) →
  (firstSame : f firstProducer ≡ cl) →
  (secondProducer : Fin n) → (secondOutputs : List ATy') →
  (secondMember : b ∈ secondOutputs) →
  (secondMatch :
    secondOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l secondProducer)))) →
  (secondSame : f secondProducer ≡ cl) →
  (different : firstProducer ≢ secondProducer) →
  {indices : Data.List.List (Fin n)} →
  (choices : ClusterChoices f cl indices) →
  (firstOccurrence : FinInList firstProducer indices) →
  (secondOccurrence : FinInList secondProducer indices) →
  (result :
    Σ (List ATy') (λ routed →
      Permutation (a ◅ b ◅ ε) routed ×
      MergePlan environment (clusterOutputsInOrderChoice l f cl choices) ε routed)) →
  routeOperationOutputsChoice f order cl firstProducer firstOutputs firstMember
    firstMatch firstSame secondProducer secondOutputs secondMember
    secondMatch secondSame different choices firstOccurrence
    secondOccurrence ≡ result →
  unpermuteAllIn (proj₁ (proj₂ result))
    (mergePlanInputs (proj₂ (proj₂ result)))
  ≡ all∷ (appendLeftMember {Δ = environment}
           (clusterOutputMemberInOrder f cl firstProducer firstOutputs
             firstMember firstMatch firstSame choices firstOccurrence))
      (all∷ (appendLeftMember {Δ = environment}
              (clusterOutputMemberInOrder f cl secondProducer secondOutputs
                secondMember secondMatch secondSame choices secondOccurrence))
            all[])
routeTwoMergeInputs f order cl firstProducer firstOutputs firstMember firstMatch
  firstSame secondProducer secondOutputs secondMember secondMatch secondSame
  different choices[] () secondOccurrence result eqR
routeTwoMergeInputs f order cl firstProducer firstOutputs firstMember firstMatch
  firstSame secondProducer secondOutputs secondMember secondMatch secondSame
  different (choices∷ _ _) (finHere refl) (finHere refl) result eqR =
  ⊥-elim (different refl)
routeTwoMergeInputs {l = l} f order cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (choices∷ {head = head} (yes refl) rest)
  (finHere refl) (finThere secondOccurrence) result eqR =
  trans
    (cong (λ R → unpermuteAllIn (proj₁ (proj₂ R))
                   (mergePlanInputs (proj₂ (proj₂ R)))) (sym eqR))
    (cong (unpermuteAllIn (perm-keep (perm-keep perm-empty)))
      (trans
        (routePrefixAppendMerge (order firstProducer)
          (subst (λ outputTypes → _ ∈ outputTypes) firstMatch firstMember)
          (routeOperationOutputChoice f order cl secondProducer secondOutputs
            secondMember secondMatch secondSame rest secondOccurrence))
        (cong₂ (λ w rest' → all∷ w rest') refl
          (trans
            (cong (λ z →
                     reassocAllIn
                       (AOut (proj₁ (proj₂ (lookupOp l firstProducer))))
                       (clusterOutputsInOrderChoice l f cl rest)
                       (liftAllIn
                         (AOut (proj₁ (proj₂ (lookupOp l firstProducer))))
                         z))
              (routeOperationOutputChoiceInputs f order cl secondProducer
                secondOutputs secondMember secondMatch secondSame rest
                secondOccurrence))
            (cong (λ v → all∷ v all[])
              (memberAssocAppendRight
                (AOut (proj₁ (proj₂ (lookupOp l firstProducer))))
                (clusterOutputsInOrderChoice l f cl rest)
                (clusterOutputMemberInOrder f cl secondProducer secondOutputs
                  secondMember secondMatch secondSame rest secondOccurrence)))))))
routeTwoMergeInputs {l = l} f order cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (choices∷ {head = head} (no notSame) rest)
  (finHere refl) (finThere secondOccurrence) result eqR =
  ⊥-elim (notSame firstSame)
routeTwoMergeInputs {l = l} f order cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (choices∷ {head = head} (yes refl) rest)
  (finThere firstOccurrence) (finHere refl) result eqR =
  trans
    (cong (λ R → unpermuteAllIn (proj₁ (proj₂ R))
                   (mergePlanInputs (proj₂ (proj₂ R)))) (sym eqR))
    (cong (unpermuteAllIn perm-swap)
      (trans
        (routePrefixAppendMerge (order secondProducer)
          (subst (λ outputTypes → _ ∈ outputTypes) secondMatch secondMember)
          (routeOperationOutputChoice f order cl firstProducer firstOutputs
            firstMember firstMatch firstSame rest firstOccurrence))
        (cong₂ (λ w rest' → all∷ w rest') refl
          (trans
            (cong (λ z →
                     reassocAllIn
                       (AOut (proj₁ (proj₂ (lookupOp l secondProducer))))
                       (clusterOutputsInOrderChoice l f cl rest)
                       (liftAllIn
                         (AOut (proj₁ (proj₂ (lookupOp l secondProducer))))
                         z))
              (routeOperationOutputChoiceInputs f order cl firstProducer
                firstOutputs firstMember firstMatch firstSame rest
                firstOccurrence))
            (cong (λ v → all∷ v all[])
              (memberAssocAppendRight
                (AOut (proj₁ (proj₂ (lookupOp l secondProducer))))
                (clusterOutputsInOrderChoice l f cl rest)
                (clusterOutputMemberInOrder f cl firstProducer firstOutputs
                  firstMember firstMatch firstSame rest firstOccurrence)))))))
routeTwoMergeInputs {l = l} f order cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (choices∷ {head = head} (no notSame) rest)
  (finThere firstOccurrence) (finHere refl) result eqR =
  ⊥-elim (notSame secondSame)
routeTwoMergeInputs {l = l} f order cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (choices∷ {head = head} (yes refl) rest)
  (finThere firstOccurrence) (finThere secondOccurrence) result eqR =
  let t = routeOperationOutputsChoice f order cl firstProducer firstOutputs
            firstMember firstMatch firstSame secondProducer secondOutputs
            secondMember secondMatch secondSame different rest
            firstOccurrence secondOccurrence
      ih = routeTwoMergeInputs f order cl firstProducer firstOutputs
             firstMember firstMatch firstSame secondProducer secondOutputs
             secondMember secondMatch secondSame different rest
             firstOccurrence secondOccurrence t refl
  in trans
       (cong (λ R → unpermuteAllIn (proj₁ (proj₂ R))
                      (mergePlanInputs (proj₂ (proj₂ R)))) (sym eqR))
       (trans
         (cong (λ R → unpermuteAllIn (proj₁ (proj₂ R))
                        (mergePlanInputs (proj₂ (proj₂ R))))
               (prependProj (AOut (proj₁ (proj₂ (lookupOp l head))) ) t))
         (trans
           (prependInputs (AOut (proj₁ (proj₂ (lookupOp l head))))
             (proj₁ (proj₂ t)) (proj₂ (proj₂ t)))
           (trans
             (cong (mapAllIn
                     (λ m → memberAssoc
                              (AOut (proj₁ (proj₂ (lookupOp l head))))
                              (clusterOutputsInOrderChoice l f cl rest)
                              (appendRightMember
                                {Γ = AOut (proj₁ (proj₂ (lookupOp l head)))} m)))
                   ih)
             (cong₂ (λ u v → all∷ u (all∷ v all[]))
               (memberAssocAppendRight
                 (AOut (proj₁ (proj₂ (lookupOp l head))))
                 (clusterOutputsInOrderChoice l f cl rest)
                 (clusterOutputMemberInOrder f cl firstProducer firstOutputs
                   firstMember firstMatch firstSame rest firstOccurrence))
               (memberAssocAppendRight
                 (AOut (proj₁ (proj₂ (lookupOp l head))))
                 (clusterOutputsInOrderChoice l f cl rest)
                 (clusterOutputMemberInOrder f cl secondProducer secondOutputs
                   secondMember secondMatch secondSame rest
                   secondOccurrence))))))
routeTwoMergeInputs {l = l} f order cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (choices∷ {head = head} (no _) rest)
  (finThere firstOccurrence) (finThere secondOccurrence) result eqR =
  routeTwoMergeInputs f order cl firstProducer firstOutputs firstMember firstMatch
    firstSame secondProducer secondOutputs secondMember secondMatch
    secondSame different rest firstOccurrence secondOccurrence result eqR

clusterOutputPrefixMember :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n} {a : ATy'} →
  (f : Fin n → Fin m) → (cl : Fin m) → (prior : Data.List.List (Fin n)) →
  (prefix : ctxt) →
  (prefixMatch : clusterOutputFold l f cl prior ε ≡ prefix) →
  (producer : Fin n) → (occurrence : FinInList producer prior) →
  (outputs : List ATy') → (member : a ∈ outputs) →
  (outputsMatch : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ cl) →
  subst (λ context → a ∈ context)
    (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
    (clusterOutputMemberInOrder {l = l} f cl producer outputs member
      outputsMatch sameCluster (clusterChoices f cl prior) occurrence)
  ≡ operationOutputInScannedPrefix l f cl prior prefix prefixMatch producer
      occurrence (subst (λ outputTypes → a ∈ outputTypes) outputsMatch member)
      sameCluster
clusterOutputPrefixMember f cl prior prefix prefixMatch producer occurrence
  outputs member outputsMatch sameCluster =
  trans
    (substTrans (sym (clusterOutputFoldInOrder _ f cl prior)) prefixMatch _)
    (cong (subst (λ context → _ ∈ context) prefixMatch)
      (sym (substSymOf (clusterOutputFoldInOrder _ f cl prior)
        (clusterOutputFoldInOrderMember _ f cl prior producer occurrence
          outputs member outputsMatch sameCluster))))

routeOperationInputs :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n}
  {a b : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) → (prior : Data.List.List (Fin n)) →
  (producer : Fin n) → (outputs : List ATy') → (member : b ∈ outputs) →
  (outputsMatch : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ cl) →
  (occurrence : FinInList producer prior) →
  (environmentMember : a ∈ environment) →
  mergePlanInputs
    (addEnvironmentInputs
      (routeOperationOutput {environment = environment} f order cl producer outputs
        member outputsMatch sameCluster prior occurrence)
      (all∷ environmentMember all[])) ≡
  all∷ (appendLeftMember {Δ = environment}
         (clusterOutputMemberInOrder {l = l} f cl producer outputs member
           outputsMatch sameCluster (clusterChoices f cl prior) occurrence))
       (all∷ (appendRightMember
               {Γ = clusterOutputsInOrder l f cl prior} {Δ = environment}
               environmentMember) all[])
routeOperationInputs {environment = environment} {l = l} f order cl prior producer
  outputs member outputsMatch sameCluster occurrence environmentMember =
  trans
    (addEnvironmentInputsInputs
      (routeOperationOutput {environment = environment} f order cl producer outputs
        member outputsMatch sameCluster prior occurrence)
      (all∷ environmentMember all[]))
    (cong
      (λ x → appendAllIn x
        (liftAllIn (clusterOutputsInOrder l f cl prior)
          (all∷ environmentMember all[])))
      (routeOperationOutputChoiceInputs {environment = environment} {l = l}
        f order cl producer outputs member outputsMatch sameCluster
        (clusterChoices f cl prior) occurrence))

routePrefixEnvInputs :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n}
  {a b : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) → (prior : Data.List.List (Fin n)) →
  (prefix : ctxt) →
  (prefixMatch : clusterOutputFold l f cl prior ε ≡ prefix) →
  (producer : Fin n) → (outputs : List ATy') → (member : a ∈ outputs) →
  (outputsMatch : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ cl) →
  (occurrence : FinInList producer prior) →
  (environmentMember : b ∈ environment) →
  unpermuteAllIn (perm-keep (perm-keep perm-empty))
    (mergePlanInputs
      (transportMergePlan (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
        (addEnvironmentInputs
          (routeOperationOutput {environment = environment} f order cl producer outputs
            member outputsMatch sameCluster prior occurrence)
          (all∷ environmentMember all[])))) ≡
  all∷ (appendLeftMember {Γ = prefix} {Δ = environment}
         (operationOutputInScannedPrefix l f cl prior prefix prefixMatch producer
           occurrence (subst (λ outputTypes → a ∈ outputTypes) outputsMatch member)
           sameCluster))
       (all∷ (appendRightMember {Γ = prefix} {Δ = environment} environmentMember)
             all[])
routePrefixEnvInputs {environment = environment} {l = l} f order cl prior prefix
  prefixMatch producer outputs member outputsMatch sameCluster occurrence
  environmentMember =
  trans
    (cong (unpermuteAllIn (perm-keep (perm-keep perm-empty)))
      (transportMergePlanInputs
        (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
        (addEnvironmentInputs
          (routeOperationOutput {environment = environment} f order cl producer outputs
            member outputsMatch sameCluster prior occurrence)
          (all∷ environmentMember all[]))))
    (trans
      (unpermuteSubst (perm-keep (perm-keep perm-empty))
        (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
        (mergePlanInputs
          (addEnvironmentInputs
            (routeOperationOutput {environment = environment} f order cl producer outputs
              member outputsMatch sameCluster prior occurrence)
            (all∷ environmentMember all[]))))
      (trans
        (cong
          (subst (λ context → AllIn (context ◅◅ environment) _)
            (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch))
          (cong (unpermuteAllIn (perm-keep (perm-keep perm-empty)))
            (routeOperationInputs {environment = environment} {l = l} f order cl prior
              producer outputs member outputsMatch sameCluster occurrence
              environmentMember)))
        (trans
          (substConsTwo
            (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
            (appendLeftMember {Δ = environment}
              (clusterOutputMemberInOrder {l = l} f cl producer outputs member
                outputsMatch sameCluster (clusterChoices f cl prior) occurrence))
            (appendRightMember
              {Γ = clusterOutputsInOrder l f cl prior} {Δ = environment}
              environmentMember))
          (cong₂ (λ x y → all∷ x (all∷ y all[]))
            (trans
              (substLeftMember
                (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
                (clusterOutputMemberInOrder {l = l} f cl producer outputs member
                  outputsMatch sameCluster (clusterChoices f cl prior) occurrence))
              (cong (λ x → appendLeftMember {Γ = prefix} {Δ = environment} x)
                (clusterOutputPrefixMember f cl prior prefix prefixMatch producer
                  occurrence outputs member outputsMatch sameCluster)))
            (substRightMember
              (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
              environmentMember)))))

permKeepKeepIdentity :
  {Γ : ctxt} {x y : ATy'} →
  (M : AllIn Γ (x ◅ y ◅ ε)) →
  unpermuteAllIn (perm-keep (perm-keep perm-empty)) M ≡ M
permKeepKeepIdentity (all∷ p (all∷ q all[])) = refl

routeEnvPrefixInputs :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n}
  {a b : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) → (prior : Data.List.List (Fin n)) →
  (prefix : ctxt) →
  (prefixMatch : clusterOutputFold l f cl prior ε ≡ prefix) →
  (producer : Fin n) → (outputs : List ATy') → (member : b ∈ outputs) →
  (outputsMatch : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ cl) →
  (occurrence : FinInList producer prior) →
  (environmentMember : a ∈ environment) →
  unpermuteAllIn perm-swap
    (mergePlanInputs
      (transportMergePlan
        (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
        (addEnvironmentInputs
          (routeOperationOutput {environment = environment} f order cl producer outputs
            member outputsMatch sameCluster prior occurrence)
          (all∷ environmentMember all[])))) ≡
  all∷ (appendRightMember {Γ = prefix} {Δ = environment} environmentMember)
       (all∷ (appendLeftMember {Γ = prefix} {Δ = environment}
               (operationOutputInScannedPrefix l f cl prior prefix prefixMatch
                 producer occurrence
                 (subst (λ outputTypes → b ∈ outputTypes) outputsMatch member)
                 sameCluster))
             all[])
routeEnvPrefixInputs {environment = environment} {l = l} f order cl prior prefix
  prefixMatch producer outputs member outputsMatch sameCluster occurrence
  environmentMember =
  cong (unpermuteAllIn perm-swap)
    (trans
      (sym (permKeepKeepIdentity
        (mergePlanInputs
          (transportMergePlan (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
            (addEnvironmentInputs
              (routeOperationOutput {environment = environment} f order cl producer outputs
                member outputsMatch sameCluster prior occurrence)
              (all∷ environmentMember all[]))))))
      (routePrefixEnvInputs {environment = environment} {l = l} f order cl prior prefix
        prefixMatch producer outputs member outputsMatch sameCluster occurrence
        environmentMember))

routePrefixPrefixInputs :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n}
  {a b : ATy'} →
  (f : Fin n → Fin m) → (order : Fin n → ℕ) → (cl : Fin m) → (prior : Data.List.List (Fin n)) →
  (prefix : ctxt) →
  (prefixMatch : clusterOutputFold l f cl prior ε ≡ prefix) →
  (firstProducer : Fin n) → (firstOutputs : List ATy') →
  (firstMember : a ∈ firstOutputs) →
  (firstMatch : firstOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l firstProducer)))) →
  (firstSame : f firstProducer ≡ cl) →
  (secondProducer : Fin n) → (secondOutputs : List ATy') →
  (secondMember : b ∈ secondOutputs) →
  (secondMatch : secondOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l secondProducer)))) →
  (secondSame : f secondProducer ≡ cl) →
  (different : firstProducer ≢ secondProducer) →
  (firstOccurrence : FinInList firstProducer prior) →
  (secondOccurrence : FinInList secondProducer prior) →
  (route :
    Σ (List ATy') (λ routed →
      Permutation (a ◅ b ◅ ε) routed ×
      MergePlan environment (clusterOutputsInOrder l f cl prior) ε routed)) →
  routeOperationOutputs {environment = environment} f order cl firstProducer
    firstOutputs firstMember firstMatch firstSame secondProducer secondOutputs
    secondMember secondMatch secondSame different prior firstOccurrence
    secondOccurrence
  ≡ route →
  unpermuteAllIn (proj₁ (proj₂ route))
    (mergePlanInputs
      (transportMergePlan
        (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
        (proj₂ (proj₂ route)))) ≡
  all∷ (appendLeftMember {Γ = prefix} {Δ = environment}
         (operationOutputInScannedPrefix l f cl prior prefix prefixMatch
           firstProducer firstOccurrence
           (subst (λ outputTypes → a ∈ outputTypes) firstMatch firstMember)
           firstSame))
       (all∷ (appendLeftMember {Γ = prefix} {Δ = environment}
               (operationOutputInScannedPrefix l f cl prior prefix prefixMatch
                 secondProducer secondOccurrence
                 (subst (λ outputTypes → b ∈ outputTypes) secondMatch secondMember)
                 secondSame))
             all[])
routePrefixPrefixInputs {environment = environment} {l = l} f order cl prior prefix
  prefixMatch firstProducer firstOutputs firstMember firstMatch firstSame
  secondProducer secondOutputs secondMember secondMatch secondSame different
  firstOccurrence secondOccurrence route eqRoute =
  trans
    (cong (unpermuteAllIn (proj₁ (proj₂ route)))
      (transportMergePlanInputs
        (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
        (proj₂ (proj₂ route))))
    (trans
      (unpermuteSubst (proj₁ (proj₂ route))
        (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
        (mergePlanInputs (proj₂ (proj₂ route))))
      (trans
        (cong (subst (λ context → AllIn (context ◅◅ environment) _)
                (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch))
          (routeTwoMergeInputs {environment = environment} {l = l} f order cl
            firstProducer firstOutputs firstMember firstMatch firstSame
            secondProducer secondOutputs secondMember secondMatch secondSame
            different (clusterChoices f cl prior) firstOccurrence
            secondOccurrence route eqRoute))
        (trans
          (substConsTwo
            (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
            (appendLeftMember {Δ = environment}
              (clusterOutputMemberInOrder {l = l} f cl firstProducer firstOutputs
                firstMember firstMatch firstSame (clusterChoices f cl prior)
                firstOccurrence))
            (appendLeftMember {Δ = environment}
              (clusterOutputMemberInOrder {l = l} f cl secondProducer
                secondOutputs secondMember secondMatch secondSame
                (clusterChoices f cl prior) secondOccurrence)))
          (cong₂ (λ x y → all∷ x (all∷ y all[]))
            (trans
              (substLeftMember
                (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
                (clusterOutputMemberInOrder {l = l} f cl firstProducer
                  firstOutputs firstMember firstMatch firstSame
                  (clusterChoices f cl prior) firstOccurrence))
              (cong (λ x → appendLeftMember {Γ = prefix} {Δ = environment} x)
                (clusterOutputPrefixMember f cl prior prefix prefixMatch
                  firstProducer firstOccurrence firstOutputs firstMember
                  firstMatch firstSame)))
            (trans
              (substLeftMember
                (trans (sym (clusterOutputFoldInOrder l f cl prior)) prefixMatch)
                (clusterOutputMemberInOrder {l = l} f cl secondProducer
                  secondOutputs secondMember secondMatch secondSame
                  (clusterChoices f cl prior) secondOccurrence))
              (cong (λ x → appendLeftMember {Γ = prefix} {Δ = environment} x)
                (clusterOutputPrefixMember f cl prior prefix prefixMatch
                  secondProducer secondOccurrence secondOutputs secondMember
                  secondMatch secondSame)))))))

prefixOperandsDistinct :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ATy'} →
  (cl : Fin (Solution.m s)) → (consumer : Fin n) →
  (firstProducer : Fin n) → (firstOutputs : List ATy') →
  (firstMember : a ∈ firstOutputs) →
  (firstMatch :
    firstOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l firstProducer)))) →
  (firstTraversal : inputTraversal s consumer
    (Solution.outputOrder s consumer)
    (operationSource firstProducer firstOutputs firstMember firstMatch)) →
  (firstSame : Solution.clusterOf s firstProducer ≡ cl) →
  (sameCluster : Solution.clusterOf s consumer ≡ cl) →
  (secondProducer : Fin n) → (secondOutputs : List ATy') →
  (secondMember : b ∈ secondOutputs) →
  (secondMatch :
    secondOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l secondProducer)))) →
  (secondTraversal : inputTraversal s consumer (gatherLabel l consumer)
    (operationSource secondProducer secondOutputs secondMember secondMatch)) →
  (secondSame : Solution.clusterOf s secondProducer ≡ cl) →
  Solution.outputOrder s consumer ≢ gatherLabel l consumer →
  firstProducer ≢ secondProducer
prefixOperandsDistinct {l = l} {s = s} cl consumer
  firstProducer firstOutputs firstMember firstMatch firstTraversal firstSame
  sameCluster secondProducer secondOutputs secondMember secondMatch
  secondTraversal secondSame ordersDistinct sameProducer =
  let firstOrder =
        inputTraversalAtSameCluster s consumer firstProducer
          (Solution.outputOrder s consumer)
          firstOutputs firstMember firstMatch firstTraversal
          (trans firstSame (sym sameCluster))
      secondOrder =
        inputTraversalAtSameCluster s consumer secondProducer
          (gatherLabel l consumer)
          secondOutputs secondMember secondMatch secondTraversal
          (trans secondSame (sym sameCluster))
  in ordersDistinct
       (trans (sym firstOrder)
         (trans
           (cong (Solution.outputOrder s) sameProducer)
           secondOrder))

priorOperandClusterMember :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {cl : Fin (Solution.m s)} →
  (consumer producer : Fin n) →
  OperationEdgeInList (producer , consumer)
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer) →
  FusibleOrder s
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer) →
  Solution.clusterOf s consumer ≡ cl →
  Solution.clusterOf s producer ≢ cl →
  FinInList (Solution.clusterOf s producer)
    (clustersBefore (Solution.clusterOf s consumer))
priorOperandClusterMember {l = l} {s = s} consumer producer
  edgeMember fusibleOrder sameCluster different =
  finBeforeClusterMember
    (finBeforeFromNatLE
      (fusibleOrderEdge s producer consumer
        (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)
        edgeMember fusibleOrder)
      (λ same → different (trans same sameCluster)))

gatherEnvEnvEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a : ETy}
  (cl : Fin (Solution.m s)) →
  (ix : Fin n) → (prefix : ctxt) → (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (Δ : ctxt) →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
        Gather , all∷ indicesIndex (all∷ valuesIndex all[]))) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  {indicesEnv : arr int ∈ clusterEnvironment l s cl} →
  {valuesEnv : arr a ∈ clusterEnvironment l s cl} →
  (indicesLocation :
    InputSourceLocation l s cl ix prior prefix prefixMatch earlier
      (appendRightMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
        indicesEnv)
      (sourceAt sources indicesIndex)) →
  (valuesLocation :
    InputSourceLocation l s cl ix prior prefix prefixMatch earlier
      (appendRightMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
        valuesEnv)
      (sourceAt sources valuesIndex)) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
      Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
    (strongOpWithInputs Gather (all∷ indicesIndex (all∷ valuesIndex all[])))
gatherEnvEnvEvidence {l = l} {s = s} cl ix prefix prior prefixMatch
  Δ indicesIndex valuesIndex sources entryMatch operationSourcesMatch
  earlier sameCluster {indicesEnv} {valuesEnv}
  indicesLocation valuesLocation =
  let _ , _ , split =
        splitInputLocations {l = l} {s = s} {cl = cl} prefix prior prefixMatch
          (environmentInput externalEnv indicesEnv)
          (environmentInput externalEnv valuesEnv) tt
  in operationInputEvidence _ _ split
       (liftAllIn prefix (all∷ indicesEnv (all∷ valuesEnv all[])))
       (sym (envEnvTransport
         (trans (sym (clusterOutputFoldInOrder l (Solution.clusterOf s) cl prior))
           prefixMatch)
         indicesEnv valuesEnv))
       entryMatch sources operationSourcesMatch
       (inputSources∷ indicesLocation
         (inputSources∷ valuesLocation inputSources[]))

gatherEnvPrefixEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a : ETy}
  (cl : Fin (Solution.m s)) →
  {indicesEnv : arr int ∈ clusterEnvironment l s cl} →
  (ix : Fin n) → (prefix : ctxt) → (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (Δ : ctxt) →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
        Gather , all∷ indicesIndex (all∷ valuesIndex all[]))) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (valuesProducer : Fin n) → (valuesOutputs : List ATy') →
  (valuesMember : arr a ∈ valuesOutputs) →
  (valuesMatch :
    valuesOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l valuesProducer)))) →
  (valuesBefore : FinBefore valuesProducer ix) →
  (valuesSame : Solution.clusterOf s valuesProducer ≡ cl) →
  (valuesSourceMatch :
    sourceAt sources valuesIndex ≡
    operationSource valuesProducer valuesOutputs valuesMember valuesMatch) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (indicesLocation :
    InputSourceLocation l s cl ix prior prefix prefixMatch earlier
      (appendRightMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
        indicesEnv)
      (sourceAt sources indicesIndex)) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
      Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
    (strongOpWithInputs Gather (all∷ indicesIndex (all∷ valuesIndex all[])))
gatherEnvPrefixEvidence {l = l} {s = s} {a = a} cl {indicesEnv} ix prefix prior
  prefixMatch Δ indicesIndex valuesIndex sources entryMatch
  operationSourcesMatch
  valuesProducer valuesOutputs valuesMember valuesMatch valuesBefore
  valuesSame valuesSourceMatch earlier sameCluster indicesLocation =
  let inputs =
        all∷ (appendRightMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
                indicesEnv)
          (all∷ (appendLeftMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
                  (operationOutputInScannedPrefix l (Solution.clusterOf s) cl
                    prior prefix prefixMatch valuesProducer
                    (earlier valuesBefore)
                    (subst (λ outputTypes → arr a ∈ outputTypes) valuesMatch
                      valuesMember)
                    valuesSame))
            all[])
      _ , _ , split =
        splitInputLocations {l = l} {s = s} {cl = cl} prefix prior prefixMatch
          (environmentInput externalEnv indicesEnv)
          (prefixInput valuesProducer valuesOutputs valuesMember valuesMatch
            valuesSame (earlier valuesBefore))
          tt
  in operationInputEvidence _ _ split inputs
       (trans (composeAllInTwoIdentity inputs)
         (sym (routeEnvPrefixInputs {environment = clusterEnvironment l s cl}
           {l = l}
           (Solution.clusterOf s) (Solution.outputOrder s) cl prior prefix prefixMatch
           valuesProducer valuesOutputs valuesMember valuesMatch valuesSame
           (earlier valuesBefore) indicesEnv)))
       entryMatch sources operationSourcesMatch
       (inputSources∷ indicesLocation
         (inputSources∷
           (prefixInputSource valuesProducer valuesOutputs valuesMember
             valuesMatch valuesBefore valuesSame
             (sourceAt sources valuesIndex) valuesSourceMatch)
           inputSources[]))

gatherPrefixEnvEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a : ETy}
  (cl : Fin (Solution.m s)) →
  (ix : Fin n) → (prefix : ctxt) → (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (Δ : ctxt) →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
        Gather , all∷ indicesIndex (all∷ valuesIndex all[]))) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (indicesProducer : Fin n) → (indicesOutputs : List ATy') →
  (indicesMember : arr int ∈ indicesOutputs) →
  (indicesMatch :
    indicesOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l indicesProducer)))) →
  (indicesBefore : FinBefore indicesProducer ix) →
  (indicesSame : Solution.clusterOf s indicesProducer ≡ cl) →
  (indicesSourceMatch :
    sourceAt sources indicesIndex ≡
    operationSource indicesProducer indicesOutputs indicesMember
      indicesMatch) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  {valuesEnv : arr a ∈ clusterEnvironment l s cl} →
  (valuesLocation :
    InputSourceLocation l s cl ix prior prefix prefixMatch earlier
      (appendRightMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
        valuesEnv)
      (sourceAt sources valuesIndex)) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
      Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
    (strongOpWithInputs Gather (all∷ indicesIndex (all∷ valuesIndex all[])))
gatherPrefixEnvEvidence {l = l} {s = s} {a = a} cl ix prefix prior prefixMatch
  Δ indicesIndex valuesIndex sources entryMatch operationSourcesMatch
  indicesProducer indicesOutputs indicesMember indicesMatch indicesBefore
  indicesSame indicesSourceMatch earlier sameCluster
  {valuesEnv} valuesLocation =
  let inputs =
        all∷ (appendLeftMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
                (operationOutputInScannedPrefix l (Solution.clusterOf s) cl
                  prior prefix prefixMatch indicesProducer
                  (earlier indicesBefore)
                  (subst (λ outputTypes → arr int ∈ outputTypes) indicesMatch
                    indicesMember)
                  indicesSame))
          (all∷ (appendRightMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
                  valuesEnv)
            all[])
      _ , _ , split =
        splitInputLocations {l = l} {s = s} {cl = cl} prefix prior prefixMatch
          (prefixInput indicesProducer indicesOutputs indicesMember indicesMatch
            indicesSame (earlier indicesBefore))
          (environmentInput externalEnv valuesEnv)
          tt
  in operationInputEvidence _ _ split inputs
       (trans (composeAllInTwoIdentity inputs)
         (sym (routePrefixEnvInputs {environment = clusterEnvironment l s cl}
           {l = l}
           (Solution.clusterOf s) (Solution.outputOrder s) cl prior prefix prefixMatch
           indicesProducer indicesOutputs indicesMember indicesMatch indicesSame
           (earlier indicesBefore) valuesEnv)))
       entryMatch sources operationSourcesMatch
       (inputSources∷
         (prefixInputSource indicesProducer indicesOutputs indicesMember
           indicesMatch indicesBefore indicesSame
           (sourceAt sources indicesIndex) indicesSourceMatch)
         (inputSources∷ valuesLocation inputSources[]))

gatherPrefixPrefixEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a : ETy}
  (cl : Fin (Solution.m s)) →
  (ix : Fin n) → (prefix : ctxt) → (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (Δ : ctxt) →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
        Gather , all∷ indicesIndex (all∷ valuesIndex all[]))) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (indicesProducer : Fin n) → (indicesOutputs : List ATy') →
  (indicesMember : arr int ∈ indicesOutputs) →
  (indicesMatch :
    indicesOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l indicesProducer)))) →
  (indicesBefore : FinBefore indicesProducer ix) →
  (indicesSame : Solution.clusterOf s indicesProducer ≡ cl) →
  (indicesSourceMatch :
    sourceAt sources indicesIndex ≡
    operationSource indicesProducer indicesOutputs indicesMember
      indicesMatch) →
  (valuesProducer : Fin n) → (valuesOutputs : List ATy') →
  (valuesMember : arr a ∈ valuesOutputs) →
  (valuesMatch :
    valuesOutputs ≡ AOut (proj₁ (proj₂ (lookupOp l valuesProducer)))) →
  (valuesBefore : FinBefore valuesProducer ix) →
  (valuesSame : Solution.clusterOf s valuesProducer ≡ cl) →
  (valuesSourceMatch :
    sourceAt sources valuesIndex ≡
    operationSource valuesProducer valuesOutputs valuesMember valuesMatch) →
  (different : indicesProducer ≢ valuesProducer) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
      Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
    (strongOpWithInputs Gather (all∷ indicesIndex (all∷ valuesIndex all[])))
gatherPrefixPrefixEvidence {l = l} {s = s} {a = a} cl ix prefix prior prefixMatch
  Δ indicesIndex valuesIndex sources entryMatch operationSourcesMatch
  indicesProducer indicesOutputs indicesMember indicesMatch indicesBefore
  indicesSame indicesSourceMatch
  valuesProducer valuesOutputs valuesMember valuesMatch valuesBefore
  valuesSame valuesSourceMatch different earlier sameCluster =
  let route =
        routeOperationOutputs {environment = clusterEnvironment l s cl}
          (Solution.clusterOf s) (Solution.outputOrder s) cl
          indicesProducer indicesOutputs indicesMember indicesMatch indicesSame
          valuesProducer valuesOutputs valuesMember valuesMatch valuesSame
          different prior
          (earlier indicesBefore) (earlier valuesBefore)
      inputs =
        all∷ (appendLeftMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
                (operationOutputInScannedPrefix l (Solution.clusterOf s) cl
                  prior prefix prefixMatch indicesProducer
                  (earlier indicesBefore)
                  (subst (λ outputTypes → arr int ∈ outputTypes) indicesMatch
                    indicesMember)
                  indicesSame))
          (all∷ (appendLeftMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
                  (operationOutputInScannedPrefix l (Solution.clusterOf s) cl
                    prior prefix prefixMatch valuesProducer
                    (earlier valuesBefore)
                    (subst (λ outputTypes → arr a ∈ outputTypes) valuesMatch
                      valuesMember)
                    valuesSame))
            all[])
  in operationInputEvidence ε (proj₁ route)
       (record
         { routing =
             transportMergePlan
               (trans (sym (clusterOutputFoldInOrder l (Solution.clusterOf s) cl
                 prior))
                 prefixMatch)
               (proj₂ (proj₂ route))
         ; reorder = proj₁ (proj₂ route)
         })
       inputs
       (trans (composeAllInTwoIdentity inputs)
         (sym (routePrefixPrefixInputs
           {environment = clusterEnvironment l s cl}
           (Solution.clusterOf s) (Solution.outputOrder s) cl prior prefix prefixMatch
           indicesProducer indicesOutputs indicesMember indicesMatch indicesSame
           valuesProducer valuesOutputs valuesMember valuesMatch valuesSame
           different (earlier indicesBefore) (earlier valuesBefore)
           route refl)))
       entryMatch sources operationSourcesMatch
       (inputSources∷
         (prefixInputSource indicesProducer indicesOutputs indicesMember
           indicesMatch indicesBefore indicesSame
           (sourceAt sources indicesIndex) indicesSourceMatch)
         (inputSources∷
           (prefixInputSource valuesProducer valuesOutputs valuesMember
             valuesMatch valuesBefore valuesSame
             (sourceAt sources valuesIndex) valuesSourceMatch)
           inputSources[]))

valuesEdgeFromTail :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {a : ETy} →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) → (ix : Fin n) →
  (producer : Fin n) → (outputs : List ATy') →
  (member : arr a ∈ outputs) →
  (match : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (valuesSourceMatch :
    sourceAt sources valuesIndex ≡
    operationSource producer outputs member match) →
  {G : Data.List.List (Fin n × Fin n)} →
  (tailMatch :
    strongInputDependencies
      (all∷ (step _ ◅ done refl ◅ ε) all[])
      (all∷ indicesIndex (all∷ valuesIndex all[])) sources ix ≡ G) →
  OperationEdgeInList (producer , ix) G
valuesEdgeFromTail indicesIndex valuesIndex sources ix producer outputs member
  match valuesSourceMatch tailMatch
  with sourceAt sources valuesIndex in valuesEq
valuesEdgeFromTail indicesIndex valuesIndex sources ix producer outputs member
  match valuesSourceMatch tailMatch
  | operationSource producer' outputs' member' match'
  with valuesSourceMatch
... | refl =
  subst (OperationEdgeInList (producer , ix)) tailMatch
    (operationEdgeHere refl)
valuesEdgeFromTail indicesIndex valuesIndex sources ix producer outputs member
  match valuesSourceMatch tailMatch
  | externalSource valuesExternal
  with valuesSourceMatch
... | ()

gatherInputEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (Δ : ctxt) →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
        Gather , all∷ indicesIndex (all∷ valuesIndex all[]))) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (edgeListMatch :
    operationInputEdges ix
      (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
        Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
      sources ≡
    DataflowGraph.operationFusibleEdges (dataflowGraph l) ix) →
  SourcesBefore ix sources →
  operationTraversal s ix Gather
    (all∷ indicesIndex (all∷ valuesIndex all[])) sources →
  FusibleOrder s
    (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
      Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
    (strongOpWithInputs Gather
      (all∷ indicesIndex (all∷ valuesIndex all[])))
gatherInputEvidence {l = l} {s = s} {a = a}
  cl ix prefix Δ indicesIndex valuesIndex
  sources entryMatch operationSourcesMatch
  edgeListMatch sourcesBefore
  (indicesTraversal , (valuesTraversal , ordersDistinct)) fusibleOrder
  prior prefixMatch earlier sameCluster
  with sourceAt sources indicesIndex in indicesSourceMatch
   | sourceBeforeAt sources sourcesBefore indicesIndex
   | sourceAt sources valuesIndex in valuesSourceMatch
   | sourceBeforeAt sources sourcesBefore valuesIndex
... | externalSource indicesExternal | externalBefore
    | externalSource valuesExternal | externalBefore =
  gatherExternalEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    indicesExternal valuesExternal indicesSourceMatch valuesSourceMatch
    earlier sameCluster
... | externalSource indicesExternal | externalBefore
    | operationSource valuesProducer valuesOutputs valuesMember valuesMatch
    | operationBefore .valuesMember .valuesMatch valuesBefore
  with Solution.clusterOf s valuesProducer Data.Fin.≟ cl
... | yes valuesSame =
  gatherEnvPrefixEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    valuesProducer valuesOutputs valuesMember valuesMatch valuesBefore
    valuesSame valuesSourceMatch earlier sameCluster
    (externalInput indicesExternal (sourceAt sources indicesIndex)
      indicesSourceMatch)
... | no valuesDifferent =
  gatherEnvEnvEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    earlier sameCluster
    (externalInput indicesExternal (sourceAt sources indicesIndex)
      indicesSourceMatch)
    (priorClusterInputSource valuesProducer valuesOutputs valuesMember
      valuesMatch
      (priorOperandClusterMember ix valuesProducer
        (valuesEdgeFromTail indicesIndex valuesIndex sources ix
          valuesProducer valuesOutputs valuesMember valuesMatch
          valuesSourceMatch edgeListMatch)
        fusibleOrder sameCluster valuesDifferent)
      sameCluster (sourceAt sources valuesIndex) valuesSourceMatch)
gatherInputEvidence {l = l} {s = s} {a = a}
  cl ix prefix Δ indicesIndex valuesIndex
  sources entryMatch operationSourcesMatch
  edgeListMatch sourcesBefore
  (indicesTraversal , (valuesTraversal , ordersDistinct)) fusibleOrder
  prior prefixMatch earlier sameCluster
  | operationSource indicesProducer indicesOutputs indicesMember indicesMatch
    | operationBefore .indicesMember .indicesMatch indicesBefore
    | externalSource valuesExternal | externalBefore
  with Solution.clusterOf s indicesProducer Data.Fin.≟ cl
... | yes indicesSame =
  gatherPrefixEnvEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    indicesProducer indicesOutputs indicesMember indicesMatch indicesBefore
    indicesSame indicesSourceMatch earlier sameCluster
    (externalInput valuesExternal (sourceAt sources valuesIndex)
      valuesSourceMatch)
... | no indicesDifferent =
  gatherEnvEnvEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    earlier sameCluster
    (priorClusterInputSource indicesProducer indicesOutputs indicesMember
      indicesMatch
      (priorOperandClusterMember ix indicesProducer
        (subst (OperationEdgeInList (indicesProducer , ix)) edgeListMatch
          (operationEdgeHere refl))
        fusibleOrder sameCluster indicesDifferent)
      sameCluster (sourceAt sources indicesIndex) indicesSourceMatch)
    (externalInput valuesExternal (sourceAt sources valuesIndex)
      valuesSourceMatch)
gatherInputEvidence {l = l} {s = s} {a = a}
  cl ix prefix Δ indicesIndex valuesIndex
  sources entryMatch operationSourcesMatch
  edgeListMatch sourcesBefore
  (indicesTraversal , (valuesTraversal , ordersDistinct)) fusibleOrder
  prior prefixMatch earlier sameCluster
  | operationSource indicesProducer indicesOutputs indicesMember indicesMatch
    | operationBefore .indicesMember .indicesMatch indicesBefore
    | operationSource valuesProducer valuesOutputs valuesMember valuesMatch
    | operationBefore .valuesMember .valuesMatch valuesBefore
  with Solution.clusterOf s indicesProducer Data.Fin.≟ cl
... | yes indicesSame
  with Solution.clusterOf s valuesProducer Data.Fin.≟ cl
... | yes valuesSame =
  gatherPrefixPrefixEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    indicesProducer indicesOutputs indicesMember indicesMatch indicesBefore
    indicesSame indicesSourceMatch
    valuesProducer valuesOutputs valuesMember valuesMatch valuesBefore
    valuesSame valuesSourceMatch
    (prefixOperandsDistinct {l = l} {s = s} cl ix
      indicesProducer indicesOutputs indicesMember indicesMatch
      indicesTraversal indicesSame sameCluster
      valuesProducer valuesOutputs valuesMember valuesMatch
      valuesTraversal valuesSame ordersDistinct)
    earlier sameCluster
... | no valuesDifferent =
  gatherPrefixEnvEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    indicesProducer indicesOutputs indicesMember indicesMatch indicesBefore
    indicesSame indicesSourceMatch earlier sameCluster
    (priorClusterInputSource valuesProducer valuesOutputs valuesMember
      valuesMatch
      (priorOperandClusterMember ix valuesProducer
        (subst (OperationEdgeInList (valuesProducer , ix)) edgeListMatch
          (operationEdgeThere
            (valuesEdgeFromTail indicesIndex valuesIndex sources ix
              valuesProducer valuesOutputs valuesMember valuesMatch
              valuesSourceMatch refl)))
        fusibleOrder sameCluster valuesDifferent)
      sameCluster (sourceAt sources valuesIndex) valuesSourceMatch)
gatherInputEvidence {l = l} {s = s} {a = a}
  cl ix prefix Δ indicesIndex valuesIndex
  sources entryMatch operationSourcesMatch
  edgeListMatch sourcesBefore
  (indicesTraversal , (valuesTraversal , ordersDistinct)) fusibleOrder
  prior prefixMatch earlier sameCluster
  | operationSource indicesProducer indicesOutputs indicesMember indicesMatch
    | operationBefore .indicesMember .indicesMatch indicesBefore
    | operationSource valuesProducer valuesOutputs valuesMember valuesMatch
    | operationBefore .valuesMember .valuesMatch valuesBefore
    | no indicesDifferent
  with Solution.clusterOf s valuesProducer Data.Fin.≟ cl
... | yes valuesSame =
  gatherEnvPrefixEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    valuesProducer valuesOutputs valuesMember valuesMatch valuesBefore
    valuesSame valuesSourceMatch earlier sameCluster
    (priorClusterInputSource indicesProducer indicesOutputs indicesMember
      indicesMatch
      (priorOperandClusterMember ix indicesProducer
        (subst (OperationEdgeInList (indicesProducer , ix)) edgeListMatch
          (operationEdgeHere refl))
        fusibleOrder sameCluster indicesDifferent)
      sameCluster (sourceAt sources indicesIndex) indicesSourceMatch)
... | no valuesDifferent =
  gatherEnvEnvEvidence cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    sources entryMatch operationSourcesMatch
    earlier sameCluster
    (priorClusterInputSource indicesProducer indicesOutputs indicesMember
      indicesMatch
      (priorOperandClusterMember ix indicesProducer
        (subst (OperationEdgeInList (indicesProducer , ix)) edgeListMatch
          (operationEdgeHere refl))
        fusibleOrder sameCluster indicesDifferent)
      sameCluster (sourceAt sources indicesIndex) indicesSourceMatch)
    (priorClusterInputSource valuesProducer valuesOutputs valuesMember
      valuesMatch
      (priorOperandClusterMember ix valuesProducer
        (subst (OperationEdgeInList (valuesProducer , ix)) edgeListMatch
          (operationEdgeThere
            (valuesEdgeFromTail indicesIndex valuesIndex sources ix
              valuesProducer valuesOutputs valuesMember valuesMatch
              valuesSourceMatch refl)))
        fusibleOrder sameCluster valuesDifferent)
      sameCluster (sourceAt sources valuesIndex) valuesSourceMatch)

deriveOperationInputEvidenceAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (entry :
    Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  lookupOpWithInputs l ix ≡ entry →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster entry
    (strongOpWithInputs
      (proj₁ (proj₂ (proj₂ entry)))
      (proj₂ (proj₂ (proj₂ entry))))
deriveOperationInputEvidenceAt l s valid cl ix prefix
  prior prefixMatch earlier sameCluster
  (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) , Gather ,
    all∷ indicesIndex (all∷ valuesIndex all[]))
  lookupMatch =
  let
    sources =
      subst (λ context → Sources l context)
        (cong proj₁ lookupMatch)
        (DataflowGraph.operationContexts (dataflowGraph l) ix)
  in
  gatherInputEvidence cl ix prefix Δ indicesIndex valuesIndex sources
    lookupMatch refl
    (operationInputEdgesTransport {ix = ix} lookupMatch
      (DataflowGraph.operationContexts (dataflowGraph l) ix))
    (sourcesBeforeTransport (cong proj₁ lookupMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)
      (DataflowGraph.operationContextSourcesBefore (dataflowGraph l) ix))
    (operationTraversalAtTransport lookupMatch
      (constraintOperationTraversals valid ix))
    (constraintFusibleOrders valid ix)
    prior prefixMatch earlier sameCluster
deriveOperationInputEvidenceAt l s valid cl ix prefix
  prior prefixMatch earlier sameCluster
  (_ , ret outputs , Generate size function , all[]) lookupMatch =
  operationInputEvidence ε ε
    (record
      { routing = passOutputs {outputs = prefix}
      ; reorder = perm-empty
      })
    all[]
    (sym
      (cong (unpermuteAllIn perm-empty)
        (passOutputsNoInputs {outputs = prefix})))
    lookupMatch
    (subst (λ context → Sources l context)
      (cong proj₁ lookupMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix))
    refl inputSources[]
deriveOperationInputEvidenceAt l s valid cl ix prefix
  prior prefixMatch earlier sameCluster
  (Δ , ((arr a ◅ ε) ≡> outputs) , Map function ,
    all∷ inputIndex all[]) lookupMatch =
  mapInputEvidence cl ix prefix
    Δ function inputIndex
    (subst (λ context → Sources l context)
      (cong proj₁ lookupMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix))
    lookupMatch refl
    (mapEdgeListMatch ix Δ function inputIndex lookupMatch)
    (sourcesBeforeTransport (cong proj₁ lookupMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)
      (DataflowGraph.operationContextSourcesBefore (dataflowGraph l) ix))
    (constraintFusibleOrders valid)
    prior prefixMatch earlier sameCluster

deriveOperationInputEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  OperationInputEvidence l s cl ix prefix
    prior prefixMatch earlier sameCluster
    (lookupOpWithInputs l ix)
    (proj₂ (proj₂ (lookupStrongOpWithInputs l ix)))
deriveOperationInputEvidence l s valid cl ix prefix
  prior prefixMatch earlier sameCluster =
  deriveOperationInputEvidenceAt l s valid cl ix prefix
    prior prefixMatch earlier sameCluster (lookupOpWithInputs l ix) refl

deriveClusterEvidenceScanFrom :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (cl : Fin (Solution.m s)) →
  (ix : Fin n) → (indices : Data.List.List (Fin n)) →
  ConsecutiveFinList (ix Data.List.∷ indices) →
  (prior : Data.List.List (Fin n)) → (prefix : ctxt) →
  clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix →
  (∀ {producer} → FinBefore producer ix → FinInList producer prior) →
  ClusterEvidence l s cl prior
    (ix Data.List.∷ indices) prefix
    (clusterOutputFold l (Solution.clusterOf s) cl
      (ix Data.List.∷ indices) prefix)
deriveClusterEvidenceScanFrom l s valid cl ix Data.List.[] consecutiveOne
  prior prefix prefixMatch earlier
  with Solution.clusterOf s ix Data.Fin.≟ cl
... | yes refl =
  let evidence =
        deriveOperationInputEvidence l s valid cl ix prefix prior
          prefixMatch earlier refl
  in
  clusterAdd refl evidence clusterDone
... | no differentCluster = clusterSkip differentCluster clusterDone
deriveClusterEvidenceScanFrom l s valid cl ix
  (next Data.List.∷ indices) (consecutiveCons adjacent rest)
  prior prefix prefixMatch earlier
  with Solution.clusterOf s ix Data.Fin.≟ cl
... | yes refl =
  let evidence =
        deriveOperationInputEvidence l s valid cl ix prefix prior
          prefixMatch earlier refl
  in
  clusterAdd refl evidence
    (deriveClusterEvidenceScanFrom l s valid cl next indices rest
      (prior Data.List.++ Data.List.[ ix ])
      (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix))))
      (trans
        (clusterOutputFoldAppend l (Solution.clusterOf s) cl
          prior Data.List.[ ix ] ε)
        (trans
          (cong
            (clusterOutputFold l (Solution.clusterOf s) cl
              Data.List.[ ix ])
            prefixMatch)
          (clusterOutputFoldSingletonAdd l (Solution.clusterOf s)
            cl ix prefix refl)))
      (advanceFinBefore adjacent earlier))
... | no differentCluster =
  clusterSkip differentCluster
    (deriveClusterEvidenceScanFrom l s valid cl next indices rest
      (prior Data.List.++ Data.List.[ ix ]) prefix
      (trans
        (clusterOutputFoldAppend l (Solution.clusterOf s) cl
          prior Data.List.[ ix ] ε)
        (trans
          (cong
            (clusterOutputFold l (Solution.clusterOf s) cl
              Data.List.[ ix ])
            prefixMatch)
          (clusterOutputFoldSingletonSkip l (Solution.clusterOf s)
            cl ix prefix differentCluster)))
      (advanceFinBefore adjacent earlier))

deriveClusterEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (cl : Fin (Solution.m s)) →
  ClusterEvidence l s cl Data.List.[]
    (allFin n) ε (outputsForCluster l (Solution.clusterOf s) cl)
deriveClusterEvidence {n = Data.Nat.zero} l s valid cl = clusterDone
deriveClusterEvidence {n = Data.Nat.suc Data.Nat.zero} l s valid cl =
  subst
    (λ indices →
      ClusterEvidence l s cl Data.List.[]
        indices ε (clusterOutputFold l (Solution.clusterOf s) cl indices ε))
    (sym (allFinSuccessor Data.Nat.zero))
    (deriveClusterEvidenceScanFrom l s valid cl zero Data.List.[]
      consecutiveOne Data.List.[] ε refl (λ { () }))
deriveClusterEvidence {n = Data.Nat.suc (Data.Nat.suc n)} l s valid cl =
  subst
    (λ indices →
      ClusterEvidence l s cl Data.List.[]
        indices ε (clusterOutputFold l (Solution.clusterOf s) cl indices ε))
    (sym (allFinSuccessor (Data.Nat.suc n)))
    (deriveClusterEvidenceScanFrom l s valid cl zero
      (Data.List.map suc (allFin (Data.Nat.suc n)))
      (consecutiveCons nextZero
        (consecutiveMapSuc (allFinConsecutive (Data.Nat.suc n))))
      Data.List.[] ε refl (λ { () }))

-- Assemble the separately derived schedule, selection, and per-operation
-- evidence into the data consumed by the AST builder.
deriveBuildSolution :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  Constraint l s → BuildSolution l s
deriveBuildSolution l s valid = record
  { constraint = valid
  ; schedule = deriveClusterSchedule l s
  ; scheduleMatch = refl
  ; resultSelection = deriveResultSelection l s valid
  ; resultSelectionMatch = refl
  ; operationEnvironment = deriveOperationEnvironment l s valid
  ; operationEnvironmentMatch = λ ix → refl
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
  {prior : Data.List.List (Fin n)} →
  {prefix final : ctxt} →
  ClusterEvidence l s cl prior
    indices prefix final →
  BuiltCluster (clusterEnvironment l s cl) prefix →
  BuiltCluster (clusterEnvironment l s cl) final
buildClusterScan l s plan cl clusterDone built = built
buildClusterScan l s plan cl (clusterSkip _ rest) built =
  buildClusterScan l s plan cl rest built
buildClusterScan l s plan cl
  (clusterAdd {ix = ix} sameCluster evidence rest) noCluster =
  buildClusterScan l s plan cl rest
    (hasCluster
      (sop (weakenedOpAtCluster l s plan cl ix sameCluster))
      (unpermuteAllIn
        (SplitAllIn.reorder
          (OperationInputEvidence.inputSplit evidence))
        (mergePlanInputs
          (SplitAllIn.routing
            (OperationInputEvidence.inputSplit evidence)))))
buildClusterScan l s plan cl
  (clusterAdd {ix = ix} sameCluster evidence rest)
  (hasCluster built inputs) =
  buildClusterScan l s plan cl rest
    (hasCluster
      (consCluster built
        (weakenedOpAtCluster l s plan cl ix sameCluster)
        (OperationInputEvidence.inputSplit evidence))
      (appendAllIn inputs
        (mergePlanEnvironmentInputs
          (SplitAllIn.routing
            (OperationInputEvidence.inputSplit evidence)))))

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
