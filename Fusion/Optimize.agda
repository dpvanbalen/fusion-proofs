module Fusion.Optimize where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥-elim)
open import Data.Fin using
  (Fin; inject₁; lower₁; zero; suc; toℕ; _≟_; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties
  using (inject₁-lower₁; toℕ-inject₁; toℕ-lower₁; toℕ<n)
open import Data.List using (allFin)
open import Data.List.Properties using (map-tabulate)
open import Data.Nat using (ℕ; _≤_; _<_; z≤n; s≤s; z<s; s<s)
import Data.Nat.Properties as NatP
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List; _∷_)
open import Data.Star.Pointer using (done; step)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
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
  AllIn Γ xs → AllIn Γ ys → AllIn Γ (xs ◃◃ ys)
appendAllIn all[] ys = ys
appendAllIn (all∷ ix xs) ys = all∷ ix (appendAllIn xs ys)

contextAppendAssoc :
  (xs ys zs : ctxt) →
  (xs ◃◃ ys) ◃◃ zs ≡ xs ◃◃ (ys ◃◃ zs)
contextAppendAssoc ε ys zs = refl
contextAppendAssoc (x ◅ xs) ys zs =
  cong (x ◅_) (contextAppendAssoc xs ys zs)

contextAppendRightIdentity :
  (xs : ctxt) → xs ◃◃ ε ≡ xs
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
  a ∈ prefix →
  MergePlan Γ prefix ε (a ◅ ε)
routePrefixInput {prefix = x ◅ prefix} (done refl ◅ _) =
  useOutput (passOutputs {outputs = prefix})
routePrefixInput {prefix = x ◅ prefix} (step _ ◅ member) =
  passOutput (routePrefixInput {prefix = prefix} member)

appendMergePlan :
  {Γ : ctxt}
  {leftOutputs rightOutputs leftEnvironment rightEnvironment : ctxt}
  {leftInputs rightInputs : List ATy'} →
  MergePlan Γ leftOutputs leftEnvironment leftInputs →
  MergePlan Γ rightOutputs rightEnvironment rightInputs →
  MergePlan Γ (leftOutputs ◃◃ rightOutputs)
    (leftEnvironment ◃◃ rightEnvironment)
    (leftInputs ◃◃ rightInputs)
appendMergePlan plan[] right = right
appendMergePlan (passOutput plan) right =
  passOutput (appendMergePlan plan right)
appendMergePlan (useOutput plan) right =
  useOutput (appendMergePlan plan right)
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
  MergePlan Γ outputs (leftEnvironment ◃◃ environmentInputs)
    (leftInputs ◃◃ environmentInputs)
addEnvironmentInputs plan[] inputs = routeEnvironmentInputs inputs
addEnvironmentInputs (passOutput plan) inputs =
  passOutput (addEnvironmentInputs plan inputs)
addEnvironmentInputs (useOutput plan) inputs =
  useOutput (addEnvironmentInputs plan inputs)
addEnvironmentInputs (useEnvironment member plan) inputs =
  useEnvironment member (addEnvironmentInputs plan inputs)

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
    (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
... | no _ = clusterOutputFoldAppend l f c left right prefix

clusterOutputsInOrder :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  Data.List.List (Fin n) → ctxt
clusterOutputsInOrder l f c Data.List.[] = ε
clusterOutputsInOrder l f c (ix Data.List.∷ indices)
  with f ix Data.Fin.≟ c
... | yes refl =
  AOut (proj₁ (proj₂ (lookupOp l ix))) ◃◃
  clusterOutputsInOrder l f c indices
... | no _ = clusterOutputsInOrder l f c indices

clusterOutputFoldShift :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (indices : Data.List.List (Fin n)) → (prefix : ctxt) →
  clusterOutputFold l f c indices prefix ≡
  prefix ◃◃ clusterOutputFold l f c indices ε
clusterOutputFoldShift l f c Data.List.[] prefix =
  sym (contextAppendRightIdentity prefix)
clusterOutputFoldShift l f c (ix Data.List.∷ indices) prefix
  with f ix Data.Fin.≟ c
... | yes refl =
  trans
    (clusterOutputFoldShift l f c indices
      (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix)))))
    (trans
      (contextAppendAssoc prefix
        (AOut (proj₁ (proj₂ (lookupOp l ix))))
        (clusterOutputFold l f c indices ε))
      (cong (prefix ◃◃_)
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
    (cong (AOut (proj₁ (proj₂ (lookupOp l ix))) ◃◃_)
      (clusterOutputFoldInOrder l f c indices))
... | no _ = clusterOutputFoldInOrder l f c indices

routeOperationOutput :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} {a : ATy'} →
  (f : Fin n → Fin m) → (cl : Fin m) →
  (producer : Fin n) → (outputs : List ATy') →
  a ∈ outputs →
  outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer))) →
  f producer ≡ cl →
  (indices : Data.List.List (Fin n)) →
  FinInList producer indices →
  MergePlan environment (clusterOutputsInOrder l f cl indices) ε (a ◅ ε)
routeOperationOutput f cl producer outputs member outputsMatch sameCluster
  Data.List.[] ()
routeOperationOutput {l = l} f cl producer outputs member outputsMatch sameCluster
  (head Data.List.∷ indices) (finHere refl)
  with f head Data.Fin.≟ cl
... | yes refl =
  appendMergePlan
    (routePrefixInput
      (subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member))
    (passOutputs {outputs = clusterOutputsInOrder l f cl indices})
... | no different = ⊥-elim (different sameCluster)
routeOperationOutput {l = l} f cl producer outputs member outputsMatch sameCluster
  (head Data.List.∷ indices) (finThere occurrence)
  with f head Data.Fin.≟ cl
... | yes refl =
  appendMergePlan
    (passOutputs {outputs = AOut (proj₁ (proj₂ (lookupOp l head)))})
    (routeOperationOutput f cl producer outputs member outputsMatch sameCluster
      indices occurrence)
... | no _ =
  routeOperationOutput f cl producer outputs member outputsMatch sameCluster
    indices occurrence

routeOperationOutputs :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ} {l : L Γ τ n}
  {a b : ATy'} →
  (f : Fin n → Fin m) → (cl : Fin m) →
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
routeOperationOutputs f cl firstProducer firstOutputs firstMember firstMatch
  firstSame secondProducer secondOutputs secondMember secondMatch secondSame
  different Data.List.[] () secondOccurrence
routeOperationOutputs {l = l} f cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (head Data.List.∷ indices)
  (finHere refl) (finHere refl) = ⊥-elim (different refl)
routeOperationOutputs {l = l} f cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (head Data.List.∷ indices)
  (finHere refl) (finThere secondOccurrence)
  with f head Data.Fin.≟ cl
... | yes refl =
  _ , perm-keep (perm-keep perm-empty) ,
  appendMergePlan
    (routePrefixInput
      (subst (λ outputTypes → _ ∈ outputTypes) firstMatch firstMember))
    (routeOperationOutput f cl secondProducer secondOutputs secondMember
      secondMatch secondSame indices secondOccurrence)
... | no notSame = ⊥-elim (notSame firstSame)
routeOperationOutputs {l = l} f cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (head Data.List.∷ indices)
  (finThere firstOccurrence) (finHere refl)
  with f head Data.Fin.≟ cl
... | yes refl =
  _ , perm-swap ,
  appendMergePlan
    (routePrefixInput
      (subst (λ outputTypes → _ ∈ outputTypes) secondMatch secondMember))
    (routeOperationOutput f cl firstProducer firstOutputs firstMember
      firstMatch firstSame indices firstOccurrence)
... | no notSame = ⊥-elim (notSame secondSame)
routeOperationOutputs {l = l} f cl firstProducer firstOutputs firstMember
  firstMatch firstSame secondProducer secondOutputs secondMember secondMatch
  secondSame different (head Data.List.∷ indices)
  (finThere firstOccurrence) (finThere secondOccurrence)
  with f head Data.Fin.≟ cl
... | yes refl =
  let routed , reorder , plan =
        routeOperationOutputs f cl firstProducer firstOutputs firstMember
          firstMatch firstSame secondProducer secondOutputs secondMember
          secondMatch secondSame different indices
          firstOccurrence secondOccurrence
  in routed , reorder ,
     appendMergePlan
       (passOutputs {outputs = AOut (proj₁ (proj₂ (lookupOp l head)))})
       plan
... | no _ =
  routeOperationOutputs f cl firstProducer firstOutputs firstMember
    firstMatch firstSame secondProducer secondOutputs secondMember
    secondMatch secondSame different indices
    firstOccurrence secondOccurrence

clusterOutputFoldSingletonAdd :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  (ix : Fin n) → (prefix : ctxt) →
  f ix ≡ c →
  clusterOutputFold l f c Data.List.[ ix ] prefix ≡
  prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix)))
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
  a ∈ Γ → a ∈ (Γ ◃◃ Δ)
appendLeftMember (done refl ◅ _) = done refl ◅ ε
appendLeftMember (step _ ◅ ix) = step _ ◅ appendLeftMember ix

appendRightMember :
  {Γ Δ : ctxt} {a : ATy'} →
  a ∈ Δ → a ∈ (Γ ◃◃ Δ)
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

weakenIxw :
  {Γ : ctxt} {a : ATy'} → (member : a ∈ Γ) →
  weakenIdx (done refl ◅ ε) (ixw member) ≡ member
weakenIxw (done refl ◅ ε) = refl
weakenIxw (step _ ◅ member) =
  cong (λ selected → step _ ◅ selected) (weakenIxw member)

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
      (weakenIdxUnderHead {Γ = prefix ◃◃ Γ} {x = x}
        (appendRightMember {Γ = prefix} member)))

routePrefixInputInputs :
  {Γ prefix : ctxt} {a : ATy'} →
  (member : a ∈ prefix) →
  mergePlanInputs (routePrefixInput {Γ = Γ} member) ≡
  all∷ (appendLeftMember {Δ = Γ} member) all[]
routePrefixInputInputs {Γ = Γ} {prefix = x ◅ prefix} (done refl ◅ _) =
  cong (all∷ (done refl ◅ ε))
    (cong (λ selected → weakenAllIn selected (wno wid))
      (passOutputsNoInputs {Γ = Γ} {outputs = prefix}))
routePrefixInputInputs {Γ = Γ} {prefix = x ◅ prefix}
  (step _ ◅ member) =
  trans
    (cong (λ selected → weakenAllIn selected (wno wid))
      (routePrefixInputInputs {Γ = Γ} {prefix = prefix} member))
    (cong (λ selected → all∷ selected all[])
      (weakenIdxUnderHead {Γ = prefix ◃◃ Γ} {x = x}
        (appendLeftMember {Δ = Γ} member)))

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
      AllIn
        (prefix ◃◃ gamma cl)
        (StrongOpWithInputs.inputContext
          (proj₂ (proj₂ (lookupStrongOpWithInputs l ix))))) →
    composeAllIn inputEnvironment
      (StrongOpWithInputs.inputs
        (proj₂ (proj₂ (lookupStrongOpWithInputs l ix))))
    ≡
    unpermuteAllIn
      (SplitAllIn.reorder split)
      (mergePlanInputs (SplitAllIn.routing split)) →
    ClusterEvidence l clusterOf gamma cl indices
      (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
      final →
    ClusterEvidence l clusterOf gamma cl (ix Data.List.∷ indices) prefix final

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

record OperationInputEvidence
       {Γ : ctxt} {τ : List ATy'} {n : ℕ}
       (l : L Γ τ n) (s : Solution l)
       (cl : Fin (Solution.m s))
       (ix : Fin n) (prefix : ctxt)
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
      AllIn (prefix ◃◃ clusterEnvironment l s cl)
        (StrongOpWithInputs.inputContext strong)
    inputRoutingAgreement :
      composeAllIn inputEnvironment (StrongOpWithInputs.inputs strong)
      ≡
      unpermuteAllIn
        (SplitAllIn.reorder inputSplit)
        (mergePlanInputs (SplitAllIn.routing inputSplit))

mapInputEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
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
  clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix →
  (∀ {producer} → FinBefore producer ix → FinInList producer prior) →
  Solution.clusterOf s ix ≡ cl →
  OperationInputEvidence l s cl ix prefix
    (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
      Map function , all∷ inputIndex all[])
    (strongOpWithInputs (Map function) (all∷ inputIndex all[]))
mapInputEvidence {Γ = Γ} {l = l} {s = s} cl ix prefix Δ function inputIndex
  sources edgeListMatch sourcesBefore fusibleOrders
  prior prefixMatch earlier sameCluster
  with sourceAt sources inputIndex
   | sourceBeforeAt sources sourcesBefore inputIndex
... | externalSource external | externalBefore =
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
... | operationSource producer outputs member outputsMatch
  | operationBefore .member .outputsMatch producerBefore
  with Solution.clusterOf s producer Data.Fin.≟ cl
... | yes refl =
  let
    prefixMember =
      operationSourceInScannedPrefix l (Solution.clusterOf s) cl ix
        prior prefix prefixMatch earlier member outputsMatch
        producerBefore refl
    combinedMember =
      appendLeftMember {Δ = clusterEnvironment l s cl} prefixMember
  in
  operationInputEvidence ε (arr _ ◅ ε)
    (record
      { routing = routePrefixInput prefixMember
      ; reorder = perm-keep perm-empty
      })
    (all∷ combinedMember all[])
    (sym
      (cong (unpermuteAllIn (perm-keep perm-empty))
        (routePrefixInputInputs {Γ = clusterEnvironment l s cl}
          prefixMember)))
... | no different =
  let
    sourceMember =
      subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member
    canonicalEdgeMember =
      subst (OperationEdgeInList (producer , ix))
        edgeListMatch (operationEdgeHere refl)
    order =
      fusibleOrderEdge s producer ix
        (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)
        canonicalEdgeMember (fusibleOrders ix)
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
  in environmentInput gammaMember

InputLocationsCompatible :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {cl : Fin (Solution.m s)}
  {prior : Data.List.List (Fin n)} {a b : ATy'} →
  InputLocation l s cl prior a →
  InputLocation l s cl prior b → Set
InputLocationsCompatible (environmentInput _) _ = ⊤
InputLocationsCompatible (prefixInput _ _ _ _ _ _)
  (environmentInput _) = ⊤
InputLocationsCompatible
  (prefixInput firstProducer _ _ _ _ _)
  (prefixInput secondProducer _ _ _ _ _) =
  firstProducer ≢ secondProducer

compatibleWithEnvironment :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {cl : Fin (Solution.m s)}
  {prior : Data.List.List (Fin n)} {a b : ATy'} →
  (first : InputLocation l s cl prior a) →
  (member : b ∈ clusterEnvironment l s cl) →
  InputLocationsCompatible first (environmentInput member)
compatibleWithEnvironment (environmentInput _) _ = tt
compatibleWithEnvironment (prefixInput _ _ _ _ _ _) _ = tt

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
  (environmentInput first) (environmentInput second) compatible =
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
  (environmentInput second) compatible =
  _ , _ , record
    { routing =
        transportMergePlan
          (trans
            (sym
              (clusterOutputFoldInOrder l (Solution.clusterOf s) cl prior))
            prefixMatch)
          (addEnvironmentInputs
            (routeOperationOutput (Solution.clusterOf s) cl producer outputs
              member outputsMatch sameCluster prior occurrence)
            (all∷ second all[]))
    ; reorder = perm-keep (perm-keep perm-empty)
    }
splitInputLocations {l = l} {s = s} {cl = cl}
  prefix prior prefixMatch
  (environmentInput first)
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
            (routeOperationOutput (Solution.clusterOf s) cl producer outputs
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
        routeOperationOutputs (Solution.clusterOf s) cl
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

gatherInputEvidenceFromLocations :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prior : Data.List.List (Fin n)) →
  clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix →
  (Δ : ctxt) →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (indices : InputLocation l s cl prior (arr int)) →
  (values : InputLocation l s cl prior (arr a)) →
  InputLocationsCompatible indices values →
  OperationInputEvidence l s cl ix prefix
    (Δ ,
      ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
      Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
    (strongOpWithInputs Gather
      (all∷ indicesIndex (all∷ valuesIndex all[])))
gatherInputEvidenceFromLocations cl ix prefix prior prefixMatch
  Δ indicesIndex valuesIndex indices values compatible =
  let _ , _ , split =
        splitInputLocations prefix prior prefixMatch indices values compatible
      routedInputs =
        unpermuteAllIn (SplitAllIn.reorder split)
          (mergePlanInputs (SplitAllIn.routing split))
  in operationInputEvidence _ _ split routedInputs
       (composeAllInTwoIdentity routedInputs)

gatherInputEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (Δ : ctxt) →
  (indicesIndex : arr int ∈ Δ) → (valuesIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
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
  clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix →
  (∀ {producer} → FinBefore producer ix → FinInList producer prior) →
  Solution.clusterOf s ix ≡ cl →
  OperationInputEvidence l s cl ix prefix
    (Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) ,
      Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
    (strongOpWithInputs Gather
      (all∷ indicesIndex (all∷ valuesIndex all[])))
gatherInputEvidence {l = l} {s = s} {a = a}
  cl ix prefix Δ indicesIndex valuesIndex
  sources edgeListMatch sourcesBefore
  (indicesTraversal , (valuesTraversal , ordersDistinct)) fusibleOrder
  prior prefixMatch earlier sameCluster
  with sourceAt sources indicesIndex in indicesSourceMatch
   | sourceBeforeAt sources sourcesBefore indicesIndex
   | sourceAt sources valuesIndex in valuesSourceMatch
   | sourceBeforeAt sources sourcesBefore valuesIndex
... | externalSource indicesExternal | externalBefore
    | externalSource valuesExternal | externalBefore =
  gatherInputEvidenceFromLocations cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    (environmentInput
      (appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
        indicesExternal))
    (environmentInput
      (appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
        valuesExternal))
    tt
... | externalSource indicesExternal | externalBefore
    | operationSource valuesProducer valuesOutputs valuesMember valuesMatch
    | operationBefore .valuesMember .valuesMatch valuesBefore
  rewrite indicesSourceMatch
  rewrite valuesSourceMatch =
  gatherInputEvidenceFromLocations cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    (environmentInput
      (appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
        indicesExternal))
    (operationInputLocation s cl ix prior
      valuesProducer valuesOutputs valuesMember valuesMatch valuesBefore
      earlier sameCluster
      (subst (OperationEdgeInList (valuesProducer , ix)) edgeListMatch
        (operationEdgeHere refl))
      fusibleOrder)
    tt
... | operationSource indicesProducer indicesOutputs indicesMember indicesMatch
    | operationBefore .indicesMember .indicesMatch indicesBefore
    | externalSource valuesExternal | externalBefore
  rewrite indicesSourceMatch
  rewrite valuesSourceMatch =
  gatherInputEvidenceFromLocations cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    (operationInputLocation s cl ix prior
      indicesProducer indicesOutputs indicesMember indicesMatch indicesBefore
      earlier sameCluster
      (subst (OperationEdgeInList (indicesProducer , ix)) edgeListMatch
        (operationEdgeHere refl))
      fusibleOrder)
    (environmentInput
      (appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
        valuesExternal))
    (compatibleWithEnvironment
      (operationInputLocation s cl ix prior
        indicesProducer indicesOutputs indicesMember indicesMatch indicesBefore
        earlier sameCluster
        (subst (OperationEdgeInList (indicesProducer , ix)) edgeListMatch
          (operationEdgeHere refl))
        fusibleOrder)
      (appendRightMember
        {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
        valuesExternal))
... | operationSource indicesProducer indicesOutputs indicesMember indicesMatch
    | operationBefore .indicesMember .indicesMatch indicesBefore
    | operationSource valuesProducer valuesOutputs valuesMember valuesMatch
    | operationBefore .valuesMember .valuesMatch valuesBefore
  rewrite indicesSourceMatch
  rewrite valuesSourceMatch =
  gatherInputEvidenceFromLocations cl ix prefix prior prefixMatch
    Δ indicesIndex valuesIndex
    (operationInputLocation s cl ix prior
      indicesProducer indicesOutputs indicesMember indicesMatch indicesBefore
      earlier sameCluster
      (subst (OperationEdgeInList (indicesProducer , ix)) edgeListMatch
        (operationEdgeHere refl))
      fusibleOrder)
    (operationInputLocation s cl ix prior
      valuesProducer valuesOutputs valuesMember valuesMatch valuesBefore
      earlier sameCluster
      (subst (OperationEdgeInList (valuesProducer , ix)) edgeListMatch
        (operationEdgeThere (operationEdgeHere refl)))
      fusibleOrder)
    (operationInputLocationsCompatible cl ix prior
      indicesProducer indicesOutputs indicesMember indicesMatch
      indicesTraversal indicesBefore
      earlier sameCluster
      (subst (OperationEdgeInList (indicesProducer , ix)) edgeListMatch
        (operationEdgeHere refl))
      fusibleOrder
      valuesProducer valuesOutputs valuesMember valuesMatch
      valuesTraversal valuesBefore
      (subst (OperationEdgeInList (valuesProducer , ix)) edgeListMatch
        (operationEdgeThere (operationEdgeHere refl)))
      ordersDistinct)

deriveOperationInputEvidence :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (cl : Fin (Solution.m s)) → (ix : Fin n) → (prefix : ctxt) →
  (prior : Data.List.List (Fin n)) →
  clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix →
  (∀ {producer} → FinBefore producer ix → FinInList producer prior) →
  Solution.clusterOf s ix ≡ cl →
  OperationInputEvidence l s cl ix prefix (lookupOpWithInputs l ix)
    (proj₂ (proj₂ (lookupStrongOpWithInputs l ix)))
deriveOperationInputEvidence l s valid cl ix prefix
  prior prefixMatch earlier sameCluster
  with lookupOpWithInputs l ix in lookupMatch | valid
... | Δ , ((arr int ◅ arr a ◅ ε) ≡> (arr a ◅ ε)) , Gather ,
  all∷ indicesIndex (all∷ valuesIndex all[])
  | _ , (fusibleOrders ,
      (_ , (_ , (_ , (operationTraversals , _))))) =
  let
    sources =
      subst (λ context → Sources l context)
        (cong proj₁ lookupMatch)
        (DataflowGraph.operationContexts (dataflowGraph l) ix)
  in
  gatherInputEvidence cl ix prefix Δ indicesIndex valuesIndex sources
    (operationInputEdgesTransport {ix = ix} lookupMatch
      (DataflowGraph.operationContexts (dataflowGraph l) ix))
    (sourcesBeforeTransport (cong proj₁ lookupMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)
      (DataflowGraph.operationContextSourcesBefore (dataflowGraph l) ix))
    (operationTraversalAtTransport lookupMatch (operationTraversals ix))
    (fusibleOrders ix)
    prior prefixMatch earlier sameCluster
... | _ , ret outputs , Generate size function , all[] | _ =
  operationInputEvidence ε ε
    (record
      { routing = passOutputs {outputs = prefix}
      ; reorder = perm-empty
      })
    all[]
    (sym
      (cong (unpermuteAllIn perm-empty)
        (passOutputsNoInputs {outputs = prefix})))
... | Δ , ((arr a ◅ ε) ≡> outputs) , Map function ,
  all∷ inputIndex all[] | _ , (fusibleOrders , _) =
      mapInputEvidence cl ix prefix
        Δ function inputIndex
        (subst (λ context → Sources l context)
          (cong proj₁ lookupMatch)
          (DataflowGraph.operationContexts (dataflowGraph l) ix))
        (mapEdgeListMatch ix Δ function inputIndex lookupMatch)
        (sourcesBeforeTransport (cong proj₁ lookupMatch)
          (DataflowGraph.operationContexts (dataflowGraph l) ix)
          (DataflowGraph.operationContextSourcesBefore (dataflowGraph l) ix))
    fusibleOrders prior prefixMatch earlier sameCluster

deriveClusterEvidenceScanFrom :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Constraint l s →
  (cl : Fin (Solution.m s)) →
  (ix : Fin n) → (indices : Data.List.List (Fin n)) →
  ConsecutiveFinList (ix Data.List.∷ indices) →
  (prior : Data.List.List (Fin n)) → (prefix : ctxt) →
  clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix →
  (∀ {producer} → FinBefore producer ix → FinInList producer prior) →
  ClusterEvidence l (Solution.clusterOf s) (clusterEnvironment l s) cl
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
  clusterAdd refl
    (OperationInputEvidence.inputSplit evidence)
    (OperationInputEvidence.inputEnvironment evidence)
    (OperationInputEvidence.inputRoutingAgreement evidence)
    clusterDone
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
  clusterAdd refl
    (OperationInputEvidence.inputSplit evidence)
    (OperationInputEvidence.inputEnvironment evidence)
    (OperationInputEvidence.inputRoutingAgreement evidence)
    (deriveClusterEvidenceScanFrom l s valid cl next indices rest
      (prior Data.List.++ Data.List.[ ix ])
      (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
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
  ClusterEvidence l (Solution.clusterOf s) (clusterEnvironment l s) cl
    (allFin n) ε (outputsForCluster l (Solution.clusterOf s) cl)
deriveClusterEvidence {n = Data.Nat.zero} l s valid cl = clusterDone
deriveClusterEvidence {n = Data.Nat.suc Data.Nat.zero} l s valid cl =
  subst
    (λ indices →
      ClusterEvidence l (Solution.clusterOf s) (clusterEnvironment l s) cl
        indices ε (clusterOutputFold l (Solution.clusterOf s) cl indices ε))
    (sym (allFinSuccessor Data.Nat.zero))
    (deriveClusterEvidenceScanFrom l s valid cl zero Data.List.[]
      consecutiveOne Data.List.[] ε refl (λ { () }))
deriveClusterEvidence {n = Data.Nat.suc (Data.Nat.suc n)} l s valid cl =
  subst
    (λ indices →
      ClusterEvidence l (Solution.clusterOf s) (clusterEnvironment l s) cl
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
