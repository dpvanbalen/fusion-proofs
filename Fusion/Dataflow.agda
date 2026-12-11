module Fusion.Dataflow where

-- The dataflow of a program L: for every operation, where each variable in its context
-- comes from (a program input or an output of an earlier operation), and the fusible and
-- infusible edges between operations.

import Data.List

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Fin using (Fin; splitAt; zero; suc; _↑ˡ_; _↑ʳ_)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List; _∷_)
open import Data.Star.Pointer using (done; step)
open import Data.Sum using (inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym; trans)

open import Fusion.Language

-- The ix-th operation of a program (in let order), with its context and its array inputs.
lookupOpWithInputs :
  {Γ : ctxt} {n : ℕ} {τ : List ATy'} →
  (l : L Γ τ n) → Fin n →
  Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)
lookupOpWithInputs (alet {i = i} bnd scp) ix with splitAt i ix
... | inj₁ j = lookupOpWithInputs bnd j
... | inj₂ j = lookupOpWithInputs scp j
lookupOpWithInputs (op {τ = τ} {Γ = Γ} o ixs) zero = Γ , τ , o , ixs

lookupOp : {Γ : ctxt} {n : ℕ} {τ : List ATy'} → L Γ τ n → Fin n → Σ ctxt (Σ ATy ∘ Op)
lookupOp l ix =
  proj₁ (lookupOpWithInputs l ix) ,
  proj₁ (proj₂ (lookupOpWithInputs l ix)) ,
  proj₁ (proj₂ (proj₂ (lookupOpWithInputs l ix)))

selectedAllIn :
  {Γ Δ : ctxt} {a : ATy'} → AllIn Γ Δ → a ∈ Δ → a ∈ Γ
selectedAllIn (all∷ ix rest) (done refl ◅ _) = ix
selectedAllIn (all∷ ix rest) (step _ ◅ member) =
  selectedAllIn rest member

splitAtBoundEmbedding :
  (i j : ℕ) (ix : Fin i) →
  splitAt i (ix ↑ˡ j) ≡ inj₁ ix
splitAtBoundEmbedding (Data.Nat.suc i) j zero = refl
splitAtBoundEmbedding (Data.Nat.suc i) j (suc ix)
  rewrite splitAtBoundEmbedding i j ix = refl

splitAtScopeEmbedding :
  (i j : ℕ) (ix : Fin j) →
  splitAt i (i ↑ʳ ix) ≡ inj₂ ix
splitAtScopeEmbedding Data.Nat.zero j ix = refl
splitAtScopeEmbedding (Data.Nat.suc i) j ix
  rewrite splitAtScopeEmbedding i j ix = refl

lookupBoundOperation :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ τ i) →
  (scope : L (τ ◅◅ Γ) σ j) →
  (ix : Fin i) →
  lookupOpWithInputs (alet bound scope) (ix ↑ˡ j) ≡
  lookupOpWithInputs bound ix
lookupBoundOperation {i = i} {j = j} bound scope ix
  rewrite splitAtBoundEmbedding i j ix = refl

lookupScopeOperation :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ τ i) →
  (scope : L (τ ◅◅ Γ) σ j) →
  (ix : Fin j) →
  lookupOpWithInputs (alet bound scope) (i ↑ʳ ix) ≡
  lookupOpWithInputs scope ix
lookupScopeOperation {i = i} {j = j} bound scope ix
  rewrite splitAtScopeEmbedding i j ix = refl

-- Where a value of type a comes from: a program input, or an output of operation ix.
data ValueSource {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                 (l : L Γ τ n) (a : ATy') : Set where
  externalSource : a ∈ Γ → ValueSource l a
  operationSource :
    (ix : Fin n) → (outputs : List ATy') → a ∈ outputs →
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l ix))) →
    ValueSource l a

-- The sources of all variables of a context.
data Sources {Γ : ctxt} {τ : List ATy'} {n : ℕ}
             (l : L Γ τ n) : ctxt → Set where
  sources[] : Sources l ε
  sources∷ : ∀ {a Δ} → ValueSource l a → Sources l Δ →
             Sources l (a ∷ Δ)

sourceAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {a : ATy'} →
  Sources l Δ → a ∈ Δ → ValueSource l a
sourceAt (sources∷ src _) (done refl ◅ _) = src
sourceAt (sources∷ _ rest) (step _ ◅ ix) = sourceAt rest ix

-- Building sources

inputSourcesFrom :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) →
  (Δ : ctxt) → (∀ {a} → a ∈ Δ → a ∈ Γ) → Sources l Δ
inputSourcesFrom l ε _ = sources[]
inputSourcesFrom l (a ◅ Δ) embed =
  sources∷ (externalSource (embed (done refl ◅ ε)))
    (inputSourcesFrom l Δ (λ ix → embed (step _ ◅ ix)))

appendSources :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ Ξ : ctxt} →
  Sources l Δ → Sources l Ξ → Sources l (Δ ◅◅ Ξ)
appendSources sources[] ys = ys
appendSources (sources∷ src xs) ys =
  sources∷ src (appendSources xs ys)

operationSourcesFrom :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (ix : Fin n) → (outputs remaining : List ATy') →
  outputs ≡ AOut (proj₁ (proj₂ (lookupOp l ix))) →
  (∀ {a} → a ∈ remaining → a ∈ outputs) → Sources l remaining
operationSourcesFrom ix outputs ε _ _ = sources[]
operationSourcesFrom ix outputs (a ◅ remaining) outputsMatch embed =
  sources∷
    (operationSource ix outputs (embed (done refl ◅ ε)) outputsMatch)
    (operationSourcesFrom ix outputs remaining
      outputsMatch
      (λ ix → embed (step _ ◅ ix)))

operationOutputSources :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (ix : Fin n) → (outputs : List ATy') →
  outputs ≡ AOut (proj₁ (proj₂ (lookupOp l ix))) →
  Sources l outputs
operationOutputSources ix outputs outputsMatch =
  operationSourcesFrom ix outputs outputs outputsMatch (λ ix → ix)

-- Tracing a sub-program of whole, whose operations are those of whole under embed, starting
-- from the sources of its inputs: the sources of its outputs, and of the context of every
-- operation.
traceOutputs :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt}
  {outputs : List ATy'} {k : ℕ} →
  (whole : L Γ τ n) → (program : L Δ outputs k) →
  (embed : Fin k → Fin n) →
  ((ix : Fin k) →
    lookupOpWithInputs whole (embed ix) ≡ lookupOpWithInputs program ix) →
  Sources whole Δ → Sources whole outputs
traceOutputs whole (var ix) embed aligned sources =
  sources∷ (sourceAt sources ix) sources[]
traceOutputs whole (op {τ = ty} operation inputs) embed aligned sources =
  operationOutputSources (embed zero) (AOut ty)
    (sym (cong (λ found → AOut (proj₁ (proj₂ found))) (aligned zero)))
traceOutputs whole (alet {i = i} {j = j} bound scope) embed aligned sources =
  traceOutputs whole scope
    (λ ix → embed (i ↑ʳ ix))
    (λ ix → trans (aligned (i ↑ʳ ix)) (lookupScopeOperation bound scope ix))
    (appendSources
      (traceOutputs whole bound
        (λ ix → embed (ix ↑ˡ j))
        (λ ix → trans (aligned (ix ↑ˡ j)) (lookupBoundOperation bound scope ix))
        sources)
      sources)

traceContexts :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt}
  {outputs : List ATy'} {k : ℕ} →
  (whole : L Γ τ n) → (program : L Δ outputs k) →
  (embed : Fin k → Fin n) →
  ((ix : Fin k) →
    lookupOpWithInputs whole (embed ix) ≡ lookupOpWithInputs program ix) →
  Sources whole Δ →
  (ix : Fin k) → Sources whole (proj₁ (lookupOpWithInputs program ix))
traceContexts whole (op operation inputs) embed aligned sources zero = sources
traceContexts whole (alet {i = i} {j = j} bound scope) embed aligned sources ix
  with splitAt i ix
... | inj₁ boundIx =
  traceContexts whole bound
    (λ ix → embed (ix ↑ˡ j))
    (λ ix → trans (aligned (ix ↑ˡ j)) (lookupBoundOperation bound scope ix))
    sources boundIx
... | inj₂ scopeIx =
  traceContexts whole scope
    (λ ix → embed (i ↑ʳ ix))
    (λ ix → trans (aligned (i ↑ʳ ix)) (lookupScopeOperation bound scope ix))
    (appendSources
      (traceOutputs whole bound
        (λ ix → embed (ix ↑ˡ j))
        (λ ix → trans (aligned (ix ↑ˡ j)) (lookupBoundOperation bound scope ix))
        sources)
      sources)
    scopeIx

-- the program inputs are their own sources
programInputSources :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (l : L Γ τ n) → Sources l Γ
programInputSources l = inputSourcesFrom l _ (λ member → member)

-- the sources of the context of operation ix
contextsOf :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (l : L Γ τ n) →
  (ix : Fin n) → Sources l (proj₁ (lookupOpWithInputs l ix))
contextsOf l = traceContexts l l (λ ix → ix) (λ ix → refl) (programInputSources l)

-- the sources of the results of the program
resultsOf :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (l : L Γ τ n) → Sources l τ
resultsOf l = traceOutputs l l (λ ix → ix) (λ ix → refl) (programInputSources l)

-- Dependencies between operations

-- Array arguments are fusible inputs: an edge for every array argument that is produced by
-- an operation.
inputDependencies :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {inputs : List ATy'} →
  AllIn Δ inputs → Sources l Δ → Fin n →
  Data.List.List (Fin n × Fin n)
inputDependencies all[] _ _ = Data.List.[]
inputDependencies (all∷ ix rest) sources consumer
  with sourceAt sources ix
... | externalSource _ = inputDependencies rest sources consumer
... | operationSource producer _ _ _ =
  (producer , consumer) Data.List.∷
  inputDependencies rest sources consumer

-- An array that is read through idx is an infusible dependency.
scalarDependencies :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {ty : ETy} →
  EOp Δ ty → Sources l Δ → Fin n →
  Data.List.List (Fin n × Fin n)
scalarDependencies (prim _) _ _ = Data.List.[]
scalarDependencies (idx ix e) sources consumer
  with sourceAt sources ix
... | externalSource _ = scalarDependencies e sources consumer
... | operationSource producer _ _ _ =
  (producer , consumer) Data.List.∷
  scalarDependencies e sources consumer

operationScalarDependencies :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {ty : ATy} →
  Op Δ ty → Sources l Δ → Fin n →
  Data.List.List (Fin n × Fin n)
operationScalarDependencies (Map f) sources consumer =
  scalarDependencies f sources consumer
operationScalarDependencies (Generate size f) sources consumer =
  scalarDependencies size sources consumer Data.List.++
  scalarDependencies f sources consumer
operationScalarDependencies Gather sources consumer = Data.List.[]

-- The fusible edges into operation ix: its array arguments that are produced by operations.
fusibleEdgesOf :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → Fin n → Data.List.List (Fin n × Fin n)
fusibleEdgesOf l ix =
  inputDependencies (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l ix))))
    (contextsOf l ix) ix

-- The infusible edges into operation ix: the arrays produced by operations that it reads
-- through idx.
operationInfusibleEdges :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → Fin n → Data.List.List (Fin n × Fin n)
operationInfusibleEdges l ix =
  operationScalarDependencies (proj₂ (proj₂ (lookupOp l ix)))
    (contextsOf l ix) ix
