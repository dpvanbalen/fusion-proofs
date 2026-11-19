{-# OPTIONS --allow-unsolved-metas #-}

module Fusion.Analyze where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Fin using (Fin; inject₁; join; splitAt; zero; suc; _↑ˡ_; _↑ʳ_; toℕ; _≟_)
open import Data.Fin.Properties using (join-splitAt)
open import Data.List using (filter; allFin)
open import Data.Nat using (ℕ; _≤_; _≤?_; _<_; _<?_)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List; []; _∷_)
open import Data.Star.Pointer using (done; step)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (concat; ε; map; _◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; cong; refl; subst; sym; trans)
open import Relation.Nullary.Decidable using (Dec; yes; no; _×?_)

open import Fusion.Utils
open import Fusion.Language
open import Fusion.Internal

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
  (scope : L (τ ◃◃ Γ) σ j) →
  (ix : Fin i) →
  lookupOpWithInputs (alet bound scope) (ix ↑ˡ j) ≡
  lookupOpWithInputs bound ix
lookupBoundOperation {i = i} {j = j} bound scope ix
  rewrite splitAtBoundEmbedding i j ix = refl

lookupScopeOperation :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ τ i) →
  (scope : L (τ ◃◃ Γ) σ j) →
  (ix : Fin j) →
  lookupOpWithInputs (alet bound scope) (i ↑ʳ ix) ≡
  lookupOpWithInputs scope ix
lookupScopeOperation {i = i} {j = j} bound scope ix
  rewrite splitAtScopeEmbedding i j ix = refl

-- returns the output types of all ops that correspond to a smaller Fin n that maps to the same Fin m.
priorAt : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} → L Γ τ n → Fin n → (Fin n → Fin m) → ctxt
priorAt {n = n} l finn nm =
  let (Γ , τ , o) = lookupOp l finn in
  let smaller = filter (λ i → (nm i Data.Fin.≟ nm finn) ×? (i Data.Fin.<? finn)) (allFin n) in
  concat (map (λ i → AOut (proj₁ (proj₂ (lookupOp l i)))) (listToStar smaller))

opInputsAt : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Fin n → List ATy'
opInputsAt l finn = let (Γ , τ , o) = lookupOp l finn in AIn τ

data ValueSource {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                 (l : L Γ τ n) (a : ATy') : Set where
  externalSource : a ∈ Γ → ValueSource l a
  operationSource :
    (ix : Fin n) → (outputs : List ATy') → a ∈ outputs →
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l ix))) →
    ValueSource l a

data Sources {Γ : ctxt} {τ : List ATy'} {n : ℕ}
             (l : L Γ τ n) : ctxt → Set where
  sources[] : Sources l ε
  sources∷ : ∀ {a Δ} → ValueSource l a → Sources l Δ →
             Sources l (a ∷ Δ)

appendOperationSources :
  {Γ Ω : ctxt} {τ σ ρ : List ATy'} {n i j : ℕ} →
  (whole : L Ω ρ n) →
  (bound : L Γ τ i) →
  (scope : L (τ ◃◃ Γ) σ j) →
  ((ix : Fin i) →
    Sources whole (proj₁ (lookupOpWithInputs bound ix))) →
  ((ix : Fin j) →
    Sources whole (proj₁ (lookupOpWithInputs scope ix))) →
  (ix : Fin (i Data.Nat.+ j)) →
  Sources whole (proj₁ (lookupOpWithInputs (alet bound scope) ix))
appendOperationSources whole bound scope boundSources scopeSources ix
  with splitAt _ ix
... | inj₁ boundIx =
  subst
    (λ result → Sources whole (proj₁ result))
    (sym
      (trans
        (cong (lookupOpWithInputs (alet bound scope))
          (sym (join-splitAt _ _ ix)))
        (lookupBoundOperation bound scope boundIx)))
    (boundSources boundIx)
... | inj₂ scopeIx =
  subst
    (λ result → Sources whole (proj₁ result))
    (sym
      (trans
        (cong (lookupOpWithInputs (alet bound scope))
          (sym (join-splitAt _ _ ix)))
        (lookupScopeOperation bound scope scopeIx)))
    (scopeSources scopeIx)

sourceAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {a : ATy'} →
  Sources l Δ → a ∈ Δ → ValueSource l a
sourceAt (sources∷ src _) (done refl ◅ _) = src
sourceAt (sources∷ _ rest) (step _ ◅ ix) = sourceAt rest ix

private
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
    Sources l Δ → Sources l Ξ → Sources l (Δ ◃◃ Ξ)
  appendSources sources[] ys = ys
  appendSources (sources∷ src xs) ys =
    sources∷ src (appendSources xs ys)

  record TraceResult {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                     (l : L Γ τ n)
                     {Δ : ctxt} {outputs : List ATy'} {count : ℕ}
                     (program : L Δ outputs count) : Set where
    constructor traceResult
    field
      outputSources : Sources l outputs
      operationContexts :
        (ix : Fin count) →
        Sources l (proj₁ (lookupOpWithInputs program ix))
      fusibleDependencies : Data.List.List (Fin n × Fin n)
      infusibleDependencies : Data.List.List (Fin n × Fin n)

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

  operationSources :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
    (ix : Fin n) → (outputs : List ATy') →
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l ix))) →
    Sources l outputs
  operationSources ix outputs outputsMatch =
    operationSourcesFrom ix outputs outputs outputsMatch (λ ix → ix)

  -- Array arguments are fusible inputs; an array reached through idx is an
  -- infusible dependency in the current language.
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

  traceProgram :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt}
    {outputs : List ATy'} {k : ℕ} →
    (whole : L Γ τ n) → (program : L Δ outputs k) →
    (embed : Fin k → Fin n) →
    ((ix : Fin k) →
      lookupOpWithInputs whole (embed ix) ≡ lookupOpWithInputs program ix) →
    Sources whole Δ → TraceResult whole program
  traceProgram whole (var ix) _ _ sources =
    traceResult
      (sources∷ (sourceAt sources ix) sources[])
      (λ ())
      Data.List.[]
      Data.List.[]
  traceProgram whole (op {τ = ty} {Γ = inputContext} operation inputs)
    embed aligned sources =
    let consumer = embed zero
        outputsMatch =
          cong (λ found → AOut (proj₁ (proj₂ found))) (aligned zero)
    in
    traceResult
      (operationSources consumer (AOut ty) (sym outputsMatch))
      (λ { zero → sources })
      (inputDependencies inputs sources consumer)
      (operationScalarDependencies operation sources consumer)
  traceProgram whole (alet {i = i} {j = j} bound scope) embed aligned sources
    with traceProgram whole bound
        (λ ix → embed (ix ↑ˡ j))
        (λ ix → trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
        sources
  ... | traceResult boundSources boundContexts boundFusible boundInfusible
    with traceProgram whole scope
        (λ ix → embed (i ↑ʳ ix))
        (λ ix → trans (aligned (i ↑ʳ ix))
          (lookupScopeOperation bound scope ix))
      (appendSources boundSources sources)
  ... | traceResult scopeSources scopeContexts scopeFusible scopeInfusible =
    traceResult scopeSources
      (appendOperationSources whole bound scope boundContexts scopeContexts)
      (boundFusible Data.List.++ scopeFusible)
      (boundInfusible Data.List.++ scopeInfusible)

-- Raw output from the ILP solver. The current language fragment needs only
-- cluster labels; further ILP variables can be added as the language grows.
record Solution {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) : Set where
  field
    m : ℕ -- number of clusters
    clusterOf : Fin n → Fin m -- which cluster each op belongs to

record DataflowGraph {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                     (l : L Γ τ n) : Set where
  field
    resultSources : Sources l τ
    operationContexts :
      (ix : Fin n) →
      Sources l (proj₁ (lookupOpWithInputs l ix))
    fusibleEdges : Data.List.List (Fin n × Fin n)
    infusibleEdges : Data.List.List (Fin n × Fin n)

dataflowGraph :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → DataflowGraph l
dataflowGraph {n = n} l
  with traceProgram l l (λ ix → ix) (λ ix → refl)
    (inputSourcesFrom l _ (λ ix → ix))
... | traceResult results contexts fusible infusible =
  record
    { resultSources = results
    ; operationContexts = contexts
    ; fusibleEdges = fusible
    ; infusibleEdges = infusible
    }

scalarInfusibleEdges :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {ty : ETy} →
  EOp Δ ty → Sources l Δ → Fin n →
  Data.List.List (Fin n × Fin n)
scalarInfusibleEdges = scalarDependencies

operationScalarInfusibleEdges :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {ty : ATy} →
  Op Δ ty → Sources l Δ → Fin n →
  Data.List.List (Fin n × Fin n)
operationScalarInfusibleEdges = operationScalarDependencies

operationInfusibleEdges :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → Fin n → Data.List.List (Fin n × Fin n)
operationInfusibleEdges l ix =
  operationScalarInfusibleEdges
    (proj₂ (proj₂ (lookupOp l ix)))
    (DataflowGraph.operationContexts (dataflowGraph l) ix)
    ix

data FinInList {n : ℕ} (ix : Fin n) :
     Data.List.List (Fin n) → Set where
  finHere :
    ∀ {head rest} → ix ≡ head →
    FinInList ix (head Data.List.∷ rest)
  finThere :
    ∀ {head rest} → FinInList ix rest →
    FinInList ix (head Data.List.∷ rest)

clustersBefore : {m : ℕ} → Fin m → Data.List.List (Fin m)
clustersBefore {m = Data.Nat.suc m} zero = Data.List.[]
clustersBefore {m = Data.Nat.suc m} (suc c) =
  inject₁ c Data.List.∷ Data.List.map inject₁ (clustersBefore c)

decideFinInList :
  {n : ℕ} → (ix : Fin n) → (indices : Data.List.List (Fin n)) →
  Dec (FinInList ix indices)
decideFinInList ix Data.List.[] = no λ ()
decideFinInList ix (head Data.List.∷ rest)
  with ix Data.Fin.≟ head | decideFinInList ix rest
... | yes refl | _ = yes (finHere refl)
... | no ix≢head | yes member = yes (finThere member)
... | no ix≢head | no ¬member =
  no λ where
    (finHere refl) → ix≢head refl
    (finThere member) → ¬member member

FusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Data.List.List (Fin n × Fin n) → Set
FusibleOrder s Data.List.[] = ⊤
FusibleOrder s ((producer , consumer) Data.List.∷ edges) =
  toℕ (Solution.clusterOf s producer) ≤
  toℕ (Solution.clusterOf s consumer) ×
  FusibleOrder s edges

InfusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Data.List.List (Fin n × Fin n) → Set
InfusibleOrder s Data.List.[] = ⊤
InfusibleOrder s ((producer , consumer) Data.List.∷ edges) =
  FinInList
    (Solution.clusterOf s producer)
    (clustersBefore (Solution.clusterOf s consumer)) ×
  InfusibleOrder s edges

Constraint : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
             (l : L Γ τ n) → Solution l → Set
-- πᵢ is represented by a Fin, so nonnegativity is intrinsic. The paper's
-- upper bound and dataflow-edge ordering conditions are checked here.
Constraint {n = n} l s =
  ((ix : Fin n) → toℕ (Solution.clusterOf s ix) ≤ n) ×
  (FusibleOrder s (DataflowGraph.fusibleEdges (dataflowGraph l)) ×
   ((ix : Fin n) → InfusibleOrder s (operationInfusibleEdges l ix)))

decideAllFin :
  (n : ℕ) → (P : Fin n → Set) →
  ((ix : Fin n) → Dec (P ix)) →
  Dec ((ix : Fin n) → P ix)
decideAllFin Data.Nat.zero P decide = yes (λ ())
decideAllFin (Data.Nat.suc n) P decide
  with decide zero
     | decideAllFin n (λ ix → P (suc ix)) (λ ix → decide (suc ix))
... | yes head | yes tail = yes λ where
  zero → head
  (suc ix) → tail ix
... | no ¬head | _ = no λ allValid → ¬head (allValid zero)
... | yes _ | no ¬tail =
  no λ allValid → ¬tail (λ ix → allValid (suc ix))

decideAllBounded :
  (bound count : ℕ) → (f : Fin count → ℕ) →
  Dec ((ix : Fin count) → f ix ≤ bound)
decideAllBounded bound Data.Nat.zero f = yes (λ ())
decideAllBounded bound (Data.Nat.suc count) f
  with f zero ≤? bound
     | decideAllBounded bound count (λ ix → f (suc ix))
... | yes head | yes tail = yes λ where
  zero → head
  (suc ix) → tail ix
... | no ¬head | _ = no λ allBounded → ¬head (allBounded zero)
... | yes _ | no ¬tail =
  no λ allBounded → ¬tail (λ ix → allBounded (suc ix))

decideFusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (edges : Data.List.List (Fin n × Fin n)) →
  Dec (FusibleOrder s edges)
decideFusibleOrder s Data.List.[] = yes tt
decideFusibleOrder s ((producer , consumer) Data.List.∷ edges)
  with toℕ (Solution.clusterOf s producer) ≤?
       toℕ (Solution.clusterOf s consumer)
     | decideFusibleOrder s edges
... | yes edge | yes rest = yes (edge , rest)
... | no ¬edge | _ = no λ { (edge , _) → ¬edge edge }
... | yes _ | no ¬rest = no λ { (_ , rest) → ¬rest rest }

decideInfusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (edges : Data.List.List (Fin n × Fin n)) →
  Dec (InfusibleOrder s edges)
decideInfusibleOrder s Data.List.[] = yes tt
decideInfusibleOrder s ((producer , consumer) Data.List.∷ edges)
  with decideFinInList
       (Solution.clusterOf s producer)
       (clustersBefore (Solution.clusterOf s consumer))
     | decideInfusibleOrder s edges
... | yes edge | yes rest = yes (edge , rest)
... | no ¬edge | _ = no λ { (edge , _) → ¬edge edge }
... | yes _ | no ¬rest = no λ { (_ , rest) → ¬rest rest }

decideAnd : {P Q : Set} → Dec P → Dec Q → Dec (P × Q)
decideAnd (yes p) (yes q) = yes (p , q)
decideAnd (no ¬p) _ = no λ { (p , _) → ¬p p }
decideAnd (yes _) (no ¬q) = no λ { (_ , q) → ¬q q }

analyze : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
          (l : L Γ τ n) → (s : Solution l) → Dec (Constraint l s)
analyze {n = n} l s =
  decideAnd
    (decideAllBounded n n (λ ix → toℕ (Solution.clusterOf s ix)))
    (decideAnd
      (decideFusibleOrder s (DataflowGraph.fusibleEdges (dataflowGraph l)))
      (decideAllFin n
        (λ ix → InfusibleOrder s (operationInfusibleEdges l ix))
        (λ ix → decideInfusibleOrder s (operationInfusibleEdges l ix)))
    )
