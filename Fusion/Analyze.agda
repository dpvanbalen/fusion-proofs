{-# OPTIONS --allow-unsolved-metas #-}

module Fusion.Analyze where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Fin using (Fin; inject₁; splitAt; zero; suc; _↑ˡ_; _↑ʳ_; toℕ; _≟_)
open import Data.Fin.Properties using (join-splitAt)
open import Data.List using (filter; allFin)
open import Data.List.Properties using (map-tabulate)
open import Data.Nat using (ℕ; _≤_; _≤?_)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List; []; _∷_)
open import Data.Star.Pointer using (done; step)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (concat; ε; map; _◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; cong; refl; subst; sym; trans)
open import Relation.Nullary.Decidable using (Dec; yes; no; _×?_)

open import Fusion.Utils
open import Fusion.Language
open import Fusion.Internal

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

data SourceOrigin {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                  {l : L Γ τ n} {Δ : ctxt} {k : ℕ}
                  (initial : Sources l Δ)
                  (embed : Fin k → Fin n)
                  : {a : ATy'} → ValueSource l a → Set where
  initialOrigin :
    ∀ {a} {source : ValueSource l a} →
    (ix : a ∈ Δ) →
    source ≡ sourceAt initial ix →
    SourceOrigin initial embed source

  operationOrigin :
    ∀ {a} (ix : Fin k) (outputs : List ATy') →
    (member : a ∈ outputs) →
    (matches : outputs ≡ AOut (proj₁ (proj₂ (lookupOp l (embed ix))))) →
    SourceOrigin initial embed
      (operationSource (embed ix) outputs member matches)

data SourcesOrigin {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                   {l : L Γ τ n} {Δ : ctxt} {k : ℕ}
                   (initial : Sources l Δ)
                   (embed : Fin k → Fin n)
                   : {Ξ : ctxt} → Sources l Ξ → Set where
  origins[] : SourcesOrigin initial embed sources[]
  origins∷ :
    ∀ {a Ξ} {source : ValueSource l a} {rest : Sources l Ξ} →
    SourceOrigin initial embed source →
    SourcesOrigin initial embed rest →
    SourcesOrigin initial embed (sources∷ source rest)

sourcesOriginFrom :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ Ξ : ctxt} {k : ℕ} →
  (initial : Sources l Δ) → (embed : Fin k → Fin n) →
  (sources : Sources l Ξ) →
  (embedMember : ∀ {a} → a ∈ Ξ → a ∈ Δ) →
  (∀ {a} (ix : a ∈ Ξ) →
    sourceAt sources ix ≡ sourceAt initial (embedMember ix)) →
  SourcesOrigin initial embed sources
sourcesOriginFrom initial embed sources[] embedMember aligned = origins[]
sourcesOriginFrom initial embed (sources∷ source rest) embedMember aligned =
  origins∷ (initialOrigin (embedMember (done refl ◅ ε))
    (aligned (done refl ◅ ε)))
    (sourcesOriginFrom initial embed rest
      (λ ix → embedMember (step _ ◅ ix))
      (λ ix → aligned (step _ ◅ ix)))

data FinBefore : {n : ℕ} → Fin n → Fin n → Set where
  beforeZero :
    ∀ {n} {ix : Fin n} →
    FinBefore zero (suc ix)
  beforeSuc :
    ∀ {n} {ix iy : Fin n} →
    FinBefore ix iy →
    FinBefore (suc ix) (suc iy)

data FinNext : {n : ℕ} → Fin n → Fin n → Set where
  nextZero :
    ∀ {n} → FinNext {Data.Nat.suc (Data.Nat.suc n)} zero (suc zero)
  nextSuc :
    ∀ {n} {ix iy : Fin n} →
    FinNext ix iy →
    FinNext (suc ix) (suc iy)

data ConsecutiveFinList {n : ℕ} :
     Data.List.List (Fin n) → Set where
  consecutive[] : ConsecutiveFinList Data.List.[]
  consecutiveOne :
    ∀ {ix} → ConsecutiveFinList (Data.List.[ ix ])
  consecutiveCons :
    ∀ {ix iy indices} →
    FinNext ix iy →
    ConsecutiveFinList (iy Data.List.∷ indices) →
    ConsecutiveFinList (ix Data.List.∷ iy Data.List.∷ indices)

consecutiveMapSuc :
  {n : ℕ} {indices : Data.List.List (Fin n)} →
  ConsecutiveFinList indices →
  ConsecutiveFinList (Data.List.map suc indices)
consecutiveMapSuc consecutive[] = consecutive[]
consecutiveMapSuc (consecutiveOne {ix}) = consecutiveOne
consecutiveMapSuc (consecutiveCons adjacent rest) =
  consecutiveCons (nextSuc adjacent) (consecutiveMapSuc rest)

allFinConsecutive :
  (n : ℕ) → ConsecutiveFinList (allFin n)
allFinConsecutive Data.Nat.zero = consecutive[]
allFinConsecutive (Data.Nat.suc Data.Nat.zero) = consecutiveOne
allFinConsecutive (Data.Nat.suc (Data.Nat.suc n)) =
  subst ConsecutiveFinList
    (sym (allFinSuccessor (Data.Nat.suc n)))
    (consecutiveCons nextZero
      (consecutiveMapSuc (allFinConsecutive (Data.Nat.suc n))))

beforeNextSplit :
  {n : ℕ} {current next producer : Fin n} →
  FinNext current next →
  FinBefore producer next →
  FinBefore producer current ⊎ producer ≡ current
beforeNextSplit nextZero beforeZero = inj₂ refl
beforeNextSplit nextZero (beforeSuc ())
beforeNextSplit (nextSuc adjacent) beforeZero = inj₁ beforeZero
beforeNextSplit (nextSuc adjacent) (beforeSuc earlier)
  with beforeNextSplit adjacent earlier
... | inj₁ before = inj₁ (beforeSuc before)
... | inj₂ refl = inj₂ refl

beforeLeft :
  {i j : ℕ} {ix iy : Fin i} →
  FinBefore ix iy → FinBefore (ix ↑ˡ j) (iy ↑ˡ j)
beforeLeft beforeZero = beforeZero
beforeLeft (beforeSuc earlier) = beforeSuc (beforeLeft earlier)

beforeRight :
  (offset : ℕ) →
  {i : ℕ} {ix iy : Fin i} →
  FinBefore ix iy →
  FinBefore (offset ↑ʳ ix) (offset ↑ʳ iy)
beforeRight Data.Nat.zero earlier = earlier
beforeRight (Data.Nat.suc offset) earlier =
  beforeSuc (beforeRight offset earlier)

beforeBoundScope :
  {i j : ℕ} →
  (bound : Fin i) → (scope : Fin j) →
  FinBefore (bound ↑ˡ j) (i ↑ʳ scope)
beforeBoundScope {i = Data.Nat.zero} ()
beforeBoundScope {i = Data.Nat.suc i} zero scope = beforeZero
beforeBoundScope {i = Data.Nat.suc i} (suc bound) scope =
  beforeSuc (beforeBoundScope bound scope)

data SourceBefore {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                  {l : L Γ τ n} (consumer : Fin n)
                  : {a : ATy'} → ValueSource l a → Set where
  externalBefore :
    ∀ {a} {ix : a ∈ Γ} →
    SourceBefore consumer (externalSource ix)
  operationBefore :
    ∀ {a} {producer : Fin n} {outputs : List ATy'} →
    (member : a ∈ outputs) →
    (outputsMatch :
      outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
    FinBefore producer consumer →
    SourceBefore consumer (operationSource producer outputs
      member outputsMatch)

data SourcesBefore {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                   {l : L Γ τ n} (consumer : Fin n)
                   : {Δ : ctxt} → Sources l Δ → Set where
  sourcesBefore[] : SourcesBefore consumer sources[]
  sourcesBefore∷ :
    ∀ {a Δ} {source : ValueSource l a} {rest : Sources l Δ} →
    SourceBefore consumer source →
    SourcesBefore consumer rest →
    SourcesBefore consumer (sources∷ source rest)

sourceBeforeAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ : ctxt} {a : ATy'} {consumer : Fin n} →
  (sources : Sources l Δ) →
  SourcesBefore consumer sources →
  (ix : a ∈ Δ) →
  SourceBefore consumer (sourceAt sources ix)
sourceBeforeAt (sources∷ source _) (sourcesBefore∷ before _) (done refl ◅ _) =
  before
sourceBeforeAt (sources∷ _ rest) (sourcesBefore∷ _ restBefore)
  (step _ ◅ ix) =
  sourceBeforeAt rest restBefore ix

sourcesBeforeFromOrigins :
  {Γ : ctxt} {τ : List ATy'} {n k : ℕ} {l : L Γ τ n}
  {Δ Ξ : ctxt} {consumer : Fin n}
  {initial : Sources l Δ} {embed : Fin k → Fin n}
  {sources : Sources l Ξ} →
  SourcesOrigin initial embed sources →
  SourcesBefore consumer initial →
  ((ix : Fin k) → FinBefore (embed ix) consumer) →
  SourcesBefore consumer sources
sourcesBeforeFromOrigins origins[] initialBefore embedBefore =
  sourcesBefore[]
sourcesBeforeFromOrigins
  (origins∷ (initialOrigin ix sourceMatch) restOrigins)
  initialBefore embedBefore =
  sourcesBefore∷
    (subst (SourceBefore _)
      (sym sourceMatch)
      (sourceBeforeAt _ initialBefore ix))
    (sourcesBeforeFromOrigins restOrigins initialBefore embedBefore)
sourcesBeforeFromOrigins
  (origins∷ (operationOrigin ix outputs member outputsMatch) restOrigins)
  initialBefore embedBefore =
  sourcesBefore∷
    (operationBefore member outputsMatch (embedBefore ix))
    (sourcesBeforeFromOrigins restOrigins initialBefore embedBefore)

private
  inputSourcesFrom :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) →
    (Δ : ctxt) → (∀ {a} → a ∈ Δ → a ∈ Γ) → Sources l Δ
  inputSourcesFrom l ε _ = sources[]
  inputSourcesFrom l (a ◅ Δ) embed =
    sources∷ (externalSource (embed (done refl ◅ ε)))
      (inputSourcesFrom l Δ (λ ix → embed (step _ ◅ ix)))

  inputSourcesBefore :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) →
    (Δ : ctxt) → (embed : ∀ {a} → a ∈ Δ → a ∈ Γ) →
    (consumer : Fin n) →
    SourcesBefore consumer (inputSourcesFrom l Δ embed)
  inputSourcesBefore l ε embed consumer = sourcesBefore[]
  inputSourcesBefore l (a ◅ Δ) embed consumer =
    sourcesBefore∷ externalBefore
      (inputSourcesBefore l Δ
        (λ ix → embed (step _ ◅ ix)) consumer)

  appendSources :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ Ξ : ctxt} →
    Sources l Δ → Sources l Ξ → Sources l (Δ ◃◃ Ξ)
  appendSources sources[] ys = ys
  appendSources (sources∷ src xs) ys =
    sources∷ src (appendSources xs ys)

  appendSourcesBefore :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ Ξ : ctxt} {consumer : Fin n}
    {xs : Sources l Δ} {ys : Sources l Ξ} →
    SourcesBefore consumer xs →
    SourcesBefore consumer ys →
    SourcesBefore consumer (appendSources xs ys)
  appendSourcesBefore sourcesBefore[] ys = ys
  appendSourcesBefore (sourcesBefore∷ source rest) ys =
    sourcesBefore∷ source (appendSourcesBefore rest ys)

  sourceOriginAt :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ Ξ : ctxt} {k : ℕ}
    {initial : Sources l Δ} {embed : Fin k → Fin n} →
    {sources : Sources l Ξ} {a : ATy'} →
    SourcesOrigin initial embed sources →
    (ix : a ∈ Ξ) →
    SourceOrigin initial embed (sourceAt sources ix)
  sourceOriginAt (origins∷ origin _) (done refl ◅ _) = origin
  sourceOriginAt (origins∷ _ rest) (step _ ◅ ix) =
    sourceOriginAt rest ix

  mapBoundSourceOrigin :
    {Γ : ctxt} {τ : List ATy'} {n i j : ℕ} {l : L Γ τ n}
    {Δ : ctxt} {initial : Sources l Δ}
    {embed : Fin (i Data.Nat.+ j) → Fin n}
    {a : ATy'} {source : ValueSource l a} →
    SourceOrigin initial (λ ix → embed (ix ↑ˡ j)) source →
    SourceOrigin initial embed source
  mapBoundSourceOrigin (initialOrigin ix sourceMatch) =
    initialOrigin ix sourceMatch
  mapBoundSourceOrigin {j = j}
    (operationOrigin ix outputs member outputsMatch) =
    operationOrigin (ix ↑ˡ j) outputs member outputsMatch

  mapBoundSourcesOrigin :
    {Γ : ctxt} {τ : List ATy'} {n i j : ℕ} {l : L Γ τ n}
    {Δ Β : ctxt} {initial : Sources l Δ}
    {embed : Fin (i Data.Nat.+ j) → Fin n} {Ξ : ctxt} →
    (sources : Sources l Ξ) →
    SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) sources →
    SourcesOrigin initial embed sources
  mapBoundSourcesOrigin sources origins[] = origins[]
  mapBoundSourcesOrigin (sources∷ source rest)
    (origins∷ origin origins) =
      origins∷ (mapBoundSourceOrigin origin)
        (mapBoundSourcesOrigin rest origins)

  appendSourceOrigin :
    {Γ : ctxt} {τ : List ATy'} {n i j : ℕ} {l : L Γ τ n}
    {Δ Β : ctxt} {initial : Sources l Δ}
    {embed : Fin (i Data.Nat.+ j) → Fin n}
    {a : ATy'} →
    (bound : Sources l Β) →
    SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) bound →
    (ix : a ∈ (Β ◃◃ Δ)) →
    SourceOrigin initial embed
      (sourceAt (appendSources bound initial) ix)
  appendSourceOrigin sources[] origins[] ix =
    initialOrigin ix refl
  appendSourceOrigin (sources∷ source bound) (origins∷ origin origins)
    (done refl ◅ _) = mapBoundSourceOrigin origin
  appendSourceOrigin (sources∷ source bound) (origins∷ _ origins)
    (step _ ◅ ix) =
      appendSourceOrigin bound origins ix

  mapScopeOutputOrigins :
    {Γ : ctxt} {τ : List ATy'} {n i j : ℕ} {l : L Γ τ n}
    {Δ Β : ctxt} {initial : Sources l Δ}
    {embed : Fin (i Data.Nat.+ j) → Fin n}
    {outputs : List ATy'} {outContext : ctxt}
    (bound : Sources l Β) →
    SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) bound →
    (scopeOutputs : Sources l outContext) →
    SourcesOrigin (appendSources bound initial)
      (λ ix → embed (i ↑ʳ ix)) scopeOutputs →
    SourcesOrigin initial embed scopeOutputs
  mapScopeOutputOrigins bound boundOrigins sources[] origins[] =
    origins[]
  mapScopeOutputOrigins {initial = initial} {embed = embed}
    bound boundOrigins (sources∷ source scopeRest)
    (origins∷ (initialOrigin ix sourceMatch) rest) =
      origins∷
        (subst (SourceOrigin initial embed)
          (sym sourceMatch)
          (appendSourceOrigin bound boundOrigins ix))
        (mapScopeOutputOrigins bound boundOrigins scopeRest rest)
  mapScopeOutputOrigins {i = i}
    bound boundOrigins (sources∷ source scopeRest)
    (origins∷ (operationOrigin ix outputs member outputsMatch) rest) =
      origins∷ (operationOrigin (i ↑ʳ ix) outputs member outputsMatch)
        (mapScopeOutputOrigins bound boundOrigins scopeRest rest)

  appendOperationContextEvidence :
    {Ω : ctxt} {τ ρ : List ATy'} {n i j : ℕ}
    {boundInputs : ctxt} {boundOutputs scopeOutputs : List ATy'} →
    (whole : L Ω ρ n) →
    (bound : L boundInputs boundOutputs i) →
    (scope : L (boundOutputs ◃◃ boundInputs) scopeOutputs j) →
    (initial : Sources whole boundInputs) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (boundSources : Sources whole boundOutputs) →
    SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) boundSources →
    (boundContexts : (ix : Fin i) →
      Sources whole (proj₁ (lookupOpWithInputs bound ix))) →
    ((ix : Fin i) →
      SourcesOrigin initial (λ jx → embed (jx ↑ˡ j))
        (boundContexts ix)) →
    ((ix : Fin i) →
      SourcesBefore (embed (ix ↑ˡ j)) (boundContexts ix)) →
    (scopeContexts : (ix : Fin j) →
      Sources whole (proj₁ (lookupOpWithInputs scope ix))) →
    ((ix : Fin j) →
      SourcesOrigin (appendSources boundSources initial)
        (λ jx → embed (i ↑ʳ jx))
        (scopeContexts ix)) →
    ((ix : Fin j) →
      SourcesBefore (embed (i ↑ʳ ix)) (scopeContexts ix)) →
    (ix : Fin (i Data.Nat.+ j)) →
    Σ (Sources whole
      (proj₁ (lookupOpWithInputs (alet bound scope) ix))) λ sources →
    SourcesOrigin initial embed sources ×
      SourcesBefore (embed ix) sources
  appendOperationContextEvidence {i = i} {j = j}
    whole bound scope initial embed
    boundSources boundOrigins boundContexts boundContextOrigins
    boundContextBefore scopeContexts scopeContextOrigins
    scopeContextBefore ix
    with splitAt _ ix
  ... | inj₁ boundIx =
    subst
      (λ result →
        Σ (Sources whole (proj₁ result)) λ sources →
        SourcesOrigin initial embed sources ×
          SourcesBefore (embed ix) sources)
      (sym
        (trans
          (cong (lookupOpWithInputs (alet bound scope))
            (sym (join-splitAt _ _ ix)))
          (lookupBoundOperation bound scope boundIx)))
      (boundContexts boundIx ,
       (mapBoundSourcesOrigin (boundContexts boundIx)
          (boundContextOrigins boundIx) ,
        subst
          (λ consumer →
            SourcesBefore consumer (boundContexts boundIx))
          (cong embed (sym (join-splitAt _ _ ix)))
          (boundContextBefore boundIx)))
  ... | inj₂ scopeIx =
    subst
      (λ result →
        Σ (Sources whole (proj₁ result)) λ sources →
        SourcesOrigin initial embed sources ×
          SourcesBefore (embed ix) sources)
      (sym
        (trans
          (cong (lookupOpWithInputs (alet bound scope))
            (sym (join-splitAt _ _ ix)))
          (lookupScopeOperation bound scope scopeIx)))
      (scopeContexts scopeIx ,
       (mapScopeOutputOrigins boundSources boundOrigins
          (scopeContexts scopeIx) (scopeContextOrigins scopeIx) ,
        subst
          (λ consumer →
            SourcesBefore consumer (scopeContexts scopeIx))
          (cong embed (sym (join-splitAt _ _ ix)))
          (scopeContextBefore scopeIx)))

  record TraceResult {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                     (l : L Γ τ n)
                     {Δ : ctxt} {outputs : List ATy'} {count : ℕ}
                     (program : L Δ outputs count)
                     (initial : Sources l Δ)
                     (embed : Fin count → Fin n) : Set where
    constructor traceResult
    field
      outputSources : Sources l outputs
      outputOrigins : SourcesOrigin initial embed outputSources
      operationContexts :
        (ix : Fin count) →
        Sources l (proj₁ (lookupOpWithInputs program ix))
      operationContextOrigins :
        (ix : Fin count) →
        SourcesOrigin initial embed (operationContexts ix)
      operationContextsBefore :
        (ix : Fin count) →
        SourcesBefore (embed ix) (operationContexts ix)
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

  operationSourcesOrigin :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ : ctxt} {k : ℕ} {outputs : List ATy'} {ix : Fin k} →
    (initial : Sources l Δ) → (embed : Fin k → Fin n) →
    (outputsMatch :
      outputs ≡ AOut (proj₁ (proj₂ (lookupOp l (embed ix))))) →
    (remaining : List ATy') →
    (embedMember : ∀ {a} → a ∈ remaining → a ∈ outputs) →
    SourcesOrigin initial embed
      (operationSourcesFrom (embed ix) outputs remaining
        outputsMatch embedMember)
  operationSourcesOrigin initial embed outputsMatch ε _ = origins[]
  operationSourcesOrigin {outputs = outputs} {ix = ix}
    initial embed outputsMatch (a ◅ remaining) embedMember =
      origins∷
        (operationOrigin ix outputs
          (embedMember (done refl ◅ ε)) outputsMatch)
        (operationSourcesOrigin initial embed outputsMatch remaining
          (λ member → embedMember (step _ ◅ member)))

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

  inputDependenciesStrong :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ Ξ : ctxt} {inputs : List ATy'} →
    AllIn Δ inputs → Weakening Δ Ξ → Sources l Ξ → Fin n →
    Data.List.List (Fin n × Fin n)
  inputDependenciesStrong all[] _ _ _ = Data.List.[]
  inputDependenciesStrong (all∷ ix rest) weakening sources consumer
    with sourceAt sources (weakenIdx ix weakening)
  ... | externalSource _ =
    inputDependenciesStrong rest weakening sources consumer
  ... | operationSource producer _ _ _ =
    (producer , consumer) Data.List.∷
    inputDependenciesStrong rest weakening sources consumer

  data EdgeInList {n : ℕ} (edge : Fin n × Fin n) :
       Data.List.List (Fin n × Fin n) → Set where
    edgeHere :
      ∀ {head rest} → edge ≡ head →
      EdgeInList edge (head Data.List.∷ rest)
    edgeThere :
      ∀ {head rest} → EdgeInList edge rest →
      EdgeInList edge (head Data.List.∷ rest)

  allInMember :
    {Δ : ctxt} {inputs : List ATy'} {a : ATy'} →
    AllIn Δ inputs → a ∈ inputs → a ∈ Δ
  allInMember (all∷ ix rest) (done refl ◅ _) = ix
  allInMember (all∷ ix rest) (step _ ◅ member) =
    allInMember rest member

  inputSourceAtStrong :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ Ξ : ctxt} {inputs : List ATy'} {a : ATy'} →
    (selected : AllIn Δ inputs) → (weakening : Weakening Δ Ξ) →
    Sources l Ξ → a ∈ inputs → ValueSource l a
  inputSourceAtStrong selected weakening sources member =
    sourceAt sources
      (weakenIdx (allInMember selected member) weakening)

  inputDependencyMemberStrong :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ Ξ : ctxt} {inputs : List ATy'} {a : ATy'} →
    {producer : Fin n} {outputs : List ATy'} →
    (selected : AllIn Δ inputs) → (weakening : Weakening Δ Ξ) →
    (sources : Sources l Ξ) → (consumer : Fin n) →
    (input : a ∈ inputs) →
    (output : a ∈ outputs) →
    (outputsMatch :
      outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
    inputSourceAtStrong selected weakening sources input ≡
      operationSource producer outputs output outputsMatch →
    EdgeInList (producer , consumer)
      (inputDependenciesStrong selected weakening sources consumer)
  inputDependencyMemberStrong {producer = producer} {outputs = outputs}
    (all∷ ix rest) weakening sources consumer
    (done refl ◅ _) output outputsMatch sourceMatch
    with sourceAt sources (weakenIdx ix weakening) | sourceMatch
  ... | externalSource _ | ()
  ... | operationSource .producer .outputs .output .outputsMatch | refl =
    edgeHere refl
  inputDependencyMemberStrong (all∷ ix rest) weakening sources consumer
    (step _ ◅ input) output outputsMatch sourceMatch
    with sourceAt sources (weakenIdx ix weakening)
  ... | externalSource _ =
    inputDependencyMemberStrong rest weakening sources consumer
      input output outputsMatch sourceMatch
  ... | operationSource _ _ _ _ =
    edgeThere
      (inputDependencyMemberStrong rest weakening sources consumer
        input output outputsMatch sourceMatch)
  inputDependencyMemberStrong all[] _ _ _ _ _ _ ()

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
    (sources : Sources whole Δ) →
    (embedOrder :
      ∀ {ix iy} → FinBefore ix iy →
      FinBefore (embed ix) (embed iy)) →
    ((ix : Fin k) → SourcesBefore (embed ix) sources) →
    TraceResult whole program sources embed
  traceProgram whole (var ix) embed _ sources embedOrder initialBefore =
    traceResult
      (sources∷ (sourceAt sources ix) sources[])
      (origins∷ (initialOrigin ix refl) origins[])
      (λ ())
      (λ ())
      (λ ())
      Data.List.[]
      Data.List.[]
  traceProgram whole (op {τ = ty} {Γ = inputContext} operation inputs)
    embed aligned sources embedOrder initialBefore =
    let consumer = embed zero
        outputsMatch =
          cong (λ found → AOut (proj₁ (proj₂ found))) (aligned zero)
    in
    traceResult
      (operationSources consumer (AOut ty) (sym outputsMatch))
      (operationSourcesOrigin {ix = zero} sources embed
        (sym outputsMatch) (AOut ty) (λ ix → ix))
      (λ { zero → sources })
      (λ { zero →
        sourcesOriginFrom sources embed sources
          (λ ix → ix) (λ ix → refl) })
      (λ { zero → initialBefore zero })
      (inputDependencies inputs sources consumer)
      (operationScalarDependencies operation sources consumer)
  traceProgram whole (alet {i = i} {j = j} bound scope)
    embed aligned sources embedOrder initialBefore
    with traceProgram whole bound
        (λ ix → embed (ix ↑ˡ j))
        (λ ix → trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
        sources
        (λ earlier → embedOrder (beforeLeft earlier))
        (λ ix → initialBefore (ix ↑ˡ j))
  ... | traceResult boundSources boundOrigins boundContexts
        boundContextOrigins boundContextBefore
        boundFusible boundInfusible
    with traceProgram whole scope
        (λ ix → embed (i ↑ʳ ix))
        (λ ix → trans (aligned (i ↑ʳ ix))
          (lookupScopeOperation bound scope ix))
      (appendSources boundSources sources)
        (λ earlier → embedOrder (beforeRight i earlier))
        (λ ix →
          appendSourcesBefore
            (sourcesBeforeFromOrigins boundOrigins
              (initialBefore (i ↑ʳ ix))
              (λ boundIx →
                embedOrder (beforeBoundScope boundIx ix)))
            (initialBefore (i ↑ʳ ix)))
  ... | traceResult scopeSources scopeOrigins scopeContexts
        scopeContextOrigins scopeContextBefore
        scopeFusible scopeInfusible =
    let contextsWithOrigins =
          appendOperationContextEvidence whole bound scope sources
            (λ ix → embed ix)
            boundSources boundOrigins boundContexts boundContextOrigins
            boundContextBefore scopeContexts scopeContextOrigins
            scopeContextBefore
    in traceResult scopeSources
         (mapScopeOutputOrigins boundSources boundOrigins
           scopeSources scopeOrigins)
         (λ ix → proj₁ (contextsWithOrigins ix))
         (λ ix → proj₁ (proj₂ (contextsWithOrigins ix)))
         (λ ix → proj₂ (proj₂ (contextsWithOrigins ix)))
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
    operationContextSourcesBefore :
      (ix : Fin n) →
      SourcesBefore ix (operationContexts ix)
    operationFusibleEdges :
      (ix : Fin n) → Data.List.List (Fin n × Fin n)
    fusibleEdges : Data.List.List (Fin n × Fin n)
    infusibleEdges : Data.List.List (Fin n × Fin n)

dataflowGraph :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → DataflowGraph l
dataflowGraph {n = n} l
  with traceProgram l l (λ ix → ix) (λ ix → refl)
    (inputSourcesFrom l _ (λ ix → ix))
    (λ earlier → earlier)
    (λ ix → inputSourcesBefore l _ (λ member → member) ix)
... | traceResult results _ contexts _ contextsBefore fusible infusible =
  record
    { resultSources = results
    ; operationContexts = contexts
    ; operationContextSourcesBefore = contextsBefore
    ; operationFusibleEdges = λ ix →
        let strong = proj₂ (proj₂ (lookupStrongOpWithInputs l ix))
        in inputDependenciesStrong
          (StrongOpWithInputs.inputs strong)
          (StrongOpWithInputs.inputWeakening strong)
          (contexts ix) ix
    ; fusibleEdges = fusible
    ; infusibleEdges = infusible
    }

data OperationEdgeInList {n : ℕ} (edge : Fin n × Fin n) :
     Data.List.List (Fin n × Fin n) → Set where
  operationEdgeHere :
    ∀ {head rest} → edge ≡ head →
    OperationEdgeInList edge (head Data.List.∷ rest)
  operationEdgeThere :
    ∀ {head rest} → OperationEdgeInList edge rest →
    OperationEdgeInList edge (head Data.List.∷ rest)

strongInputDependencies :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ Ξ : ctxt} {inputs : List ATy'} →
  AllIn Δ inputs → Weakening Δ Ξ → Sources l Ξ → Fin n →
  Data.List.List (Fin n × Fin n)
strongInputDependencies = inputDependenciesStrong

strongInputDependencyMember :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ Ξ : ctxt} {inputs : List ATy'} {a : ATy'} →
  {producer : Fin n} {outputs : List ATy'} →
  (selected : AllIn Δ inputs) → (weakening : Weakening Δ Ξ) →
  (sources : Sources l Ξ) → (consumer : Fin n) →
  (input : a ∈ inputs) →
  (output : a ∈ outputs) →
  (outputsMatch :
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  inputSourceAtStrong selected weakening sources input ≡
    operationSource producer outputs output outputsMatch →
  OperationEdgeInList (producer , consumer)
    (strongInputDependencies selected weakening sources consumer)
strongInputDependencyMember selected weakening sources consumer input output
  outputsMatch sourceMatch =
  convert (inputDependencyMemberStrong selected weakening sources consumer
    input output outputsMatch sourceMatch)
  where
  convert :
    ∀ {edge edges} →
    EdgeInList edge edges → OperationEdgeInList edge edges
  convert (edgeHere same) = operationEdgeHere same
  convert (edgeThere member) = operationEdgeThere (convert member)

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

finInListLiftSuccessor :
  {n : ℕ} {ix : Fin n} {indices : Data.List.List (Fin n)} →
  FinInList ix indices →
  FinInList (suc ix) (Data.List.map suc indices)
finInListLiftSuccessor (finHere refl) = finHere refl
finInListLiftSuccessor (finThere member) =
  finThere (finInListLiftSuccessor member)

mapShiftTabulateSuc :
  (offset shift : ℕ) →
  Data.List.map (λ ix → ix ↑ˡ shift) (Data.List.tabulate suc) ≡
  Data.List.map suc
    (Data.List.map (λ ix → ix ↑ˡ shift) (allFin offset))
mapShiftTabulateSuc offset shift =
  trans (map-tabulate suc (λ ix → ix ↑ˡ shift))
    (trans (cong Data.List.tabulate refl)
      (sym
        (trans
          (cong (Data.List.map suc)
            (map-tabulate (λ ix → ix) (λ ix → ix ↑ˡ shift)))
          (map-tabulate (λ ix → ix ↑ˡ shift) suc))))

priorOperationMember :
  {offset remaining : ℕ}
  {producer : Fin (offset Data.Nat.+ Data.Nat.suc remaining)} →
  FinBefore producer (offset ↑ʳ zero) →
  FinInList producer
    (Data.List.map (λ ix → ix ↑ˡ Data.Nat.suc remaining) (allFin offset))
priorOperationMember {offset = Data.Nat.zero} ()
priorOperationMember {offset = Data.Nat.suc offset}
  {producer = zero} beforeZero rewrite allFinSuccessor offset =
  finHere refl
priorOperationMember {offset = Data.Nat.suc offset}
  {remaining = remaining} {producer = suc producer} (beforeSuc earlier)
  rewrite allFinSuccessor offset =
  finThere
    (subst (FinInList (suc producer))
      (sym (mapShiftTabulateSuc offset (Data.Nat.suc remaining)))
      (finInListLiftSuccessor (priorOperationMember earlier)))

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
  (((ix : Fin n) →
      FusibleOrder s
        (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)) ×
   ((ix : Fin n) → InfusibleOrder s (operationInfusibleEdges l ix)))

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

analyze : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
          (l : L Γ τ n) → (s : Solution l) → Dec (Constraint l s)
analyze {n = n} l s =
  decideAnd
    (decideAllBounded n n (λ ix → toℕ (Solution.clusterOf s ix)))
    (decideAnd
      (decideAllFin n
        (λ ix →
          FusibleOrder s
            (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix))
        (λ ix →
          decideFusibleOrder s
            (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)))
      (decideAllFin n
        (λ ix → InfusibleOrder s (operationInfusibleEdges l ix))
        (λ ix → decideInfusibleOrder s (operationInfusibleEdges l ix)))
    )
