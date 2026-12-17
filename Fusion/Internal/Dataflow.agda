module Fusion.Internal.Dataflow where

import Relation.Binary.HeterogeneousEquality as H

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Fin using (Fin; join; splitAt; zero; suc; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (join-splitAt)
open import Data.List using (allFin)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.Decoration using (_◅◅◅_)
open import Data.Star.Environment using (lookup)
open import Data.Star.List using (List; _∷_)
open import Data.Star.Pointer using (done; step)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; subst; sym; trans)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal.Core
open import Fusion.Interpreters
open import Fusion.Dataflow public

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

sourceOriginAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ Ξ : ctxt} {k : ℕ}
  {initial : Sources l Δ} {embed : Fin k → Fin n}
  {sources : Sources l Ξ} {a : ATy'} →
  SourcesOrigin initial embed sources →
  (member : a ∈ Ξ) →
  SourceOrigin initial embed (sourceAt sources member)
sourceOriginAt (origins∷ origin _) (done refl ◅ ε) = origin
sourceOriginAt (origins∷ _ rest) (step _ ◅ member) =
  sourceOriginAt rest member

sourcesOriginFromAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ Ξ : ctxt} {k : ℕ}
  {initial : Sources l Δ} {embed : Fin k → Fin n}
  (sources : Sources l Ξ)
  (embedMember : ∀ {a} → a ∈ Ξ → a ∈ Δ) →
  (aligned :
    ∀ {a} (member : a ∈ Ξ) →
    sourceAt sources member ≡ sourceAt initial (embedMember member)) →
  {a : ATy'} → (member : a ∈ Ξ) →
  sourceOriginAt
    (sourcesOriginFrom initial embed sources embedMember aligned)
    member ≡
  initialOrigin (embedMember member) (aligned member)
sourcesOriginFromAt (sources∷ source rest) embedMember aligned
  (done refl ◅ ε) = refl
sourcesOriginFromAt (sources∷ source rest) embedMember aligned
  (step _ ◅ member) =
  sourcesOriginFromAt rest
    (λ selected → embedMember (step _ ◅ selected))
    (λ selected → aligned (step _ ◅ selected))
    member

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

record OperationEvaluation
       (entry : Σ ctxt λ Δ → Σ ATy λ τ →
         Op Δ τ × AllIn Δ (AIn τ)) : Set where
  field
    environment : Environment (proj₁ entry)
    output : fromATy'L (AOut (proj₁ (proj₂ entry)))
    correct :
      output ≡
      afun
        {proj₁ (proj₂ entry)}
        (⟦ proj₁ (proj₂ (proj₂ entry)) ⟧ₒ environment)
        (idxAll environment (proj₂ (proj₂ (proj₂ entry))))

record ProgramEvaluation
       {Γ : ctxt} {τ : List ATy'} {n : ℕ}
       (l : L Γ τ n) (env : Environment Γ) : Set where
  field
    entryAt :
      (ix : Fin n) →
      Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)
    evaluationAt :
      (ix : Fin n) → OperationEvaluation (entryAt ix)
    matchesAt :
      (ix : Fin n) → lookupOpWithInputs l ix ≡ entryAt ix

transportOperationEvaluation :
  {source target : Σ ctxt λ Δ → Σ ATy λ τ →
    Op Δ τ × AllIn Δ (AIn τ)} →
  target ≡ source →
  OperationEvaluation source → OperationEvaluation target
transportOperationEvaluation refl evaluation = evaluation

transportOperationEvaluationIrrelevant :
  {source target :
    Σ ctxt λ Δ → Σ ATy λ τ → Op Δ τ × AllIn Δ (AIn τ)} →
  (left right : target ≡ source) →
  (evaluation : OperationEvaluation source) →
  transportOperationEvaluation left evaluation ≡
  transportOperationEvaluation right evaluation
transportOperationEvaluationIrrelevant refl refl evaluation = refl

transportOperationEvaluationThrough :
  {target left right :
    Σ ctxt λ Δ → Σ ATy λ τ → Op Δ τ × AllIn Δ (AIn τ)} →
  (entryMatch : left ≡ right) →
  (toLeft : target ≡ left) → (toRight : target ≡ right) →
  (leftEvaluation : OperationEvaluation left) →
  (rightEvaluation : OperationEvaluation right) →
  leftEvaluation ≡
  subst OperationEvaluation (sym entryMatch) rightEvaluation →
  transportOperationEvaluation toLeft leftEvaluation ≡
  transportOperationEvaluation toRight rightEvaluation
transportOperationEvaluationThrough
  refl toLeft toRight leftEvaluation rightEvaluation evaluationMatch =
  trans
    (cong (transportOperationEvaluation toLeft) evaluationMatch)
    (transportOperationEvaluationIrrelevant
      toLeft toRight rightEvaluation)

lookupTransportOperationEvaluation :
  {source target :
    Σ ctxt λ Δ → Σ ATy λ τ → Op Δ τ × AllIn Δ (AIn τ)} →
  (match : target ≡ source) →
  (evaluation : OperationEvaluation source) →
  {a : ATy'} → (member : a ∈ proj₁ target) →
  lookup ATy'
    (OperationEvaluation.environment
      (transportOperationEvaluation match evaluation))
    member ≡
  lookup ATy'
    (OperationEvaluation.environment evaluation)
    (subst (λ entry → a ∈ proj₁ entry) match member)
lookupTransportOperationEvaluation refl evaluation member = refl

valueAt :
  {Γ : ctxt} {a : ATy'} →
  fromATy'L Γ → a ∈ Γ → fromATy' a
valueAt (x , _) (done refl ◅ _) = x
valueAt (_ , values) (step _ ◅ member) = valueAt values member

lookupOperationEvaluation :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  {l : L Γ τ n} {env : Environment Γ} {a : ATy'} →
  (evaluation : ProgramEvaluation l env) → (ix : Fin n) →
  a ∈ proj₁ (lookupOpWithInputs l ix) → fromATy' a
lookupOperationEvaluation {env = env} {a = a} evaluation ix member =
  lookup ATy'
    (OperationEvaluation.environment
      (ProgramEvaluation.evaluationAt evaluation ix))
    (subst
      (λ entry → a ∈ proj₁ entry)
      (ProgramEvaluation.matchesAt evaluation ix)
      member)

sourceValue :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} {l : L Γ τ n} →
  (env : Environment Γ) → (evaluation : ProgramEvaluation l env) →
  ValueSource l a → fromATy' a
sourceValue env evaluation (externalSource member) =
  lookup ATy' env member
sourceValue env evaluation
  (operationSource ix outputs member outputsMatch) =
  valueAt
    (subst fromATy'L (sym outputsMatch)
      (OperationEvaluation.output
        (transportOperationEvaluation
          (ProgramEvaluation.matchesAt evaluation ix)
          (ProgramEvaluation.evaluationAt evaluation ix))))
    member

alignedOperationEvaluation :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
  {Δ : ctxt} {outputs : List ATy'} {k : ℕ}
  {program : L Δ outputs k} {embed : Fin k → Fin n} →
  (aligned :
    (ix : Fin k) →
    lookupOpWithInputs whole (embed ix) ≡
    lookupOpWithInputs program ix) →
  (env : Environment Δ) →
  (evaluation : ProgramEvaluation program env) →
  (ix : Fin k) →
  OperationEvaluation (lookupOpWithInputs whole (embed ix))
alignedOperationEvaluation aligned env evaluation ix =
  transportOperationEvaluation
    (trans (aligned ix) (ProgramEvaluation.matchesAt evaluation ix))
    (ProgramEvaluation.evaluationAt evaluation ix)

originValue :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
  {Δ : ctxt} {outputs : List ATy'} {k : ℕ}
  {program : L Δ outputs k} {initial : Sources whole Δ}
  {embed : Fin k → Fin n} {a : ATy'} {source : ValueSource whole a} →
  (aligned :
    (ix : Fin k) →
    lookupOpWithInputs whole (embed ix) ≡
    lookupOpWithInputs program ix) →
  (env : Environment Δ) →
  (evaluation : ProgramEvaluation program env) →
  SourceOrigin initial embed source → fromATy' a
originValue {whole = whole} {program = program} {embed = embed}
  aligned env evaluation
  (initialOrigin member sourceMatch) =
  lookup ATy' env member
originValue {whole = whole} {program = program} {embed = embed}
  aligned env evaluation
  (operationOrigin ix outputs member outputsMatch) =
  valueAt
    (subst fromATy'L (sym outputsMatch)
      (OperationEvaluation.output
        (alignedOperationEvaluation
          {whole = whole} {program = program} {embed = embed}
          aligned env evaluation ix)))
    member

originValues :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
  {Δ Ξ : ctxt} {outputs : List ATy'} {k : ℕ}
  {program : L Δ outputs k} {initial : Sources whole Δ}
  {embed : Fin k → Fin n} {sources : Sources whole Ξ} →
  (aligned :
    (ix : Fin k) →
    lookupOpWithInputs whole (embed ix) ≡
    lookupOpWithInputs program ix) →
  (env : Environment Δ) →
  (evaluation : ProgramEvaluation program env) →
  SourcesOrigin initial embed sources → fromATy'L Ξ
originValues aligned env evaluation origins[] = tt
originValues aligned env evaluation (origins∷ origin rest) =
  originValue aligned env evaluation origin ,
  originValues aligned env evaluation rest

selectValues :
  {Γ Δ : ctxt} →
  fromATy'L Γ → (embed : ∀ {a} → a ∈ Δ → a ∈ Γ) →
  fromATy'L Δ
selectValues {Δ = ε} values embed = tt
selectValues {Δ = _ ◅ Δ} values embed =
  valueAt values (embed (done refl ◅ ε)) ,
  selectValues values (λ member → embed (step _ ◅ member))

selectValuesStep :
  {a : ATy'} {Γ Δ : ctxt} →
  (head : fromATy' a) → (values : fromATy'L Γ) →
  (embed : ∀ {b} → b ∈ Δ → b ∈ Γ) →
  selectValues (head , values) (λ member → step _ ◅ embed member) ≡
  selectValues values embed
selectValuesStep {Δ = ε} head values embed = refl
selectValuesStep {Δ = _ ◅ Δ} head values embed =
  cong
    (valueAt values (embed (done refl ◅ ε)) ,_)
    (selectValuesStep head values
      (λ member → embed (step _ ◅ member)))

selectValuesIdentity :
  {Γ : ctxt} → (values : fromATy'L Γ) →
  selectValues values (λ member → member) ≡ values
selectValuesIdentity {ε} tt = refl
selectValuesIdentity {_ ◅ _} (value , values) =
  cong (value ,_)
    (trans
      (selectValuesStep value values (λ member → member))
      (selectValuesIdentity values))

operationOutputTransport :
  {source target :
    Σ ctxt λ Δ → Σ ATy λ τ → Op Δ τ × AllIn Δ (AIn τ)} →
  (match : target ≡ source) →
  (evaluation : OperationEvaluation source) →
  subst fromATy'L
    (cong (λ entry → AOut (proj₁ (proj₂ entry))) match)
    (OperationEvaluation.output
      (transportOperationEvaluation match evaluation)) ≡
  OperationEvaluation.output evaluation
operationOutputTransport refl evaluation = refl

substDoubleSym :
  {A : Set} {P : A → Set} {x y : A}
  (match : x ≡ y) → (value : P x) →
  subst P (sym (sym match)) value ≡ subst P match value
substDoubleSym refl value = refl

substIrrelevant :
  {A : Set} {P : A → Set} {x y : A} →
  (left right : x ≡ y) → (value : P x) →
  subst P left value ≡ subst P right value
substIrrelevant refl refl value = refl

transRightIdentity :
  {A : Set} {x y : A} → (match : x ≡ y) →
  trans match refl ≡ match
transRightIdentity refl = refl

evaluateAletEntry :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  {env : Environment Γ} →
  (boundEvaluation : ProgramEvaluation bound env) →
  (scopeEvaluation :
    ProgramEvaluation scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)) →
  (ix : Fin (i Data.Nat.+ j)) →
  Σ ctxt λ Δ → Σ ATy λ ty → Op Δ ty × AllIn Δ (AIn ty)
evaluateAletEntry {i = i}
  bound scope boundEvaluation scopeEvaluation ix
  with splitAt i ix
... | inj₁ boundIx =
  ProgramEvaluation.entryAt boundEvaluation boundIx
... | inj₂ scopeIx =
  ProgramEvaluation.entryAt scopeEvaluation scopeIx

evaluateAletEvaluation :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  {env : Environment Γ} →
  (boundEvaluation : ProgramEvaluation bound env) →
  (scopeEvaluation :
    ProgramEvaluation scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)) →
  (ix : Fin (i Data.Nat.+ j)) →
  OperationEvaluation
    (evaluateAletEntry bound scope
      boundEvaluation scopeEvaluation ix)
evaluateAletEvaluation {i = i}
  bound scope boundEvaluation scopeEvaluation ix
  with splitAt i ix
... | inj₁ boundIx =
  ProgramEvaluation.evaluationAt boundEvaluation boundIx
... | inj₂ scopeIx =
  ProgramEvaluation.evaluationAt scopeEvaluation scopeIx

evaluateAletMatches :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  {env : Environment Γ} →
  (boundEvaluation : ProgramEvaluation bound env) →
  (scopeEvaluation :
    ProgramEvaluation scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)) →
  (ix : Fin (i Data.Nat.+ j)) →
  lookupOpWithInputs (alet bound scope) ix ≡
  evaluateAletEntry bound scope boundEvaluation scopeEvaluation ix
evaluateAletMatches {i = i}
  bound scope boundEvaluation scopeEvaluation ix
  with splitAt i ix
... | inj₁ boundIx =
  ProgramEvaluation.matchesAt boundEvaluation boundIx
... | inj₂ scopeIx =
  ProgramEvaluation.matchesAt scopeEvaluation scopeIx

evaluateProgram :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  ProgramEvaluation l env
evaluateProgram (var _) env =
  record
    { entryAt = λ ()
    ; evaluationAt = λ ()
    ; matchesAt = λ ()
    }
evaluateProgram (op {τ = ty} operation inputs) env =
  record
    { entryAt = λ { zero → _ , ty , operation , inputs }
    ; evaluationAt = λ
        { zero → record
            { environment = env
            ; output =
                afun {ty} (⟦ operation ⟧ₒ env) (idxAll env inputs)
            ; correct = refl
            }
        }
    ; matchesAt = λ { zero → refl }
    }
evaluateProgram (alet bound scope) env =
  let boundEvaluation = evaluateProgram bound env
      scopeEvaluation =
        evaluateProgram scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)
  in record
    { entryAt =
        evaluateAletEntry bound scope
          boundEvaluation scopeEvaluation
    ; evaluationAt =
        evaluateAletEvaluation bound scope
          boundEvaluation scopeEvaluation
    ; matchesAt =
        evaluateAletMatches bound scope
          boundEvaluation scopeEvaluation
    }

evaluateAletBoundEntry :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  (env : Environment Γ) → (ix : Fin i) →
  ProgramEvaluation.entryAt
    (evaluateProgram (alet bound scope) env) (ix ↑ˡ j) ≡
  ProgramEvaluation.entryAt (evaluateProgram bound env) ix
evaluateAletBoundEntry {i = i} {j = j} bound scope env ix
  rewrite splitAtBoundEmbedding i j ix = refl

evaluateAletScopeEntry :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  (env : Environment Γ) → (ix : Fin j) →
  ProgramEvaluation.entryAt
    (evaluateProgram (alet bound scope) env) (i ↑ʳ ix) ≡
  ProgramEvaluation.entryAt
    (evaluateProgram scope
      (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
    ix
evaluateAletScopeEntry {i = i} {j = j} bound scope env ix
  rewrite splitAtScopeEmbedding i j ix = refl

evaluateAletBoundEvaluation :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  (env : Environment Γ) → (ix : Fin i) →
  ProgramEvaluation.evaluationAt
    (evaluateProgram (alet bound scope) env) (ix ↑ˡ j) ≡
  subst OperationEvaluation
    (sym (evaluateAletBoundEntry bound scope env ix))
    (ProgramEvaluation.evaluationAt (evaluateProgram bound env) ix)
evaluateAletBoundEvaluation {i = i} {j = j} bound scope env ix
  rewrite splitAtBoundEmbedding i j ix = refl

evaluateAletScopeEvaluation :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  (env : Environment Γ) → (ix : Fin j) →
  ProgramEvaluation.evaluationAt
    (evaluateProgram (alet bound scope) env) (i ↑ʳ ix) ≡
  subst OperationEvaluation
    (sym (evaluateAletScopeEntry bound scope env ix))
    (ProgramEvaluation.evaluationAt
      (evaluateProgram scope
        (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
      ix)
evaluateAletScopeEvaluation {i = i} {j = j} bound scope env ix
  rewrite splitAtScopeEmbedding i j ix = refl

lookupAletBoundSplit :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  (ix : Fin (i Data.Nat.+ j)) → (boundIx : Fin i) →
  splitAt i ix ≡ inj₁ boundIx →
  lookupOpWithInputs (alet bound scope) ix ≡
  lookupOpWithInputs bound boundIx
lookupAletBoundSplit bound scope ix boundIx splitMatch
  rewrite splitMatch = refl

entryAletBoundSplit :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  {env : Environment Γ} →
  (boundEvaluation : ProgramEvaluation bound env) →
  (scopeEvaluation :
    ProgramEvaluation scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)) →
  (ix : Fin (i Data.Nat.+ j)) → (boundIx : Fin i) →
  splitAt i ix ≡ inj₁ boundIx →
  evaluateAletEntry bound scope boundEvaluation scopeEvaluation ix ≡
  ProgramEvaluation.entryAt boundEvaluation boundIx
entryAletBoundSplit bound scope boundEvaluation scopeEvaluation
  ix boundIx splitMatch
  rewrite splitMatch = refl

evaluationAletBoundSplit :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  {env : Environment Γ} →
  (boundEvaluation : ProgramEvaluation bound env) →
  (scopeEvaluation :
    ProgramEvaluation scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)) →
  (ix : Fin (i Data.Nat.+ j)) → (boundIx : Fin i) →
  (splitMatch : splitAt i ix ≡ inj₁ boundIx) →
  evaluateAletEvaluation bound scope boundEvaluation scopeEvaluation ix
    H.≅
  ProgramEvaluation.evaluationAt boundEvaluation boundIx
evaluationAletBoundSplit bound scope boundEvaluation scopeEvaluation
  ix boundIx splitMatch
  rewrite splitMatch = H.refl

lookupAletScopeSplit :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  (ix : Fin (i Data.Nat.+ j)) → (scopeIx : Fin j) →
  splitAt i ix ≡ inj₂ scopeIx →
  lookupOpWithInputs (alet bound scope) ix ≡
  lookupOpWithInputs scope scopeIx
lookupAletScopeSplit bound scope ix scopeIx splitMatch
  rewrite splitMatch = refl

entryAletScopeSplit :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  {env : Environment Γ} →
  (boundEvaluation : ProgramEvaluation bound env) →
  (scopeEvaluation :
    ProgramEvaluation scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)) →
  (ix : Fin (i Data.Nat.+ j)) → (scopeIx : Fin j) →
  splitAt i ix ≡ inj₂ scopeIx →
  evaluateAletEntry bound scope boundEvaluation scopeEvaluation ix ≡
  ProgramEvaluation.entryAt scopeEvaluation scopeIx
entryAletScopeSplit bound scope boundEvaluation scopeEvaluation
  ix scopeIx splitMatch
  rewrite splitMatch = refl

evaluationAletScopeSplit :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ} →
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  {env : Environment Γ} →
  (boundEvaluation : ProgramEvaluation bound env) →
  (scopeEvaluation :
    ProgramEvaluation scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)) →
  (ix : Fin (i Data.Nat.+ j)) → (scopeIx : Fin j) →
  (splitMatch : splitAt i ix ≡ inj₂ scopeIx) →
  evaluateAletEvaluation bound scope boundEvaluation scopeEvaluation ix
    H.≅
  ProgramEvaluation.evaluationAt scopeEvaluation scopeIx
evaluationAletScopeSplit bound scope boundEvaluation scopeEvaluation
  ix scopeIx splitMatch
  rewrite splitMatch = H.refl

rawOperationLookup :
  {entry : Σ ctxt λ Δ → Σ ATy λ ty →
    Op Δ ty × AllIn Δ (AIn ty)}
  {a : ATy'} →
  OperationEvaluation entry → a ∈ proj₁ entry → fromATy' a
rawOperationLookup evaluation member =
  lookup ATy' (OperationEvaluation.environment evaluation) member

rawOperationLookupH :
  {left right :
    Σ ctxt λ Δ → Σ ATy λ ty → Op Δ ty × AllIn Δ (AIn ty)}
  {a : ATy'} →
  left ≡ right →
  {leftEvaluation : OperationEvaluation left}
  {rightEvaluation : OperationEvaluation right} →
  leftEvaluation H.≅ rightEvaluation →
  {leftMember : a ∈ proj₁ left} {rightMember : a ∈ proj₁ right} →
  leftMember H.≅ rightMember →
  rawOperationLookup leftEvaluation leftMember H.≅
  rawOperationLookup rightEvaluation rightMember
rawOperationLookupH refl H.refl H.refl = H.refl

operationLookupAletBoundSplit :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ}
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  (env : Environment Γ) →
  (ix : Fin (i Data.Nat.+ j)) → (boundIx : Fin i) →
  (splitMatch : splitAt i ix ≡ inj₁ boundIx) →
  {a : ATy'} →
  (member : a ∈ proj₁ (lookupOpWithInputs (alet bound scope) ix)) →
  lookupOperationEvaluation
    (evaluateProgram (alet bound scope) env) ix member ≡
  lookupOperationEvaluation (evaluateProgram bound env) boundIx
    (subst
      (λ entry → a ∈ proj₁ entry)
      (lookupAletBoundSplit bound scope ix boundIx splitMatch)
      member)
operationLookupAletBoundSplit
  bound scope env ix boundIx splitMatch {a = a} member =
  let fullEvaluation = evaluateProgram (alet bound scope) env
      childEvaluation = evaluateProgram bound env
      entryMatch =
        entryAletBoundSplit bound scope
          childEvaluation
          (evaluateProgram scope
            (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
          ix boundIx splitMatch
      evaluationMatch =
        evaluationAletBoundSplit bound scope
          childEvaluation
          (evaluateProgram scope
            (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
          ix boundIx splitMatch
      operationMatch =
        lookupAletBoundSplit bound scope ix boundIx splitMatch
      rawFullMember =
        subst (λ entry → a ∈ proj₁ entry)
          (ProgramEvaluation.matchesAt fullEvaluation ix)
          member
      childMember =
        subst (λ entry → a ∈ proj₁ entry) operationMatch member
      rawChildMember =
        subst (λ entry → a ∈ proj₁ entry)
          (ProgramEvaluation.matchesAt childEvaluation boundIx)
          childMember
      memberMatch =
        H.trans
          (H.≡-subst-removable
            (λ entry → a ∈ proj₁ entry)
            (ProgramEvaluation.matchesAt fullEvaluation ix)
            member)
          (H.sym
            (H.trans
              (H.≡-subst-removable
                (λ entry → a ∈ proj₁ entry)
                (ProgramEvaluation.matchesAt childEvaluation boundIx)
                childMember)
              (H.≡-subst-removable
                (λ entry → a ∈ proj₁ entry)
                operationMatch member)))
  in H.≅-to-≡
       (rawOperationLookupH entryMatch evaluationMatch memberMatch)

operationLookupAletScopeSplit :
  {Γ : ctxt} {τ σ : List ATy'} {i j : ℕ}
  (bound : L Γ σ i) → (scope : L (σ ◅◅ Γ) τ j) →
  (env : Environment Γ) →
  (ix : Fin (i Data.Nat.+ j)) → (scopeIx : Fin j) →
  (splitMatch : splitAt i ix ≡ inj₂ scopeIx) →
  {a : ATy'} →
  (member : a ∈ proj₁ (lookupOpWithInputs (alet bound scope) ix)) →
  lookupOperationEvaluation
    (evaluateProgram (alet bound scope) env) ix member ≡
  lookupOperationEvaluation
    (evaluateProgram scope
      (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
    scopeIx
    (subst
      (λ entry → a ∈ proj₁ entry)
      (lookupAletScopeSplit bound scope ix scopeIx splitMatch)
      member)
operationLookupAletScopeSplit
  bound scope env ix scopeIx splitMatch {a = a} member =
  let fullEvaluation = evaluateProgram (alet bound scope) env
      childEvaluation =
        evaluateProgram scope
          (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)
      entryMatch =
        entryAletScopeSplit bound scope
          (evaluateProgram bound env) childEvaluation
          ix scopeIx splitMatch
      evaluationMatch =
        evaluationAletScopeSplit bound scope
          (evaluateProgram bound env) childEvaluation
          ix scopeIx splitMatch
      operationMatch =
        lookupAletScopeSplit bound scope ix scopeIx splitMatch
      rawFullMember =
        subst (λ entry → a ∈ proj₁ entry)
          (ProgramEvaluation.matchesAt fullEvaluation ix)
          member
      childMember =
        subst (λ entry → a ∈ proj₁ entry) operationMatch member
      rawChildMember =
        subst (λ entry → a ∈ proj₁ entry)
          (ProgramEvaluation.matchesAt childEvaluation scopeIx)
          childMember
      memberMatch =
        H.trans
          (H.≡-subst-removable
            (λ entry → a ∈ proj₁ entry)
            (ProgramEvaluation.matchesAt fullEvaluation ix)
            member)
          (H.sym
            (H.trans
              (H.≡-subst-removable
                (λ entry → a ∈ proj₁ entry)
                (ProgramEvaluation.matchesAt childEvaluation scopeIx)
                childMember)
              (H.≡-subst-removable
                (λ entry → a ∈ proj₁ entry)
                operationMatch member)))
  in H.≅-to-≡
       (rawOperationLookupH entryMatch evaluationMatch memberMatch)

boundAlignedOperationEvaluation :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
  {Δ : ctxt} {σ ρ : List ATy'} {i j : ℕ}
  (bound : L Δ σ i) → (scope : L (σ ◅◅ Δ) ρ j) →
  (embed : Fin (i Data.Nat.+ j) → Fin n) →
  (aligned :
    (ix : Fin (i Data.Nat.+ j)) →
    lookupOpWithInputs whole (embed ix) ≡
    lookupOpWithInputs (alet bound scope) ix) →
  (env : Environment Δ) → (ix : Fin i) →
  alignedOperationEvaluation
    {whole = whole} {program = alet bound scope} {embed = embed}
    aligned env
    (evaluateProgram (alet bound scope) env) (ix ↑ˡ j) ≡
  alignedOperationEvaluation
    {whole = whole} {program = bound}
    {embed = λ operation → embed (operation ↑ˡ j)}
    (λ operation →
      trans (aligned (operation ↑ˡ j))
        (lookupBoundOperation bound scope operation))
    env (evaluateProgram bound env) ix
boundAlignedOperationEvaluation {whole = whole}
  bound scope embed aligned env ix =
  let fullEvaluation =
        alignedOperationEvaluation
          {whole = whole} {program = alet bound scope} {embed = embed}
          aligned env (evaluateProgram (alet bound scope) env) (ix ↑ˡ _)
      boundEvaluation =
        alignedOperationEvaluation
          {whole = whole} {program = bound}
          {embed = λ operation → embed (operation ↑ˡ _)}
          (λ operation →
            trans (aligned (operation ↑ˡ _))
              (lookupBoundOperation bound scope operation))
          env (evaluateProgram bound env) ix
  in
  transportOperationEvaluationThrough
    (evaluateAletBoundEntry bound scope env ix)
    (trans (aligned (ix ↑ˡ _))
      (ProgramEvaluation.matchesAt
        (evaluateProgram (alet bound scope) env) (ix ↑ˡ _)))
    (trans
      (trans (aligned (ix ↑ˡ _))
        (lookupBoundOperation bound scope ix))
      (ProgramEvaluation.matchesAt (evaluateProgram bound env) ix))
    (ProgramEvaluation.evaluationAt
      (evaluateProgram (alet bound scope) env) (ix ↑ˡ _))
    (ProgramEvaluation.evaluationAt (evaluateProgram bound env) ix)
    (evaluateAletBoundEvaluation bound scope env ix)

scopeAlignedOperationEvaluation :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
  {Δ : ctxt} {σ ρ : List ATy'} {i j : ℕ}
  (bound : L Δ σ i) → (scope : L (σ ◅◅ Δ) ρ j) →
  (embed : Fin (i Data.Nat.+ j) → Fin n) →
  (aligned :
    (ix : Fin (i Data.Nat.+ j)) →
    lookupOpWithInputs whole (embed ix) ≡
    lookupOpWithInputs (alet bound scope) ix) →
  (env : Environment Δ) → (ix : Fin j) →
  alignedOperationEvaluation
    {whole = whole} {program = alet bound scope} {embed = embed}
    aligned env
    (evaluateProgram (alet bound scope) env) (i ↑ʳ ix) ≡
  alignedOperationEvaluation
    {whole = whole} {program = scope}
    {embed = λ operation → embed (i ↑ʳ operation)}
    (λ operation →
      trans (aligned (i ↑ʳ operation))
        (lookupScopeOperation bound scope operation))
    (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)
    (evaluateProgram scope
      (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
    ix
scopeAlignedOperationEvaluation
  {whole = whole} {i = i} bound scope embed aligned env ix =
  let fullEvaluation =
        alignedOperationEvaluation
          {whole = whole} {program = alet bound scope} {embed = embed}
          aligned env (evaluateProgram (alet bound scope) env) (i ↑ʳ ix)
      scopeEnvironment =
        toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env
      scopeEvaluation =
        alignedOperationEvaluation
          {whole = whole} {program = scope}
          {embed = λ operation → embed (i ↑ʳ operation)}
          (λ operation →
            trans (aligned (i ↑ʳ operation))
              (lookupScopeOperation bound scope operation))
          scopeEnvironment (evaluateProgram scope scopeEnvironment) ix
  in
  transportOperationEvaluationThrough
    (evaluateAletScopeEntry bound scope env ix)
    (trans (aligned (i ↑ʳ ix))
      (ProgramEvaluation.matchesAt
        (evaluateProgram (alet bound scope) env) (i ↑ʳ ix)))
    (trans
      (trans (aligned (i ↑ʳ ix))
        (lookupScopeOperation bound scope ix))
      (ProgramEvaluation.matchesAt
        (evaluateProgram scope scopeEnvironment) ix))
    (ProgramEvaluation.evaluationAt
      (evaluateProgram (alet bound scope) env) (i ↑ʳ ix))
    (ProgramEvaluation.evaluationAt
      (evaluateProgram scope scopeEnvironment) ix)
    (evaluateAletScopeEvaluation bound scope env ix)

private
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

  inputSourceAt :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ : ctxt} {a : ATy'} →
    (embed : ∀ {b} → b ∈ Δ → b ∈ Γ) →
    (member : a ∈ Δ) →
    sourceAt (inputSourcesFrom l Δ embed) member ≡
    externalSource (embed member)
  inputSourceAt {Δ = _ ◅ _} embed (done refl ◅ ε) = refl
  inputSourceAt {Δ = _ ◅ Δ} embed (step _ ◅ member) =
    inputSourceAt (λ selected → embed (step _ ◅ selected)) member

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
    {Δ : ctxt} {initial : Sources l Δ}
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
    (ix : a ∈ (Β ◅◅ Δ)) →
    SourceOrigin initial embed
      (sourceAt (appendSources bound initial) ix)
  appendSourceOrigin sources[] origins[] ix =
    initialOrigin ix refl
  appendSourceOrigin (sources∷ source bound) (origins∷ origin origins)
    (done refl ◅ _) = mapBoundSourceOrigin origin
  appendSourceOrigin (sources∷ source bound) (origins∷ _ origins)
    (step _ ◅ ix) =
      appendSourceOrigin bound origins ix

  mapScopeSourceOrigin :
    {Γ : ctxt} {τ : List ATy'} {n i j : ℕ} {l : L Γ τ n}
    {Δ Β : ctxt} {initial : Sources l Δ}
    {embed : Fin (i Data.Nat.+ j) → Fin n}
    {a : ATy'} {source : ValueSource l a} →
    (bound : Sources l Β) →
    SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) bound →
    SourceOrigin
      (appendSources bound initial)
      (λ ix → embed (i ↑ʳ ix))
      source →
    SourceOrigin initial embed source
  mapScopeSourceOrigin {initial = initial} {embed = embed}
    bound boundOrigins (initialOrigin ix sourceMatch) =
    subst (SourceOrigin initial embed)
      (sym sourceMatch)
      (appendSourceOrigin bound boundOrigins ix)
  mapScopeSourceOrigin {i = i}
    bound boundOrigins
    (operationOrigin ix outputs member outputsMatch) =
    operationOrigin (i ↑ʳ ix) outputs member outputsMatch

  mapScopeOutputOrigins :
    {Γ : ctxt} {τ : List ATy'} {n i j : ℕ} {l : L Γ τ n}
    {Δ Β : ctxt} {initial : Sources l Δ}
    {embed : Fin (i Data.Nat.+ j) → Fin n}
    {outContext : ctxt}
    (bound : Sources l Β) →
    SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) bound →
    (scopeOutputs : Sources l outContext) →
    SourcesOrigin (appendSources bound initial)
      (λ ix → embed (i ↑ʳ ix)) scopeOutputs →
    SourcesOrigin initial embed scopeOutputs
  mapScopeOutputOrigins bound boundOrigins sources[] origins[] =
    origins[]
  mapScopeOutputOrigins bound boundOrigins
    (sources∷ source scopeRest) (origins∷ origin rest) =
    origins∷ (mapScopeSourceOrigin bound boundOrigins origin)
      (mapScopeOutputOrigins bound boundOrigins scopeRest rest)

  appendOperationContextAt :
    {Ω : ctxt} {ρ : List ATy'} {n i j : ℕ}
    {boundInputs : ctxt} {boundOutputs scopeOutputs : List ATy'} →
    (whole : L Ω ρ n) →
    (bound : L boundInputs boundOutputs i) →
    (scope : L (boundOutputs ◅◅ boundInputs) scopeOutputs j) →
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
    (split : Fin i ⊎ Fin j) → splitAt i ix ≡ split →
    Σ (Sources whole
      (proj₁ (lookupOpWithInputs (alet bound scope) ix))) λ sources →
    SourcesOrigin initial embed sources ×
      SourcesBefore (embed ix) sources
  appendOperationContextAt {i = i} {j = j}
    whole bound scope initial embed
    boundSources boundOrigins boundContexts boundContextOrigins
    boundContextBefore scopeContexts scopeContextOrigins
    scopeContextBefore ix (inj₁ boundIx) splitMatch = let
    indexMatch : (boundIx ↑ˡ j) ≡ ix
    indexMatch = trans (sym (cong (join i j) splitMatch)) (join-splitAt i j ix)
    in
    subst
      (λ Z →
        Σ (Sources whole Z) (λ sources →
          SourcesOrigin initial embed sources ×
          SourcesBefore (embed ix) sources))
      (sym (cong proj₁
        (lookupAletBoundSplit bound scope ix boundIx splitMatch)))
      (boundContexts boundIx ,
       (mapBoundSourcesOrigin (boundContexts boundIx)
          (boundContextOrigins boundIx) ,
        subst
          (λ consumer →
            SourcesBefore consumer (boundContexts boundIx))
          (cong embed indexMatch)
          (boundContextBefore boundIx)))
  appendOperationContextAt {i = i} {j = j}
    whole bound scope initial embed
    boundSources boundOrigins boundContexts boundContextOrigins
    boundContextBefore scopeContexts scopeContextOrigins
    scopeContextBefore ix (inj₂ scopeIx) splitMatch = let
    indexMatch : (i ↑ʳ scopeIx) ≡ ix
    indexMatch = trans (sym (cong (join i j) splitMatch)) (join-splitAt i j ix)
    in
    subst
      (λ Z →
        Σ (Sources whole Z) (λ sources →
          SourcesOrigin initial embed sources ×
          SourcesBefore (embed ix) sources))
      (sym (cong proj₁
        (lookupAletScopeSplit bound scope ix scopeIx splitMatch)))
      (scopeContexts scopeIx ,
       (mapScopeOutputOrigins boundSources boundOrigins
          (scopeContexts scopeIx) (scopeContextOrigins scopeIx) ,
        subst
          (λ consumer →
            SourcesBefore consumer (scopeContexts scopeIx))
          (cong embed indexMatch)
          (scopeContextBefore scopeIx)))

  split-transport :
    {A B : Set} {u v : A} (F : (x : A) → u ≡ x → B) (e : u ≡ v) →
    F u refl ≡ F v e
  split-transport F refl = refl

  subst-member-back :
    {A : Set} {f : A → List ATy'} {x y : A} {a : ATy'} →
    (L : x ≡ y) → (m : a ∈ f x) →
    subst (λ Z → a ∈ Z) (sym (cong f L))
      (subst (λ e → a ∈ f e) L m) ≡ m
  subst-member-back refl m = refl

  subst-origin-value :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    {Δ : ctxt} {outputs : List ATy'} {k : ℕ}
    {program : L Δ outputs k} {initial : Sources whole Δ}
    {embed : Fin k → Fin n} {ix : Fin k} {a : ATy'}
    {Z0 Z1 : List ATy'} →
    (aligned :
      (op : Fin k) →
      lookupOpWithInputs whole (embed op) ≡
      lookupOpWithInputs program op) →
    (env : Environment Δ) →
    (evaluation : ProgramEvaluation program env) →
    (eq : Z0 ≡ Z1) →
    (triple :
      Σ (Sources whole Z0) (λ s →
        SourcesOrigin initial embed s ×
        SourcesBefore (embed ix) s)) →
    (m0 : a ∈ Z0) → (m1 : a ∈ Z1) →
    subst (λ Z → a ∈ Z) eq m0 ≡ m1 →
    originValue aligned env evaluation
      (sourceOriginAt
        (proj₁ (proj₂
          (subst
            (λ Z → Σ (Sources whole Z) (λ s →
              SourcesOrigin initial embed s ×
              SourcesBefore (embed ix) s))
            eq triple)))
        m1)
    ≡ originValue aligned env evaluation
        (sourceOriginAt (proj₁ (proj₂ triple)) m0)
  subst-origin-value aligned env evaluation refl triple m0 .m0 refl = refl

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

  operationOriginsValues :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ : ctxt} {outputsₚ : List ATy'} {k : ℕ}
    {program : L Δ outputsₚ k}
    {initial : Sources l Δ} {embed : Fin k → Fin n}
    (aligned :
      (ix : Fin k) →
      lookupOpWithInputs l (embed ix) ≡
      lookupOpWithInputs program ix) →
    (env : Environment Δ) →
    (evaluation : ProgramEvaluation program env) →
    (ix : Fin k) → (outputs remaining : List ATy') →
    (outputsMatch :
      outputs ≡ AOut (proj₁ (proj₂ (lookupOp l (embed ix))))) →
    (embedMember : ∀ {a} → a ∈ remaining → a ∈ outputs) →
    originValues aligned env evaluation
      (operationSourcesOrigin {ix = ix}
        initial embed outputsMatch remaining embedMember) ≡
    selectValues
      (subst fromATy'L (sym outputsMatch)
        (OperationEvaluation.output
          (alignedOperationEvaluation
            {whole = l} {program = program} {embed = embed}
            aligned env evaluation ix)))
      embedMember
  operationOriginsValues
    {l = l} {program = program} {embed = embed}
    aligned env evaluation ix outputs ε outputsMatch embedMember = refl
  operationOriginsValues
    {l = l} {program = program} {embed = embed}
    aligned env evaluation ix outputs (a ◅ remaining)
    outputsMatch embedMember =
    cong
      (valueAt
        (subst fromATy'L (sym outputsMatch)
          (OperationEvaluation.output
            (alignedOperationEvaluation
              {whole = l} {program = program} {embed = embed}
              aligned env evaluation ix)))
        (embedMember (done refl ◅ ε)) ,_)
      (operationOriginsValues aligned env evaluation ix outputs
        remaining outputsMatch
        (λ member → embedMember (step _ ◅ member)))

  mapBoundOriginValue :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    {Δ : ctxt} {initial : Sources whole Δ}
    {σ ρ : List ATy'} {i j : ℕ}
    (bound : L Δ σ i) → (scope : L (σ ◅◅ Δ) ρ j) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (aligned :
      (ix : Fin (i Data.Nat.+ j)) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs (alet bound scope) ix) →
    (env : Environment Δ) →
    {a : ATy'} {source : ValueSource whole a} →
    (origin :
      SourceOrigin initial
        (λ (ix : Fin i) → embed (ix ↑ˡ j)) source) →
    originValue
      {whole = whole} {program = alet bound scope} {embed = embed}
      aligned env (evaluateProgram (alet bound scope) env)
      (mapBoundSourceOrigin origin) ≡
    originValue
      {whole = whole} {program = bound}
      {embed = λ ix → embed (ix ↑ˡ j)}
      (λ ix →
        trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
      env (evaluateProgram bound env) origin
  mapBoundOriginValue {whole = whole}
    bound scope embed aligned env
    (initialOrigin member sourceMatch) = refl
  mapBoundOriginValue {whole = whole}
    bound scope embed aligned env
    (operationOrigin ix outputs member outputsMatch) =
    cong
      (λ operationEvaluation →
        valueAt
          (subst fromATy'L (sym outputsMatch)
            (OperationEvaluation.output operationEvaluation))
          member)
      (boundAlignedOperationEvaluation
        {whole = whole} bound scope embed aligned env ix)

  mapBoundOriginAt :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ Ξ : ctxt} {i j : ℕ} {initial : Sources l Δ}
    {embed : Fin (i Data.Nat.+ j) → Fin n}
    {sources : Sources l Ξ} {a : ATy'} →
    (origins :
      SourcesOrigin initial
        (λ ix → embed (ix ↑ˡ j)) sources) →
    (member : a ∈ Ξ) →
    sourceOriginAt
      (mapBoundSourcesOrigin {i = i} {j = j} {embed = embed} sources origins)
      member ≡
    mapBoundSourceOrigin {i = i} {j = j} {embed = embed}
      (sourceOriginAt origins member)
  mapBoundOriginAt (origins∷ origin origins) (done refl ◅ ε) = refl
  mapBoundOriginAt (origins∷ origin origins) (step _ ◅ member) =
    mapBoundOriginAt origins member

  mapScopeOriginAt :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
    {Δ Β Ξ : ctxt} {i j : ℕ} {initial : Sources l Δ}
    {embed : Fin (i Data.Nat.+ j) → Fin n}
    {bound : Sources l Β}
    (boundOrigins :
      SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) bound) →
    {sources : Sources l Ξ} {a : ATy'} →
    (origins :
      SourcesOrigin (appendSources bound initial)
        (λ ix → embed (i ↑ʳ ix)) sources) →
    (member : a ∈ Ξ) →
    sourceOriginAt
      (mapScopeOutputOrigins {i = i} {j = j} {embed = embed}
        bound boundOrigins sources origins)
      member ≡
    mapScopeSourceOrigin {i = i} {j = j} {embed = embed}
      bound boundOrigins (sourceOriginAt origins member)
  mapScopeOriginAt boundOrigins (origins∷ origin origins)
    (done refl ◅ ε) = refl
  mapScopeOriginAt boundOrigins (origins∷ origin origins)
    (step _ ◅ member) =
    mapScopeOriginAt boundOrigins origins member

  originValueSubst :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    {Δ : ctxt} {outputs : List ATy'} {k : ℕ}
    {program : L Δ outputs k} {initial : Sources whole Δ}
    {embed : Fin k → Fin n} {a : ATy'}
    {left right : ValueSource whole a} →
    (aligned :
      (ix : Fin k) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs program ix) →
    (env : Environment Δ) →
    (evaluation : ProgramEvaluation program env) →
    (match : left ≡ right) →
    (origin : SourceOrigin initial embed left) →
    originValue aligned env evaluation
      (subst (SourceOrigin initial embed) match origin) ≡
    originValue aligned env evaluation origin
  originValueSubst aligned env evaluation refl origin = refl

  appendSourceOriginValue :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    {Δ remaining : ctxt} {initial : Sources whole Δ}
    {σ ρ : List ATy'} {i j : ℕ}
    (bound : L Δ σ i) → (scope : L (σ ◅◅ Δ) ρ j) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (aligned :
      (ix : Fin (i Data.Nat.+ j)) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs (alet bound scope) ix) →
    (env : Environment Δ) →
    (boundSources : Sources whole remaining) →
    (boundOrigins :
      SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) boundSources) →
    (boundValues : fromATy'L remaining) →
    originValues
      (λ ix →
        trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
      env (evaluateProgram bound env) boundOrigins ≡
    boundValues →
    {a : ATy'} → (member : a ∈ (remaining ◅◅ Δ)) →
    lookup ATy' (toEnv boundValues ◅◅◅ env) member ≡
    originValue aligned env (evaluateProgram (alet bound scope) env)
      (appendSourceOrigin boundSources boundOrigins member)
  appendSourceOriginValue
    bound scope embed aligned env
    sources[] origins[] tt resultSound member = refl
  appendSourceOriginValue {j = j}
    bound scope embed aligned env
    (sources∷ source rest) (origins∷ origin origins)
    (value , values) resultSound (done refl ◅ ε) =
    trans
      (sym (cong proj₁ resultSound))
      (sym
        (mapBoundOriginValue bound scope embed aligned env origin))
  appendSourceOriginValue {j = j}
    bound scope embed aligned env
    (sources∷ source rest) (origins∷ origin origins)
    (value , values) resultSound (step _ ◅ member) =
    appendSourceOriginValue bound scope embed aligned env
      rest origins values (cong proj₂ resultSound) member

  mapScopeOriginValue :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    {Δ : ctxt} {initial : Sources whole Δ}
    {σ ρ : List ATy'} {i j : ℕ}
    (bound : L Δ σ i) → (scope : L (σ ◅◅ Δ) ρ j) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (aligned :
      (ix : Fin (i Data.Nat.+ j)) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs (alet bound scope) ix) →
    (env : Environment Δ) →
    (boundSources : Sources whole σ) →
    (boundOrigins :
      SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) boundSources) →
    originValues
      (λ ix →
        trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
      env (evaluateProgram bound env) boundOrigins ≡
    ⟦ bound ⟧ₗ env →
    {a : ATy'} {source : ValueSource whole a} →
    (origin :
      SourceOrigin
        (appendSources boundSources initial)
        (λ ix → embed (i ↑ʳ ix))
        source) →
    originValue
      {whole = whole} {program = alet bound scope} {embed = embed}
      aligned env (evaluateProgram (alet bound scope) env)
      (mapScopeSourceOrigin boundSources boundOrigins origin) ≡
    originValue
      {whole = whole} {program = scope}
      {embed = λ ix → embed (i ↑ʳ ix)}
      (λ ix →
        trans (aligned (i ↑ʳ ix))
          (lookupScopeOperation bound scope ix))
      (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)
      (evaluateProgram scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
      origin
  mapScopeOriginValue
    bound scope embed aligned env boundSources boundOrigins
    boundResult
    (initialOrigin member sourceMatch) =
    trans
      (originValueSubst
        aligned env (evaluateProgram (alet bound scope) env)
        (sym sourceMatch)
        (appendSourceOrigin boundSources boundOrigins member))
      (sym
        (appendSourceOriginValue
          bound scope embed aligned env
          boundSources boundOrigins (⟦ bound ⟧ₗ env) boundResult member))
  mapScopeOriginValue {whole = whole} {i = i}
    bound scope embed aligned env boundSources boundOrigins
    boundResult
    (operationOrigin ix outputs member outputsMatch) =
    cong
      (λ operationEvaluation →
        valueAt
          (subst fromATy'L (sym outputsMatch)
            (OperationEvaluation.output operationEvaluation))
          member)
      (scopeAlignedOperationEvaluation {whole = whole} {i = i}
        bound scope embed aligned env ix)

  mapScopeOriginsValues :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    {Δ Ξ : ctxt} {initial : Sources whole Δ}
    {σ ρ : List ATy'} {i j : ℕ}
    (bound : L Δ σ i) → (scope : L (σ ◅◅ Δ) ρ j) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (aligned :
      (ix : Fin (i Data.Nat.+ j)) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs (alet bound scope) ix) →
    (env : Environment Δ) →
    (boundSources : Sources whole σ) →
    (boundOrigins :
      SourcesOrigin initial (λ ix → embed (ix ↑ˡ j)) boundSources) →
    originValues
      (λ ix →
        trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
      env (evaluateProgram bound env) boundOrigins ≡
    ⟦ bound ⟧ₗ env →
    (scopeSources : Sources whole Ξ) →
    (scopeOrigins :
      SourcesOrigin
        (appendSources boundSources initial)
        (λ ix → embed (i ↑ʳ ix))
        scopeSources) →
    originValues
      {whole = whole} {program = alet bound scope} {embed = embed}
      aligned env (evaluateProgram (alet bound scope) env)
      (mapScopeOutputOrigins boundSources boundOrigins
        scopeSources scopeOrigins) ≡
    originValues
      {whole = whole} {program = scope}
      {embed = λ ix → embed (i ↑ʳ ix)}
      (λ ix →
        trans (aligned (i ↑ʳ ix))
          (lookupScopeOperation bound scope ix))
      (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)
      (evaluateProgram scope (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
      scopeOrigins
  mapScopeOriginsValues
    bound scope embed aligned env boundSources boundOrigins
    boundResult sources[] origins[] = refl
  mapScopeOriginsValues {whole = whole} {i = i}
    bound scope embed aligned env boundSources boundOrigins
    boundResult
    (sources∷ source rest) (origins∷ origin origins) =
    let scopeAligned =
          λ ix →
            trans (aligned (i ↑ʳ ix))
              (lookupScopeOperation bound scope ix)
        scopeEnvironment = toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env
        fullHead =
          originValue
            {whole = whole} {program = alet bound scope} {embed = embed}
            aligned env (evaluateProgram (alet bound scope) env)
            (mapScopeSourceOrigin boundSources boundOrigins origin)
        childHead =
          originValue
            {whole = whole} {program = scope}
            {embed = λ ix → embed (i ↑ʳ ix)}
            scopeAligned scopeEnvironment
            (evaluateProgram scope scopeEnvironment)
            origin
        childRest =
          originValues scopeAligned scopeEnvironment
            (evaluateProgram scope scopeEnvironment) origins
    in
    trans
      (cong (fullHead ,_)
        (mapScopeOriginsValues
          bound scope embed aligned env
          boundSources boundOrigins boundResult
          rest origins))
      (cong (_, childRest)
        (mapScopeOriginValue
          bound scope embed aligned env
          boundSources boundOrigins boundResult
          origin))

  -- Array arguments are fusible inputs; an array reached through idx is an
  -- infusible dependency in the current language.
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
      (operationOutputSources consumer (AOut ty) (sym outputsMatch))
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
        (λ ix → initialBefore (ix ↑ˡ j)) in boundTraceMatch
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
            (initialBefore (i ↑ʳ ix))) in scopeTraceMatch
  ... | traceResult scopeSources scopeOrigins scopeContexts
        scopeContextOrigins scopeContextBefore
        scopeFusible scopeInfusible =
    let contextsWithOrigins =
          (λ ix →
            appendOperationContextAt whole bound scope sources
              (λ ix → embed ix)
              boundSources boundOrigins boundContexts boundContextOrigins
              boundContextBefore scopeContexts scopeContextOrigins
              scopeContextBefore ix (splitAt _ ix) refl)
    in traceResult scopeSources
         (mapScopeOutputOrigins boundSources boundOrigins
           scopeSources scopeOrigins)
         (λ ix → proj₁ (contextsWithOrigins ix))
         (λ ix → proj₁ (proj₂ (contextsWithOrigins ix)))
         (λ ix → proj₂ (proj₂ (contextsWithOrigins ix)))
         (boundFusible Data.List.++ scopeFusible)
         (boundInfusible Data.List.++ scopeInfusible)

  record TraceSemantics
         {Γ : ctxt} {τ : List ATy'} {n : ℕ}
         (whole : L Γ τ n)
         {Δ : ctxt} {outputs : List ATy'} {k : ℕ}
         (program : L Δ outputs k)
         (initial : Sources whole Δ)
         (embed : Fin k → Fin n)
         (aligned :
           (ix : Fin k) →
           lookupOpWithInputs whole (embed ix) ≡
           lookupOpWithInputs program ix)
         (env : Environment Δ)
         (trace : TraceResult whole program initial embed) : Set where
    field
      resultSound :
        originValues aligned env (evaluateProgram program env)
          (TraceResult.outputOrigins trace) ≡
        ⟦ program ⟧ₗ env
      operationEnvironmentSound :
        (ix : Fin k) → {a : ATy'} →
        (member : a ∈ proj₁ (lookupOpWithInputs program ix)) →
        lookupOperationEvaluation
          (evaluateProgram program env) ix
          member ≡
        originValue aligned env (evaluateProgram program env)
          (sourceOriginAt
            (TraceResult.operationContextOrigins trace ix)
            member)

  traceAletOperationEnvironmentSound :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ}
    (whole : L Γ τ n)
    {Δ : ctxt} {σ ρ : List ATy'} {i j : ℕ}
    (bound : L Δ σ i) → (scope : L (σ ◅◅ Δ) ρ j) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (aligned :
      (ix : Fin (i Data.Nat.+ j)) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs (alet bound scope) ix) →
    (sources : Sources whole Δ) → (env : Environment Δ) →
    (boundSources : Sources whole σ) →
    (boundOrigins :
      SourcesOrigin sources (λ ix → embed (ix ↑ˡ j)) boundSources) →
    (boundContexts :
      (ix : Fin i) →
      Sources whole (proj₁ (lookupOpWithInputs bound ix))) →
    (boundContextOrigins :
      (ix : Fin i) →
      SourcesOrigin sources (λ operation → embed (operation ↑ˡ j))
        (boundContexts ix)) →
    (boundContextBefore :
      (ix : Fin i) →
      SourcesBefore (embed (ix ↑ˡ j)) (boundContexts ix)) →
    (scopeContexts :
      (ix : Fin j) →
      Sources whole (proj₁ (lookupOpWithInputs scope ix))) →
    (scopeContextOrigins :
      (ix : Fin j) →
      SourcesOrigin (appendSources boundSources sources)
        (λ operation → embed (i ↑ʳ operation))
        (scopeContexts ix)) →
    (scopeContextBefore :
      (ix : Fin j) →
      SourcesBefore (embed (i ↑ʳ ix)) (scopeContexts ix)) →
    (boundResultSound :
      originValues
        (λ ix →
          trans (aligned (ix ↑ˡ j))
            (lookupBoundOperation bound scope ix))
        env (evaluateProgram bound env) boundOrigins ≡
      ⟦ bound ⟧ₗ env) →
    (boundOperationSound :
      (ix : Fin i) → {a : ATy'} →
      (member : a ∈ proj₁ (lookupOpWithInputs bound ix)) →
      lookupOperationEvaluation (evaluateProgram bound env) ix member ≡
      originValue
        (λ operation →
          trans (aligned (operation ↑ˡ j))
            (lookupBoundOperation bound scope operation))
        env (evaluateProgram bound env)
        (sourceOriginAt (boundContextOrigins ix) member)) →
    (scopeOperationSound :
      (ix : Fin j) → {a : ATy'} →
      (member : a ∈ proj₁ (lookupOpWithInputs scope ix)) →
      lookupOperationEvaluation
        (evaluateProgram scope
          (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
        ix member ≡
      originValue
        (λ operation →
          trans (aligned (i ↑ʳ operation))
            (lookupScopeOperation bound scope operation))
        (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env)
        (evaluateProgram scope
          (toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env))
        (sourceOriginAt (scopeContextOrigins ix) member)) →
    (ix : Fin (i Data.Nat.+ j)) → {a : ATy'} →
    (member :
      a ∈ proj₁ (lookupOpWithInputs (alet bound scope) ix)) →
    lookupOperationEvaluation
      (evaluateProgram (alet bound scope) env) ix member ≡
    originValue aligned env (evaluateProgram (alet bound scope) env)
      (sourceOriginAt
        (proj₁
          (proj₂
            (appendOperationContextAt
              whole bound scope sources embed
              boundSources boundOrigins
              boundContexts boundContextOrigins boundContextBefore
              scopeContexts scopeContextOrigins scopeContextBefore
              ix (splitAt _ ix) refl)))
        member)
  traceAletOperationEnvironmentSound
    whole bound scope embed aligned sources env
    boundSources boundOrigins
    boundContexts boundContextOrigins boundContextBefore
    scopeContexts scopeContextOrigins scopeContextBefore
    boundResultSound boundOperationSound scopeOperationSound
    ix member
    with splitAt _ ix in splitMatch
  ... | inj₁ boundIx =
    let boundAligned =
          λ operation →
            trans (aligned (operation ↑ˡ _))
              (lookupBoundOperation bound scope operation)
        operationMatch =
          lookupAletBoundSplit bound scope ix boundIx splitMatch
        memberChild =
          subst (λ entry → _ ∈ proj₁ entry) operationMatch member
        childOrigin =
          sourceOriginAt (boundContextOrigins boundIx) memberChild
    in
    trans
      (operationLookupAletBoundSplit
        bound scope env ix boundIx splitMatch member)
      (trans
        (boundOperationSound boundIx memberChild)
        (trans
          (sym
            (trans
              (cong (originValue aligned env
                  (evaluateProgram (alet bound scope) env))
                (mapBoundOriginAt
                  (boundContextOrigins boundIx) memberChild))
              (mapBoundOriginValue
                bound scope embed aligned env childOrigin)))
          (trans
            (sym
              (subst-origin-value aligned env
                (evaluateProgram (alet bound scope) env)
                (sym (cong proj₁ operationMatch)) _ memberChild member
                (subst-member-back operationMatch member)))
            (sym
              (cong
                (λ T →
                  originValue aligned env
                    (evaluateProgram (alet bound scope) env)
                    (sourceOriginAt (proj₁ (proj₂ T)) member))
                (split-transport
                  (λ x e →
                    appendOperationContextAt whole bound scope sources embed
                      boundSources boundOrigins boundContexts boundContextOrigins
                      boundContextBefore scopeContexts scopeContextOrigins
                      scopeContextBefore ix x e)
                  splitMatch))))))
  ... | inj₂ scopeIx =
    let childOrigin =
          sourceOriginAt
            (scopeContextOrigins scopeIx)
            (subst (λ entry → _ ∈ proj₁ entry)
              (lookupAletScopeSplit
                bound scope ix scopeIx splitMatch)
              member)
    in
    trans
      (operationLookupAletScopeSplit
        bound scope env ix scopeIx splitMatch member)
      (trans
        (scopeOperationSound scopeIx
          (subst (λ entry → _ ∈ proj₁ entry)
            (lookupAletScopeSplit
              bound scope ix scopeIx splitMatch)
            member))
        (trans
          (sym
            (trans
              (cong (originValue aligned env
                  (evaluateProgram (alet bound scope) env))
                (mapScopeOriginAt boundOrigins
                  (scopeContextOrigins scopeIx)
                  (subst (λ entry → _ ∈ proj₁ entry)
                    (lookupAletScopeSplit
                      bound scope ix scopeIx splitMatch)
                    member)))
              (mapScopeOriginValue
                bound scope embed aligned env
                boundSources boundOrigins
                boundResultSound childOrigin)))
          (trans
            (sym
              (subst-origin-value aligned env
                (evaluateProgram (alet bound scope) env)
                (sym (cong proj₁
                  (lookupAletScopeSplit
                    bound scope ix scopeIx splitMatch)))
                _
                (subst (λ entry → _ ∈ proj₁ entry)
                  (lookupAletScopeSplit
                    bound scope ix scopeIx splitMatch)
                  member)
                member
                (subst-member-back
                  (lookupAletScopeSplit
                    bound scope ix scopeIx splitMatch)
                  member)))
            (sym
              (cong
                (λ T →
                  originValue aligned env
                    (evaluateProgram (alet bound scope) env)
                    (sourceOriginAt (proj₁ (proj₂ T)) member))
                (split-transport
                  (λ x e →
                    appendOperationContextAt whole bound scope sources embed
                      boundSources boundOrigins boundContexts boundContextOrigins
                      boundContextBefore scopeContexts scopeContextOrigins
                      scopeContextBefore ix x e)
                  splitMatch))))))

  traceProgramSemantics :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt}
    {outputs : List ATy'} {k : ℕ} →
    (whole : L Γ τ n) → (program : L Δ outputs k) →
    (embed : Fin k → Fin n) →
    (aligned :
      (ix : Fin k) →
      lookupOpWithInputs whole (embed ix) ≡ lookupOpWithInputs program ix) →
    (sources : Sources whole Δ) →
    (embedOrder :
      ∀ {ix iy} → FinBefore ix iy →
      FinBefore (embed ix) (embed iy)) →
    (initialBefore : (ix : Fin k) → SourcesBefore (embed ix) sources) →
    (env : Environment Δ) →
    TraceSemantics whole program sources embed aligned env
      (traceProgram whole program embed aligned sources
        embedOrder initialBefore)
  traceProgramSemantics whole (var member) embed aligned sources
    embedOrder initialBefore env =
    record
      { resultSound = refl
      ; operationEnvironmentSound = λ ()
      }
  traceProgramSemantics whole
    (op {τ = ty} operation inputs)
    embed aligned sources embedOrder initialBefore env =
    let evaluation = evaluateProgram (op operation inputs) env
        operationEvaluation =
          ProgramEvaluation.evaluationAt evaluation zero
        alignedEntry = aligned zero
        localEntry =
          trans alignedEntry
            (ProgramEvaluation.matchesAt evaluation zero)
        outputMatch =
          cong
            (λ found → AOut (proj₁ (proj₂ found)))
            alignedEntry
        fullOutputMatch =
          cong
            (λ found → AOut (proj₁ (proj₂ found)))
            localEntry
        outputPathMatch =
          cong
            (cong (λ found → AOut (proj₁ (proj₂ found))))
            (sym (transRightIdentity alignedEntry))
        resultOrigins =
          operationOriginsValues aligned env evaluation zero
            (AOut ty) (AOut ty) (sym outputMatch) (λ member → member)
    in
    record
      { resultSound =
          trans resultOrigins
            (trans
              (selectValuesIdentity
                (subst fromATy'L (sym (sym outputMatch))
                  (OperationEvaluation.output
                    (transportOperationEvaluation localEntry
                      operationEvaluation))))
              (trans
                (substDoubleSym outputMatch
                  (OperationEvaluation.output
                    (transportOperationEvaluation localEntry
                      operationEvaluation)))
                (trans
                  (substIrrelevant outputMatch fullOutputMatch
                    (OperationEvaluation.output
                      (transportOperationEvaluation localEntry
                        operationEvaluation)))
                  (operationOutputTransport localEntry operationEvaluation))))
      ; operationEnvironmentSound = λ
          { zero member →
              sym
                (cong (originValue aligned env evaluation)
                  (sourcesOriginFromAt sources
                    (λ selected → selected) (λ selected → refl) member))
          }
      }
  traceProgramSemantics whole (alet {i = i} {j = j} bound scope)
    embed aligned sources embedOrder initialBefore env
    with traceProgram whole bound
        (λ ix → embed (ix ↑ˡ j))
        (λ ix →
          trans (aligned (ix ↑ˡ j))
            (lookupBoundOperation bound scope ix))
        sources
        (λ earlier → embedOrder (beforeLeft earlier))
        (λ ix → initialBefore (ix ↑ˡ j)) in boundTraceMatch
  ... | traceResult boundSources boundOrigins boundContexts
        boundContextOrigins boundContextBefore
        boundFusible boundInfusible
    with traceProgram whole scope
        (λ ix → embed (i ↑ʳ ix))
        (λ ix →
          trans (aligned (i ↑ʳ ix))
            (lookupScopeOperation bound scope ix))
        (appendSources boundSources sources)
        (λ earlier → embedOrder (beforeRight i earlier))
        (λ ix →
          appendSourcesBefore
            (sourcesBeforeFromOrigins boundOrigins
              (initialBefore (i ↑ʳ ix))
              (λ boundIx →
                embedOrder (beforeBoundScope boundIx ix)))
            (initialBefore (i ↑ʳ ix))) in scopeTraceMatch
  ... | traceResult scopeSources scopeOrigins scopeContexts
        scopeContextOrigins scopeContextBefore
        scopeFusible scopeInfusible =
    let boundAligned =
          λ ix →
            trans (aligned (ix ↑ˡ j))
              (lookupBoundOperation bound scope ix)
        scopeAligned =
          λ ix →
            trans (aligned (i ↑ʳ ix))
              (lookupScopeOperation bound scope ix)
        boundEvaluation = evaluateProgram bound env
        scopeEnvironment =
          toEnv (⟦ bound ⟧ₗ env) ◅◅◅ env
        boundSemantics =
          subst
            (λ trace →
              TraceSemantics whole bound sources
                (λ ix → embed (ix ↑ˡ j))
                boundAligned env trace)
            boundTraceMatch
            (traceProgramSemantics whole bound
              (λ ix → embed (ix ↑ˡ j))
              boundAligned sources
              (λ earlier → embedOrder (beforeLeft earlier))
              (λ ix → initialBefore (ix ↑ˡ j))
              env)
        scopeSemantics =
          subst
            (λ trace →
              TraceSemantics whole scope
                (appendSources boundSources sources)
                (λ ix → embed (i ↑ʳ ix))
                scopeAligned scopeEnvironment trace)
            scopeTraceMatch
            (traceProgramSemantics whole scope
              (λ ix → embed (i ↑ʳ ix))
              scopeAligned
              (appendSources boundSources sources)
              (λ earlier → embedOrder (beforeRight i earlier))
              (λ ix →
                appendSourcesBefore
                  (sourcesBeforeFromOrigins boundOrigins
                    (initialBefore (i ↑ʳ ix))
                    (λ boundIx →
                      embedOrder (beforeBoundScope boundIx ix)))
                  (initialBefore (i ↑ʳ ix)))
              scopeEnvironment)
    in
    record
      { resultSound =
          trans
            (mapScopeOriginsValues
              bound scope embed aligned env
              boundSources boundOrigins
              (TraceSemantics.resultSound boundSemantics)
              scopeSources scopeOrigins)
            (TraceSemantics.resultSound scopeSemantics)
      ; operationEnvironmentSound = λ ix member →
          traceAletOperationEnvironmentSound
            whole bound scope embed aligned sources env
            boundSources boundOrigins
            boundContexts boundContextOrigins boundContextBefore
            scopeContexts scopeContextOrigins scopeContextBefore
            (TraceSemantics.resultSound boundSemantics)
            (TraceSemantics.operationEnvironmentSound boundSemantics)
            (TraceSemantics.operationEnvironmentSound scopeSemantics)
            ix member
      }

-- traceProgram computes the sources of Fusion.Dataflow (traceOutputs and traceContexts)
private
  substProj₁ :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    (P : {Z : ctxt} → Sources whole Z → Set) {Z0 Z1 : ctxt} →
    (eq : Z0 ≡ Z1) → (t : Σ (Sources whole Z0) (P {Z0})) →
    proj₁ (subst (λ Z → Σ (Sources whole Z) (P {Z})) eq t) ≡
    subst (Sources whole) eq (proj₁ t)
  substProj₁ P refl t = refl

  traceContextsBound :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt} {σ ρ : List ATy'} {i j : ℕ}
    (whole : L Γ τ n) (bound : L Δ σ i) (scope : L (σ ◅◅ Δ) ρ j) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (aligned :
      (ix : Fin (i Data.Nat.+ j)) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs (alet bound scope) ix) →
    (sources : Sources whole Δ) →
    (ix : Fin (i Data.Nat.+ j)) → (boundIx : Fin i) →
    splitAt i ix ≡ inj₁ boundIx →
    (eq :
      proj₁ (lookupOpWithInputs bound boundIx) ≡
      proj₁ (lookupOpWithInputs (alet bound scope) ix)) →
    subst (Sources whole) eq
      (traceContexts whole bound (λ ix → embed (ix ↑ˡ j))
        (λ ix → trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
        sources boundIx) ≡
    traceContexts whole (alet bound scope) embed aligned sources ix
  traceContextsBound {i = i} whole bound scope embed aligned sources
    ix boundIx splitMatch eq
    with splitAt i ix
  traceContextsBound whole bound scope embed aligned sources
    ix boundIx refl refl | inj₁ .boundIx = refl
  traceContextsBound whole bound scope embed aligned sources
    ix boundIx () eq | inj₂ _

  traceContextsScope :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt} {σ ρ : List ATy'} {i j : ℕ}
    (whole : L Γ τ n) (bound : L Δ σ i) (scope : L (σ ◅◅ Δ) ρ j) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (aligned :
      (ix : Fin (i Data.Nat.+ j)) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs (alet bound scope) ix) →
    (sources : Sources whole Δ) →
    (ix : Fin (i Data.Nat.+ j)) → (scopeIx : Fin j) →
    splitAt i ix ≡ inj₂ scopeIx →
    (eq :
      proj₁ (lookupOpWithInputs scope scopeIx) ≡
      proj₁ (lookupOpWithInputs (alet bound scope) ix)) →
    subst (Sources whole) eq
      (traceContexts whole scope (λ ix → embed (i ↑ʳ ix))
        (λ ix → trans (aligned (i ↑ʳ ix))
          (lookupScopeOperation bound scope ix))
        (appendSources
          (traceOutputs whole bound (λ ix → embed (ix ↑ˡ j))
            (λ ix → trans (aligned (ix ↑ˡ j))
              (lookupBoundOperation bound scope ix))
            sources)
          sources)
        scopeIx) ≡
    traceContexts whole (alet bound scope) embed aligned sources ix
  traceContextsScope {i = i} whole bound scope embed aligned sources
    ix scopeIx splitMatch eq
    with splitAt i ix
  traceContextsScope whole bound scope embed aligned sources
    ix scopeIx refl refl | inj₂ .scopeIx = refl
  traceContextsScope whole bound scope embed aligned sources
    ix scopeIx () eq | inj₁ _

  appendContextsAgree :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt} {σ ρ : List ATy'} {i j : ℕ}
    (whole : L Γ τ n) (bound : L Δ σ i) (scope : L (σ ◅◅ Δ) ρ j) →
    (embed : Fin (i Data.Nat.+ j) → Fin n) →
    (aligned :
      (ix : Fin (i Data.Nat.+ j)) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs (alet bound scope) ix) →
    (sources : Sources whole Δ) →
    (boundSources : Sources whole σ) →
    (boundOrigins :
      SourcesOrigin sources (λ ix → embed (ix ↑ˡ j)) boundSources) →
    (boundContexts : (ix : Fin i) →
      Sources whole (proj₁ (lookupOpWithInputs bound ix))) →
    (boundContextOrigins : (ix : Fin i) →
      SourcesOrigin sources (λ jx → embed (jx ↑ˡ j)) (boundContexts ix)) →
    (boundContextBefore : (ix : Fin i) →
      SourcesBefore (embed (ix ↑ˡ j)) (boundContexts ix)) →
    (scopeContexts : (ix : Fin j) →
      Sources whole (proj₁ (lookupOpWithInputs scope ix))) →
    (scopeContextOrigins : (ix : Fin j) →
      SourcesOrigin (appendSources boundSources sources)
        (λ jx → embed (i ↑ʳ jx)) (scopeContexts ix)) →
    (scopeContextBefore : (ix : Fin j) →
      SourcesBefore (embed (i ↑ʳ ix)) (scopeContexts ix)) →
    ((ix : Fin i) →
      boundContexts ix ≡
      traceContexts whole bound (λ ix → embed (ix ↑ˡ j))
        (λ ix → trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
        sources ix) →
    ((ix : Fin j) →
      scopeContexts ix ≡
      traceContexts whole scope (λ ix → embed (i ↑ʳ ix))
        (λ ix → trans (aligned (i ↑ʳ ix))
          (lookupScopeOperation bound scope ix))
        (appendSources
          (traceOutputs whole bound (λ ix → embed (ix ↑ˡ j))
            (λ ix → trans (aligned (ix ↑ˡ j))
              (lookupBoundOperation bound scope ix))
            sources)
          sources)
        ix) →
    (ix : Fin (i Data.Nat.+ j)) → (split : Fin i ⊎ Fin j) →
    (splitMatch : splitAt i ix ≡ split) →
    proj₁ (appendOperationContextAt whole bound scope sources embed
      boundSources boundOrigins boundContexts boundContextOrigins
      boundContextBefore scopeContexts scopeContextOrigins
      scopeContextBefore ix split splitMatch) ≡
    traceContexts whole (alet bound scope) embed aligned sources ix
  appendContextsAgree whole bound scope embed aligned sources
    boundSources boundOrigins boundContexts boundContextOrigins
    boundContextBefore scopeContexts scopeContextOrigins scopeContextBefore
    boundAgree scopeAgree ix (inj₁ boundIx) splitMatch =
    let eq = sym (cong proj₁ (lookupAletBoundSplit bound scope ix boundIx splitMatch))
    in
    trans
      (substProj₁
        (λ {_} s → SourcesOrigin sources embed s × SourcesBefore (embed ix) s)
        eq _)
      (trans (cong (subst (Sources whole) eq) (boundAgree boundIx))
        (traceContextsBound whole bound scope embed aligned sources
          ix boundIx splitMatch eq))
  appendContextsAgree whole bound scope embed aligned sources
    boundSources boundOrigins boundContexts boundContextOrigins
    boundContextBefore scopeContexts scopeContextOrigins scopeContextBefore
    boundAgree scopeAgree ix (inj₂ scopeIx) splitMatch =
    let eq = sym (cong proj₁ (lookupAletScopeSplit bound scope ix scopeIx splitMatch))
    in
    trans
      (substProj₁
        (λ {_} s → SourcesOrigin sources embed s × SourcesBefore (embed ix) s)
        eq _)
      (trans (cong (subst (Sources whole) eq) (scopeAgree scopeIx))
        (traceContextsScope whole bound scope embed aligned sources
          ix scopeIx splitMatch eq))

  traceAgrees :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt}
    {outputs : List ATy'} {k : ℕ} →
    (whole : L Γ τ n) → (program : L Δ outputs k) →
    (embed : Fin k → Fin n) →
    (aligned :
      (ix : Fin k) →
      lookupOpWithInputs whole (embed ix) ≡ lookupOpWithInputs program ix) →
    (sources : Sources whole Δ) →
    (embedOrder :
      ∀ {ix iy} → FinBefore ix iy →
      FinBefore (embed ix) (embed iy)) →
    (initialBefore : (ix : Fin k) → SourcesBefore (embed ix) sources) →
    (TraceResult.outputSources
       (traceProgram whole program embed aligned sources embedOrder initialBefore) ≡
     traceOutputs whole program embed aligned sources) ×
    ((ix : Fin k) →
      TraceResult.operationContexts
        (traceProgram whole program embed aligned sources embedOrder initialBefore) ix ≡
      traceContexts whole program embed aligned sources ix)
  traceAgrees whole (var member) embed aligned sources embedOrder initialBefore =
    refl , λ ()
  traceAgrees whole (op operation inputs) embed aligned sources
    embedOrder initialBefore =
    refl , λ { zero → refl }
  traceAgrees whole (alet {i = i} {j = j} bound scope)
    embed aligned sources embedOrder initialBefore
    with traceProgram whole bound
        (λ ix → embed (ix ↑ˡ j))
        (λ ix → trans (aligned (ix ↑ˡ j))
          (lookupBoundOperation bound scope ix))
        sources
        (λ earlier → embedOrder (beforeLeft earlier))
        (λ ix → initialBefore (ix ↑ˡ j)) in boundTraceMatch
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
            (initialBefore (i ↑ʳ ix))) in scopeTraceMatch
  ... | traceResult scopeSources scopeOrigins scopeContexts
        scopeContextOrigins scopeContextBefore
        scopeFusible scopeInfusible =
    let boundEmbed = λ ix → embed (ix ↑ˡ j)
        boundAligned = λ ix →
          trans (aligned (ix ↑ˡ j)) (lookupBoundOperation bound scope ix)
        scopeEmbed = λ ix → embed (i ↑ʳ ix)
        scopeAligned = λ ix →
          trans (aligned (i ↑ʳ ix)) (lookupScopeOperation bound scope ix)
        boundAgree =
          traceAgrees whole bound boundEmbed boundAligned sources
            (λ earlier → embedOrder (beforeLeft earlier))
            (λ ix → initialBefore (ix ↑ˡ j))
        scopeAgree =
          traceAgrees whole scope scopeEmbed scopeAligned
            (appendSources boundSources sources)
            (λ earlier → embedOrder (beforeRight i earlier))
            (λ ix →
              appendSourcesBefore
                (sourcesBeforeFromOrigins boundOrigins
                  (initialBefore (i ↑ʳ ix))
                  (λ boundIx →
                    embedOrder (beforeBoundScope boundIx ix)))
                (initialBefore (i ↑ʳ ix)))
        boundOutputs =
          trans (sym (cong TraceResult.outputSources boundTraceMatch))
            (proj₁ boundAgree)
    in
    trans (sym (cong TraceResult.outputSources scopeTraceMatch))
      (trans (proj₁ scopeAgree)
        (cong (λ b → traceOutputs whole scope scopeEmbed scopeAligned
                 (appendSources b sources))
          boundOutputs)) ,
    λ ix →
      appendContextsAgree whole bound scope embed aligned sources
        boundSources boundOrigins boundContexts boundContextOrigins
        boundContextBefore scopeContexts scopeContextOrigins
        scopeContextBefore
        (λ boundIx →
          trans
            (sym (cong (λ t → TraceResult.operationContexts t boundIx)
              boundTraceMatch))
            (proj₂ boundAgree boundIx))
        (λ scopeIx →
          trans
            (sym (cong (λ t → TraceResult.operationContexts t scopeIx)
              scopeTraceMatch))
            (trans (proj₂ scopeAgree scopeIx)
              (cong (λ b → traceContexts whole scope scopeEmbed scopeAligned
                       (appendSources b sources) scopeIx)
                boundOutputs)))
        ix (splitAt _ ix) refl

-- inputDependencies, for inputs that are selected from a larger context
strongInputDependencies :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ Ξ : ctxt} {inputs : List ATy'} →
  AllIn Δ inputs → AllIn Ξ Δ → Sources l Ξ → Fin n →
  Data.List.List (Fin n × Fin n)
strongInputDependencies all[] _ _ _ = Data.List.[]
strongInputDependencies (all∷ ix rest) selection sources consumer
  with sourceAt sources (selectedAllIn selection ix)
... | externalSource _ =
  strongInputDependencies rest selection sources consumer
... | operationSource producer _ _ _ =
  (producer , consumer) Data.List.∷
  strongInputDependencies rest selection sources consumer

programInitialSources :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → Sources l Γ
programInitialSources l = inputSourcesFrom l _ (λ member → member)

record DataflowSemantics
       {Γ : ctxt} {τ : List ATy'} {n : ℕ}
       (l : L Γ τ n) (env : Environment Γ)
       (resultSources : Sources l τ)
       (resultOrigins :
         SourcesOrigin (programInitialSources l) (λ ix → ix) resultSources)
       (operationContexts :
         (ix : Fin n) →
         Sources l (proj₁ (lookupOpWithInputs l ix)))
       (operationContextOrigins :
         (ix : Fin n) →
         SourcesOrigin (programInitialSources l) (λ operation → operation)
           (operationContexts ix)) : Set where
  field
    resultSound :
      originValues
        {whole = l} {program = l} {embed = λ ix → ix}
        (λ ix → refl) env (evaluateProgram l env) resultOrigins ≡
      ⟦ l ⟧ₗ env
    operationEnvironmentSound :
      (ix : Fin n) → {a : ATy'} →
      (member : a ∈ proj₁ (lookupOpWithInputs l ix)) →
      lookupOperationEvaluation (evaluateProgram l env) ix member ≡
      originValue
        {whole = l} {program = l} {embed = λ ix → ix}
        (λ operation → refl) env (evaluateProgram l env)
        (sourceOriginAt (operationContextOrigins ix) member)

record DataflowGraph {Γ : ctxt} {τ : List ATy'} {n : ℕ}
                     (l : L Γ τ n) : Set where
  field
    resultSources : Sources l τ
    resultOrigins :
      SourcesOrigin (programInitialSources l) (λ ix → ix) resultSources
    operationContexts :
      (ix : Fin n) →
      Sources l (proj₁ (lookupOpWithInputs l ix))
    operationContextOrigins :
      (ix : Fin n) →
      SourcesOrigin (programInitialSources l) (λ ix → ix)
        (operationContexts ix)
    operationContextSourcesBefore :
      (ix : Fin n) →
      SourcesBefore ix (operationContexts ix)
    operationFusibleEdges :
      (ix : Fin n) → Data.List.List (Fin n × Fin n)
    fusibleEdges : Data.List.List (Fin n × Fin n)
    infusibleEdges : Data.List.List (Fin n × Fin n)
    semantics :
      (env : Environment Γ) →
      DataflowSemantics l env resultSources resultOrigins
        operationContexts operationContextOrigins

private
  programTrace :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
    (l : L Γ τ n) → TraceResult l l (programInitialSources l) (λ ix → ix)
  programTrace l =
    traceProgram l l (λ ix → ix) (λ ix → refl) (programInitialSources l)
      (λ earlier → earlier)
      (λ ix → inputSourcesBefore l _ (λ member → member) ix)

  programTraceAgrees :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (l : L Γ τ n) →
    (TraceResult.outputSources (programTrace l) ≡ resultsOf l) ×
    ((ix : Fin n) →
      TraceResult.operationContexts (programTrace l) ix ≡ contextsOf l ix)
  programTraceAgrees l =
    traceAgrees l l (λ ix → ix) (λ ix → refl) (programInitialSources l)
      (λ earlier → earlier)
      (λ ix → inputSourcesBefore l _ (λ member → member) ix)

  substOriginValues :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    {Δ Ξ : ctxt} {outputs : List ATy'} {k : ℕ}
    {program : L Δ outputs k} {initial : Sources whole Δ}
    {embed : Fin k → Fin n} {sources sources' : Sources whole Ξ} →
    (aligned :
      (ix : Fin k) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs program ix) →
    (env : Environment Δ) →
    (evaluation : ProgramEvaluation program env) →
    (eq : sources ≡ sources') →
    (origins : SourcesOrigin initial embed sources) →
    originValues aligned env evaluation
      (subst (SourcesOrigin initial embed) eq origins) ≡
    originValues aligned env evaluation origins
  substOriginValues aligned env evaluation refl origins = refl

  substOriginAt :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {whole : L Γ τ n}
    {Δ Ξ : ctxt} {outputs : List ATy'} {k : ℕ}
    {program : L Δ outputs k} {initial : Sources whole Δ}
    {embed : Fin k → Fin n} {sources sources' : Sources whole Ξ} {a : ATy'} →
    (aligned :
      (ix : Fin k) →
      lookupOpWithInputs whole (embed ix) ≡
      lookupOpWithInputs program ix) →
    (env : Environment Δ) →
    (evaluation : ProgramEvaluation program env) →
    (eq : sources ≡ sources') →
    (origins : SourcesOrigin initial embed sources) →
    (member : a ∈ Ξ) →
    originValue aligned env evaluation
      (sourceOriginAt (subst (SourcesOrigin initial embed) eq origins) member) ≡
    originValue aligned env evaluation (sourceOriginAt origins member)
  substOriginAt aligned env evaluation refl origins member = refl

dataflowGraph :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → DataflowGraph l
dataflowGraph l =
  record
    { resultSources = resultsOf l
    ; resultOrigins =
        subst (SourcesOrigin (programInitialSources l) (λ ix → ix))
          (proj₁ (programTraceAgrees l))
          (TraceResult.outputOrigins (programTrace l))
    ; operationContexts = contextsOf l
    ; operationContextOrigins = λ ix →
        subst (SourcesOrigin (programInitialSources l) (λ ix → ix))
          (proj₂ (programTraceAgrees l) ix)
          (TraceResult.operationContextOrigins (programTrace l) ix)
    ; operationContextSourcesBefore = λ ix →
        subst (SourcesBefore ix)
          (proj₂ (programTraceAgrees l) ix)
          (TraceResult.operationContextsBefore (programTrace l) ix)
    ; operationFusibleEdges = λ ix →
        let strong = proj₂ (proj₂ (lookupStrongOpWithInputs l ix))
        in strongInputDependencies
          (StrongOpWithInputs.inputs strong)
          (StrongOpWithInputs.inputWeakening strong)
          (contextsOf l ix) ix
    ; fusibleEdges = TraceResult.fusibleDependencies (programTrace l)
    ; infusibleEdges = TraceResult.infusibleDependencies (programTrace l)
    ; semantics = λ env →
        let semantics =
              traceProgramSemantics l l
                (λ ix → ix) (λ ix → refl)
                (programInitialSources l)
                (λ earlier → earlier)
                (λ ix → inputSourcesBefore l _
                  (λ member → member) ix)
                env
        in record
          { resultSound =
              trans
                (substOriginValues (λ ix → refl) env (evaluateProgram l env)
                  (proj₁ (programTraceAgrees l))
                  (TraceResult.outputOrigins (programTrace l)))
                (TraceSemantics.resultSound semantics)
          ; operationEnvironmentSound = λ ix member →
              trans
                (TraceSemantics.operationEnvironmentSound semantics ix member)
                (sym
                  (substOriginAt (λ ix → refl) env (evaluateProgram l env)
                    (proj₂ (programTraceAgrees l) ix)
                    (TraceResult.operationContextOrigins (programTrace l) ix)
                    member))
          }
    }

dataflowGraphSemantics :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  DataflowSemantics l env
    (DataflowGraph.resultSources (dataflowGraph l))
    (DataflowGraph.resultOrigins (dataflowGraph l))
    (DataflowGraph.operationContexts (dataflowGraph l))
    (DataflowGraph.operationContextOrigins (dataflowGraph l))
dataflowGraphSemantics l env =
  DataflowGraph.semantics (dataflowGraph l) env

programInitialSourceAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {a : ATy'} → (member : a ∈ Γ) →
  sourceAt (programInitialSources l) member ≡ externalSource member
programInitialSourceAt member =
  inputSourceAt (λ selected → selected) member

data OperationEdgeInList {n : ℕ} (edge : Fin n × Fin n) :
     Data.List.List (Fin n × Fin n) → Set where
  operationEdgeHere :
    ∀ {head rest} → edge ≡ head →
    OperationEdgeInList edge (head Data.List.∷ rest)
  operationEdgeThere :
    ∀ {head rest} → OperationEdgeInList edge rest →
    OperationEdgeInList edge (head Data.List.∷ rest)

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

-- the fusible edges of Fusion.Dataflow are the ones that the optimizer uses
fusibleEdgesEntry :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (ix : Fin n) →
  (entry : Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  (sources : Sources l (proj₁ entry)) →
  inputDependencies (proj₂ (proj₂ (proj₂ entry))) sources ix ≡
  strongInputDependencies
    (StrongOpWithInputs.inputs
      (strongOpWithInputs (proj₁ (proj₂ (proj₂ entry))) (proj₂ (proj₂ (proj₂ entry)))))
    (StrongOpWithInputs.inputWeakening
      (strongOpWithInputs (proj₁ (proj₂ (proj₂ entry))) (proj₂ (proj₂ (proj₂ entry)))))
    sources ix
fusibleEdgesEntry ix (_ , _ , Map _ , all∷ input all[]) sources
  with sourceAt sources input
... | externalSource _ = refl
... | operationSource _ _ _ _ = refl
fusibleEdgesEntry ix (_ , _ , Generate _ _ , all[]) sources = refl
fusibleEdgesEntry ix (_ , _ , Gather , all∷ indices (all∷ values all[])) sources
  with sourceAt sources indices
... | externalSource _ with sourceAt sources values
...   | externalSource _ = refl
...   | operationSource _ _ _ _ = refl
fusibleEdgesEntry ix (_ , _ , Gather , all∷ indices (all∷ values all[])) sources
  | operationSource _ _ _ _ with sourceAt sources values
...   | externalSource _ = refl
...   | operationSource _ _ _ _ = refl

fusibleEdgesAgree :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (l : L Γ τ n) → (ix : Fin n) →
  fusibleEdgesOf l ix ≡ DataflowGraph.operationFusibleEdges (dataflowGraph l) ix
fusibleEdgesAgree l ix =
  fusibleEdgesEntry ix (lookupOpWithInputs l ix) (contextsOf l ix)
