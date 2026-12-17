module Fusion.Internal.AnalyzeHelpers where

open import Data.Bool using (false; true)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Star.List using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Fusion.Language
open import Fusion.Internal.Dataflow using (ValueSource; operationSource; externalSource)
justFin-injective : {n : ℕ} {p q : Fin n} → just p ≡ just q → p ≡ q
justFin-injective refl = refl

nothing≢just : {n : ℕ} {x : Fin n} → nothing ≡ just x → ⊥
nothing≢just ()

true≢false : true ≡ false → ⊥
true≢false ()

false≢true : false ≡ true → ⊥
false≢true ()

-- the producer of a source, if it is an operation output
srcProducer : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'} →
  ValueSource l a → Maybe (Fin n)
srcProducer (externalSource _) = nothing
srcProducer (operationSource ix _ _ _) = just ix
