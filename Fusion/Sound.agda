{-# OPTIONS --allow-unsolved-metas #-}

module Fusion.Sound where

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

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Analyze
open import Fusion.Optimize

-- the point of this whole file
-- plan: induction with outputs outermost
sound :
  {τ : List ATy'} {n : ℕ} →
  (p : L [] τ n) → (s : Solution p) →
  (corr : analyze p s) →
  ⟦ p ⟧ₗ ≡ ⟦ optimize p s corr ⟧ₖ
sound l s p = {!!}
