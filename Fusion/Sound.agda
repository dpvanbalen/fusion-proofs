{-# OPTIONS --allow-unsolved-metas #-}

module Fusion.Sound where

open import Data.Nat using (ℕ)
open import Data.Star.List using (List; [])
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Analyze
open import Fusion.Optimize

-- the point of this whole file
-- plan: induction with outputs outermost
sound :
  {τ : List ATy'} {n : ℕ} →
  (p : L [] τ n) → (s : Solution p) →
  (corr : Constraint p s) →
  ⟦ p ⟧ₗ ≡ ⟦ optimize p s corr ⟧ₖ
sound l s p = {!!}
