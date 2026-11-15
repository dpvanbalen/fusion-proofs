{-# OPTIONS --allow-unsolved-metas #-}

module Fusion.Analyze where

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

open import Fusion.Utils
open import Fusion.Language
open import Fusion.Internal

-- returns the output types of all ops that correspond to a smaller Fin n that maps to the same Fin m.
priorAt : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} → L Γ τ n → Fin n → (Fin n → Fin m) → ctxt
priorAt {n = n} l finn nm =
  let (Γ , τ , o) = lookupOp l finn in
  let smaller = filter (λ i → (nm i Data.Fin.≟ nm finn) ×? (i Data.Fin.<? finn)) (allFin n) in
  concat (map (λ i → AOut (proj₁ (proj₂ (lookupOp l i)))) (listToStar smaller))

opInputsAt : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Fin n → List ATy'
opInputsAt l finn = let (Γ , τ , o) = lookupOp l finn in AIn τ

-- Raw output from the ILP solver. The current language fragment needs only
-- cluster labels; further ILP variables can be added as the language grows.
record Solution {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) : Set where
  field
    m : ℕ -- number of clusters
    clusterOf : Fin n → Fin m -- which cluster each op belongs to

Constraint : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
             L Γ τ n → Set₁
Constraint l = Solution l → Set

-- Graph.hs: check the ILP constraints for a proposed solver assignment.
analyze : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
          (l : L Γ τ n) → Constraint l
analyze l = {!!}
