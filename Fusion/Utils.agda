module Fusion.Utils where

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


_◃_ : ∀ {A : Set} {i j k : A} {T : A → A → Set} (x : T i j) (xs : Star T j k) → Star T i k
_◃_ = _◅_ -- cons on starlist
_◃◃_ = _◅◅_ -- append on starlist
_◃◃◃_ = _◅◅◅_ -- append on environment

append-right-id : ∀ {A : Set} (xs : List A) → xs ◃◃ ε ≡ xs
append-right-id ε = refl
append-right-id (x ◅ xs) = cong (x ◅_) (append-right-id xs)

listToStar : ∀ {a} {A : Set a} {B : Set} {i : A} →
             Data.List.List B → Star (λ _ _ → B) i i
listToStar Data.List.[]       = ε
listToStar (x Data.List.∷ xs) = x ◅ listToStar xs

starToList : ∀ {a} {A : Set a} {B : Set} {i j : A} →
             Star (λ _ _ → B) i j → Data.List.List B
starToList ε = Data.List.[]
starToList (x ◅ xs) = x Data.List.∷ starToList xs

data Permutation {a : Level} {A : Set a} : List A → List A → Set a where
  perm-empty : Permutation ε ε
  perm-keep  : ∀ {x xs ys} →
               Permutation xs ys →
               Permutation (x ◅ xs) (x ◅ ys)
  perm-swap  : ∀ {x y xs} →
               Permutation (x ◅ y ◅ xs) (y ◅ x ◅ xs)
  perm-trans : ∀ {xs ys zs} →
               Permutation xs ys →
               Permutation ys zs →
               Permutation xs zs
