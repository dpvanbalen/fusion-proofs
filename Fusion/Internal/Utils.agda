module Fusion.Internal.Utils where

import Data.List

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; splitAt; zero; suc; _↑ˡ_; _↑ʳ_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (allFin)
open import Data.List.Properties using (map-tabulate)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤?_)
open import Data.Product using (_×_; _,_)
open import Data.Star.List using (List)
open import Data.Sum using (inj₁; inj₂)
open import Level using (Level)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym)
open import Relation.Nullary.Decidable using (Dec; yes; no)



-- unpacking a Maybe with a proof that it is not nothing
unJust : {A : Set} (m : Maybe A) → (m ≡ nothing → ⊥) → A
unJust (just a) _ = a
unJust nothing h = ⊥-elim (h refl)

justUnJust : {A : Set} (m : Maybe A) (h : m ≡ nothing → ⊥) → m ≡ just (unJust m h)
justUnJust (just a) _ = refl
justUnJust nothing h = ⊥-elim (h refl)

listToStar : 
  ∀ {a} {A : Set a} {B : Set} {i : A} →
  Data.List.List B → Star (λ _ _ → B) i i
listToStar Data.List.[]       = ε
listToStar (x Data.List.∷ xs) = x ◅ listToStar xs

allFinSuccessor :
  (m : ℕ) →
  allFin (Data.Nat.suc m) ≡
  zero Data.List.∷ Data.List.map suc (allFin m)
allFinSuccessor m =
  cong (zero Data.List.∷_)
    (sym (map-tabulate (λ c → c) suc))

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

decideAnd : {P Q : Set} → Dec P → Dec Q → Dec (P × Q)
decideAnd (yes p) (yes q) = yes (p , q)
decideAnd (no ¬p) _ = no λ { (p , _) → ¬p p }
decideAnd (yes _) (no ¬q) = no λ { (_ , q) → ¬q q }
