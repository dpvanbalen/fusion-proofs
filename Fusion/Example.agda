module Fusion.Example where

open import Data.Bool using (false)
open import Data.Fin using (Fin)
open import Data.Product using (proj₁; proj₂)
open import Data.Star.List using ([]; _∷_)
open import Data.Star.Pointer using (step; done)
open import Data.Unit using (tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

open import Fusion.Utils
open import Fusion.Language
open import Fusion.Internal
open import Fusion.Analyze
open import Fusion.Optimize

-- examples
-----------

-- foo = map id (generate id :: [Int])
foo : {Γ : ctxt} → L Γ (arr int ∷ []) 2
foo = alet
  (op (Generate (prim 10) (prim (λ i → i))) all[])
  (op (Map (prim (λ x → x))) (all∷ (done refl ◅ ε) all[]))

fusedfoo : {Γ : ctxt} → K Γ (arr int ∷ [])
fusedfoo = alet
  (cluster {_} {ε ≡> (arr int ∷ arr int ∷ ε)}
    (fuse
      (perm-keep perm-empty)
      (Diagonal (rightOut Base))
      (sop (Generate (prim 10) (prim (λ i → i))))
      (sop (Map (prim (λ x → x)))))
    all[])
  (select (all∷ (step _ ◅ (done refl ◅ ε)) all[]))

solutionFoo : Solution (foo {Γ = ε})
solutionFoo = record
  { m = 1
  ; clusterOf = λ where
      Fin.zero → Fin.zero
      (Fin.suc Fin.zero) → Fin.zero
  ; outputOrder = λ _ → 0
  ; fusedAway = λ _ → false
  }

solutionFooValid : Constraint (foo {Γ = ε}) solutionFoo
solutionFooValid = toWitness {a? = analyze (foo {Γ = ε}) solutionFoo} tt

optimizeFooIsFusedFoo :
  optimize (foo {Γ = ε}) solutionFoo solutionFooValid ≡ fusedfoo {Γ = ε}
optimizeFooIsFusedFoo = refl
