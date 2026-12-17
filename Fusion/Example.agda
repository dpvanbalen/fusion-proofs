module Fusion.Example where

open import Data.Bool using (false; true)
open import Data.Fin using (Fin)
open import Data.Product using (_,_)
open import Data.Star.List using ([]; _∷_)
open import Data.Star.Pointer using (step; done)
open import Data.Unit using (tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Maybe using (just)
open import Relation.Nullary.Decidable using (toWitness)

open import Fusion.Language
open import Fusion.Constraint
open import Fusion.Internal.AnalyzeDecide using (analyze)
open import Fusion.Internal.Optimize
open import Fusion.Internal.CodeGeneration
open import Fusion.Internal.Liveness using (dropFusedAway)

-- foo = map id (generate id :: [Int])
foo : {Γ : ctxt} → L Γ (arr int ∷ []) 2
foo = alet
  (op (Generate (prim 10) (prim (λ i → i))) all[])
  (op (Map (prim (λ x → x))) (all∷ (done refl ◅ ε) all[]))

-- A possible (the optimal) solution: vertically fuse Generate into Map.
solutionFoo : Solution (foo {Γ = ε})
solutionFoo = record
  { m = 1
  ; clusterOf = λ where
      Fin.zero → Fin.zero
      (Fin.suc Fin.zero) → Fin.zero
  ; outputOrder = λ _ → 0
  ; fusedAway = λ where
      Fin.zero → true
      _ → false
  }
-- check that the solution satisfies the constraints
solutionFooValid : Constraint (foo {Γ = ε}) solutionFoo
solutionFooValid = toWitness {a? = analyze (foo {Γ = ε}) solutionFoo} tt

-- result of optimize
fusedfoo : {Γ : ctxt} → K Γ (arr int ∷ [])
fusedfoo = alet
  (cluster {_} {ε ≡> (arr int ∷ arr int ∷ ε)}
    (fuse
      (perm-keep perm-empty)
      (Diagonal 0 (rightOut Base))
      (sop (Generate (prim 10) (prim (λ i → i))))
      (sop (Map (prim (λ x → x)))))
    all[])
  (select (all∷ (step _ ◅ (done refl ◅ ε)) all[]))
optimizeFooIsFusedFoo :
  optimize (foo {Γ = ε}) solutionFoo solutionFooValid ≡ fusedfoo {Γ = ε}
optimizeFooIsFusedFoo = refl

-- result of dropFusedAway
fusedfooLive : {Γ : ctxt} → K Γ (arr int ∷ [])
fusedfooLive = alet
  (cluster {_} {ε ≡> (arr int ∷ ε)}
    (fuse
      (perm-keep perm-empty)
      (Vertical 0 (rightOut Base))
      (sop (Generate (prim 10) (prim (λ i → i))))
      (sop (Map (prim (λ x → x)))))
    all[])
  (select (all∷ (done refl ◅ ε) all[]))
liveFoo : dropFusedAway (foo {Γ = ε}) solutionFoo (fusedfoo {Γ = ε}) ≡ just fusedfooLive
liveFoo = refl

-- result of codegen
liveFooCode : I ε (arr int ◅ ε) ∅
liveFooCode =
  (((alloc (iprim 10) (iprim 0) ⨾ skip) ⨾
    (for (iprim 10)
       (bind (iapp (iprim (λ i → i)) (ivar here))
         (bind (iapp (iprim (λ x → x)) (ivar here))
           ((write (done refl ◅ ε) (ivar (there (there here))) (ivar here)) ⨾ skip))))) ⨾
   skip)
codegenLiveFoo :
  codegen (fusedfooLive {Γ = ε}) ≡ (arr int ◅ ε , liveFooCode , all∷ (done refl ◅ ε) all[])
codegenLiveFoo = refl
