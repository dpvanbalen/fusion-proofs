module Fusion.Example where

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
open import Fusion.Analyze
open import Fusion.Optimize
open import Fusion.Sound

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
  }

buildSolutionFoo : BuildSolution (foo {Γ = ε}) solutionFoo
buildSolutionFoo = record
  { gamma = λ where
      Fin.zero → ε
  ; schedule = scheduleStep refl scheduleDone
  ; resultSelection = all∷ (step _ ◅ (done refl ◅ ε)) all[]
  ; operationEnvironment = λ where
      Fin.zero → wempty
      (Fin.suc Fin.zero) → wempty
  ; clusterEvidence = λ where
      Fin.zero →
        clusterAdd refl
          (record
            { routing = plan[]
            ; reorder = perm-empty
            })
          wempty refl
          (clusterAdd refl
            (record
              { routing = useOutput plan[]
              ; reorder = perm-keep perm-empty
              })
            wid refl
            clusterDone)
  }

buildSolutionFooIsFusedFoo :
  buildScheduled (foo {Γ = ε}) solutionFoo buildSolutionFoo
    (BuildSolution.schedule buildSolutionFoo)
    (BuildSolution.resultSelection buildSolutionFoo)
  ≡ fusedfoo {Γ = ε}
buildSolutionFooIsFusedFoo = refl
