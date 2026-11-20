module Fusion.Example where

open import Data.Fin using (Fin)
open import Data.Star.List using ([]; _∷_)
open import Data.Star.Pointer using (step; done)
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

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
  }

buildSolutionFoo : BuildSolution (foo {Γ = ε}) solutionFoo
buildSolutionFoo = record
  { schedule = scheduleStep refl scheduleDone
  ; resultSelection = all∷ (step _ ◅ (done refl ◅ ε)) all[]
  ; operationEnvironment = λ where
      Fin.zero →
        proj₁ (proj₂
          (strongestOp
            (proj₂ (proj₂ (lookupOp (foo {Γ = ε}) Fin.zero)))))
      (Fin.suc Fin.zero) →
        proj₁ (proj₂
          (strongestOp
            (proj₂
              (proj₂ (lookupOp (foo {Γ = ε}) (Fin.suc Fin.zero))))))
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

mapInputSelection : AllIn (arr int ◅ arr int ◅ ε) (arr int ◅ ε)
mapInputSelection = all∷ (step _ ◅ done refl ◅ ε) all[]

mapStrongInput :
  StrongOpWithInputs (arr int ◅ arr int ◅ ε)
    ((arr int ◅ ε) ≡> (arr int ◅ ε))
mapStrongInput =
  strongOpWithInputs (Map (prim (λ x → x))) mapInputSelection

mapInputRestoration :
  weakenAllIn (StrongOpWithInputs.inputs mapStrongInput)
    (StrongOpWithInputs.inputWeakening mapStrongInput) ≡ mapInputSelection
mapInputRestoration = refl

environmentInputRouting :
  mergePlanInputs
    (routeEnvironmentInput
      {Γ = arr int ◅ arr int ◅ ε} {prefix = arr int ◅ arr int ◅ ε}
      (step _ ◅ done refl ◅ ε)) ≡
  all∷ (step _ ◅ step _ ◅ step _ ◅ done refl ◅ ε) all[]
environmentInputRouting = refl

prefixInputRouting :
  mergePlanInputs
    (routePrefixInput
      {Γ = arr int ◅ ε} {prefix = arr int ◅ arr int ◅ ε}
      (step _ ◅ done refl ◅ ε)) ≡
  all∷ (step _ ◅ done refl ◅ ε) all[]
prefixInputRouting = refl
