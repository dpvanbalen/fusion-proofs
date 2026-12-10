module Fusion.Example where

open import Data.Bool using (false; true)
open import Data.Fin using (Fin)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Star.List using ([]; _∷_)
open import Data.Star.Pointer using (step; done)
open import Data.Unit using (tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Maybe using (just)
open import Relation.Nullary.Decidable using (toWitness)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal
open import Fusion.Analyze
open import Fusion.Internal.Optimize
open import Fusion.Internal.CodeGeneration
open import Fusion.Internal.Liveness using (dropFusedAway)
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
      (Diagonal 0 (rightOut Base))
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

-- same clustering, but the Generate array is marked as fused away (m = 1)
solutionFooAway : Solution (foo {Γ = ε})
solutionFooAway = record solutionFoo
  { fusedAway = λ where
      Fin.zero → true
      _ → false
  }

solutionFooAwayValid : Constraint (foo {Γ = ε}) solutionFooAway
solutionFooAwayValid = toWitness {a? = analyze (foo {Γ = ε}) solutionFooAway} tt

-- optimize ignores fusedAway: the Generate array is still output (Diagonal),
-- where a fused-away array should give a Vertical edge and no output
optimizeFooAway :
  optimize (foo {Γ = ε}) solutionFooAway solutionFooAwayValid ≡ fusedfoo {Γ = ε}
optimizeFooAway = refl

-- hand-written imperative code for fusedfoo: both outputs are allocated, then
-- one loop fills them. The Map output (head of the context) is written from the
-- Generate output's value.
fusedFooCode : I ε (arr int ◅ arr int ◅ ε) ∅
fusedFooCode =
  ((alloc (iprim 10) (iprim 0) ⨾ (alloc (iprim 10) (iprim 0) ⨾ skip)) ⨾
   (for (iprim 10)
      (bind (iapp (iprim (λ i → i)) (ivar here))
        (bind (iapp (iprim (λ x → x)) (ivar here))
          ((write (step _ ◅ (done refl ◅ ε)) (ivar (there (there here))) (ivar (there here))) ⨾
           (write (done refl ◅ ε) (ivar (there (there here))) (ivar here) ⨾ skip)))))) ⨾
  skip

codegenFusedFooIsFusedFooCode :
  codegen (fusedfoo {Γ = ε}) ≡ (arr int ◅ arr int ◅ ε , fusedFooCode , all∷ (done refl ◅ ε) all[])
codegenFusedFooIsFusedFooCode = refl

-- a Generate of indices fused (vertically) into a Gather over an external array
gatherK : K (arr int ◅ ε) (arr int ◅ ε)
gatherK = cluster {_} {(arr int ◅ ε) ≡> (arr int ◅ ε)}
  (fuse
    (perm-keep (perm-keep perm-empty))
    (Vertical 0 (rightIn (rightOut Base)))
    (sop (Generate (prim 10) (prim (λ i → i))))
    (sop Gather))
  (all∷ (done refl ◅ ε) all[])

-- the index i1 is the Generate element itself; the gathered value x is bound once
gatherCode : I (arr int ◅ ε) (arr int ◅ arr int ◅ ε) ∅
gatherCode =
  ((alloc (iprim 10) (iprim 0) ⨾ skip) ⨾
   (for (iprim 10)
      (bind (iapp (iprim (λ i → i)) (ivar here))
        (bind (read (step _ ◅ (done refl ◅ ε)) (ivar here))
          ((write (done refl ◅ ε) (ivar (there (there here))) (ivar here)) ⨾ skip)))))

codegenGatherK :
  codegen gatherK ≡ (arr int ◅ arr int ◅ ε , gatherCode , all∷ (done refl ◅ ε) all[])
codegenGatherK = refl

-- the Generate is the source (second input) of the Gather, the indices are external
gatherSourceK : K (arr int ◅ ε) (arr int ◅ ε)
gatherSourceK = cluster {_} {(arr int ◅ ε) ≡> (arr int ◅ ε)}
  (fuse
    perm-swap
    (Vertical 2 (rightIn (rightOut Base)))
    (sop (Generate (prim 10) (prim (λ i → i))))
    (sop Gather))
  (all∷ (done refl ◅ ε) all[])

-- the Generate feeds only the Gather source (Vertical, so not an output): it is not
-- bound at the loop index, and the element is computed once, at i1
gatherSourceCode : I (arr int ◅ ε) (arr int ◅ arr int ◅ ε) ∅
gatherSourceCode =
  ((alloc (len (done refl ◅ ε)) (iprim 0) ⨾ skip) ⨾
   (for (len (step _ ◅ (done refl ◅ ε)))
      (bind (read (step _ ◅ (done refl ◅ ε)) (ivar here))
        (bind (iapp (iprim (λ i → i)) (ivar here))
          ((write (done refl ◅ ε) (ivar (there (there here))) (ivar here)) ⨾ skip)))))

codegenGatherSourceK :
  codegen gatherSourceK ≡ (arr int ◅ arr int ◅ ε , gatherSourceCode , all∷ (done refl ◅ ε) all[])
codegenGatherSourceK = refl

-- two Maps over the same array, fused horizontally
horizK : K (arr int ◅ ε) (arr int ◅ arr int ◅ ε)
horizK = cluster {_} {(arr int ◅ ε) ≡> (arr int ◅ arr int ◅ ε)}
  (fuse
    (perm-keep perm-empty)
    (Horizontal (leftOut (rightOut Base)))
    (sop (Map (prim (λ x → x))))
    (sop (Map (prim (λ x → x)))))
  (all∷ (done refl ◅ ε) all[])

-- horizontal fusion shares the loop and the read: the shared input is read once,
-- into a local that both Maps use
horizCode : I (arr int ◅ ε) (arr int ◅ arr int ◅ arr int ◅ ε) ∅
horizCode =
  ((alloc (len (done refl ◅ ε)) (iprim 0) ⨾
    (alloc (len (step _ ◅ (done refl ◅ ε))) (iprim 0) ⨾ skip)) ⨾
   (for (len (step _ ◅ (step _ ◅ (done refl ◅ ε))))
      (bind (read (step _ ◅ (step _ ◅ (done refl ◅ ε))) (ivar here))
        (bind (iapp (iprim (λ x → x)) (ivar here))
          (bind (iapp (iprim (λ x → x)) (ivar (there here)))
            ((write (step _ ◅ (done refl ◅ ε)) (ivar (there (there (there here)))) (ivar (there here))) ⨾
             (write (done refl ◅ ε) (ivar (there (there (there here)))) (ivar here) ⨾ skip)))))))

codegenHorizK :
  codegen horizK ≡ (arr int ◅ arr int ◅ arr int ◅ ε , horizCode
                   , all∷ (step _ ◅ (done refl ◅ ε)) (all∷ (done refl ◅ ε) all[]))
codegenHorizK = refl

-- two Gathers with the same indices and the same source, fused horizontally.
-- The index array and the gathered element xs[i1] are each read once: the second
-- Gather finds the first one's read in the memo of the shared source
gatherHorizK : K (arr int ◅ arr int ◅ ε) (arr int ◅ arr int ◅ ε)
gatherHorizK = cluster {_} {(arr int ◅ arr int ◅ ε) ≡> (arr int ◅ arr int ◅ ε)}
  (fuse
    (perm-keep (perm-keep perm-empty))
    (Horizontal (Horizontal (leftOut (rightOut Base))))
    (sop Gather)
    (sop Gather))
  (all∷ (done refl ◅ ε) (all∷ (step _ ◅ (done refl ◅ ε)) all[]))

gatherHorizCode : I (arr int ◅ arr int ◅ ε) (arr int ◅ arr int ◅ arr int ◅ arr int ◅ ε) ∅
gatherHorizCode =
  ((alloc (len (done refl ◅ ε)) (iprim 0) ⨾
    (alloc (len (step _ ◅ (done refl ◅ ε))) (iprim 0) ⨾ skip)) ⨾
   (for (len (step _ ◅ (step _ ◅ (done refl ◅ ε))))
      (bind (read (step _ ◅ (step _ ◅ (done refl ◅ ε))) (ivar here))
        (bind (read (step _ ◅ (step _ ◅ (step _ ◅ (done refl ◅ ε)))) (ivar here))
          ((write (step _ ◅ (done refl ◅ ε)) (ivar (there (there here))) (ivar here)) ⨾
           (write (done refl ◅ ε) (ivar (there (there here))) (ivar here) ⨾ skip))))))

codegenGatherHorizK :
  codegen gatherHorizK ≡ (arr int ◅ arr int ◅ arr int ◅ arr int ◅ ε , gatherHorizCode
                         , all∷ (step _ ◅ (done refl ◅ ε)) (all∷ (done refl ◅ ε) all[]))
codegenGatherHorizK = refl

-- the solution marks the Generate array of foo as fused away (solutionFooAway), so the
-- cluster of fusedfoo no longer outputs it and its Diagonal becomes a Vertical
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

liveFoo : dropFusedAway (foo {Γ = ε}) solutionFooAway (fusedfoo {Γ = ε}) ≡ just fusedfooLive
liveFoo = refl

-- on the output of optimize, guided by the same solution
liveOptimizeFoo :
  dropFusedAway (foo {Γ = ε}) solutionFooAway
    (optimize (foo {Γ = ε}) solutionFooAway solutionFooAwayValid)
  ≡ just fusedfooLive
liveOptimizeFoo = refl

-- nothing is marked fused away in solutionFoo, so nothing is dropped
liveFooUnchanged :
  dropFusedAway (foo {Γ = ε}) solutionFoo (fusedfoo {Γ = ε}) ≡ just fusedfoo
liveFooUnchanged = refl

-- the generated code now allocates and writes only the Map output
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
