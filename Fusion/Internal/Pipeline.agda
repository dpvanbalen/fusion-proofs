module Fusion.Internal.Pipeline where

import Data.List
open import Data.Star.List using (List)
open import Data.Nat using (ℕ)
open import Data.Product using (proj₁; proj₂)
open import Data.Empty using (⊥)
open import Data.Maybe using (just; nothing)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)

open import Fusion.Example
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Analyze using (Solution; Constraint; constraintResOK; constraintConsC)
open import Fusion.Internal.PruneSound using (prunedProgram)
open import Fusion.Internal.CodegenSound using (GatherK; EqL)
open import Fusion.Internal.Utils using (unJust; justUnJust)

import Fusion.Internal.Liveness as Liveness
import Fusion.Internal.Optimize as Optimize
import Fusion.Internal.CodeGeneration as CodeGeneration
import Fusion.Internal.SafeSched as SafeSched
import Fusion.Internal.Consumed as Consumed
import Fusion.Internal.Final as Final
import Fusion.Internal.LivenessSound as LivenessSound

nothing≢just : {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing≢just ()

-- the liveness pass on the optimized program never returns nothing, since the constraint
-- guarantees that the pass succeeds
liveNotNothing : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  Liveness.dropFusedAway p s (Optimize.optimize p s corr) ≡ nothing → ⊥
liveNotNothing p s corr eq =
  nothing≢just (trans (sym eq)
    (proj₂ (SafeSched.passSucceeds p s corr (constraintResOK corr) (Consumed.optimizeCons p s corr (constraintConsC corr)))))

-- liveness pass: drops the arrays that the constraint marks as fused away. The pass cannot
-- fail for a checked constraint (ResOK and ConsC are part of it), so the Just is unpacked here.
dropFusedAway : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s)
  (k : K ε τ) → k ≡ Optimize.optimize p s corr → K ε τ
dropFusedAway {τ} {n} {p} {s} corr k eq =
  unJust (Liveness.dropFusedAway p s k)
    (λ dropNothing → liveNotNothing p s corr (subst (λ x → Liveness.dropFusedAway p s x ≡ nothing) eq dropNothing))

-- the Maybe-valued liveness pass returns exactly this program
dropFusedAway-just : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  Liveness.dropFusedAway p s (Optimize.optimize p s corr) ≡ just (dropFusedAway corr (Optimize.optimize p s corr) refl)
dropFusedAway-just {τ} {n} {p} {s} corr = justUnJust (Liveness.dropFusedAway p s (Optimize.optimize p s corr)) (liveNotNothing p s corr)

-- the unpacked program is the one that the pruned-program witness of the Final theorem gives
dropFusedAway-prune : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  dropFusedAway corr (Optimize.optimize p s corr) refl ≡ prunedProgram p s corr (SafeSched.passSucceeds p s corr (constraintResOK corr) (Consumed.optimizeCons p s corr (constraintConsC corr)))
dropFusedAway-prune {τ} {n} {p} {s} corr =
  justInj (trans (sym (dropFusedAway-just corr))
    (proj₂ (SafeSched.passSucceeds p s corr (constraintResOK corr) (Consumed.optimizeCons p s corr (constraintConsC corr)))))
  where
    justInj : {A : Set} {a b : A} → just a ≡ just b → a ≡ b
    justInj refl = refl

-- liveness does not change the semantics: dropping the fused-away arrays gives the optimized program
dropFusedAway-sound : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  ⟦ dropFusedAway corr (Optimize.optimize p s corr) refl ⟧ₖ ε ≡ ⟦ Optimize.optimize p s corr ⟧ₖ ε
dropFusedAway-sound {τ} {n} {p} {s} corr =
  LivenessSound.dropFusedAwayWithSound
    (Data.List.map (λ cl → Liveness.clusterFlagsScan p s cl (Data.List.allFin _))
      (Data.List.allFin (Solution.m s)))
    ε (Optimize.optimize p s corr) (dropFusedAway corr (Optimize.optimize p s corr) refl) (dropFusedAway-just corr)

-- whole pipeline soundness: the imperative code produced from the liveness-pruned program
-- computes the same arrays as the original program; everything it needs is in Constraint
wholePipelineSound : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  GatherK (dropFusedAway corr (Optimize.optimize p s corr) refl) ε →
  EqL τ (⟦ p ⟧ₗ ε) (codegenOutput (CodeGeneration.codegen (dropFusedAway corr (Optimize.optimize p s corr) refl)) ε)
wholePipelineSound {τ} {n} {p} {s} corr gather =
  subst (λ k → EqL τ (⟦ p ⟧ₗ ε) (codegenOutput (CodeGeneration.codegen k) ε))
    (sym (dropFusedAway-prune corr))
    (Final.pipelineSoundFinal p s corr (subst (λ k → GatherK k ε) (dropFusedAway-prune corr) gather))
