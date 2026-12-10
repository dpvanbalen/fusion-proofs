module fusion where

open import Data.Star.List using (List)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; proj₁; proj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Fusion.Example
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Analyze using (Solution; Constraint; constraintResOK; constraintConsC)
open import Fusion.Internal.PruneSound using (PassSucceeds; prunedProgram)
open import Fusion.Internal.CodegenSound using (GatherK; EqL)
open import Fusion.Utils

-- The proof modules, checked as part of the development
import Fusion.Internal.Sound
import Fusion.Internal.CodegenSound
import Fusion.Internal.ShapeSound
import Fusion.Internal.LivenessSound
import Fusion.Internal.Total
import Fusion.Internal.Position
import Fusion.Internal.Safety
import Fusion.Internal.SafeSched
import Fusion.Internal.Consumed
import Fusion.Internal.PruneSound
import Fusion.Final

-- Synonyms of the key functions of the pipeline, to give reviewers an overview.
-- The implementations refer to the real definitions.
import Fusion.Analyze as Analyze
import Fusion.Optimize as Optimize
import Fusion.CodeGeneration as CodeGeneration
import Fusion.Liveness as Liveness
import Fusion.Internal.Sound as Sound
import Fusion.Internal.Consumed as Consumed
import Fusion.Internal.SafeSched as SafeSched
import Fusion.Internal.PruneSound as PruneSound
import Fusion.Final as Final

-- analysis: the constraints a solution must satisfy
analyze : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) → Dec (Constraint l s)
analyze = Analyze.analyze

-- optimize: given a checked solution, fuse the program
optimize : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (p : L Γ τ n) (s : Solution p) → Constraint p s → K Γ τ
optimize = Optimize.optimize

-- code generation: imperative loops for a fused program
codegen : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Σ ctxt (λ Δ → I Γ Δ ∅ × AllIn Δ τ)
codegen = CodeGeneration.codegen

-- soundness: the fused program has the same semantics as the original one
sound : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  ⟦ p ⟧ₗ ε ≡ ⟦ optimize p s corr ⟧ₖ ε
sound = Sound.sound

-- liveness soundness: the whole pipeline with the liveness pass (dropFusedAway, through
-- prunedProgram) is sound for a checked solution; everything it needs is in Constraint
livenessSound : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  GatherK (prunedProgram p s corr (SafeSched.passSucceeds p s corr (constraintResOK corr) (Consumed.optimizeCons p s corr (constraintConsC corr)))) ε →
  EqL τ (⟦ p ⟧ₗ ε)
    (idxAll {τ} (⟦ proj₁ (proj₂ (codegen (prunedProgram p s corr (SafeSched.passSucceeds p s corr (constraintResOK corr) (Consumed.optimizeCons p s corr (constraintConsC corr)))))) ⟧ᵢ ε ∅ᵥ)
                (proj₂ (proj₂ (codegen (prunedProgram p s corr (SafeSched.passSucceeds p s corr (constraintResOK corr) (Consumed.optimizeCons p s corr (constraintConsC corr))))))))
livenessSound = Final.pipelineSoundFinal
