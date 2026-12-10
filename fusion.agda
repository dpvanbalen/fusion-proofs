module fusion where

open import Data.Star.List using (List)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; proj₁; proj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Maybe using (Maybe; just)

open import Fusion.Example
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Analyze using (Solution; Constraint)
open import Fusion.Internal.CodegenSound using (WF; GatherK; EqL)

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
import Fusion.Internal.Final

-- Synonyms of the key functions of the pipeline, to give reviewers an overview.
-- The implementations refer to the real definitions.
import Fusion.Analyze as Analyze
import Fusion.Internal.Optimize as Optimize
import Fusion.Internal.CodeGeneration as CodeGeneration
import Fusion.Internal.Liveness as Liveness
import Fusion.Internal.Sound as Sound
import Fusion.Internal.Consumed as Consumed
import Fusion.Internal.SafeSched as SafeSched
import Fusion.Internal.PruneSound as PruneSound
import Fusion.Internal.Final as Final
import Fusion.Internal.Pipeline as Pipeline
import Fusion.Internal.Correctness as Correctness
open import Fusion.Correctness using (RealizesClusters; NoManifestFusedAway; LoopPerCluster)

-- analysis: the constraints a solution must satisfy
analyze : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) → Dec (Constraint l s)
analyze = Analyze.analyze

-- optimize: given a checked solution, fuse the program
optimize : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (p : L Γ τ n) (s : Solution p) → Constraint p s → K Γ τ
optimize = Optimize.optimize

-- soundness: the fused program has the same semantics as the original one
sound : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  ⟦ p ⟧ₗ ε ≡ ⟦ optimize p s corr ⟧ₖ ε
sound = Sound.sound

-- code generation: imperative loops for a fused program
codegen : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Σ ctxt λ Δ → I Γ Δ ∅ × AllIn Δ τ
codegen = CodeGeneration.codegen

-- codegen soundness: the imperative code of a well-formed K program computes the same arrays
codegenSound : {Γ : ctxt} {τ : List ATy'} (k : K Γ τ) (env : Environment Γ) → WF k env →
  EqL τ (⟦ k ⟧ₖ env) (codegenOutput (codegen k) env)
codegenSound = Sound.codegenSound

-- Liveness: convert superfluous Diagonals into Verticals.
dropFusedAway : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s)
  (k : K ε τ) → k ≡ optimize p s corr → K ε τ
dropFusedAway = Pipeline.dropFusedAway

-- liveness does not change the semantics
dropFusedAway-sound : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  ⟦ dropFusedAway corr (optimize p s corr) refl ⟧ₖ ε ≡ ⟦ optimize p s corr ⟧ₖ ε
dropFusedAway-sound = Pipeline.dropFusedAway-sound

-- whole pipeline soundness: liveness, then codegen, computes the same arrays as the original program
wholePipelineSound : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  GatherK (dropFusedAway corr (optimize p s corr) refl) ε →
  EqL τ (⟦ p ⟧ₗ ε) (codegenOutput (codegen (dropFusedAway corr (optimize p s corr) refl)) ε)
wholePipelineSound = Pipeline.wholePipelineSound

-- Correctness of the individual passes (the proofs are still to be done)

-- optimize makes the clusters of the solution
optimize-realizes-clusters : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  RealizesClusters p s (optimize p s corr)
optimize-realizes-clusters = Correctness.optimize-realizes-clusters

-- dropFusedAway never makes a fused-away array manifest
dropFusedAway-no-manifest : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s)
  (k : K ε τ) (eq : k ≡ optimize p s corr) →
  NoManifestFusedAway p s (dropFusedAway corr k eq)
dropFusedAway-no-manifest = Correctness.dropFusedAway-no-manifest

-- codegen creates a single loop per cluster
codegen-loop-per-cluster : {Γ : ctxt} {τ : List ATy'} (k : K Γ τ) →
  LoopPerCluster k (codegen k)
codegen-loop-per-cluster = Correctness.codegen-loop-per-cluster
