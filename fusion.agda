-- This file gives an overview.

-- In the Internal folder are implementation details and proofs that do not need to be trusted;
-- their type (e.g. 'sound' below) should be enough. Expect long, illegible, LLM-generated proofs. The modules in Internal
-- are only imported here and in Example.agda, the trusted codebase (everything else) does not rely on them.

-- The other files are:

-- Language.agda defines the three languages: the input langue L, the fused language K, and the target language I;
-- Interpreters.agda defines reference interpreters for each of these languages, allowing us to prove that
-- the passes are semantics-preserving;
-- Constraint.agda defines the equivalent of the ILP constraints in the Haskell implementation,
-- in the form of a predicate over Solutions;
-- Correctness.agda contains the propositions for the proofs that are mentioned at the bottom of this file;
-- Example.agda contains one example program, and the results of calling analyze, optimize, dropFusedAway, and codegen.
-- Dataflow.agda contains some utilities, comparable to Graph.hs. This defines (in)fusible edges, lookups, etc.

module fusion where

open import Data.Star.List using (List)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Fusion.Example
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Constraint using (Solution; Constraint)
open import Fusion.Internal.CodegenSound using (WF; GatherK; EqL)

-- Synonyms of the key functions of the pipeline, to give reviewers an overview.
-- The implementations refer to the real definitions.
import Fusion.Internal.AnalyzeDecide as Analyze
import Fusion.Internal.Optimize as Optimize
import Fusion.Internal.CodeGeneration as CodeGeneration
import Fusion.Internal.Sound as Sound
import Fusion.Internal.Pipeline as Pipeline
import Fusion.Internal.Correctness as Correctness
open import Fusion.Correctness using (RealizesClusters; NoManifestFusedAway; LoopPerCluster)

-- The constraints imposed on a solution: Constraint (from Constraint.agda) defines them,
-- and Analyze additionally provides a decision procedure, which allows us to actually run the passes on programs.
analyze : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) → Dec (Constraint l s)
analyze = Analyze.analyze

-- The fusion pass
optimize : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (p : L Γ τ n) (s : Solution p) → Constraint p s → K Γ τ
optimize = Optimize.optimize

-- soundness of fusion
sound : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  ⟦ p ⟧ₗ ε ≡ ⟦ optimize p s corr ⟧ₖ ε
sound = Sound.sound

-- code generation: imperative loops for a fused program
codegen : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Σ ctxt λ Δ → I Γ Δ ∅ × AllIn Δ τ
codegen = CodeGeneration.codegen

-- soundness of codegen. This takes an extra constraint (WF), and only guarantees equality within the bounds of arrays.
codegenSound : {Γ : ctxt} {τ : List ATy'} (k : K Γ τ) (env : Environment Γ) → WF k env →
  EqL τ (⟦ k ⟧ₖ env) (codegenOutput (codegen k) env)
codegenSound = Sound.codegenSound

-- Liveness: convert superfluous Diagonals into Verticals. Works on the output of fusion, but takes the original L to propagate the Constraint proofs.
dropFusedAway : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s)
  (k : K ε τ) → k ≡ optimize p s corr → K ε τ
dropFusedAway = Pipeline.dropFusedAway

-- soundness of liveness
dropFusedAway-sound : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  ⟦ dropFusedAway corr (optimize p s corr) refl ⟧ₖ ε ≡ ⟦ optimize p s corr ⟧ₖ ε
dropFusedAway-sound = Pipeline.dropFusedAway-sound

-- soundness of fusion into liveness into codegen
wholePipelineSound : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  GatherK (dropFusedAway corr (optimize p s corr) refl) ε →
  EqL τ (⟦ p ⟧ₗ ε) (codegenOutput (codegen (dropFusedAway corr (optimize p s corr) refl)) ε)
wholePipelineSound = Pipeline.wholePipelineSound

----------------------
-- Correctness indicators of the individual passes
-- These are not proofs of correctness, but in they show that none of the passes are implemented as an identity,
-- and that the outputs are of the expected size/shape. In combination with the soundness proofs, they make a strong
-- argument for full correctness, even though all they do is compare counts.
----------------------

-- optimize makes as many clusters as are in the Solution
optimize-realizes-clusters : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  RealizesClusters p s (optimize p s corr)
optimize-realizes-clusters = Correctness.optimize-realizes-clusters

-- after liveness, the number of manifest arrays is equal to those in the Solution
dropFusedAway-no-manifest : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s)
  (k : K ε τ) (eq : k ≡ optimize p s corr) →
  NoManifestFusedAway p s (dropFusedAway corr k eq)
dropFusedAway-no-manifest = Correctness.dropFusedAway-no-manifest

-- codegen creates as many loops as there as clusters in K
codegen-loop-per-cluster : {Γ : ctxt} {τ : List ATy'} (k : K Γ τ) →
  LoopPerCluster k (codegen k)
codegen-loop-per-cluster = Correctness.codegen-loop-per-cluster
