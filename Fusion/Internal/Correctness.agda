module Fusion.Internal.Correctness where

open import Data.Star.List using (List)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Analyze using (Solution; Constraint)
open import Fusion.Correctness using (RealizesClusters; NoManifestFusedAway; LoopPerCluster)

import Fusion.Internal.Optimize as Optimize
import Fusion.Internal.CodeGeneration as CodeGeneration
import Fusion.Internal.Pipeline as Pipeline
import Fusion.Internal.CodegenLoops as CodegenLoops
import Fusion.Internal.OptimizeCount as OptimizeCount
import Fusion.Internal.DropCount as DropCount
import Fusion.Internal.NoManifest as NoManifest

optimize-realizes-clusters : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  RealizesClusters p s (Optimize.optimize p s corr)
optimize-realizes-clusters p s corr = OptimizeCount.optimize-realizes-clusters p s corr

dropFusedAway-no-manifest : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s)
  (k : K ε τ) (eq : k ≡ Optimize.optimize p s corr) →
  NoManifestFusedAway p s (Pipeline.dropFusedAway corr k eq)
dropFusedAway-no-manifest corr k refl = NoManifest.noManifest corr

codegen-loop-per-cluster : {Γ : ctxt} {τ : List ATy'} (k : K Γ τ) →
  LoopPerCluster k (CodeGeneration.codegen k)
codegen-loop-per-cluster k = CodegenLoops.codegen-loop-per-cluster k
