module Fusion.Internal.Final where

import Data.List
open import Data.Star.List using (List)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε)
open import Data.Nat using (ℕ)
open import Data.Product using (proj₁; proj₂)

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Internal.Dataflow using (DataflowGraph; dataflowGraph)
open import Fusion.Analyze
open import Fusion.Internal.Optimize
open import Fusion.Internal.Liveness
open import Fusion.Internal.CodegenSound using (GatherK; EqL)
open import Fusion.Internal.CodeGeneration using (codegen)
open import Fusion.Internal.PruneSound using (prunedProgram)
open import Fusion.Internal.SafeSched
open import Fusion.Internal.Consumed

open import Fusion.Internal.Utils

-- The whole pipeline is sound for a checked solution: the fused program, with its fused-away
-- arrays dropped (the pass cannot fail), is turned into imperative code that computes the
-- original program's result. The conditions on the solution are all in Constraint, which
-- includes that the results are not fused away (ResOK) and that every fused-away array is read
-- by another operation of its cluster (ConsC). Only the gather indices must still be in range
-- (GatherK).
pipelineSoundFinal : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  GatherK (prunedProgram p s corr (passSucceeds p s corr (constraintResOK corr) (optimizeCons p s corr (constraintConsC corr)))) ε →
  EqL τ (⟦ p ⟧ₗ ε)
    (idxAll {τ} (⟦ proj₁ (proj₂ (codegen (prunedProgram p s corr (passSucceeds p s corr (constraintResOK corr) (optimizeCons p s corr (constraintConsC corr)))))) ⟧ᵢ ε ∅ᵥ)
                (proj₂ (proj₂ (codegen (prunedProgram p s corr (passSucceeds p s corr (constraintResOK corr) (optimizeCons p s corr (constraintConsC corr))))))))
pipelineSoundFinal p s corr gather =
  finalPipelineSound p s corr (constraintResOK corr) (optimizeCons p s corr (constraintConsC corr)) gather
