{-# OPTIONS --allow-unsolved-metas #-}
module Fusion.Correctness where

open import Data.Star.List using (List)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_)

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Analyze using (Solution)

-- Every cluster of the solution appears as a cluster node in the fused program,
-- containing exactly the operations the solution assigns to it.
RealizesClusters : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (p : L Γ τ n) → Solution p → K Γ τ → Set
RealizesClusters p s k = {!!}

-- No array the solution marks as fused away is made manifest, i.e. none of them exits its cluster.
NoManifestFusedAway : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (p : L Γ τ n) → Solution p → K Γ τ → Set
NoManifestFusedAway p s k = {!!}

-- The imperative code has exactly one loop per cluster node of the fused program.
LoopPerCluster : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Σ ctxt (λ Δ → I Γ Δ ∅ × AllIn Δ τ) → Set
LoopPerCluster k code = {!!}
