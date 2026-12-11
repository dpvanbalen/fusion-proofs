module Fusion.Correctness where

open import Data.Star.List using (List)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Bool using (Bool; true; false; _∨_; not)
open import Data.Fin using (Fin; _≟_)
import Data.Fin as F
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Data.Product using (Σ; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Constraint using (Solution)

-- Number of cluster nodes in a fused program.
clusterNodes : {Γ : ctxt} {τ : List ATy'} → K Γ τ → ℕ
clusterNodes (var _) = 0
clusterNodes (alet b k) = clusterNodes b + clusterNodes k
clusterNodes unit = 0
clusterNodes (select _) = 0
clusterNodes (cluster _ _) = 1

-- Number of for loops in an imperative program.
loops : {Γ Δ : ctxt} {Σ : Scope} → I Γ Δ Σ → ℕ
loops skip = 0
loops (a ⨾ b) = loops a + loops b
loops (write _ _ _) = 0
loops (for _ body) = 1 + loops body
loops (alloc _ _) = 0
loops (bind _ body) = loops body

existsFin : (k : ℕ) → (Fin k → Bool) → Bool
existsFin zero _ = false
existsFin (suc k) p = p F.zero ∨ existsFin k (λ i → p (F.suc i))

bit : Bool → ℕ
bit true = 1
bit false = 0

countFin : (k : ℕ) → (Fin k → Bool) → ℕ
countFin zero _ = 0
countFin (suc k) p = bit (p F.zero) + countFin k (λ i → p (F.suc i))

-- Number of clusters of the solution that contain at least one operation.
nonEmptyClusters : {n : ℕ} (m : ℕ) → (Fin n → Fin m) → ℕ
nonEmptyClusters {n} m f = countFin m (λ cl → existsFin n (λ ix → ⌊ f ix ≟ cl ⌋))

-- Number of arrays a list of ATy' holds.
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
listLen : List ATy' → ℕ
listLen ε = 0
listLen (x ◅ xs) = suc (listLen xs)

-- Number of arrays made manifest by a fused program: the outputs of its cluster nodes.
manifestArrays : {Γ : ctxt} {τ : List ATy'} → K Γ τ → ℕ
manifestArrays (var _) = 0
manifestArrays (alet b k) = manifestArrays b + manifestArrays k
manifestArrays unit = 0
manifestArrays (select _) = 0
manifestArrays (cluster {τ = τ} _ _) = listLen (AOut τ)

-- Every nonempty cluster of the solution appears as a cluster node in the fused program.
-- TODO: only the number of cluster nodes is checked here; the operation-to-node
-- correspondence needs a link between K and the solution's op indices.
RealizesClusters : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (p : L Γ τ n) → Solution p → K Γ τ → Set
RealizesClusters p s k = clusterNodes k ≡ nonEmptyClusters (Solution.m s) (Solution.clusterOf s)

-- The arrays made manifest by the fused program are exactly the arrays the solution keeps,
-- so no array the solution marks as fused away is made manifest.
NoManifestFusedAway : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (p : L Γ τ n) → Solution p → K Γ τ → Set
NoManifestFusedAway {n = n} p s k = manifestArrays k ≡ countFin n (λ ix → not (Solution.fusedAway s ix))

-- The imperative code has exactly one loop per cluster node of the fused program.
LoopPerCluster : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Σ ctxt (λ Δ → I Γ Δ ∅ × AllIn Δ τ) → Set
LoopPerCluster k code = loops (proj₁ (proj₂ code)) ≡ clusterNodes k
