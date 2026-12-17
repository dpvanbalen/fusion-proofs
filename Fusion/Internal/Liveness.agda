module Fusion.Internal.Liveness where

import Data.List
import Data.Fin
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin)
open import Data.Maybe using (Maybe; just; nothing; map; _>>=_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Constraint using (Solution)
-- deleting one entry of a list
data Del (y : ATy') : List ATy' → List ATy' → Set where
  delHere : {xs : List ATy'} → Del y (y ◅ xs) xs
  delThere : {x : ATy'} {xs ys : List ATy'} → Del y xs ys → Del y (x ◅ xs) (x ◅ ys)

-- Where an output of a fusion comes from, after removing it from the outputs:
--   - from a Diagonal (also consumed by the right side): the Diagonal becomes a Vertical;
--   - from a left or right output that is not consumed: the producer has to drop it too.
data Origin (y : ATy') (li lo ri ro ti to' : List ATy') : Set where
  viaDiag : Fusion li lo ri ro ti to' → Origin y li lo ri ro ti to'
  viaLeft : {lo' : List ATy'} → Del y lo lo' → Fusion li lo' ri ro ti to' →
            Origin y li lo ri ro ti to'
  viaRight : {ro' : List ATy'} → Del y ro ro' → Fusion li lo ri ro' ti to' →
             Origin y li lo ri ro ti to'

dropIn : {y : ATy'} {li lo ri ro ti to to' : List ATy'} →
  Del y to to' → Fusion li lo ri ro ti to → Origin y li lo ri ro ti to'
dropIn () Base
dropIn d (Vertical o f) with dropIn d f
... | viaDiag f' = viaDiag (Vertical o f')
... | viaLeft dl f' = viaLeft (delThere dl) (Vertical o f')
... | viaRight dr f' = viaRight dr (Vertical o f')
dropIn delHere (Diagonal o f) = viaDiag (Vertical o f)
dropIn (delThere d) (Diagonal o f) with dropIn d f
... | viaDiag f' = viaDiag (Diagonal o f')
... | viaLeft dl f' = viaLeft (delThere dl) (Diagonal o f')
... | viaRight dr f' = viaRight dr (Diagonal o f')
dropIn d (Horizontal f) with dropIn d f
... | viaDiag f' = viaDiag (Horizontal f')
... | viaLeft dl f' = viaLeft dl (Horizontal f')
... | viaRight dr f' = viaRight dr (Horizontal f')
dropIn d (leftIn f) with dropIn d f
... | viaDiag f' = viaDiag (leftIn f')
... | viaLeft dl f' = viaLeft dl (leftIn f')
... | viaRight dr f' = viaRight dr (leftIn f')
dropIn d (rightIn f) with dropIn d f
... | viaDiag f' = viaDiag (rightIn f')
... | viaLeft dl f' = viaLeft dl (rightIn f')
... | viaRight dr f' = viaRight dr (rightIn f')
dropIn delHere (leftOut f) = viaLeft delHere f
dropIn (delThere d) (leftOut f) with dropIn d f
... | viaDiag f' = viaDiag (leftOut f')
... | viaLeft dl f' = viaLeft (delThere dl) (leftOut f')
... | viaRight dr f' = viaRight dr (leftOut f')
dropIn delHere (rightOut f) = viaRight delHere f
dropIn (delThere d) (rightOut f) with dropIn d f
... | viaDiag f' = viaDiag (rightOut f')
... | viaLeft dl f' = viaLeft dl (rightOut f')
... | viaRight dr f' = viaRight (delThere dr) (rightOut f')

-- Removes an output of a cluster, if every producer of it can stop producing it: an output
-- that is also consumed inside the cluster (a Diagonal). An output of a single operation
-- cannot be removed.
dropCluster : {Γ : ctxt} {τ : ATy} {y : ATy'} {outs' : List ATy'} →
  Del y (AOut τ) outs' → Cluster Γ τ → Maybe (Cluster Γ (AIn τ ≡> outs'))
dropCluster d (sop o) = nothing
dropCluster d (fuse p x l r) with dropIn d x
... | viaDiag x' = just (fuse p x' l r)
... | viaLeft dl x' with dropCluster dl l
...   | nothing = nothing
...   | just l' = just (fuse p x' l' r)
dropCluster d (fuse p x l r) | viaRight dr x' with dropCluster dr r
...   | nothing = nothing
...   | just r' = just (fuse p x' l r')

-- Strengthening: renaming a program after deleting an entry of its context. It fails
-- exactly when the deleted entry is used, which is the liveness analysis.
delPtr : {y x : ATy'} {Δ Δ' : ctxt} → Del y Δ Δ' → x ∈ Δ → Maybe (x ∈ Δ')
delPtr delHere (done refl ◅ ε) = nothing
delPtr delHere (step _ ◅ p) = just p
delPtr (delThere d) (done refl ◅ ε) = just (done refl ◅ ε)
delPtr (delThere d) (step _ ◅ p) = map (λ q → step _ ◅ q) (delPtr d p)

delPrefix : {y : ATy'} {Δ Δ' : ctxt} (σ : List ATy') → Del y Δ Δ' → Del y (σ ◅◅ Δ) (σ ◅◅ Δ')
delPrefix ε d = d
delPrefix (x ◅ σ) d = delThere (delPrefix σ d)

delAppendRight : {y : ATy'} {σ σ' Γ : ctxt} → Del y σ σ' → Del y (σ ◅◅ Γ) (σ' ◅◅ Γ)
delAppendRight delHere = delHere
delAppendRight (delThere d) = delThere (delAppendRight d)

strEOp : {y : ATy'} {Δ Δ' : ctxt} {a : ETy} → Del y Δ Δ' → EOp Δ a → Maybe (EOp Δ' a)
strEOp d (prim x) = just (prim x)
strEOp d (idx p i) = delPtr d p >>= λ p' → strEOp d i >>= λ i' → just (idx p' i')

strOp : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} → Del y Δ Δ' → Op Δ τ → Maybe (Op Δ' τ)
strOp d (Map f) = map Map (strEOp d f)
strOp d (Generate n f) = strEOp d n >>= λ n' → strEOp d f >>= λ f' → just (Generate n' f')
strOp d Gather = just Gather

strAll : {y : ATy'} {Δ Δ' : ctxt} {τs : List ATy'} → Del y Δ Δ' → AllIn Δ τs → Maybe (AllIn Δ' τs)
strAll d all[] = just all[]
strAll d (all∷ p ps) = delPtr d p >>= λ p' → strAll d ps >>= λ ps' → just (all∷ p' ps')

strCluster : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} → Del y Δ Δ' → Cluster Δ τ → Maybe (Cluster Δ' τ)
strCluster d (sop o) = map sop (strOp d o)
strCluster d (fuse p x l r) =
  strCluster d l >>= λ l' → strCluster d r >>= λ r' → just (fuse p x l' r')

strK : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} → Del y Δ Δ' → K Δ τ → Maybe (K Δ' τ)
strK d (var p) = map var (delPtr d p)
strK d (alet {σ = σ} b s) =
  strK d b >>= λ b' → strK (delPrefix σ d) s >>= λ s' → just (alet b' s')
strK d unit = just unit
strK d (select ixs) = map select (strAll d ixs)
strK d (cluster c ixs) =
  strCluster d c >>= λ c' → strAll d ixs >>= λ ixs' → just (cluster c' ixs')

-- the number of entries of a list
listLen : List ATy' → ℕ
listLen ε = 0
listLen (x ◅ xs) = suc (listLen xs)

-- the first flagged entry of a list, with the flags that remain after deleting it
DelOf : List ATy' → Set
DelOf σ = Σ ATy' λ y → Σ (List ATy') λ σ' → Del y σ σ'

firstFlagged : (σ : List ATy') → Data.List.List Bool →
  Maybe (DelOf σ × Data.List.List Bool)
firstFlagged ε fs = nothing
firstFlagged (x ◅ xs) Data.List.[] = nothing
firstFlagged (x ◅ xs) (true Data.List.∷ bs) = just ((x , xs , delHere) , bs)
firstFlagged (x ◅ xs) (false Data.List.∷ bs) =
  map (λ { ((y , ys , d) , bs') → (y , x ◅ ys , delThere d) , (false Data.List.∷ bs') })
    (firstFlagged xs bs)

-- the result of pruning a let: the outputs that remain, the cluster, and the rest
Pruned : ctxt → List ATy' → Set
Pruned Γ τ = Σ (List ATy') λ σ → K Γ σ × K (σ ◅◅ Γ) τ

-- For a cluster bound by a let, removes the outputs flagged as fused away (one flag per
-- output of the cluster, in order; they come from the solution, so nothing is analysed). An
-- output that is flagged is removed by turning its Diagonal into a Vertical; the pruning
-- fails (nothing) if a flagged output cannot be removed from the cluster, or if the rest of
-- the program uses it. The fuel bounds the number of removals.
pruneAlet : {Γ : ctxt} {σ τ : List ATy'} → ℕ → Data.List.List Bool →
  K Γ σ → K (σ ◅◅ Γ) τ → Maybe (Pruned Γ τ)
pruneAlet {σ = σ} f fs b s with firstFlagged σ fs
... | nothing = just (σ , b , s)
pruneAlet zero fs b s | just _ = nothing
pruneAlet (suc f) fs (cluster {_} {τc} c ixs) s | just ((y , σ' , d) , fs')
  with dropCluster d c | strK (delAppendRight d) s
... | just c' | just s' = pruneAlet f fs' (cluster c' ixs) s'
... | _ | _ = nothing
pruneAlet (suc f) fs b s | just _ = nothing

-- one list of flags for every let-bound cluster, in order; lets beyond the flags are kept
dropFusedAwayWith : {Γ : ctxt} {τ : List ATy'} →
  Data.List.List (Data.List.List Bool) → K Γ τ → Maybe (K Γ τ)
dropFusedAwayWith Data.List.[] k = just k
dropFusedAwayWith (fs Data.List.∷ fss) (alet {σ = σ} b s) =
  pruneAlet (listLen σ) fs b s >>= λ { (σ'' , b'' , s'') →
  dropFusedAwayWith fss s'' >>= λ s''' →
  just (alet b'' s''') }
dropFusedAwayWith (fs Data.List.∷ fss) k = just k

-- the fused-away flag of every operation of a cluster, in the order of the cluster outputs
clusterFlagsScan : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) →
  Fin (Solution.m s) → Data.List.List (Fin n) → Data.List.List Bool
clusterFlagsScan l s cl Data.List.[] = Data.List.[]
clusterFlagsScan l s cl (ix Data.List.∷ rest)
  with Solution.clusterOf s ix Data.Fin.≟ cl
... | yes _ = Solution.fusedAway s ix Data.List.∷ clusterFlagsScan l s cl rest
... | no _ = clusterFlagsScan l s cl rest

-- Drops from the fused program the arrays that the solution marks as fused away, from the
-- outputs of their clusters (optimize schedules the clusters in order). Fails if an array
-- cannot be dropped.
dropFusedAway : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {τ' : List ATy'} →
  (l : L Γ τ n) → (s : Solution l) → K Γ τ' → Maybe (K Γ τ')
dropFusedAway {n = n} l s =
  dropFusedAwayWith
    (Data.List.map (λ cl → clusterFlagsScan l s cl (Data.List.allFin n))
      (Data.List.allFin (Solution.m s)))
