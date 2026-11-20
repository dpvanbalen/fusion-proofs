module Fusion.Analyze where

open import Agda.Builtin.Sigma using (_,_)
open import Data.Fin using (Fin; inject₁; zero; suc; toℕ; _≟_)
import Data.List
open import Data.Nat using (ℕ; _≤_; _≤?_)
open import Data.Product using (_×_)
open import Data.Star.List using (List)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (Dec; yes; no)

open import Fusion.Utils
open import Fusion.Language
open import Fusion.Dataflow public

-- For a program with n operations, clusterOf assigns each operation a label
-- in Fin m. Constraint additionally requires:
--   * every label is at most n;
--   * each fusible edge has producer label <= consumer label;
--   * each infusible edge has producer label < consumer label.
-- The checked edges are DataflowGraph.operationFusibleEdges and
-- operationInfusibleEdges, computed per consumer in Fusion.Dataflow. Fusible
-- edges come from strengthened operation-produced array inputs; infusible edges
-- come from operation-produced arrays indexed in scalar expressions. External
-- inputs create no edges.
-- There is no separate bound on m or requirement that clusters be nonempty or
-- connected. The paper's other ILP variables, constraints and objective are
-- not represented here; no equivalence with the full ILP is claimed.
record Solution {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) : Set where
  field
    m : ℕ -- number of clusters
    clusterOf : Fin n → Fin m -- which cluster each op belongs to

data FinInList {n : ℕ} (ix : Fin n) :
     Data.List.List (Fin n) → Set where
  finHere :
    ∀ {head rest} → ix ≡ head →
    FinInList ix (head Data.List.∷ rest)
  finThere :
    ∀ {head rest} → FinInList ix rest →
    FinInList ix (head Data.List.∷ rest)

clustersBefore : {m : ℕ} → Fin m → Data.List.List (Fin m)
clustersBefore {m = Data.Nat.suc m} zero = Data.List.[]
clustersBefore {m = Data.Nat.suc m} (suc c) =
  inject₁ c Data.List.∷ Data.List.map inject₁ (clustersBefore c)

FusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Data.List.List (Fin n × Fin n) → Set
FusibleOrder s Data.List.[] = ⊤
FusibleOrder s ((producer , consumer) Data.List.∷ edges) =
  toℕ (Solution.clusterOf s producer) ≤
  toℕ (Solution.clusterOf s consumer) ×
  FusibleOrder s edges

InfusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Data.List.List (Fin n × Fin n) → Set
InfusibleOrder s Data.List.[] = ⊤
InfusibleOrder s ((producer , consumer) Data.List.∷ edges) =
  FinInList
    (Solution.clusterOf s producer)
    (clustersBefore (Solution.clusterOf s consumer)) ×
  InfusibleOrder s edges

Constraint : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
             (l : L Γ τ n) → Solution l → Set
Constraint {n = n} l s =
  ((ix : Fin n) → toℕ (Solution.clusterOf s ix) ≤ n) ×
  (((ix : Fin n) →
      FusibleOrder s
        (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)) ×
   ((ix : Fin n) → InfusibleOrder s (operationInfusibleEdges l ix)))

decideFinInList :
  {n : ℕ} → (ix : Fin n) → (indices : Data.List.List (Fin n)) →
  Dec (FinInList ix indices)
decideFinInList ix Data.List.[] = no λ ()
decideFinInList ix (head Data.List.∷ rest)
  with ix Data.Fin.≟ head | decideFinInList ix rest
... | yes refl | _ = yes (finHere refl)
... | no ix≢head | yes member = yes (finThere member)
... | no ix≢head | no ¬member =
  no λ where
    (finHere refl) → ix≢head refl
    (finThere member) → ¬member member

decideFusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (edges : Data.List.List (Fin n × Fin n)) →
  Dec (FusibleOrder s edges)
decideFusibleOrder s Data.List.[] = yes tt
decideFusibleOrder s ((producer , consumer) Data.List.∷ edges)
  with toℕ (Solution.clusterOf s producer) ≤?
       toℕ (Solution.clusterOf s consumer)
     | decideFusibleOrder s edges
... | yes edge | yes rest = yes (edge , rest)
... | no ¬edge | _ = no λ { (edge , _) → ¬edge edge }
... | yes _ | no ¬rest = no λ { (_ , rest) → ¬rest rest }

decideInfusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (edges : Data.List.List (Fin n × Fin n)) →
  Dec (InfusibleOrder s edges)
decideInfusibleOrder s Data.List.[] = yes tt
decideInfusibleOrder s ((producer , consumer) Data.List.∷ edges)
  with decideFinInList
       (Solution.clusterOf s producer)
       (clustersBefore (Solution.clusterOf s consumer))
     | decideInfusibleOrder s edges
... | yes edge | yes rest = yes (edge , rest)
... | no ¬edge | _ = no λ { (edge , _) → ¬edge edge }
... | yes _ | no ¬rest = no λ { (_ , rest) → ¬rest rest }

analyze : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
          (l : L Γ τ n) → (s : Solution l) → Dec (Constraint l s)
analyze {n = n} l s =
  decideAnd
    (decideAllBounded n n (λ ix → toℕ (Solution.clusterOf s ix)))
    (decideAnd
      (decideAllFin n
        (λ ix →
          FusibleOrder s
            (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix))
        (λ ix →
          decideFusibleOrder s
            (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)))
      (decideAllFin n
        (λ ix → InfusibleOrder s (operationInfusibleEdges l ix))
        (λ ix → decideInfusibleOrder s (operationInfusibleEdges l ix)))
    )
