module Fusion.Analyze where

open import Agda.Builtin.Sigma using (_,_)
open import Data.Bool using (Bool; false; true)
open import Data.Fin using (Fin; inject₁; zero; suc; toℕ; _≟_)
import Data.List
open import Data.List using (allFin)
open import Data.Nat using (ℕ; _≤_; _≤?_)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary.Decidable using (Dec; yes; no)

open import Fusion.Utils
open import Fusion.Language
open import Fusion.Internal using (lookupOp; lookupOpWithInputs)
open import Fusion.Dataflow public

countGathers :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → Data.List.List (Fin n) → ℕ
countGathers l Data.List.[] = 0
countGathers l (ix Data.List.∷ rest) with lookupOp l ix
... | _ , _ , Map _ = countGathers l rest
... | _ , _ , Generate _ _ = countGathers l rest
... | _ , _ , Gather = Data.Nat.suc (countGathers l rest)

gatherCount :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → ℕ
gatherCount {n = n} l = countGathers l (allFin n)

gatherLabel :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Fin n → ℕ
gatherLabel {n = n} l ix =
  Data.Nat.suc (Data.Nat.suc
    (countGathers l (Data.List.take (toℕ ix) (allFin n))))

-- For a program with n operations, clusterOf assigns each operation a label
-- in Fin m. Constraint additionally requires:
--   * every label is at most n;
--   * each fusible edge has producer label <= consumer label;
--   * each infusible edge has producer label < consumer label.
-- Traversal orders are 0, 1, or a unique Gather label. A materialized
-- operation has output order 0 or 1; an unfused dependency is materialized.
-- Fused inputs must match the consumer's required order: Map and Gather's
-- index input use the output order, while Gather's source uses its label.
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
    outputOrder : Fin n → ℕ
    fusedAway : Fin n → Bool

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

manifestOutputOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Fin n → Set
manifestOutputOrder s ix with Solution.fusedAway s ix
... | false = Solution.outputOrder s ix ≤ 1
... | true = ⊤

inputTraversal :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {a : ATy'} →
  Solution l → Fin n → ℕ → ValueSource l a → Set
inputTraversal s consumer required (externalSource _) = ⊤
inputTraversal s consumer required (operationSource producer _ _ _)
  with Solution.clusterOf s producer Data.Fin.≟ Solution.clusterOf s consumer
... | yes _ = Solution.outputOrder s producer ≡ required
... | no _ = Solution.fusedAway s producer ≡ false

gatherInputSourcesDistinct :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {a : ATy'} →
  ValueSource l (arr int) → ValueSource l a → Set
gatherInputSourcesDistinct
  (operationSource first _ _ _) (operationSource second _ _ _) =
  first ≢ second
gatherInputSourcesDistinct _ _ = ⊤

operationTraversal :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (consumer : Fin n) →
  {Δ : ctxt} {ty : ATy} →
  (operation : Op Δ ty) → AllIn Δ (AIn ty) → Sources l Δ → Set
operationTraversal s consumer (Map _) (all∷ input all[]) sources =
  inputTraversal s consumer (Solution.outputOrder s consumer)
    (sourceAt sources input)
operationTraversal s consumer (Generate _ _) all[] sources = ⊤
operationTraversal {l = l} s consumer Gather
  (all∷ indices (all∷ values all[])) sources =
  inputTraversal s consumer (Solution.outputOrder s consumer)
    (sourceAt sources indices) ×
  (inputTraversal s consumer (gatherLabel l consumer)
    (sourceAt sources values) ×
   gatherInputSourcesDistinct (sourceAt sources indices)
     (sourceAt sources values))

infusibleMaterialization :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Data.List.List (Fin n × Fin n) → Set
infusibleMaterialization s Data.List.[] = ⊤
infusibleMaterialization s ((producer , _) Data.List.∷ edges) =
  (Solution.fusedAway s producer ≡ false) ×
  infusibleMaterialization s edges

operationTraversalAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Fin n → Set
operationTraversalAt l s ix =
  let entry = lookupOpWithInputs l ix
  in operationTraversal s ix
    (proj₁ (proj₂ (proj₂ entry)))
    (proj₂ (proj₂ (proj₂ entry)))
    (DataflowGraph.operationContexts (dataflowGraph l) ix)

TraversalConstraint :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → Solution l → Set
TraversalConstraint {n = n} l s =
  ((ix : Fin n) → Solution.outputOrder s ix ≤ Data.Nat.suc (gatherCount l)) ×
  (((ix : Fin n) → manifestOutputOrder s ix) ×
   (((ix : Fin n) → operationTraversalAt l s ix) ×
    ((ix : Fin n) → infusibleMaterialization s (operationInfusibleEdges l ix))))

Constraint : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
             (l : L Γ τ n) → Solution l → Set
Constraint {n = n} l s =
  ((ix : Fin n) → toℕ (Solution.clusterOf s ix) ≤ n) ×
  (((ix : Fin n) →
      FusibleOrder s
        (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)) ×
   (((ix : Fin n) → InfusibleOrder s (operationInfusibleEdges l ix)) ×
    TraversalConstraint l s))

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

decideMaterialized :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (ix : Fin n) →
  Dec (Solution.fusedAway s ix ≡ false)
decideMaterialized s ix with Solution.fusedAway s ix
... | false = yes refl
... | true = no λ ()

decideManifestOutputOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (ix : Fin n) → Dec (manifestOutputOrder s ix)
decideManifestOutputOrder s ix with Solution.fusedAway s ix
... | false = Solution.outputOrder s ix ≤? 1
... | true = yes tt

decideInputTraversal :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {a : ATy'} →
  (s : Solution l) → (consumer : Fin n) → (required : ℕ) →
  (source : ValueSource l a) → Dec (inputTraversal s consumer required source)
decideInputTraversal s consumer required (externalSource _) = yes tt
decideInputTraversal s consumer required (operationSource producer _ _ _)
  with Solution.clusterOf s producer Data.Fin.≟ Solution.clusterOf s consumer
... | yes _ = Solution.outputOrder s producer Data.Nat.≟ required
... | no _ = decideMaterialized s producer

decideGatherInputSourcesDistinct :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {a : ATy'} →
  (first : ValueSource l (arr int)) → (second : ValueSource l a) →
  Dec (gatherInputSourcesDistinct first second)
decideGatherInputSourcesDistinct
  (operationSource first _ _ _) (operationSource second _ _ _)
  with first Data.Fin.≟ second
... | yes refl = no λ different → different refl
... | no different = yes different
decideGatherInputSourcesDistinct (externalSource _) (externalSource _) =
  yes tt
decideGatherInputSourcesDistinct (externalSource _) (operationSource _ _ _ _) =
  yes tt
decideGatherInputSourcesDistinct (operationSource _ _ _ _) (externalSource _) =
  yes tt

decideOperationTraversal :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (consumer : Fin n) →
  {Δ : ctxt} {ty : ATy} →
  (operation : Op Δ ty) → (inputs : AllIn Δ (AIn ty)) →
  (sources : Sources l Δ) →
  Dec (operationTraversal s consumer operation inputs sources)
decideOperationTraversal s consumer (Map _) (all∷ input all[]) sources =
  decideInputTraversal s consumer (Solution.outputOrder s consumer)
    (sourceAt sources input)
decideOperationTraversal s consumer (Generate _ _) all[] sources = yes tt
decideOperationTraversal {l = l} s consumer Gather
  (all∷ indices (all∷ values all[])) sources =
  decideAnd
    (decideInputTraversal s consumer (Solution.outputOrder s consumer)
      (sourceAt sources indices))
    (decideAnd
      (decideInputTraversal s consumer (gatherLabel l consumer)
        (sourceAt sources values))
      (decideGatherInputSourcesDistinct
        (sourceAt sources indices) (sourceAt sources values)))

decideInfusibleMaterialization :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (edges : Data.List.List (Fin n × Fin n)) →
  Dec (infusibleMaterialization s edges)
decideInfusibleMaterialization s Data.List.[] = yes tt
decideInfusibleMaterialization s ((producer , _) Data.List.∷ edges) =
  decideAnd (decideMaterialized s producer)
    (decideInfusibleMaterialization s edges)

decideOperationTraversalAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (ix : Fin n) →
  Dec (operationTraversalAt l s ix)
decideOperationTraversalAt l s ix =
  let entry = lookupOpWithInputs l ix
  in decideOperationTraversal s ix
    (proj₁ (proj₂ (proj₂ entry)))
    (proj₂ (proj₂ (proj₂ entry)))
    (DataflowGraph.operationContexts (dataflowGraph l) ix)

decideTraversalConstraint :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Dec (TraversalConstraint l s)
decideTraversalConstraint {n = n} l s =
  decideAnd
    (decideAllBounded (Data.Nat.suc (gatherCount l)) n (Solution.outputOrder s))
    (decideAnd
      (decideAllFin n (manifestOutputOrder s) (decideManifestOutputOrder s))
      (decideAnd
        (decideAllFin n (operationTraversalAt l s) (decideOperationTraversalAt l s))
        (decideAllFin n
          (λ ix → infusibleMaterialization s (operationInfusibleEdges l ix))
          (λ ix → decideInfusibleMaterialization s (operationInfusibleEdges l ix)))))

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
      (decideAnd
        (decideAllFin n
          (λ ix → InfusibleOrder s (operationInfusibleEdges l ix))
          (λ ix → decideInfusibleOrder s (operationInfusibleEdges l ix)))
        (decideTraversalConstraint l s))
    )
