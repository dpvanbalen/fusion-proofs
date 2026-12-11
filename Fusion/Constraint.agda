module Fusion.Constraint where

import Data.List

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; false; true)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin; inject₁; zero; suc; toℕ; _≟_)
open import Data.List using (allFin)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary.Decidable using (yes; no)

open import Fusion.Language
open import Fusion.Dataflow public

-- Constraints posed on a Solution, each with the function that defines it.
-- Variables:
--   pi_i = toℕ (Solution.clusterOf s i)
--   m_i = Solution.fusedAway s i
--   d^o_i = Solution.outputOrder s i
--   g = gatherCount l, and L_G = gatherLabel l G
--   F = fusibleEdgesOf, I = operationInfusibleEdges (both from Fusion.Dataflow)
--
-- ILP constraints:
--   0 <= pi_i <= n                                : Constraint (upper bound only;
--                                                   the lower bound is automatic in ℕ)
--   pi_i <= pi_j, (i,j) in F                      : FusibleOrder
--   pi_i < pi_j, (i,j) in I                       : InfusibleOrder
--   pi_i = pi_j => d^o_i = d^i_j, (i,j) in F      : inputTraversal
--   pi_i != pi_j => m_i = 0, (i,j) in F           : inputTraversal
--   m_i = 0 for producer i of (i,j) in I          : infusibleMaterialization
--   d^o_i <= 1 + g * m_i                          : TraversalConstraint (d^o_i <= 1 + g)
--                                                   and manifestOutputOrder (d^o_i <= 1
--                                                   when m_i = 0)
--   d^o_i >= 0                                    : automatic (outputOrder : Fin n → ℕ)
--   d^i_Map = d^o_Map                             : operationTraversal (Map)
--   d^i_G(indices) = d^o_G                        : operationTraversal (Gather)
--   d^i_G(values) = L_G                           : operationTraversal (Gather)
--   d^o_G != L_G                                  : operationTraversal (Gather)
--   m_i in {0, 1}                                 : automatic (fusedAway : Fin n → Bool)
--
-- Constraints that are not ILP constraints:
--   Operations in a cluster that are not fused away share one shape : ShapeConstraint
--   Every fused-away operation is read by a consumer in its cluster : ConsC
--   Results of the program are not fused away                       : ResOne, ResOK
--
-- Constraint bundles all of the above. No cost function or separate
-- x_ij variable is represented here.

-- g = countGathers l indices: the number of Gather operations in indices.
countGathers :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → Data.List.List (Fin n) → ℕ
countGathers l Data.List.[] = 0
countGathers l (ix Data.List.∷ rest) with lookupOp l ix
... | _ , _ , Map _ = countGathers l rest
... | _ , _ , Generate _ _ = countGathers l rest
... | _ , _ , Gather = Data.Nat.suc (countGathers l rest)

-- g = the number of Gather operations in the program.
gatherCount :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → ℕ
gatherCount {n = n} l = countGathers l (allFin n)

-- L_G is the unique Gather label in {2, ..., g + 1}.
gatherLabel :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Fin n → ℕ
gatherLabel {n = n} l ix =
  Data.Nat.suc (Data.Nat.suc
    (countGathers l (Data.List.take (toℕ ix) (allFin n))))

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

-- pi_i <= pi_j for every fusible edge (i,j) in F.
FusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Data.List.List (Fin n × Fin n) → Set
FusibleOrder s Data.List.[] = ⊤
FusibleOrder s ((producer , consumer) Data.List.∷ edges) =
  toℕ (Solution.clusterOf s producer) ≤
  toℕ (Solution.clusterOf s consumer) ×
  FusibleOrder s edges

-- pi_i < pi_j for every infusible edge (i,j) in I.
InfusibleOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Data.List.List (Fin n × Fin n) → Set
InfusibleOrder s Data.List.[] = ⊤
InfusibleOrder s ((producer , consumer) Data.List.∷ edges) =
  FinInList
    (Solution.clusterOf s producer)
    (clustersBefore (Solution.clusterOf s consumer)) ×
  InfusibleOrder s edges

-- d^o_i <= 1 + g * m_i.
-- For a manifest array, m_i = 0 forces the output order to be 0 or 1.
manifestOutputOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Fin n → Set
manifestOutputOrder s ix with Solution.fusedAway s ix
... | false = Solution.outputOrder s ix ≤ 1
... | true = ⊤

-- For an operation-produced array input of j from i:
--   pi_i = pi_j => d^o_i = d^i_j
--   pi_i != pi_j => m_i = 0
inputTraversal :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {a : ATy'} →
  Solution l → Fin n → ℕ → ValueSource l a → Set
inputTraversal s consumer required (externalSource _) = ⊤
inputTraversal s consumer required (operationSource producer _ _ _)
  with Solution.clusterOf s producer ≟ Solution.clusterOf s consumer
... | yes _ = Solution.outputOrder s producer ≡ required
... | no _ = Solution.fusedAway s producer ≡ false

-- Operation-specific traversal equations:
--   Map:    d^i_Map = d^o_Map
--   Gather: d^i_G(indices) = d^o_G
--           d^i_G(values) = L_G
--           d^o_G != L_G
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
   (Solution.outputOrder s consumer ≢ gatherLabel l consumer))

-- m_i = 0 for every producer i of an infusible edge (i,j) in I.
infusibleMaterialization :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  Solution l → Data.List.List (Fin n × Fin n) → Set
infusibleMaterialization s Data.List.[] = ⊤
infusibleMaterialization s ((producer , _) Data.List.∷ edges) =
  (Solution.fusedAway s producer ≡ false) ×
  infusibleMaterialization s edges

-- Apply the operation-specific traversal equations at operation ix.
operationTraversalAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Fin n → Set
operationTraversalAt l s ix =
  let entry = lookupOpWithInputs l ix
  in operationTraversal s ix
    (proj₁ (proj₂ (proj₂ entry)))
    (proj₂ (proj₂ (proj₂ entry)))
    (contextsOf l ix)

-- Symbolic lengths of arrays, to require that the outputs of a cluster agree: a program
-- input (by its position), a literal size, or unknown (that operation's own output).
data Shape (n : ℕ) : Set where
  shExt : ℕ → Shape n
  shConst : ℕ → Shape n
  shOp : Fin n → Shape n

ptrPos : {Γ : ctxt} {a : ATy'} → a ∈ Γ → ℕ
ptrPos (done refl ◅ ε) = 0
ptrPos (step _ ◅ p) = Data.Nat.suc (ptrPos p)

-- The shape of an operation's output, looking through at most k producers: a Map and a
-- Gather have the shape of their (index) input, a Generate its literal size.
mutual
  sourceShape :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'} →
    ℕ → ValueSource l a → Shape n
  sourceShape k (externalSource p) = shExt (ptrPos p)
  sourceShape {l = l} k (operationSource ix _ _ _) = opShape l k ix

  entryShape :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) → ℕ → Fin n →
    (entry : Σ ctxt λ Δ → Σ ATy λ ty → Op Δ ty × AllIn Δ (AIn ty)) →
    Sources l (proj₁ entry) → Shape n
  entryShape l k ix (Δ , _ , Map _ , all∷ input all[]) srcs =
    sourceShape k (sourceAt srcs input)
  entryShape l k ix (Δ , _ , Generate (prim m) _ , all[]) srcs = shConst m
  entryShape l k ix (Δ , _ , Generate (idx _ _) _ , all[]) srcs = shOp ix
  entryShape l k ix (Δ , _ , Gather , all∷ indices (all∷ _ all[])) srcs =
    sourceShape k (sourceAt srcs indices)

  opShape :
    {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) → ℕ → Fin n → Shape n
  opShape l Data.Nat.zero ix = shOp ix
  opShape l (Data.Nat.suc k) ix =
    entryShape l k ix (lookupOpWithInputs l ix)
      (contextsOf l ix)

-- The shape of the first operation of a cluster that is not fused away (a literal 0 if
-- there is none).
clusterShapeScan :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) →
  Fin (Solution.m s) → Data.List.List (Fin n) → Shape n
clusterShapeScan l s cl Data.List.[] = shConst 0
clusterShapeScan {n = n} l s cl (ix Data.List.∷ rest)
  with Solution.clusterOf s ix ≟ cl | Solution.fusedAway s ix
... | yes _ | false = opShape l n ix
... | _ | _ = clusterShapeScan l s cl rest

clusterShape :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) →
  Fin (Solution.m s) → Shape n
clusterShape {n = n} l s cl = clusterShapeScan l s cl (allFin n)

-- Every operation of a cluster whose array is not fused away has the shape of the cluster,
-- so the arrays that are materialized as cluster outputs have equal lengths.
-- This is not in the ILP formulation, but follows from it after splitting a cluster into connected components.
ShapeConstraint :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (l : L Γ τ n) → Solution l → Set
ShapeConstraint {n = n} l s =
  (ix : Fin n) → Solution.fusedAway s ix ≡ false →
  opShape l n ix ≡ clusterShape l s (Solution.clusterOf s ix)

-- Combined traversal constraints:
--   0 <= d^o_i <= 1 + g * m_i
--   operation-specific input/output traversal equations
--   m_i = 0 for infusible dependencies
TraversalConstraint :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → Solution l → Set
TraversalConstraint {n = n} l s =
  ((ix : Fin n) → Solution.outputOrder s ix ≤ Data.Nat.suc (gatherCount l)) ×
  (((ix : Fin n) → manifestOutputOrder s ix) ×
   (((ix : Fin n) → operationTraversalAt l s ix) ×
    (((ix : Fin n) → infusibleMaterialization s (operationInfusibleEdges l ix)) ×
     ShapeConstraint l s)))

selectSources :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {Δ inputs : ctxt} →
  AllIn Δ inputs → Sources l Δ → Sources l inputs
selectSources all[] sources = sources[]
selectSources (all∷ member rest) sources =
  sources∷ (sourceAt sources member) (selectSources rest sources)

srcsOf : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (jx : Fin n) →
  Sources l (AIn (proj₁ (proj₂ (lookupOpWithInputs l jx))))
srcsOf l jx =
  selectSources (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l jx))))
                (contextsOf l jx)

-- the source list mentions the output of an operation
AnySrc : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {Δ : ctxt} → Fin n → Sources l Δ → Set
AnySrc ix sources[] = ⊥
AnySrc {l = l} ix (sources∷ {a} src rest) =
  (Σ (List ATy') λ outs → Σ (a ∈ outs) λ m →
     Σ (outs ≡ AOut (proj₁ (proj₂ (lookupOp l ix)))) λ om → src ≡ operationSource ix outs m om)
  ⊎ AnySrc ix rest

-- Every fused-away operation has a consumer in its own cluster that reads it.
-- This extra constraint is needed to rule out dead code, which is not relevant in the Haskell implementation.
ConsC : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) → Solution l → Set
ConsC {n = n} l s =
  (ix : Fin n) → Solution.fusedAway s ix ≡ true →
  Σ (Fin n) λ jx → Solution.clusterOf s jx ≡ Solution.clusterOf s ix × AnySrc ix (srcsOf l jx)

-- The results of the program are not fused away.
ResOne : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'} →
  Solution l → ValueSource l a → Set
ResOne {n = n} {l = l} {a = a} s src =
  (producer : Fin n) (outs : List ATy') (m : a ∈ outs)
  (om : outs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  src ≡ operationSource producer outs m om → Solution.fusedAway s producer ≡ false

ResOK : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {Δ : ctxt} →
  Solution l → Sources l Δ → Set
ResOK s sources[] = ⊤
ResOK s (sources∷ src rest) = ResOne s src × ResOK s rest

-- All represented constraints:
--   0 <= pi_i <= n
--   FusibleOrder, InfusibleOrder, TraversalConstraint, ConsC, and ResOK.
Constraint : {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
             (l : L Γ τ n) → Solution l → Set
Constraint {n = n} l s =
  ((ix : Fin n) → toℕ (Solution.clusterOf s ix) ≤ n) ×
  (((ix : Fin n) →
      FusibleOrder s (fusibleEdgesOf l ix)) ×
   (((ix : Fin n) → InfusibleOrder s (operationInfusibleEdges l ix)) ×
    (TraversalConstraint l s ×
     (ConsC l s × ResOK s (resultsOf l)))))

-- The consumption and result conditions, as components of Constraint
constraintConsC : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l} →
  Constraint l s → ConsC l s
constraintConsC (_ , (_ , (_ , (_ , (cc , _))))) = cc

constraintResOK : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l} →
  Constraint l s → ResOK s (resultsOf l)
constraintResOK (_ , (_ , (_ , (_ , (_ , res))))) = res

