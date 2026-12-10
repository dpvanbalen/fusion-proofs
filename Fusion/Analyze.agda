module Fusion.Analyze where

import Data.List

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; false; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; inject₁; zero; suc; toℕ; _≟_)
open import Data.List using (allFin)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_; _≤?_)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal using (lookupOp; lookupOpWithInputs)
open import Fusion.Internal.Dataflow public

-- ILP constraints represented in this module.
-- Variable encoding:
--   pi_i = toN (Solution.clusterOf s i)
--   m_i  = 1 iff Solution.fusedAway s i is true
--   d^o_i = Solution.outputOrder s i
--   x_ij = 0 iff pi_i = pi_j; x_ij is otherwise implicit
--   g is gatherCount l, and L_G is gatherLabel l G.
-- F and I are the fusible and infusible dataflow edges, respectively.
--
--   0 <= pi_i <= n                                  : Constraint
--   pi_i <= pi_j, (i,j) in F                        : FusibleOrder
--   pi_i < pi_j, (i,j) in I                         : InfusibleOrder
--   pi_i = pi_j => d^o_i = d^i_j, (i,j) in F        : inputTraversal
--   pi_i != pi_j => m_i = 0, (i,j) in F             : inputTraversal
--   m_i = 0, (i,j) in I                             : infusibleMaterialization
--   0 <= d^o_i <= 1 + g * m_i                       : TraversalConstraint,
--                                                      manifestOutputOrder
--   d^i_Map = d^o_Map                                : operationTraversal
--   d^i_G(indices) = d^o_G                           : operationTraversal
--   d^i_G(values) = L_G                              : operationTraversal
--   d^o_G != L_G                                     : operationTraversal
--
-- The Bool encoding makes 0 <= m_i <= 1 automatic. No cost function or
-- separate x_ij variable is represented here.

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

-- For a program with n operations, clusterOf assigns each operation a label
-- in Fin m. Constraint additionally requires:
--   * every label is at most n;
--   * each fusible edge has producer label <= consumer label;
--   * each infusible edge has producer label < consumer label.
-- Traversal orders are 0, 1, or a unique Gather label. A materialized
-- operation has output order 0 or 1; an unfused dependency is materialized.
-- Fused inputs must match the consumer's required order: Map and Gather's
-- index input use the output order, while Gather's source uses its label.
-- A Gather's output order cannot equal that Gather's own unique label.
-- The checked edges are DataflowGraph.operationFusibleEdges and
-- operationInfusibleEdges, computed per consumer in Fusion.Internal.Dataflow. Fusible
-- edges come from strengthened operation-produced array inputs; infusible edges
-- come from operation-produced arrays indexed in scalar expressions. External
-- inputs create no edges.
-- There is no separate bound on m or requirement that clusters be nonempty or
-- connected. The paper's other ILP variables, constraints and objective are
-- not represented here; no equivalence with the full ILP is claimed.
-- ILP variable carrier:
--   clusterOf = pi, outputOrder = d^o, fusedAway = m.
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
  with Solution.clusterOf s producer Data.Fin.≟ Solution.clusterOf s consumer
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
    (DataflowGraph.operationContexts (dataflowGraph l) ix)

-- Symbolic lengths of arrays, to require that the outputs of a cluster agree: a program
-- input (by its position), a literal size, or unknown (that operation's own output).
data Shape (n : ℕ) : Set where
  shExt : ℕ → Shape n
  shConst : ℕ → Shape n
  shOp : Fin n → Shape n

ptrPos : {Γ : ctxt} {a : ATy'} → a ∈ Γ → ℕ
ptrPos (done refl ◅ ε) = 0
ptrPos (step _ ◅ p) = Data.Nat.suc (ptrPos p)

decideShape : {n : ℕ} (x y : Shape n) → Dec (x ≡ y)
decideShape (shExt a) (shExt b) with a Data.Nat.≟ b
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
decideShape (shExt _) (shConst _) = no λ ()
decideShape (shExt _) (shOp _) = no λ ()
decideShape (shConst _) (shExt _) = no λ ()
decideShape (shConst a) (shConst b) with a Data.Nat.≟ b
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }
decideShape (shConst _) (shOp _) = no λ ()
decideShape (shOp _) (shExt _) = no λ ()
decideShape (shOp _) (shConst _) = no λ ()
decideShape (shOp a) (shOp b) with a ≟ b
... | yes refl = yes refl
... | no ne = no λ { refl → ne refl }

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
      (DataflowGraph.operationContexts (dataflowGraph l) ix)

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
ShapeConstraint :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (l : L Γ τ n) → Solution l → Set
ShapeConstraint {n = n} l s =
  (ix : Fin n) → Solution.fusedAway s ix ≡ false →
  opShape l n ix ≡ clusterShape l s (Solution.clusterOf s ix)

decideShapeAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (ix : Fin n) →
  Dec (Solution.fusedAway s ix ≡ false →
       opShape l n ix ≡ clusterShape l s (Solution.clusterOf s ix))
decideShapeAt {n = n} l s ix with Solution.fusedAway s ix
... | true = yes (λ ())
... | false with decideShape (opShape l n ix) (clusterShape l s (Solution.clusterOf s ix))
...   | yes eq = yes (λ _ → eq)
...   | no ne = no (λ f → ne (f refl))

decideShapeConstraint :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Dec (ShapeConstraint l s)
decideShapeConstraint {n = n} l s =
  decideAllFin n
    (λ ix → Solution.fusedAway s ix ≡ false →
            opShape l n ix ≡ clusterShape l s (Solution.clusterOf s ix))
    (decideShapeAt l s)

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
                (DataflowGraph.operationContexts (dataflowGraph l) jx)

-- the source list mentions the output of an operation
AnySrc : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {Δ : ctxt} → Fin n → Sources l Δ → Set
AnySrc ix sources[] = ⊥
AnySrc {l = l} ix (sources∷ {a} src rest) =
  (Σ (List ATy') λ outs → Σ (a ∈ outs) λ m →
     Σ (outs ≡ AOut (proj₁ (proj₂ (lookupOp l ix)))) λ om → src ≡ operationSource ix outs m om)
  ⊎ AnySrc ix rest

-- Every fused-away operation has a consumer in its own cluster that reads it.
ConsC : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) → Solution l → Set
ConsC {n = n} l s =
  (ix : Fin n) → Solution.fusedAway s ix ≡ true →
  Σ (Fin n) λ jx → Solution.clusterOf s jx ≡ Solution.clusterOf s ix × AnySrc ix (srcsOf l jx)

-- the producer of a source, if it is an operation output
srcProducer : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'} →
  ValueSource l a → Maybe (Fin n)
srcProducer (externalSource _) = nothing
srcProducer (operationSource ix _ _ _) = just ix

justFin-injective : {n : ℕ} {p q : Fin n} → just p ≡ just q → p ≡ q
justFin-injective refl = refl

nothing≢just : {n : ℕ} {x : Fin n} → nothing ≡ just x → ⊥
nothing≢just ()

true≢false : true ≡ false → ⊥
true≢false ()

false≢true : false ≡ true → ⊥
false≢true ()

-- the sources of the results of the program are not fused away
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
      FusibleOrder s
        (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)) ×
   (((ix : Fin n) → InfusibleOrder s (operationInfusibleEdges l ix)) ×
    (TraversalConstraint l s ×
     (ConsC l s × ResOK s (DataflowGraph.resultSources (dataflowGraph l))))))

-- The consumption and result conditions, as components of Constraint
constraintConsC : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l} →
  Constraint l s → ConsC l s
constraintConsC (_ , (_ , (_ , (_ , (cc , _))))) = cc

constraintResOK : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l} →
  Constraint l s → ResOK s (DataflowGraph.resultSources (dataflowGraph l))
constraintResOK (_ , (_ , (_ , (_ , (_ , res))))) = res

-- Decides membership used to encode pi_i < pi_j via prior clusters.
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

-- Decides: pi_i <= pi_j for every (i,j) in the given F-edge list.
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

-- Decides: pi_i < pi_j for every (i,j) in the given I-edge list.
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

-- Decides: m_i = 0.
decideMaterialized :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (ix : Fin n) →
  Dec (Solution.fusedAway s ix ≡ false)
decideMaterialized s ix with Solution.fusedAway s ix
... | false = yes refl
... | true = no λ ()

-- Decides: d^o_i <= 1 when m_i = 0.
decideManifestOutputOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (ix : Fin n) → Dec (manifestOutputOrder s ix)
decideManifestOutputOrder s ix with Solution.fusedAway s ix
... | false = Solution.outputOrder s ix ≤? 1
... | true = yes tt

-- Decides the fused-order equality or materialization rule for an input.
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

-- Decides: d^o_G != L_G.
decideGatherOutputOrder :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (consumer : Fin n) →
  Dec (Solution.outputOrder s consumer ≢ gatherLabel l consumer)
decideGatherOutputOrder l s consumer
  with Solution.outputOrder s consumer Data.Nat.≟ gatherLabel l consumer
... | yes same = no λ different → different same
... | no different = yes different

-- Decides the operation-specific traversal equations.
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
      (decideGatherOutputOrder l s consumer))

-- Decides: m_i = 0 for every producer i in the given I-edge list.
decideInfusibleMaterialization :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} →
  (s : Solution l) → (edges : Data.List.List (Fin n × Fin n)) →
  Dec (infusibleMaterialization s edges)
decideInfusibleMaterialization s Data.List.[] = yes tt
decideInfusibleMaterialization s ((producer , _) Data.List.∷ edges) =
  decideAnd (decideMaterialized s producer)
    (decideInfusibleMaterialization s edges)

-- Decides the operation traversal constraints for one operation.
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

-- Decides the combined order and materialization constraints.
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
        (decideAnd
          (decideAllFin n
            (λ ix → infusibleMaterialization s (operationInfusibleEdges l ix))
            (λ ix → decideInfusibleMaterialization s (operationInfusibleEdges l ix)))
          (decideShapeConstraint l s))))

-- Decides that a source list mentions the output of an operation.
decideAnySrc :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {Δ : ctxt} →
  (ix : Fin n) → (srcs : Sources l Δ) → Dec (AnySrc ix srcs)
decideAnySrc ix sources[] = no λ ()
decideAnySrc ix (sources∷ (externalSource _) rest)
  with decideAnySrc ix rest
... | yes r = yes (inj₂ r)
... | no ¬r = no λ where
  (inj₁ (_ , _ , _ , e)) → nothing≢just (cong srcProducer e)
  (inj₂ r) → ¬r r
decideAnySrc ix (sources∷ (operationSource p outs m om) rest)
  with p ≟ ix
... | yes refl = yes (inj₁ (outs , m , om , refl))
... | no p≢ix
  with decideAnySrc ix rest
... | yes r = yes (inj₂ r)
... | no ¬r = no λ where
  (inj₁ (_ , _ , _ , e)) → p≢ix (justFin-injective (cong srcProducer e))
  (inj₂ r) → ¬r r

-- Decides ResOne for a single source.
decideResOne :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'} →
  (s : Solution l) → (src : ValueSource l a) → Dec (ResOne s src)
decideResOne s (externalSource _) =
  yes λ producer _ _ _ e → ⊥-elim (nothing≢just (cong srcProducer e))
decideResOne s (operationSource p outs m om) with Solution.fusedAway s p in eq
... | false =
  yes λ q _ _ _ e →
    subst (λ x → Solution.fusedAway s x ≡ false)
          (justFin-injective (cong srcProducer e)) eq
... | true =
  no λ r → true≢false (trans (sym eq) (r p outs m om refl))

-- Decides ResOK for a source list.
decideResOK :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {Δ : ctxt} →
  (s : Solution l) → (srcs : Sources l Δ) → Dec (ResOK s srcs)
decideResOK s sources[] = yes tt
decideResOK s (sources∷ src rest) =
  decideAnd (decideResOne s src) (decideResOK s rest)

decideExistsFin :
  (n : ℕ) → (P : Fin n → Set) → ((ix : Fin n) → Dec (P ix)) →
  Dec (Σ (Fin n) P)
decideExistsFin Data.Nat.zero P decide = no λ { (() , _) }
decideExistsFin (Data.Nat.suc n) P decide with decide zero
... | yes p = yes (zero , p)
... | no ¬p
  with decideExistsFin n (λ ix → P (suc ix)) (λ ix → decide (suc ix))
... | yes (ix , p) = yes (suc ix , p)
... | no ¬ps = no λ where
  (zero , p) → ¬p p
  (suc ix , p) → ¬ps (ix , p)

-- Decides the ConsC implication for a single fused-away operation.
decideConsCAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (ix : Fin n) →
  Dec (Solution.fusedAway s ix ≡ true →
       Σ (Fin n) λ jx → Solution.clusterOf s jx ≡ Solution.clusterOf s ix × AnySrc ix (srcsOf l jx))
decideConsCAt {n = n} l s ix with Solution.fusedAway s ix in eq
... | false = yes λ h → ⊥-elim (false≢true h)
... | true
  with decideExistsFin n
         (λ jx → Solution.clusterOf s jx ≡ Solution.clusterOf s ix × AnySrc ix (srcsOf l jx))
         (λ jx → decideAnd (Solution.clusterOf s jx ≟ Solution.clusterOf s ix)
                           (decideAnySrc ix (srcsOf l jx)))
... | yes w = yes (λ _ → w)
... | no ¬w = no λ h → ¬w (h refl)

decideConsC :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → Dec (ConsC l s)
decideConsC {n = n} l s =
  decideAllFin n
    (λ ix → Solution.fusedAway s ix ≡ true →
            Σ (Fin n) λ jx → Solution.clusterOf s jx ≡ Solution.clusterOf s ix × AnySrc ix (srcsOf l jx))
    (decideConsCAt l s)

-- Decides all represented cluster and traversal constraints in Constraint.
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
        (decideAnd
          (decideTraversalConstraint l s)
          (decideAnd
            (decideConsC l s)
            (decideResOK s (DataflowGraph.resultSources (dataflowGraph l))))))
    )
