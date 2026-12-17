module Fusion.Internal.AnalyzeDecide where

import Data.List

open import Data.Bool using (false; true)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ; _≟_)
open import Data.Nat using (ℕ; _≤?_)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Star.List using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Unit using (tt)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal.Core using (lookupOpWithInputs)
open import Fusion.Internal.AnalyzeHelpers
open import Fusion.Constraint
open import Fusion.Internal.Dataflow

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

-- Decides membership used to encode pi_i < pi_j via prior clusters.
decideFinInList :
  {n : ℕ} → (ix : Fin n) → (indices : Data.List.List (Fin n)) →
  Dec (FinInList ix indices)
decideFinInList ix Data.List.[] = no λ ()
decideFinInList ix (head Data.List.∷ rest)
  with ix ≟ head | decideFinInList ix rest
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
  with Solution.clusterOf s producer ≟ Solution.clusterOf s consumer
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
        (λ ix → FusibleOrder s (fusibleEdgesOf l ix))
        (λ ix → decideFusibleOrder s (fusibleEdgesOf l ix)))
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

