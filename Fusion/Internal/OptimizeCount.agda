module Fusion.Internal.OptimizeCount where

open import Data.Bool using (Bool; true; false; _∨_)
open import Data.Bool.Properties using (∨-identityʳ)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; _≟_)
import Data.Fin as F
open import Data.List using (allFin)
import Data.List
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Star.List using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; refl; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (⌊_⌋)

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Constraint using (Solution; Constraint)
open import Fusion.Correctness using (clusterNodes; bit; countFin; existsFin; nonEmptyClusters)
open import Fusion.Internal.Utils using (allFinSuccessor)
import Fusion.Internal.Optimize as O

yes-⌊⌋ : {A : Set} (a? : Dec A) → A → ⌊ a? ⌋ ≡ true
yes-⌊⌋ (yes _) _ = refl
yes-⌊⌋ (no ¬a) a = ⊥-elim (¬a a)

no-⌊⌋ : {A : Set} (a? : Dec A) → ¬ A → ⌊ a? ⌋ ≡ false
no-⌊⌋ (no _) _ = refl
no-⌊⌋ (yes a) ¬a = ⊥-elim (¬a a)

existsIn : {n : ℕ} → Data.List.List (Fin n) → (Fin n → Bool) → Bool
existsIn Data.List.[] _ = false
existsIn (ix Data.List.∷ ixs) p = p ix ∨ existsIn ixs p

countBits : {m : ℕ} → Data.List.List (Fin m) → (Fin m → Bool) → ℕ
countBits Data.List.[] _ = zero
countBits (c Data.List.∷ cs) f = bit (f c) + countBits cs f

-- Whether a partially built cluster already contributes a cluster node.
nodeOf : {Γ outs : ctxt} → O.BuiltCluster Γ outs → Bool
nodeOf O.noCluster = false
nodeOf (O.hasCluster _ _) = true

builtNodes : {Γ outs : ctxt} (built : O.BuiltCluster Γ outs) →
  clusterNodes (O.builtClusterToK built) ≡ bit (nodeOf built)
builtNodes O.noCluster = refl
builtNodes (O.hasCluster _ _) = refl

skip-step : (x d r : Bool) → d ≡ false → bit (x ∨ (d ∨ r)) ≡ bit (x ∨ r)
skip-step x d r eq = cong (λ e → bit (x ∨ (e ∨ r))) eq

add-step : (d r : Bool) → d ≡ true → bit (false ∨ (d ∨ r)) ≡ bit true
add-step d r eq = cong (λ e → bit (false ∨ (e ∨ r))) eq

clusterNodes-subst : {Γ Δ : ctxt} {τ : List ATy'} (eq : Γ ≡ Δ) (x : K Γ τ) →
  clusterNodes (subst (λ Θ → K Θ τ) eq x) ≡ clusterNodes x
clusterNodes-subst refl x = refl

-- Nodes produced while scanning one cluster's evidence: the cluster has a node
-- exactly when it was already started or some operation in the scan belongs to it.
scanNodes :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (plan : O.BuildSolution l s) →
  (cl : Fin (Solution.m s)) →
  {indices prior : Data.List.List (Fin n)} {prefix final : ctxt} →
  (ev : O.ClusterEvidence l s cl prior indices prefix final) →
  (built : O.BuiltCluster (O.clusterEnvironment l s cl) prefix) →
  clusterNodes (O.builtClusterToK (O.buildClusterScan l s plan cl ev built))
    ≡ bit (nodeOf built ∨ existsIn indices (λ ix → ⌊ Solution.clusterOf s ix ≟ cl ⌋))
scanNodes l s plan cl O.clusterDone built =
  trans (builtNodes built) (cong bit (sym (∨-identityʳ (nodeOf built))))
scanNodes l s plan cl (O.clusterSkip {ix = ix} ne rest) built =
  trans (scanNodes l s plan cl rest built)
        (sym (skip-step (nodeOf built) _ _ (no-⌊⌋ (Solution.clusterOf s ix ≟ cl) ne)))
scanNodes l s plan cl (O.clusterAdd {ix = ix} same _ rest) O.noCluster =
  trans (scanNodes l s plan cl rest _)
        (sym (add-step _ _ (yes-⌊⌋ (Solution.clusterOf s ix ≟ cl) same)))
scanNodes l s plan cl (O.clusterAdd _ _ rest) (O.hasCluster _ _) =
  scanNodes l s plan cl rest _

-- Nodes of the whole schedule: one per cluster that contains an operation.
scheduleNodes :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (plan : O.BuildSolution l s) →
  {clusters : Data.List.List (Fin (Solution.m s))} {environment final : ctxt} →
  (sched : O.ClusterSchedule (O.clusterEnvironment l s)
             (O.outputsForCluster l (Solution.clusterOf s)) clusters environment final) →
  (results : AllIn final τ) →
  clusterNodes (O.buildScheduled l s plan sched results)
    ≡ countBits clusters (λ cl → existsIn (allFin n) (λ ix → ⌊ Solution.clusterOf s ix ≟ cl ⌋))
scheduleNodes l s plan O.scheduleDone results = refl
scheduleNodes l s plan (O.scheduleStep {cl = cl} env rest) results =
  cong₂ _+_
    (trans (clusterNodes-subst env _)
           (scanNodes l s plan cl (O.BuildSolution.clusterEvidence plan cl) O.noCluster))
    (scheduleNodes l s plan rest results)

countBits-map : {m : ℕ} (xs : Data.List.List (Fin m)) (f : Fin (suc m) → Bool) →
  countBits (Data.List.map F.suc xs) f ≡ countBits xs (λ i → f (F.suc i))
countBits-map Data.List.[] _ = refl
countBits-map (x Data.List.∷ xs) f = cong (bit (f (F.suc x)) +_) (countBits-map xs f)

existsIn-map : {m : ℕ} (xs : Data.List.List (Fin m)) (q : Fin (suc m) → Bool) →
  existsIn (Data.List.map F.suc xs) q ≡ existsIn xs (λ i → q (F.suc i))
existsIn-map Data.List.[] _ = refl
existsIn-map (x Data.List.∷ xs) q = cong (q (F.suc x) ∨_) (existsIn-map xs q)

countBits-allFin : (m : ℕ) (f : Fin m → Bool) → countBits (allFin m) f ≡ countFin m f
countBits-allFin zero f = refl
countBits-allFin (suc m) f =
  trans (cong (λ xs → countBits xs f) (allFinSuccessor m))
        (cong (bit (f F.zero) +_)
          (trans (countBits-map (allFin m) f) (countBits-allFin m (λ i → f (F.suc i)))))

existsIn-allFin : (m : ℕ) (q : Fin m → Bool) → existsIn (allFin m) q ≡ existsFin m q
existsIn-allFin zero q = refl
existsIn-allFin (suc m) q =
  trans (cong (λ xs → existsIn xs q) (allFinSuccessor m))
        (cong (q F.zero ∨_)
          (trans (existsIn-map (allFin m) q) (existsIn-allFin m (λ i → q (F.suc i)))))

countFin-cong : (m : ℕ) (f g : Fin m → Bool) → ((i : Fin m) → f i ≡ g i) →
  countFin m f ≡ countFin m g
countFin-cong zero _ _ _ = refl
countFin-cong (suc m) f g h =
  cong₂ _+_ (cong bit (h F.zero))
    (countFin-cong m (λ i → f (F.suc i)) (λ i → g (F.suc i)) (λ i → h (F.suc i)))

optimize-realizes-clusters :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} (p : L Γ τ n) (s : Solution p) (corr : Constraint p s) →
  clusterNodes (O.optimize p s corr)
    ≡ nonEmptyClusters (Solution.m s) (Solution.clusterOf s)
optimize-realizes-clusters p s corr =
  trans (scheduleNodes p s plan (O.BuildSolution.schedule plan) (O.BuildSolution.resultSelection plan))
        (trans (countBits-allFin (Solution.m s) _)
               (countFin-cong (Solution.m s) _ _
                 (λ cl → existsIn-allFin _ (λ ix → ⌊ Solution.clusterOf s ix ≟ cl ⌋))))
  where
    plan = O.deriveBuildSolution p s corr
