module Fusion.Internal.NoManifest where

open import Agda.Builtin.Sigma using (_,_)
open import Data.Bool using (Bool; true; false; not; _∧_)
open import Data.Bool.Properties using (∧-identityʳ; ∧-zeroʳ)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Data.Fin using (Fin; _≟_)
import Data.Fin as F
import Data.Fin.Properties
open import Data.List using (allFin)
import Data.List
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Product using (proj₁; proj₂; _×_)
open import Data.Star.List using (List)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Nullary.Decidable using (⌊_⌋)

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Constraint using (Solution; Constraint)
open import Fusion.Correctness using (listLen; manifestArrays; countFin; bit; NoManifestFusedAway)
open import Fusion.Internal.Core using (lookupOp)
open import Fusion.Internal.OptimizeCount using (yes-⌊⌋; no-⌊⌋; countBits; countBits-allFin; countFin-cong)
open import Fusion.Internal.DropCount using (zeros; LetsOK; kept; dropFusedAwayWith-inv)
import Fusion.Internal.Liveness as Liveness
import Fusion.Internal.Optimize as O
import Fusion.Internal.Pipeline as Pipeline

-- sums of a function over a list
sumL : {A : Set} → Data.List.List A → (A → ℕ) → ℕ
sumL Data.List.[] _ = zero
sumL (x Data.List.∷ xs) g = g x + sumL xs g

sumL-cong : {A : Set} (xs : Data.List.List A) (f g : A → ℕ) →
  ((x : A) → f x ≡ g x) → sumL xs f ≡ sumL xs g
sumL-cong Data.List.[] _ _ _ = refl
sumL-cong (x Data.List.∷ xs) f g h = cong₂ _+_ (h x) (sumL-cong xs f g h)

sumL-zero : {A : Set} (xs : Data.List.List A) → sumL xs (λ _ → zero) ≡ zero
sumL-zero Data.List.[] = refl
sumL-zero (x Data.List.∷ xs) = sumL-zero xs

+-swap : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-swap a b c d =
  trans (NP.+-assoc a b (c + d))
    (trans (cong (a +_) (trans (sym (NP.+-assoc b c d))
                         (trans (cong (_+ d) (NP.+-comm b c)) (NP.+-assoc c b d))))
      (sym (NP.+-assoc a c (b + d))))

sumL-plus : {A : Set} (xs : Data.List.List A) (f g : A → ℕ) →
  sumL xs (λ x → f x + g x) ≡ sumL xs f + sumL xs g
sumL-plus Data.List.[] f g = refl
sumL-plus (x Data.List.∷ xs) f g =
  trans (cong ((f x + g x) +_) (sumL-plus xs f g)) (+-swap (f x) (g x) (sumL xs f) (sumL xs g))

sumL-bit : {m : ℕ} (xs : Data.List.List (Fin m)) (g : Fin m → Bool) →
  sumL xs (λ x → bit (g x)) ≡ countBits xs g
sumL-bit Data.List.[] g = refl
sumL-bit (x Data.List.∷ xs) g = cong (bit (g x) +_) (sumL-bit xs g)

countFalse : (j : ℕ) → countFin j (λ _ → false) ≡ 0
countFalse zero = refl
countFalse (suc j) = countFalse j

sucEq : {m : ℕ} (k i : Fin m) → ⌊ F.suc k ≟ F.suc i ⌋ ≡ ⌊ k ≟ i ⌋
sucEq k i with k ≟ i | F.suc k ≟ F.suc i
... | yes p | yes _ = refl
... | yes p | no ¬q = ⊥-elim (¬q (cong F.suc p))
... | no ¬p | yes q = ⊥-elim (¬p (Data.Fin.Properties.suc-injective q))
... | no _ | no _ = refl

-- exactly one cluster contains the operation
onehot : (m : ℕ) (k : Fin m) → countFin m (λ cl → ⌊ k ≟ cl ⌋) ≡ 1
onehot (suc m) F.zero =
  trans (cong (λ b → bit b + countFin m (λ i → ⌊ F.zero ≟ F.suc i ⌋)) (yes-⌊⌋ (F.zero {m} ≟ F.zero {m}) refl))
    (trans (cong (1 +_) (countFin-cong m _ (λ _ → false) (λ i → no-⌊⌋ (F.zero ≟ F.suc i) (λ ()))))
      (cong (1 +_) (countFalse m)))
onehot (suc m) (F.suc k) =
  trans (cong (λ b → bit b + countFin m (λ i → ⌊ F.suc k ≟ F.suc i ⌋)) (no-⌊⌋ (F.suc k ≟ F.zero) (λ ())))
    (trans (cong (0 +_) (countFin-cong m _ _ (λ i → sucEq k i)))
      (onehot m k))

-- every operation outputs exactly one array
opOutLen : {Γ : ctxt} {σ : ATy} (o : Op Γ σ) → listLen (AOut σ) ≡ 1
opOutLen (Map _) = refl
opOutLen (Generate _ _) = refl
opOutLen Gather = refl

listLen-◅◅ : (xs ys : List ATy') → listLen (xs ◅◅ ys) ≡ listLen xs + listLen ys
listLen-◅◅ ε ys = refl
listLen-◅◅ (x ◅ xs) ys = cong suc (listLen-◅◅ xs ys)

foldYes : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} (l : L Γ τ n) (f : Fin n → Fin m) (c : Fin m)
  (ix : Fin n) (ixs : Data.List.List (Fin n)) (pre : ctxt) → f ix ≡ c →
  O.clusterOutputFold l f c (ix Data.List.∷ ixs) pre ≡
    O.clusterOutputFold l f c ixs (pre ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix))))
foldYes l f c ix ixs pre e with f ix ≟ c
... | yes refl = refl
... | no ¬e = ⊥-elim (¬e e)

foldNo : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} (l : L Γ τ n) (f : Fin n → Fin m) (c : Fin m)
  (ix : Fin n) (ixs : Data.List.List (Fin n)) (pre : ctxt) → ¬ (f ix ≡ c) →
  O.clusterOutputFold l f c (ix Data.List.∷ ixs) pre ≡ O.clusterOutputFold l f c ixs pre
foldNo l f c ix ixs pre ¬e with f ix ≟ c
... | yes e = ⊥-elim (¬e e)
... | no _ = refl

scanYes : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (ix : Fin n) (rest : Data.List.List (Fin n)) →
  Solution.clusterOf s ix ≡ cl →
  Liveness.clusterFlagsScan l s cl (ix Data.List.∷ rest) ≡
    (Solution.fusedAway s ix Data.List.∷ Liveness.clusterFlagsScan l s cl rest)
scanYes l s cl ix rest e with Solution.clusterOf s ix ≟ cl
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e e)

scanNo : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (ix : Fin n) (rest : Data.List.List (Fin n)) →
  ¬ (Solution.clusterOf s ix ≡ cl) →
  Liveness.clusterFlagsScan l s cl (ix Data.List.∷ rest) ≡ Liveness.clusterFlagsScan l s cl rest
scanNo l s cl ix rest ¬e with Solution.clusterOf s ix ≟ cl
... | yes e = ⊥-elim (¬e e)
... | no _ = refl

-- the outputs of a cluster are as many as its flagged operations
mutual
  fold-len : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
    (cl : Fin (Solution.m s)) (ixs : Data.List.List (Fin n)) (pre : ctxt) →
    listLen (O.clusterOutputFold l (Solution.clusterOf s) cl ixs pre)
      ≡ listLen pre + Data.List.length (Liveness.clusterFlagsScan l s cl ixs)
  fold-len l s cl Data.List.[] pre = sym (NP.+-identityʳ (listLen pre))
  fold-len l s cl (ix Data.List.∷ ixs) pre = fold-len-dec l s cl ix ixs pre (Solution.clusterOf s ix ≟ cl)

  fold-len-dec : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
    (cl : Fin (Solution.m s)) (ix : Fin n) (ixs : Data.List.List (Fin n)) (pre : ctxt) →
    Relation.Nullary.Dec (Solution.clusterOf s ix ≡ cl) →
    listLen (O.clusterOutputFold l (Solution.clusterOf s) cl (ix Data.List.∷ ixs) pre)
      ≡ listLen pre + Data.List.length (Liveness.clusterFlagsScan l s cl (ix Data.List.∷ ixs))
  fold-len-dec l s cl ix ixs pre (yes e) = fold-len-yes l s cl ix ixs pre e
  fold-len-dec l s cl ix ixs pre (no ¬e) = fold-len-no l s cl ix ixs pre ¬e

  fold-len-yes : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
    (cl : Fin (Solution.m s)) (ix : Fin n) (ixs : Data.List.List (Fin n)) (pre : ctxt) →
    Solution.clusterOf s ix ≡ cl →
    listLen (O.clusterOutputFold l (Solution.clusterOf s) cl (ix Data.List.∷ ixs) pre)
      ≡ listLen pre + Data.List.length (Liveness.clusterFlagsScan l s cl (ix Data.List.∷ ixs))
  fold-len-yes l s cl ix ixs pre e =
    trans (cong listLen (foldYes l (Solution.clusterOf s) cl ix ixs pre e))
    (trans (fold-len l s cl ixs (pre ◅◅ AOut (proj₁ (proj₂ (lookupOp l ix)))))
    (trans (cong (_+ Data.List.length (Liveness.clusterFlagsScan l s cl ixs))
              (listLen-◅◅ pre (AOut (proj₁ (proj₂ (lookupOp l ix))))))
    (trans (cong (λ x → (listLen pre + x) + Data.List.length (Liveness.clusterFlagsScan l s cl ixs))
              (opOutLen (proj₂ (proj₂ (lookupOp l ix)))))
    (trans (NP.+-assoc (listLen pre) 1 (Data.List.length (Liveness.clusterFlagsScan l s cl ixs)))
    (cong (λ x → listLen pre + Data.List.length x) (sym (scanYes l s cl ix ixs e)))))))

  fold-len-no : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
    (cl : Fin (Solution.m s)) (ix : Fin n) (ixs : Data.List.List (Fin n)) (pre : ctxt) →
    ¬ (Solution.clusterOf s ix ≡ cl) →
    listLen (O.clusterOutputFold l (Solution.clusterOf s) cl (ix Data.List.∷ ixs) pre)
      ≡ listLen pre + Data.List.length (Liveness.clusterFlagsScan l s cl (ix Data.List.∷ ixs))
  fold-len-no l s cl ix ixs pre ¬e =
    trans (cong listLen (foldNo l (Solution.clusterOf s) cl ix ixs pre ¬e))
    (trans (fold-len l s cl ixs pre)
    (cong (λ x → listLen pre + Data.List.length x) (sym (scanNo l s cl ix ixs ¬e))))

-- the flags of a cluster, over all operations of the program
flagsOf : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) →
  Fin (Solution.m s) → Data.List.List Bool
flagsOf {n = n} l s cl = Liveness.clusterFlagsScan l s cl (allFin n)

flags-len : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s)) →
  Data.List.length (flagsOf l s cl) ≡ listLen (O.outputsForCluster l (Solution.clusterOf s) cl)
flags-len l s cl = sym (fold-len l s cl (allFin _) ε)

-- the manifest arrays of a program do not change when its context is transported
subst-manifest : {A B X : ctxt} (eq : A ≡ B) (x : K A X) →
  manifestArrays (subst (λ Δ → K Δ X) eq x) ≡ manifestArrays x
subst-manifest refl x = refl

manifest-built : {Γ X : ctxt} (b : O.BuiltCluster Γ X) →
  manifestArrays (O.builtClusterToK b) ≡ listLen X
manifest-built O.noCluster = refl
manifest-built (O.hasCluster _ _) = refl

step-manifest : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (plan : O.BuildSolution l s)
  (cl : Fin (Solution.m s)) {environment : ctxt} (eq : O.clusterEnvironment l s cl ≡ environment) →
  manifestArrays (subst (λ Δ → K Δ (O.outputsForCluster l (Solution.clusterOf s) cl)) eq
    (O.builtClusterToK (O.buildClusterScan l s plan cl (O.BuildSolution.clusterEvidence plan cl) O.noCluster)))
    ≡ listLen (O.outputsForCluster l (Solution.clusterOf s) cl)
step-manifest l s plan cl eq =
  trans (subst-manifest eq (O.builtClusterToK (O.buildClusterScan l s plan cl (O.BuildSolution.clusterEvidence plan cl) O.noCluster)))
    (manifest-built (O.buildClusterScan l s plan cl (O.BuildSolution.clusterEvidence plan cl) O.noCluster))

-- the schedule builds lets whose flags match the clusters and whose kept arrays are counted per cluster
sched-ok : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (plan : O.BuildSolution l s)
  {clusters : Data.List.List (Fin (Solution.m s))} {environment final : ctxt}
  (sched : O.ClusterSchedule (O.clusterEnvironment l s) (O.outputsForCluster l (Solution.clusterOf s)) clusters environment final)
  (results : AllIn final τ) →
  LetsOK (Data.List.map (flagsOf l s) clusters) (O.buildScheduled l s plan sched results) ×
  (kept (Data.List.map (flagsOf l s) clusters) (O.buildScheduled l s plan sched results)
    ≡ sumL clusters (λ cl → zeros (flagsOf l s cl)))
sched-ok l s plan O.scheduleDone results = tt , refl
sched-ok l s plan (O.scheduleStep {cl = cl} env rest) results =
  let ih = sched-ok l s plan rest results
  in ((step-manifest l s plan cl env , flags-len l s cl , proj₁ ih) , cong (zeros (flagsOf l s cl) +_) (proj₂ ih))

-- counting the unflagged operations of a cluster
zeros-cons : (b : Bool) (bs : Data.List.List Bool) → zeros (b Data.List.∷ bs) ≡ bit (not b) + zeros bs
zeros-cons true _ = refl
zeros-cons false _ = refl

zeros-scan-cons-dec : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (ix : Fin n) (ixs : Data.List.List (Fin n)) (d : Relation.Nullary.Dec (Solution.clusterOf s ix ≡ cl)) →
  zeros (Liveness.clusterFlagsScan l s cl (ix Data.List.∷ ixs))
    ≡ bit (not (Solution.fusedAway s ix) ∧ ⌊ d ⌋) + zeros (Liveness.clusterFlagsScan l s cl ixs)
zeros-scan-cons-dec l s cl ix ixs (yes e) = trans (trans (cong zeros (scanYes l s cl ix ixs e)) (zeros-cons (Solution.fusedAway s ix) (Liveness.clusterFlagsScan l s cl ixs)))
  (cong (λ b → bit b + zeros (Liveness.clusterFlagsScan l s cl ixs)) (sym (∧-identityʳ (not (Solution.fusedAway s ix)))))
zeros-scan-cons-dec l s cl ix ixs (no ¬e) = trans (cong zeros (scanNo l s cl ix ixs ¬e))
  (sym (cong (λ b → bit b + zeros (Liveness.clusterFlagsScan l s cl ixs)) (∧-zeroʳ (not (Solution.fusedAway s ix)))))

zeros-scan-cons : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (ix : Fin n) (ixs : Data.List.List (Fin n)) →
  zeros (Liveness.clusterFlagsScan l s cl (ix Data.List.∷ ixs))
    ≡ bit (not (Solution.fusedAway s ix) ∧ ⌊ Solution.clusterOf s ix ≟ cl ⌋) + zeros (Liveness.clusterFlagsScan l s cl ixs)
zeros-scan-cons l s cl ix ixs = zeros-scan-cons-dec l s cl ix ixs (Solution.clusterOf s ix ≟ cl)


zeros-scan : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s))
  (ixs : Data.List.List (Fin n)) →
  zeros (Liveness.clusterFlagsScan l s cl ixs)
    ≡ countBits ixs (λ ix → not (Solution.fusedAway s ix) ∧ ⌊ Solution.clusterOf s ix ≟ cl ⌋)
zeros-scan l s cl Data.List.[] = refl
zeros-scan l s cl (ix Data.List.∷ ixs) =
  trans (zeros-scan-cons l s cl ix ixs)
    (cong (bit (not (Solution.fusedAway s ix) ∧ ⌊ Solution.clusterOf s ix ≟ cl ⌋) +_) (zeros-scan l s cl ixs))

-- each element is counted in exactly one cluster
sumQ : {m : ℕ} (q : Bool) (k : Fin m) →
  sumL (allFin m) (λ cl → bit (q ∧ ⌊ k ≟ cl ⌋)) ≡ bit q
sumQ {m} false k = sumL-zero (allFin m)
sumQ {m} true k =
  trans (sumL-bit (allFin m) (λ cl → ⌊ k ≟ cl ⌋))
    (trans (countBits-allFin m (λ cl → ⌊ k ≟ cl ⌋)) (onehot m k))

countSplit : {m n : ℕ} (xs : Data.List.List (Fin n)) (q : Fin n → Bool) (c : Fin n → Fin m) →
  sumL (allFin m) (λ cl → countBits xs (λ ix → q ix ∧ ⌊ c ix ≟ cl ⌋)) ≡ countBits xs q
countSplit {m = m} Data.List.[] q c = sumL-zero (allFin m)
countSplit {m = m} (x Data.List.∷ xs) q c =
  trans (sumL-plus (allFin m) (λ cl → bit (q x ∧ ⌊ c x ≟ cl ⌋))
          (λ cl → countBits xs (λ ix → q ix ∧ ⌊ c ix ≟ cl ⌋)))
    (cong₂ _+_ (sumQ (q x) (c x)) (countSplit xs q c))

flags-sum : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) →
  sumL (allFin (Solution.m s)) (λ cl → zeros (flagsOf l s cl))
    ≡ countBits (allFin n) (λ ix → not (Solution.fusedAway s ix))
flags-sum {n = n} l s =
  trans (sumL-cong (allFin (Solution.m s)) (λ cl → zeros (flagsOf l s cl))
           (λ cl → countBits (allFin n) (λ ix → not (Solution.fusedAway s ix) ∧ ⌊ Solution.clusterOf s ix ≟ cl ⌋))
           (λ cl → zeros-scan l s cl (allFin n)))
    (countSplit (allFin n) (λ ix → not (Solution.fusedAway s ix)) (Solution.clusterOf s))

-- the fused program makes manifest exactly the arrays the solution keeps
noManifest : {τ : List ATy'} {n : ℕ} {p : L ε τ n} {s : Solution p} (corr : Constraint p s) →
  NoManifestFusedAway p s (Pipeline.dropFusedAway corr (O.optimize p s corr) refl)
noManifest {n = n} {p = p} {s = s} corr =
  trans (dropFusedAwayWith-inv (Data.List.map (flagsOf p s) (allFin (Solution.m s))) (O.optimize p s corr)
           (Pipeline.dropFusedAway-just corr) (proj₁ ok))
    (trans (proj₂ ok) (trans (flags-sum p s) (countBits-allFin n _)))
  where
    plan = O.deriveBuildSolution p s corr
    ok = sched-ok p s plan (O.BuildSolution.schedule plan) (O.BuildSolution.resultSelection plan)

