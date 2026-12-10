module Fusion.Internal.Position where

import Data.List
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NatP
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (yes; no)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal using (lookupOp)
open import Fusion.Analyze
open import Fusion.Internal.Optimize
open import Fusion.Internal.Liveness
open import Fusion.Internal.Total

-- every operation has exactly one output
outCtxtLen : {Δ : ctxt} {ty : ATy} (op : Op Δ ty) → ctxtLength (AOut ty) ≡ 1
outCtxtLen (Map _) = refl
outCtxtLen (Generate _ _) = refl
outCtxtLen Gather = refl

outPos : {Δ : ctxt} {ty : ATy} {a : ATy'} (op : Op Δ ty) (m : a ∈ AOut ty) → memberPosition m ≡ 0
outPos (Map _) (done refl ◅ ε) = refl
outPos (Map _) (step _ ◅ (() ◅ _))
outPos (Generate _ _) (done refl ◅ ε) = refl
outPos (Generate _ _) (step _ ◅ (() ◅ _))
outPos Gather (done refl ◅ ε) = refl
outPos Gather (step _ ◅ (() ◅ _))

-- The flag at the position of an operation's output in the fold of a cluster's outputs is
-- the operation's fused-away flag.
foldFlag : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'}
  (l : L Γ τ n) (s : Solution l) (c : Fin (Solution.m s))
  (indices : Data.List.List (Fin n)) (ix : Fin n) (occ : FinInList ix indices)
  (member : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) (same : Solution.clusterOf s ix ≡ c) →
  flagAt (clusterFlagsScan l s c indices)
    (memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) c indices ε ix occ member same))
  ≡ Solution.fusedAway s ix
foldFlag l s c Data.List.[] ix () member same
foldFlag l s c (h Data.List.∷ indices) .h (finHere refl) member same
  with Solution.clusterOf s h Data.Fin.≟ c
... | no ¬same = ⊥-elim (¬same same)
... | yes refl =
  cong (flagAt (Solution.fusedAway s h Data.List.∷ clusterFlagsScan l s (Solution.clusterOf s h) indices))
    (trans (memberPositionPrefix l (Solution.clusterOf s) _ indices _ (appendRightMember member))
           (outPos (proj₂ (proj₂ (lookupOp l h))) member))
foldFlag l s c (h Data.List.∷ indices) ix (finThere occ) member same
  with Solution.clusterOf s h Data.Fin.≟ c
... | no _ = foldFlag l s c indices ix occ member same
... | yes refl =
  trans
    (cong (flagAt (Solution.fusedAway s h Data.List.∷ clusterFlagsScan l s (Solution.clusterOf s h) indices))
      (trans (memberPositionFoldShift l (Solution.clusterOf s) _ indices _ ix occ member same)
             (cong (λ t → t + memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) (Solution.clusterOf s h) indices ε ix occ member same)) (outCtxtLen (proj₂ (proj₂ (lookupOp l h)))))))
    (foldFlag l s _ indices ix occ member same)

posLt : {Γ : ctxt} {a : ATy'} (x : a ∈ Γ) → suc (memberPosition x) ≤ ctxtLength Γ
posLt (done _ ◅ _) = s≤s z≤n
posLt (step _ ◅ x) = s≤s (posLt x)

flagAtAppendL : (xs ys : Flags) (k : ℕ) → suc k ≤ Data.List.length xs →
  flagAt (xs Data.List.++ ys) k ≡ flagAt xs k
flagAtAppendL Data.List.[] ys k ()
flagAtAppendL (b Data.List.∷ xs) ys zero lt = refl
flagAtAppendL (b Data.List.∷ xs) ys (suc k) (s≤s lt) = flagAtAppendL xs ys k lt

flagAtAppendR : (xs ys : Flags) (k : ℕ) →
  flagAt (xs Data.List.++ ys) (Data.List.length xs + k) ≡ flagAt ys k
flagAtAppendR Data.List.[] ys k = refl
flagAtAppendR (b Data.List.∷ xs) ys k = flagAtAppendR xs ys k

foldLen : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (c : Fin (Solution.m s)) (indices : Data.List.List (Fin n)) (prefix : ctxt) →
  ctxtLength (clusterOutputFold l (Solution.clusterOf s) c indices prefix)
  ≡ ctxtLength prefix + Data.List.length (clusterFlagsScan l s c indices)
foldLen l s c Data.List.[] prefix = sym (NatP.+-identityʳ (ctxtLength prefix))
foldLen l s c (h Data.List.∷ indices) prefix with Solution.clusterOf s h Data.Fin.≟ c
... | no _ = foldLen l s c indices prefix
... | yes refl =
  trans (foldLen l s _ indices (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h)))))
    (trans (cong (_+ Data.List.length (clusterFlagsScan l s (Solution.clusterOf s h) indices))
              (trans (ctxtLengthAppend prefix (AOut (proj₁ (proj₂ (lookupOp l h)))))
                     (cong (ctxtLength prefix +_) (outCtxtLen (proj₂ (proj₂ (lookupOp l h)))))))
           (NatP.+-assoc (ctxtLength prefix) 1 _))

concatFlags : {m : ℕ} → (Fin m → Flags) → Data.List.List (Fin m) → Flags
concatFlags g Data.List.[] = Data.List.[]
concatFlags g (h Data.List.∷ rest) = g h Data.List.++ concatFlags g rest

concatFlag : {m : ℕ} {a : ATy'} (outputs : Fin m → ctxt) (g : Fin m → Flags)
  (hl : (cl : Fin m) → ctxtLength (outputs cl) ≡ Data.List.length (g cl))
  (clusters : Data.List.List (Fin m)) (cl : Fin m) (occ : FinInList cl clusters)
  (member : a ∈ outputs cl) →
  flagAt (concatFlags g clusters) (memberPosition (concatMapMember outputs clusters cl occ member))
  ≡ flagAt (g cl) (memberPosition member)
concatFlag outputs g hl Data.List.[] cl () member
concatFlag outputs g hl (h Data.List.∷ rest) .h (finHere refl) member =
  trans
    (cong (flagAt (g h Data.List.++ concatFlags g rest)) (memberPositionAppendLeft member))
    (flagAtAppendL (g h) (concatFlags g rest) _
      (subst' (hl h) (posLt member)))
  where
    subst' : {x y z : ℕ} → x ≡ y → z ≤ x → z ≤ y
    subst' refl p = p
concatFlag outputs g hl (h Data.List.∷ rest) cl (finThere occ) member =
  trans
    (cong (flagAt (g h Data.List.++ concatFlags g rest))
      (trans (memberPositionAppendRight {Γ = outputs h} (concatMapMember outputs rest cl occ member))
             (cong (_+ memberPosition (concatMapMember outputs rest cl occ member)) (hl h))))
    (trans (flagAtAppendR (g h) (concatFlags g rest) _)
           (concatFlag outputs g hl rest cl occ member))

clusterFlagsOf : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) →
  Fin (Solution.m s) → Flags
clusterFlagsOf {n = n} l s cl = clusterFlagsScan l s cl (Data.List.allFin n)

-- the flags of the outputs of the clusters before a cluster, as laid out in its environment
prevFlags : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) →
  Fin (Solution.m s) → Flags
prevFlags l s c = concatFlags (clusterFlagsOf l s) (clustersBefore c)

clusterLenFlags : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) →
  ctxtLength (outputsForCluster l (Solution.clusterOf s) cl) ≡ Data.List.length (clusterFlagsOf l s cl)
clusterLenFlags l s cl = foldLen l s cl (Data.List.allFin _) ε

-- a pointer to the output of an operation of an earlier cluster has that operation's flag
beforeFlag : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} (l : L Γ τ n) (s : Solution l)
  (consumer producer : Fin n)
  (cm : FinInList (Solution.clusterOf s producer) (clustersBefore (Solution.clusterOf s consumer)))
  (m : a ∈ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  flagAt (prevFlags l s (Solution.clusterOf s consumer))
    (memberPosition (operationOutputBeforeCluster l (Solution.clusterOf s) consumer producer cm m))
  ≡ Solution.fusedAway s producer
beforeFlag l s consumer producer cm m =
  trans
    (concatFlag (outputsForCluster l (Solution.clusterOf s)) (clusterFlagsOf l s)
      (clusterLenFlags l s) (clustersBefore (Solution.clusterOf s consumer))
      (Solution.clusterOf s producer) cm _)
    (foldFlag l s (Solution.clusterOf s producer) (Data.List.allFin _) producer
      (finInAllFin producer) m refl)
