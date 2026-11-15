module Fusion.Language where

open import Agda.Builtin.Sigma
open import Data.Bool
open import Data.Fin
open import Data.List using (filter; allFin; _++_)
import      Data.List.NonEmpty
open import Data.Nat
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.Decoration
open import Data.Star.Environment
open import Data.Star.List
open import Data.Star.Pointer using (step; done; result)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit
open import Function.Base using (_∘_)
open import Level
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable using (no; yes; does; _×?_; Dec)

open import Fusion.Utils

data ETy : Set where
  int : ETy
  _⇒_ : ETy → ETy → ETy

data ATy' : Set where
  arr : ETy → ATy'
  -- unt : ATy'
  -- two : ATy' → ATy' → ATy'
data ATy : Set where
  ret : List ATy' → ATy
  _≡>_ : List ATy' → List ATy' → ATy
    
fromETy : ETy → Set
fromETy int = ℕ
fromETy (x ⇒ y) = fromETy x → fromETy y
fromATy' : ATy' → Set
fromATy' (arr e) = ℕ → fromETy e -- pull array
fromATy'L : List ATy' → Set
fromATy'L ε = ⊤
fromATy'L (x ◅ xs) = fromATy' x × fromATy'L xs
Environment = Env ATy' fromATy'
ctxt = Ctxt ATy'
_∈_ : ATy' → ctxt → Set
_∈_ x y = (_∋_) ATy' y x
AIn : ATy → List ATy'
AIn (ret _) = ε
AIn (x ≡> _) = x
AOut : ATy -> List ATy'
AOut (ret x) = x
AOut (_ ≡> y) = y
fromATy : ATy → Set
fromATy xs = fromATy'L (AIn xs) → fromATy'L (AOut xs)
-- fromATy (ret x) = ⊤ → fromATy'L x
-- fromATy (x ≡> y) = fromATy'L x → fromATy'L y
afun : {ty : ATy} → fromATy ty → fromATy'L (AIn ty) → fromATy'L (AOut ty)
afun {ret _} f ⊤ = f tt
afun {x ≡> y} f xs = f xs
data AllIn (Γ : ctxt) : List ATy' → Set where -- the difference with a weakening is that this can change the order of the elements, and can duplicate them.
  all[]  : AllIn Γ ε
  all∷   : ∀ {τ x} → x ∈ Γ → AllIn Γ τ → AllIn Γ (x ◅ τ)
idxAll : {τ Γ : ctxt} → Environment Γ → AllIn Γ τ → fromATy'L τ
idxAll {ε} Γ all[] = tt
idxAll {x ◅ xs} Γ (all∷ ix ai) = lookup ATy' Γ ix , idxAll {xs} Γ ai
toEnv : {τ : ctxt} → fromATy'L τ → Environment τ
toEnv {ε} ⊤ = ε
-- toEnv {_ ◅ ε} x = ↦ x ◃ ε
toEnv {_ ◅ τ} (x , xs) = ↦ x ◃ toEnv {τ} xs

-- element-level expressions
data EOp : ctxt -> ETy -> Set where
  prim : {Γ : ctxt} {a : ETy} → fromETy a → EOp Γ a
  idx :  {Γ : ctxt} {a : ETy} → arr a ∈ Γ → EOp Γ int → EOp Γ a -- fusion-preventing array indexing

-- array primitives
data Op : ctxt → ATy → Set where
  Map : {Γ : ctxt} {a b : ETy}
      → EOp Γ (a ⇒ b)
      → Op Γ ((arr  a ∷ []) ≡> (arr b ∷ [] ))
  Generate : {Γ : ctxt} {a : ETy} → EOp Γ int → EOp Γ (int ⇒ a) → Op Γ (ret (arr a ∷ []))

-- pre-fusion AST
data L : ctxt → List ATy' → ℕ → Set where
  var : {τ : ATy'} {Γ : ctxt} → τ ∈ Γ → L Γ (τ ∷ []) 0
  alet : {σ τ : List ATy'} {Γ : ctxt} {i j : ℕ}
       → L Γ σ i
       → L (σ ◃◃ Γ) τ j
       → L Γ τ (i Data.Nat.+ j)
  op : {τ : ATy} {Γ : ctxt} → Op Γ τ → AllIn Γ (AIn τ) → L Γ (AOut τ) 1

data Fusion : List ATy' → List ATy' → List ATy' → List ATy' → List ATy' → List ATy' → Set where
  Base : Fusion ε ε ε ε ε ε
  Vertical : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) (x ∷ ri) ro ti to
  Diagonal : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) (x ∷ ri) ro ti (x ∷ to)
  Horizontal : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion (x ∷ li) lo (x ∷ ri) ro (x ∷ ti) to
  leftIn : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion (x ∷ li) lo ri ro (x ∷ ti) to
  rightIn : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li lo (x ∷ ri) ro (x ∷ ti) to
  leftOut : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) ri ro ti (x ∷ to)
  rightOut : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li lo ri (x ∷ ro) ti (x ∷ to)

leftIns : {li lo ri ro ti to li' : List ATy'} → Fusion li lo ri ro ti to → Fusion (li' ◃◃ li) lo ri ro (li' ◃◃ ti) to
leftIns {li' = ε} f = f
leftIns {li' = x ◅ xs} f = leftIn (leftIns {li' = xs} f)

rightIns : {li lo ri ro ti to ri' : List ATy'} → Fusion li lo ri ro ti to → Fusion li lo (ri' ◃◃ ri) ro (ri' ◃◃ ti) to
rightIns {ri' = ε} f = f
rightIns {ri' = x ◅ xs} f = rightIn (rightIns {ri' = xs} f)

rightOuts : {li lo ri ro ti to ro' : List ATy'} → Fusion li lo ri ro ti to → Fusion li lo ri (ro' ◃◃ ro) ti (ro' ◃◃ to)
rightOuts {ro' = ε} f = f
rightOuts {ro' = x ◅ xs} f = rightOut (rightOuts {ro' = xs} f)

leftOuts : {li lo ri ro ti to lo' : List ATy'} → Fusion li lo ri ro ti to → Fusion li (lo' ◃◃ lo) ri ro ti (lo' ◃◃ to)
leftOuts {lo' = ε} f = f
leftOuts {lo' = x ◅ xs} f = leftOut (leftOuts {lo' = xs} f)

leftInsExact :
  {lo ri ro ti to : List ATy'} →
  (xs : List ATy') →
  Fusion ε lo ri ro ti to →
  Fusion xs lo ri ro (xs ◃◃ ti) to
leftInsExact ε f = f
leftInsExact (x ◅ xs) f = leftIn (leftInsExact xs f)

rightOutsExact :
  {li lo ri ti : List ATy'} →
  (xs : List ATy') →
  Fusion li lo ri ε ti ε →
  Fusion li lo ri xs ti xs
rightOutsExact ε f = f
rightOutsExact (x ◅ xs) f = rightOut (rightOutsExact xs f)

leftOutsExact :
  {li ri ro ti to : List ATy'} →
  (xs : List ATy') →
  Fusion li ε ri ro ti to →
  Fusion li xs ri ro ti (xs ◃◃ to)
leftOutsExact ε f = f
leftOutsExact (x ◅ xs) f = leftOut (leftOutsExact xs f)

data Cluster : ctxt → ATy → Set where
  sop : {τ : ATy} {Γ : ctxt} → Op Γ τ → Cluster Γ τ
  fuse : {τₗ τᵣ τₜ : ATy} {Γ τᵣin : ctxt}
       → Permutation (AIn τᵣ) τᵣin
       → Fusion (AIn τₗ) (AOut τₗ) τᵣin (AOut τᵣ) (AIn τₜ) (AOut τₜ)
       → Cluster Γ τₗ → Cluster Γ τᵣ → Cluster Γ τₜ

-- fused AST
data K : ctxt → List ATy' → Set where
  var : {τ : ATy'} {Γ : ctxt} → τ ∈ Γ → K Γ (τ ∷ [])
  alet : {σ τ : List ATy'} {Γ : ctxt}
       → K Γ σ
       → K (σ ◃◃ Γ) τ
       → K Γ τ
  unit : {Γ : ctxt} → K Γ []
  select : {Γ : ctxt} {τ : List ATy'} → AllIn Γ τ → K Γ τ
  cluster : {Γ : ctxt} {τ : ATy} → Cluster Γ τ → AllIn Γ (AIn τ) → K Γ (AOut τ)
