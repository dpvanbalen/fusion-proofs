module Fusion.Language where

open import Agda.Builtin.Sigma using (_,_)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)
open import Data.Star.Decoration using (↦)
open import Data.Star.Environment using (Ctxt; Env; lookup; _∋_)
open import Data.Star.List using (List; []; _∷_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)

open import Level using (Level)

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
fromATy' (arr e) = ℕ × (ℕ → fromETy e) -- length-tagged pull array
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
-- toEnv {_ ◅ ε} x = ↦ x ◅ ε
toEnv {_ ◅ τ} (x , xs) = ↦ x ◅ toEnv {τ} xs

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
  Gather : {Γ : ctxt} {a : ETy}
         → Op Γ ((arr int ∷ arr a ∷ []) ≡> (arr a ∷ []))

-- pre-fusion AST
data L : ctxt → List ATy' → ℕ → Set where
  var : {τ : ATy'} {Γ : ctxt} → τ ∈ Γ → L Γ (τ ∷ []) 0
  alet : {σ τ : List ATy'} {Γ : ctxt} {i j : ℕ}
       → L Γ σ i
       → L (σ ◅◅ Γ) τ j
       → L Γ τ (i Data.Nat.+ j)
  op : {τ : ATy} {Γ : ctxt} → Op Γ τ → AllIn Γ (AIn τ) → L Γ (AOut τ) 1

data Fusion : List ATy' → List ATy' → List ATy' → List ATy' → List ATy' → List ATy' → Set where
  Base : Fusion ε ε ε ε ε ε
  Vertical : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → ℕ -- traversal order of the fused array: 0, 1, or a Gather label
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) (x ∷ ri) ro ti to
  Diagonal : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → ℕ -- traversal order of the fused array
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

leftInsExact :
  {lo ri ro ti to : List ATy'} →
  (xs : List ATy') →
  Fusion ε lo ri ro ti to →
  Fusion xs lo ri ro (xs ◅◅ ti) to
leftInsExact ε f = f
leftInsExact (x ◅ xs) f = leftIn (leftInsExact xs f)

rightOutsExact :
  {li lo ri ti : List ATy'} →
  (xs : List ATy') →
  Fusion li lo ri ε ti ε →
  Fusion li lo ri xs ti xs
rightOutsExact ε f = f
rightOutsExact (x ◅ xs) f = rightOut (rightOutsExact xs f)

-- permutations of a list, used to reorder the inputs of a fused cluster
data Permutation {a : Level} {A : Set a} : List A → List A → Set a where
  perm-empty : Permutation ε ε
  perm-keep  : ∀ {x xs ys} →
               Permutation xs ys →
               Permutation (x ◅ xs) (x ◅ ys)
  perm-swap  : ∀ {x y xs} →
               Permutation (x ◅ y ◅ xs) (y ◅ x ◅ xs)
  perm-trans : ∀ {xs ys zs} →
               Permutation xs ys →
               Permutation ys zs →
               Permutation xs zs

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
       → K (σ ◅◅ Γ) τ
       → K Γ τ
  unit : {Γ : ctxt} → K Γ []
  select : {Γ : ctxt} {τ : List ATy'} → AllIn Γ τ → K Γ τ
  cluster : {Γ : ctxt} {τ : ATy} → Cluster Γ τ → AllIn Γ (AIn τ) → K Γ (AOut τ)

-- imperative language: mutable arrays, loops, reads and writes
-- mutable arrays are length-tagged memory (index ↦ cell), updated in place by write

-- local scope: the types of the local variables in scope, innermost last
data Scope : Set where
  ∅   : Scope
  _▸_ : Scope → ETy → Scope

-- a local variable of type a in scope Σ
data Local : Scope → ETy → Set where
  here  : {Σ : Scope} {a : ETy} → Local (Σ ▸ a) a
  there : {Σ : Scope} {a b : ETy} → Local Σ a → Local (Σ ▸ b) a

-- runtime values of the local variables in scope Σ
data Locals : Scope → Set where
  ∅ᵥ    : Locals ∅
  _,ᵥ_  : {Σ : Scope} {a : ETy} → Locals Σ → fromETy a → Locals (Σ ▸ a)

-- expressions; Σ is the local scope in which the expression is evaluated
data IExp : ctxt → Scope → ETy → Set where
  iprim : {Γ : ctxt} {Σ : Scope} {a : ETy} → fromETy a → IExp Γ Σ a
  ivar  : {Γ : ctxt} {Σ : Scope} {a : ETy} → Local Σ a → IExp Γ Σ a
  read  : {Γ : ctxt} {Σ : Scope} {a : ETy} → arr a ∈ Γ → IExp Γ Σ int → IExp Γ Σ a
  len   : {Γ : ctxt} {Σ : Scope} {a : ETy} → arr a ∈ Γ → IExp Γ Σ int
  iapp  : {Γ : ctxt} {Σ : Scope} {a b : ETy} → IExp Γ Σ (a ⇒ b) → IExp Γ Σ a → IExp Γ Σ b

-- statements: I Γ Δ Σ runs in context Γ and leaves the environment in context Δ
data I : ctxt → ctxt → Scope → Set where
  skip  : {Γ : ctxt} {Σ : Scope} → I Γ Γ Σ
  _⨾_   : {Γ Δ Θ : ctxt} {Σ : Scope} → I Γ Δ Σ → I Δ Θ Σ → I Γ Θ Σ
  write : {Γ : ctxt} {Σ : Scope} {a : ETy} → arr a ∈ Γ → IExp Γ Σ int → IExp Γ Σ a → I Γ Γ Σ
  for   : {Γ : ctxt} {Σ : Scope} → IExp Γ Σ int → I Γ Γ (Σ ▸ int) → I Γ Γ Σ -- runs the body for i = 0 .. bound-1. Loop bodies can't allocate.
  alloc : {Γ : ctxt} {Σ : Scope} {a : ETy} → IExp Γ Σ int → IExp Γ Σ a → I Γ (arr a ◅ Γ) Σ -- new array of given length, filled with a value, prepended to the context
  bind  : {Γ Δ : ctxt} {Σ : Scope} {a : ETy} → IExp Γ Σ a → I Γ Δ (Σ ▸ a) → I Γ Δ Σ -- evaluates the expression into a local variable for the statement
