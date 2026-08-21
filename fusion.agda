{-# OPTIONS --safe #-}
open import Agda.Builtin.Sigma
open import Data.Bool
open import Data.Fin
open import Data.Nat
open import Data.Star.Decoration
open import Data.Star.Environment using ( Ctxt; _∋_; vz; vs; Env; lookup )
open import Data.Star.List
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (_▻_; map)
open import Relation.Binary.PropositionalEquality

-- TODO: 
-- remove the ectxt again, because I don't actually have any variables at that level?
-- would simplify things mebe

-- Add clusters

-- start on the real meat: the functions at the bottom


data ETy : Set where
    int : ETy
    _⇒_ : ETy → ETy → ETy

data ATy : Set where
    arr : ETy -> ATy
    _≡>_ : ATy → ATy → ATy
    
fromETy : ETy → Set
fromETy int = ℕ
fromETy (x ⇒ y) = fromETy x → fromETy y
fromATy : ATy → Set
fromATy (arr e) = ℕ → fromETy e -- pull array
fromATy (x ≡> y) = fromATy x → fromATy y
EEnv = Env ETy fromETy
AEnv = Env ATy fromATy
actxt = Ctxt ATy
ectxt = Ctxt (ETy ⊎ ATy)
eΓ : actxt → ectxt
eΓ = map inj₂ 
_∈a_ : ATy → actxt → Set
_∈a_ x y = (_∋_) ATy y x
_∈e_ : ETy ⊎ ATy → ectxt → Set
_∈e_ x y = (_∋_) (ETy ⊎ ATy) y x

-- element-level expressions
data EOp : ectxt -> ETy -> Set where
  prim : {Γ : ectxt} {a : ETy} → fromETy a → EOp Γ a
  idx :  {Γ : ectxt} {a : ETy} → inj₂ (arr a) ∈e Γ → EOp Γ int → EOp Γ a -- fusion-preventing array indexing

-- array primitives
data Op : actxt → ATy → Set where
  Map : {Γ : actxt} {a : ETy} {b : ETy}
      → fromETy (a ⇒ b) -- TODO: need an expression language instead to add indexing into arrays
      → Op Γ (arr a ≡> arr b)
  Generate : {Γ : actxt} {a : ETy} → EOp (eΓ Γ) int → EOp (eΓ Γ) (int ⇒ a) → Op Γ (arr a)

-- pre-fusion AST
data L : actxt → ATy → ℕ → Set where
  var : {τ : ATy} {Γ : actxt} → τ ∈a Γ → L Γ τ 0
  lam : {σ : ATy} {τ : ATy} {Γ : actxt} {i : ℕ}
      → L (σ ∷ Γ) τ       i
      → L      Γ (σ ≡> τ) i
  _$_ : {σ : ATy} {τ : ATy} {Γ : actxt} {i : ℕ} {j : ℕ}
      → L Γ (σ ≡> τ) i
      → L Γ  σ       j
      → L Γ       τ (i Data.Nat.+ j)
  op : {τ : ATy} {Γ : actxt} → Op Γ τ → L Γ τ 1
  -- ...

-- fused AST
data K : actxt → ATy → Set where
  var : {τ : ATy} {Γ : actxt} → τ ∈a Γ → K Γ τ
  lam : {σ : ATy} {τ : ATy} {Γ : actxt} {i : ℕ}
      → K (σ ∷ Γ) τ       
      → K      Γ (σ ≡> τ) 
  _$_ : {σ : ATy} {τ : ATy} {Γ : actxt} {i : ℕ} {j : ℕ}
      → K Γ (σ ≡> τ)
      → K Γ  σ      
      → K Γ       τ 
      -- TODO: cluster

-- interpreters
⟦_⟧ₑ : {a : ETy} {Γ : ectxt} → EOp Γ a → fromETy a
⟦ e ⟧ₑ = {!!}

⟦_⟧ₗ : {Γ : actxt} {τ : ATy} {n : ℕ} → L Γ τ n → AEnv Γ → fromATy τ 
⟦ var x ⟧ₗ env = lookup ATy env x
⟦ lam l ⟧ₗ env = \x → ⟦ l ⟧ₗ (env ▻ ↦ x)
⟦ f $ x ⟧ₗ env = ⟦ f ⟧ₗ env (⟦ x ⟧ₗ env)
⟦ op (Map f) ⟧ₗ env = λ xs → f ∘ xs
⟦ op (Generate n f) ⟧ₗ env = λ i → (if i Data.Nat.< ⟦ n ⟧ₑ then ⟦ f ⟧ₑ i else 0)


⟦_⟧ₖ : {Γ : actxt} {τ : ATy} {n : ℕ} → K Γ τ → AEnv Γ → fromATy τ
⟦ var x ⟧ₖ env = lookup ATy env x
⟦ lam k ⟧ₖ env = λ x → ⟦ k ⟧ₖ (env ▻ ↦ x)
⟦ f $ x ⟧ₖ env = ⟦ f ⟧ₖ env (⟦ x ⟧ₖ env)

lookupOp : {Γ : actxt} {n : ℕ} {τ : ATy} → L Γ τ n → Fin n → Σ ATy λ t → Σ actxt λ γ → Op γ t
lookupOp (lam l) n = lookupOp l n
lookupOp (_$_ {i = i} f x) n with splitAt i n
... | inj₁ fin1 = lookupOp f fin1
... | inj₂ fin2 = lookupOp x fin2
lookupOp (op {τ = τ} {Γ = Γ} o) zero = τ , Γ , o

-- output of ILP solver: assignment of ops to clusters
record Solution (n : ℕ) : Set where
  field
     m : ℕ -- number of clusters
     clusterOf : Fin n → Fin m

-- this encodes the ILP constraints
Constraint : {Γ : actxt} {τ : ATy} {n : ℕ} → L Γ τ n → Set₁
Constraint {n = n} _ = Solution n → Set
 

-- Graph.hs
-- makes a predicate over solutions
analyze : {Γ : actxt} {τ : ATy} {n : ℕ} → (l : L Γ τ n) → Constraint l
analyze = {!!}

-- Clustering.hs
optimize : {τ : ATy} {n : ℕ} → (p : L [] τ n) → (s : Solution n) → (analyze p s) → K [] τ
optimize = {{!   !}}

-- thesis.pdf
sound : {τ : ATy} {n : ℕ} → (p : L [] τ n) (s : Solution n) → (corr : analyze p s) → ⟦ p ⟧ₗ ≡ ⟦ optimize p s corr ⟧ₖ
sound = {{!   !}}