{-# OPTIONS --safe #-}


open import Data.Star.Environment using ( Ctxt; _∋_; vz; vs; Env; lookup )
open import Function.Base using (_∘_)
open import Data.Star.List
open import Data.Star.Decoration
open import Data.Nat
open import Data.Fin
open import Data.Sum
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (_▻_)
open import Agda.Builtin.Sigma

-- todo: split into array level and element level types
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
_∈a_ : ATy → actxt → Set
_∈a_ x y = (_∋_) ATy y x
_∈e_ : ETy ⊎ ATy → ectxt → Set
_∈e_ x y = (_∋_) (ETy ⊎ ATy) y x
-- L ::= λ x . L | L · L | x
--     | suc | zero | fold-ℕ   -- naturals
--     | op x₁ ... xₙ

-- array primitives
data Op : actxt → ATy → Set where
  Map : {Γ : actxt} {a : ETy} {b : ETy}
      → fromETy (a ⇒ b) -- TODO: need an expression language instead to add indexing into arrays
      → Op Γ (arr a ≡> arr b)

-- pre-fusion AST
data L : actxt → ATy → ℕ → Set where
  var : {τ : ATy} {Γ : actxt} → τ ∈a Γ → L Γ τ 0
  lam : {σ : ATy} {τ : ATy} {Γ : actxt} {i : ℕ}
      → L (σ ∷ Γ) τ       i
      → L       Γ (σ ≡> τ) i
  _$_ : {σ : ATy} {τ : ATy} {Γ : actxt} {i : ℕ} {j : ℕ}
      → L Γ (σ ≡> τ) i
      → L Γ  σ      j
      → L Γ      τ (i Data.Nat.+ j)
  op : {τ : ATy} {Γ : actxt} → Op Γ τ → L Γ τ 1
  -- ...

-- fused AST
data K : actxt → ATy → Set where
  -- ...

-- interpreters
⟦_⟧ₗ : {Γ : actxt} {τ : ATy} {n : ℕ} → L Γ τ n → AEnv Γ → fromATy τ 
⟦ var x ⟧ₗ env = lookup ATy env x
⟦ lam l ⟧ₗ env = \x → ⟦ l ⟧ₗ (env ▻ ↦ x)
⟦ f $ x ⟧ₗ env = ⟦ f ⟧ₗ env (⟦ x ⟧ₗ env)
⟦ op (Map f) ⟧ₗ env = λ xs → f ∘ xs


⟦_⟧ₖ : {Γ : actxt} {τ : ATy} {n : ℕ} → K Γ τ → AEnv Γ → fromATy τ
⟦_⟧ₖ k env = {!!}

lookupOp : {Γ : actxt} {n : ℕ} {τ : ATy} → L Γ τ n → Fin n → Σ ATy (λ t → Σ actxt λ γ → Op γ t)
lookupOp (lam l) n = lookupOp l n
lookupOp (_$_ {i = i} f x) n with splitAt i n
... | inj₁ fin1 = lookupOp f fin1
... | inj₂ fin2 = lookupOp x fin2
lookupOp (op {τ = τ} {Γ = Γ} o) zero = τ , Γ , o

-- encode ilp constraints here
data Constraint (n : ℕ) : Set where
  _<=_ : Fin n → Fin n → Constraint n

-- output of ILP solver: assignment of ops to clusters with some proof that it implements the constraints
-- note: try to limit what I add here; ideally everything is encoded in 'Constraint' itself
record Solution (n : ℕ) (c : Constraint n) : Set where
  field
     m : ℕ -- number of clusters
     clusterOf : Fin n → Fin m
    -- not quite this, but something relating each constraint on L to an equivalent constraint on K
    --  proof : ∀ (i j : Fin n) → i <= j → clusterOf i Data.Fin.≤ clusterOf j
 

-- Graph.hs
analyze : {Γ : actxt} {τ : ATy} {n : ℕ} → L Γ τ n → Constraint n
analyze = {!!}

-- Clustering.hs
optimize : {τ : ATy} {n : ℕ} → (p : L [] τ n) → Solution n (analyze p) → K [] τ
optimize = {{!   !}}

-- thesis.pdf
sound : {τ : ATy} {n : ℕ} → (p : L [] τ n) (s : Solution n (analyze p)) → ⟦ p ⟧ₗ ≡ ⟦ optimize p s ⟧ₖ
sound = {{!   !}}