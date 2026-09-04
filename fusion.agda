{-# OPTIONS --safe #-}
open import Agda.Builtin.Sigma
open import Data.Product
open import Data.Unit
open import Data.Bool
open import Data.List using (filter; allFin; _++_)
import Data.List.NonEmpty
open import Data.Fin
open import Relation.Nullary.Decidable using (no; yes)
open import Data.Nat
open import Data.Star.Decoration
open import Data.Star.Environment using ( Ctxt; _∋_; vz; vs; Env; lookup )
open import Data.Star.List
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
open import Relation.Binary.PropositionalEquality

------
-- language definitions
------
data ETy : Set where
    int : ℕ → ETy
    _⇒_ : ETy → ETy → ETy

data ATy : Set where
    unt : ATy
    arr : ℕ → ETy → ATy
    _≡>_ : ATy → ATy → ATy
    
fromETy : ETy → Set
fromETy (int n) = Fin n
fromETy (x ⇒ y) = fromETy x → fromETy y
fromATy : ATy → Set
fromATy unt = ⊤
fromATy (arr n e) = Fin n → fromETy e -- pull array
fromATy (x ≡> y) = fromATy x → fromATy y
Environment = Env ATy fromATy
ctxt = Ctxt ATy
_∈_ : ATy → ctxt → Set
_∈_ x y = (_∋_) ATy y x
mutual -- get lists of input and output arrays from a function type
  AIn : ATy → List (ℕ × ETy)
  AIn unt = []
  AIn (arr n e) = []
  AIn (x ≡> y) = AOut x ◅◅ AIn y

  AOut : ATy -> List (ℕ × ETy)
  AOut unt = []
  AOut (arr n e) = (n , e) ∷ []
  AOut (x ≡> y) = AIn x ◅◅  AOut y

-- element-level expressions
data EOp : ctxt -> ETy -> Set where
  prim : {Γ : ctxt} {a : ETy} → fromETy a → EOp Γ a
  idx :  {Γ : ctxt} {a : ETy} {n : ℕ} → arr n a ∈ Γ → EOp Γ (int n) → EOp Γ a -- fusion-preventing array indexing

-- array primitives
data Op : ctxt → ATy → Set where
  Map : {Γ : ctxt} {a b : ETy} {n : ℕ}
      → fromETy (a ⇒ b) -- TODO: need an expression language instead to add indexing into arrays
      → Op Γ (arr n a ≡> arr n b)
  Generate : {Γ : ctxt} {a : ETy} {n : ℕ} → EOp Γ (int n) → EOp Γ (int n ⇒ a) → Op Γ (arr n a)

-- pre-fusion AST
data L : ctxt → ATy → ℕ → Set where
  var : {τ : ATy} {Γ : ctxt} → τ ∈ Γ → L Γ τ 0
  lam : {σ τ : ATy} {Γ : ctxt} {i : ℕ}
      → L (σ ∷ Γ) τ       i
      → L      Γ (σ ≡> τ) i
  _$_ : {σ τ : ATy} {Γ : ctxt} {i j : ℕ}
      → L Γ (σ ≡> τ) i
      → L Γ  σ       j
      → L Γ       τ (i Data.Nat.+ j)
  op : {τ : ATy} {Γ : ctxt} → Op Γ τ → L Γ τ 1

data Fusion : List (ℕ × ETy) → List (ℕ × ETy) → List (ℕ × ETy) → List (ℕ × ETy) → List (ℕ × ETy) → List (ℕ × ETy) → Set where
  Base : Fusion [] [] [] [] [] []
  Vertical : {li lo ri ro ti to : List (ℕ × ETy)} {x : ℕ × ETy}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) (x ∷ ri) ro ti to
  Diagonal : {li lo ri ro ti to : List (ℕ × ETy)} {x : ℕ × ETy}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) (x ∷ ri) ro ti (x ∷ to)
  Horizontal : {li lo ri ro ti to : List (ℕ × ETy)} {x : ℕ × ETy}
           → Fusion li lo ri ro ti to
           → Fusion (x ∷ li) lo (x ∷ ri) ro (x ∷ ti) to
  leftIn : {li lo ri ro ti to : List (ℕ × ETy)} {x : ℕ × ETy}
           → Fusion li lo ri ro ti to
           → Fusion (x ∷ li) lo ri ro (x ∷ ti) to
  rightIn : {li lo ri ro ti to : List (ℕ × ETy)} {x : ℕ × ETy}
           → Fusion li lo ri ro ti to
           → Fusion li lo (x ∷ ri) ro (x ∷ ti) to
  leftOut : {li lo ri ro ti to : List (ℕ × ETy)} {x : ℕ × ETy}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) ri ro ti (x ∷ to)
  rightOut : {li lo ri ro ti to : List (ℕ × ETy)} {x : ℕ × ETy}
           → Fusion li lo ri ro ti to
           → Fusion li lo ri (x ∷ ro) ti (x ∷ to)

data Cluster : ctxt → ATy → Set where
  sop : {τ : ATy} {Γ : ctxt} → Op Γ τ → Cluster Γ τ
  fuse : {τₗ τᵣ τₜ : ATy} {Γ : ctxt}
       → Fusion (AIn τₗ) (AOut τₗ) (AIn τᵣ) (AOut τᵣ) (AIn τₜ) (AOut τₜ)
       → Cluster Γ τₗ → Cluster Γ τᵣ → Cluster Γ τₜ

-- fused AST
data K : ctxt → ATy → Set where
  var : {τ : ATy} {Γ : ctxt} → τ ∈ Γ → K Γ τ
  lam : {σ τ : ATy} {Γ : ctxt} {i : ℕ}
      → K (σ ∷ Γ) τ       
      → K      Γ (σ ≡> τ) 
  _$_ : {σ τ : ATy} {Γ : ctxt} {i j : ℕ}
      → K Γ (σ ≡> τ)
      → K Γ  σ      
      → K Γ       τ 
  unit : {Γ : ctxt} → K Γ unt
  cluster : {Γ : ctxt} {τ : ATy} → Cluster Γ τ → K Γ τ

--------
-- interpreters
--------
⟦_⟧ₑ : {a : ETy} {Γ : ctxt} → EOp Γ a → Environment Γ → fromETy a
⟦ prim x ⟧ₑ env = x
⟦ idx xs i ⟧ₑ env = lookup ATy env xs (⟦ i ⟧ₑ env)

⟦_⟧ₒ : {Γ : ctxt} {τ : ATy} → Op Γ τ → Environment Γ → fromATy τ
⟦ Map f ⟧ₒ env = λ xs → f ∘ xs
⟦ Generate n f ⟧ₒ env = ⟦ f ⟧ₑ env

⟦_⟧ₗ : {Γ : ctxt} {τ : ATy} {n : ℕ} → L Γ τ n → Environment Γ → fromATy τ 
⟦ var x ⟧ₗ env = lookup ATy env x
⟦ lam l ⟧ₗ env = \x → ⟦ l ⟧ₗ (env ▻ ↦ x)
⟦ f $ x ⟧ₗ env = ⟦ f ⟧ₗ env (⟦ x ⟧ₗ env)
⟦ op o ⟧ₗ env = ⟦ o ⟧ₒ env

⟦_⟧ₓ :  {Γ : ctxt} {τ : ATy} → Cluster Γ τ → Environment Γ → fromATy τ
⟦ sop o ⟧ₓ env = ⟦ o ⟧ₒ env
⟦ c ⟧ₓ env = {!!}

⟦_⟧ₖ : {Γ : ctxt} {τ : ATy} → K Γ τ → Environment Γ → fromATy τ
⟦ var x ⟧ₖ env = lookup ATy env x
⟦ lam k ⟧ₖ env = λ x → ⟦ k ⟧ₖ (env ▻ ↦ x)
⟦ f $ x ⟧ₖ env = ⟦ f ⟧ₖ env (⟦ x ⟧ₖ env)
⟦ unit ⟧ₖ _ = tt
⟦ cluster c ⟧ₖ env = ⟦ c ⟧ₓ env



--------------
-- utilities to analyze/traverse/build these ASTs
--------------
lookupOp : {Γ : ctxt} {n : ℕ} {τ : ATy} → L Γ τ n → Fin n → Σ ctxt (Σ ATy ∘ Op)
lookupOp (lam l) n = lookupOp l n
lookupOp (_$_ {i = i} f x) n with splitAt i n
... | inj₁ fin1 = lookupOp f fin1
... | inj₂ fin2 = lookupOp x fin2
lookupOp (op {τ = τ} {Γ = Γ} o) zero = Γ , τ , o

-- Γ contains Δ
Weakening : ctxt → ctxt → Set
Weakening Γ Δ = ∀ {τ} → τ ∈ Δ → τ ∈ Γ

-- only those elements of Γ that L actually uses
getUsedEnv : {Γ : ctxt} {n : ℕ} {τ : ATy} → L Γ τ n → ctxt
getUsedEnv = {!!}

strengthenL : {Γ : ctxt} {n : ℕ} {τ : ATy} → (l : L Γ τ n) → L (getUsedEnv l) τ n
strengthenL = {!!}

weakenL : {Γ Δ : ctxt} {n : ℕ} {τ : ATy} → L Γ τ n → Weakening Δ Γ → L Δ τ n
weakenL = {!!}

-- todo: add the list of previous tau's to the Γ in the Weakening (might need to use something other than a List for that)
-- todo: output type of cluster.
-- mkCluster : List (Σ ctxt λ γ → Σ ATy λ τ → L γ τ n × Weakening Γ γ) → Cluster Γ _

--------------
-- proofs
--------------

-- output of ILP solver: assignment of ops to clusters
record Solution (n : ℕ) : Set where
  field
     m : ℕ -- number of clusters
     clusterOf : Fin n → Fin m

-- this should encode the ILP constraints
-- todo: maybe Solution n → Set isn't right? need an inspectable list of specific proofs
-- toAdd: 
--  - assign each (Fin m) a ctxt Γ (call this function 'foo')
--  - define a separate function 'bar' that, given a Fin n, returns a list of the result types of every *smaller* Fin n that maps to the same Fin m
--  - for every x : Fin n, Weakening (foo (clusterOf x)) (bar x ++ getUsedEnv (lookupOp x))
Constraint : {Γ : ctxt} {τ : ATy} {n : ℕ} → L Γ τ n → Set₁
Constraint {n = n} _ = Solution n → Set
-- @LLM: please define a good Constraint type



-- Graph.hs
-- makes a predicate over solutions
analyze : {Γ : ctxt} {τ : ATy} {n : ℕ} → (l : L Γ τ n) → Constraint l
analyze l = {!!}

-- Clustering.hs
-- given a solution and a proof that it's valid, make a K.
-- note: there is no implementation here that finds this solution or makes such a proof,
-- so this is not executable out-of-the-box. If Constraint and analyze faithfully mirror
-- the ILP constraints, this just leaves an ILP solver-shaped gap in the proof.
-- If instead, Constraint/analyze are impossible to satisfy, this proof is vacuously useless.
optimize : {τ : ATy} {n : ℕ} → (p : L [] τ n) → (s : Solution n) → (analyze p s) → K [] τ
optimize l s c = let clusternumbers = Data.List.mapMaybe Data.List.NonEmpty.fromList (Data.List.map (λ m → filter (λ i → Solution.clusterOf s i Data.Fin.≟ m) (allFin _)) (allFin _))
                 in {! clusternumbers !}

-- the point of this whole file
-- plan: induction with outputs outermost
sound : {τ : ATy} {n : ℕ} → (p : L [] τ n) (s : Solution n) → (corr : analyze p s) → ⟦ p ⟧ₗ ≡ ⟦ optimize p s corr ⟧ₖ
sound l s p = {!!}
