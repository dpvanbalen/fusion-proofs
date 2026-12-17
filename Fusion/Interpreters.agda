module Fusion.Interpreters where

open import Agda.Builtin.Sigma using (_,_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_)
open import Data.Product using (Σ; proj₁; proj₂; _×_)
open import Data.Star.Decoration using (_◅◅◅_; ↦)
open import Data.Star.Pointer using (done; step)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Data.Star.Environment using (lookup)
open import Data.Star.List using (List)
open import Data.Unit using (tt)
open import Function.Base using (_∘_)

open import Fusion.Language

-- loop i k f s runs f on i, i+1, .., i+k-1, threading the state s
loop : {S : Set} → ℕ → ℕ → (ℕ → S → S) → S → S
loop i zero f s = s
loop i (suc k) f s = loop (suc i) k f (f i s)

permute' : {xs ys : List ATy'} →
          Permutation xs ys →
          fromATy'L ys →
          fromATy'L xs
permute' perm-empty tt = tt
permute' (perm-keep p) (x , xs) = x , permute' p xs
permute' perm-swap (x , (y , xs)) = y , (x , xs)
permute' (perm-trans p q) xs = permute' p (permute' q xs)

-- fill value for freshly allocated arrays and for out-of-range reads
dflt : (a : ETy) → fromETy a
dflt int = 0
dflt (a ⇒ b) = λ _ → dflt b

-- reading an array outside its range gives the default value, so only the elements
-- within the length are observable
readArr : {a : ETy} → ℕ × (ℕ → fromETy a) → ℕ → fromETy a
readArr {a} (n , f) i = if i <ᵇ n then f i else dflt a

⟦_⟧ₑ : {a : ETy} {Γ : ctxt} → EOp Γ a → Environment Γ → fromETy a
⟦ prim x ⟧ₑ env = x
⟦ idx xs i ⟧ₑ env = readArr (lookup ATy' env xs) (⟦ i ⟧ₑ env)

⟦_⟧ₒ : {Γ : ctxt} {τ : ATy} → Op Γ τ → Environment Γ → fromATy τ
⟦ Map f ⟧ₒ env = λ ((n , xs) , tt) → (n , ⟦ f ⟧ₑ env ∘ xs) , tt
⟦ Generate n f ⟧ₒ env = λ tt → (⟦ n ⟧ₑ env , ⟦ f ⟧ₑ env) , tt
⟦ Gather ⟧ₒ env = λ ((m , is) , (xs , tt)) → (m , readArr xs ∘ is) , tt

⟦_⟧ₗ : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Environment Γ → fromATy'L τ
⟦ var x ⟧ₗ env = lookup ATy' env x , tt
⟦ alet bnd scp ⟧ₗ env = ⟦ scp ⟧ₗ (toEnv (⟦ bnd ⟧ₗ env) ◅◅◅ env)
⟦ op {τ} o ixs ⟧ₗ env = afun {τ} (⟦ o ⟧ₒ env) (idxAll env ixs)

-- fusion interpreters: left in, right in, total out
⟦_⟧li : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → fromATy'L ti → fromATy'L li
⟦ Base ⟧li _ = tt
⟦ Vertical _ f ⟧li Γ = ⟦ f ⟧li Γ
⟦ Diagonal _ f ⟧li Γ = ⟦ f ⟧li Γ
⟦ Horizontal f ⟧li (τ , Γ) = τ , ⟦ f ⟧li Γ
⟦ leftIn f ⟧li (τ , Γ) = τ , ⟦ f ⟧li Γ
⟦ rightIn f ⟧li (τ , Γ) = ⟦ f ⟧li Γ
⟦ leftOut f ⟧li Γ = ⟦ f ⟧li Γ
⟦ rightOut f ⟧li Γ = ⟦ f ⟧li Γ
⟦_⟧ri : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → fromATy'L ti → fromATy'L lo → fromATy'L ri
⟦ Base ⟧ri _ _ = tt
⟦ Vertical _ f ⟧ri ti (τ , lo) = τ , ⟦ f ⟧ri ti lo
⟦ Diagonal _ f ⟧ri ti (τ , lo) = τ , ⟦ f ⟧ri ti lo
⟦ Horizontal f ⟧ri (τ , ti) lo = τ , ⟦ f ⟧ri ti lo
⟦ leftIn f ⟧ri (τ , ti) lo = ⟦ f ⟧ri ti lo
⟦ rightIn f ⟧ri (τ , ti) lo = τ , ⟦ f ⟧ri ti lo
⟦ leftOut f ⟧ri ti (τ , lo) = ⟦ f ⟧ri ti lo
⟦ rightOut f ⟧ri ti lo = ⟦ f ⟧ri ti lo
⟦_⟧to : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → fromATy'L lo → fromATy'L ro → fromATy'L to
⟦ Base ⟧to _ _ = tt
⟦ Vertical _ f ⟧to (τ , lo) ro = ⟦ f ⟧to lo ro
⟦ Diagonal _ f ⟧to (τ , lo) ro = τ , ⟦ f ⟧to lo ro
⟦ Horizontal f ⟧to lo ro = ⟦ f ⟧to lo ro
⟦ leftIn f ⟧to lo ro = ⟦ f ⟧to lo ro
⟦ rightIn f ⟧to lo ro = ⟦ f ⟧to lo ro
⟦ leftOut f ⟧to (τ , lo) ro = τ , ⟦ f ⟧to lo ro
⟦ rightOut f ⟧to lo (τ , ro) = τ , ⟦ f ⟧to lo ro

⟦_⟧ₓ :  {Γ : ctxt} {τ : ATy} → Cluster Γ τ → Environment Γ → fromATy τ
⟦ sop o ⟧ₓ env = ⟦ o ⟧ₒ env
⟦ fuse p x l r ⟧ₓ env = λ ti →
  let lo = ⟦ l ⟧ₓ env (⟦ x ⟧li ti)
      ro = ⟦ r ⟧ₓ env (permute' p (⟦ x ⟧ri ti lo))
  in ⟦ x ⟧to lo ro

⟦_⟧ₖ : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Environment Γ → fromATy'L τ
⟦ var x ⟧ₖ env = lookup ATy' env x , tt
⟦ alet bnd scp ⟧ₖ env = ⟦ scp ⟧ₖ (toEnv (⟦ bnd ⟧ₖ env) ◅◅◅ env)
⟦ unit ⟧ₖ _ = tt
⟦ select ixs ⟧ₖ env = idxAll env ixs
⟦ cluster {_} {τ} c ixs ⟧ₖ env = afun {τ} (⟦ c ⟧ₓ env) (idxAll env ixs)

-- imperative interpreter
updateEnv : {Γ : ctxt} {σ : ATy'} → Environment Γ → σ ∈ Γ → fromATy' σ → Environment Γ
updateEnv (↦ _ ◅ rs) (done refl ◅ ε) v = ↦ v ◅ rs
updateEnv (↦ r ◅ rs) (step _ ◅ ps) v = ↦ r ◅ updateEnv rs ps v

lookupLocal : {Σ : Scope} {a : ETy} → Local Σ a → Locals Σ → fromETy a
lookupLocal here (_ ,ᵥ v) = v
lookupLocal (there x) (ls ,ᵥ _) = lookupLocal x ls

⟦_⟧ᵢₑ : {Γ : ctxt} {Σ : Scope} {a : ETy} → IExp Γ Σ a → Environment Γ → Locals Σ → fromETy a
⟦ iprim x ⟧ᵢₑ env ls = x
⟦ ivar x ⟧ᵢₑ env ls = lookupLocal x ls
⟦ read a i ⟧ᵢₑ env ls = readArr (lookup ATy' env a) (⟦ i ⟧ᵢₑ env ls)
⟦ len a ⟧ᵢₑ env ls = proj₁ (lookup ATy' env a)
⟦ iapp f x ⟧ᵢₑ env ls = ⟦ f ⟧ᵢₑ env ls (⟦ x ⟧ᵢₑ env ls)

⟦_⟧ᵢ : {Γ Δ : ctxt} {Σ : Scope} → I Γ Δ Σ → Environment Γ → Locals Σ → Environment Δ
⟦ skip ⟧ᵢ env ls = env
⟦ s ⨾ t ⟧ᵢ env ls = ⟦ t ⟧ᵢ (⟦ s ⟧ᵢ env ls) ls
⟦ alloc l v ⟧ᵢ env ls = ↦ (⟦ l ⟧ᵢₑ env ls , λ _ → ⟦ v ⟧ᵢₑ env ls) ◅ env
⟦ write a i v ⟧ᵢ env ls =
  updateEnv env a
    (proj₁ (lookup ATy' env a)
    , λ j → if j ≡ᵇ ⟦ i ⟧ᵢₑ env ls then ⟦ v ⟧ᵢₑ env ls else proj₂ (lookup ATy' env a) j)
⟦ for b s ⟧ᵢ env ls = loop 0 (⟦ b ⟧ᵢₑ env ls) (λ i e → ⟦ s ⟧ᵢ e (ls ,ᵥ i)) env
⟦ bind e s ⟧ᵢ env ls = ⟦ s ⟧ᵢ env (ls ,ᵥ ⟦ e ⟧ᵢₑ env ls)

-- Runs an instruction from the empty scope and reads out the result arrays.
codegenOutput : {Γ : ctxt} {τ : List ATy'} →
  Σ ctxt (λ Δ → I Γ Δ ∅ × AllIn Δ τ) → Environment Γ → fromATy'L τ
codegenOutput (Δ , i , ai) env = idxAll (⟦ i ⟧ᵢ env ∅ᵥ) ai
