module Fusion.Interpreters where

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
open import Fusion.Language

permute : {xs ys : List ATy'} →
          Permutation xs ys →
          fromATy'L xs →
          fromATy'L ys
permute perm-empty tt = tt
permute (perm-keep p) (x , xs) = x , permute p xs
permute perm-swap (x , (y , xs)) = y , (x , xs)
permute (perm-trans p q) xs = permute q (permute p xs)

permute' : {xs ys : List ATy'} →
          Permutation xs ys →
          fromATy'L ys →
          fromATy'L xs
permute' perm-empty tt = tt
permute' (perm-keep p) (x , xs) = x , permute' p xs
permute' perm-swap (x , (y , xs)) = y , (x , xs)
permute' (perm-trans p q) xs = permute' p (permute' q xs)

⟦_⟧ₑ : {a : ETy} {Γ : ctxt} → EOp Γ a → Environment Γ → fromETy a
⟦ prim x ⟧ₑ env = x
⟦ idx xs i ⟧ₑ env = lookup ATy' env xs (⟦ i ⟧ₑ env)

⟦_⟧ₒ : {Γ : ctxt} {τ : ATy} → Op Γ τ → Environment Γ → fromATy τ
⟦ Map f ⟧ₒ env = λ (xs , tt) → ⟦ f ⟧ₑ env  ∘ xs , tt
⟦ Generate n f ⟧ₒ env = λ tt → ⟦ f ⟧ₑ env , tt

⟦_⟧ₗ : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Environment Γ → fromATy'L τ
⟦ var x ⟧ₗ env = lookup ATy' env x , tt
⟦ alet bnd scp ⟧ₗ env = ⟦ scp ⟧ₗ (toEnv (⟦ bnd ⟧ₗ env) ◃◃◃ env)
⟦ op {τ} o ixs ⟧ₗ env = afun {τ} (⟦ o ⟧ₒ env) (idxAll env ixs)

-- fusion interpreters: left in, right in, total out
⟦_⟧li : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → fromATy'L ti → fromATy'L li
⟦ Base ⟧li _ = tt
⟦ Vertical f ⟧li Γ = ⟦ f ⟧li Γ
⟦ Diagonal f ⟧li Γ = ⟦ f ⟧li Γ
⟦ Horizontal f ⟧li (τ , Γ) = τ , ⟦ f ⟧li Γ
⟦ leftIn f ⟧li (τ , Γ) = τ , ⟦ f ⟧li Γ
⟦ rightIn f ⟧li (τ , Γ) = ⟦ f ⟧li Γ
⟦ leftOut f ⟧li Γ = ⟦ f ⟧li Γ
⟦ rightOut f ⟧li Γ = ⟦ f ⟧li Γ
⟦_⟧ri : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → fromATy'L ti → fromATy'L lo → fromATy'L ri
⟦ Base ⟧ri _ _ = tt
⟦ Vertical f ⟧ri ti (τ , lo) = τ , ⟦ f ⟧ri ti lo
⟦ Diagonal f ⟧ri ti (τ , lo) = τ , ⟦ f ⟧ri ti lo
⟦ Horizontal f ⟧ri (τ , ti) lo = τ , ⟦ f ⟧ri ti lo
⟦ leftIn f ⟧ri (τ , ti) lo = ⟦ f ⟧ri ti lo
⟦ rightIn f ⟧ri (τ , ti) lo = τ , ⟦ f ⟧ri ti lo
⟦ leftOut f ⟧ri ti (τ , lo) = ⟦ f ⟧ri ti lo
⟦ rightOut f ⟧ri ti lo = ⟦ f ⟧ri ti lo
⟦_⟧to : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → fromATy'L lo → fromATy'L ro → fromATy'L to
⟦ Base ⟧to _ _ = tt
⟦ Vertical f ⟧to (τ , lo) ro = ⟦ f ⟧to lo ro
⟦ Diagonal f ⟧to (τ , lo) ro = τ , ⟦ f ⟧to lo ro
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
⟦ alet bnd scp ⟧ₖ env = ⟦ scp ⟧ₖ (toEnv (⟦ bnd ⟧ₖ env) ◃◃◃ env)
⟦ unit ⟧ₖ _ = tt
⟦ select ixs ⟧ₖ env = idxAll env ixs
⟦ cluster {_} {τ} c ixs ⟧ₖ env = afun {τ} (⟦ c ⟧ₓ env) (idxAll env ixs)
