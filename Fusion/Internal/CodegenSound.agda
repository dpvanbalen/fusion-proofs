module Fusion.Internal.CodegenSound where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (true; false)
open import Data.Maybe using (just; nothing)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; suc; zero; _<ᵇ_; _+_; _<_; _≤_; _≡ᵇ_)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.Decoration using (_◅◅◅_; ↦)
open import Data.Star.Environment using (lookup)
open import Data.Star.List using (List)
open import Data.Nat.Properties using (+-suc; +-identityʳ; n<1+n; n≤1+n; <-≤-trans; <⇒≢; ≤-trans; ≤-reflexive; m≤m+n)
open import Data.Star.Pointer using (done; step; this)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Internal.CodeGeneration

-- Arrays are equal within their range: every read is guarded, so elements outside
-- the length are unobservable (K computes some there, I only has the default).
EqA : (x : ATy') → fromATy' x → fromATy' x → Set
EqA (arr a) (n , f) (m , g) = n ≡ m × ((i : ℕ) → (i <ᵇ n) ≡ true → f i ≡ g i)

EqL : (τs : List ATy') → fromATy'L τs → fromATy'L τs → Set
EqL ε tt tt = ⊤
EqL (x ◅ xs) (a , as) (b , bs) = EqA x a b × EqL xs as bs

-- the environment of an I program in context Δ represents the K environment in Γ
EnvRel : {Γ Δ : ctxt} → Wk Γ Δ → Environment Γ → Environment Δ → Set
EnvRel {Γ} w e1 e2 = {x : ATy'} (p : x ∈ Γ) → EqA x (lookup ATy' e1 p) (lookup ATy' e2 (w p))

-- all the arrays of a cluster's output have the same length n (codegen loops once)
AllLen : ℕ → (τs : List ATy') → fromATy'L τs → Set
AllLen n ε tt = ⊤
AllLen n (arr a ◅ xs) ((m , _) , vs) = m ≡ n × AllLen n xs vs

Uniform : (τs : List ATy') → fromATy'L τs → Set
Uniform τs vs = Σ ℕ (λ n → AllLen n τs vs)

eqAAll : {Γ Δ : ctxt} {τs : List ATy'} {w : Wk Γ Δ} {e1 : Environment Γ} {e2 : Environment Δ} →
  EnvRel w e1 e2 → (ixs : AllIn Γ τs) → EqL τs (idxAll e1 ixs) (idxAll e2 (mapAllIn w ixs))
eqAAll rel all[] = tt
eqAAll rel (all∷ p ps) = rel p , eqAAll rel ps

eqARefl : (x : ATy') (a : fromATy' x) → EqA x a a
eqARefl (arr e) (n , f) = refl , λ _ _ → refl

eqATrans : (x : ATy') {a b c : fromATy' x} → EqA x a b → EqA x b c → EqA x a c
eqATrans (arr e) {n , f} {m , g} {k , h} (n≡m , fg) (m≡k , gh) =
  trans n≡m m≡k , λ i lt → trans (fg i lt) (gh i (subst (λ z → (i <ᵇ z) ≡ true) n≡m lt))

envRefl : {Γ : ctxt} (e : Environment Γ) → EnvRel (λ p → p) e e
envRefl e p = eqARefl _ _

-- binding the values of a K let-binding: they are related to the outputs the I code leaves
splitRel : {Γ Δ : ctxt} {σ : List ATy'} (vals : fromATy'L σ) (outs : AllIn Δ σ) (w : Wk Γ Δ)
  {e1 : Environment Γ} {e2 : Environment Δ} →
  EqL σ vals (idxAll e2 outs) → EnvRel w e1 e2 → EnvRel (splitWk outs w) (toEnv vals ◅◅◅ e1) e2
splitRel tt all[] w eqs rel p = rel p
splitRel (v , vs) (all∷ q qs) w eqs rel (done refl ◅ ε) = proj₁ eqs
splitRel (v , vs) (all∷ q qs) w eqs rel (step _ ◅ ps) = splitRel vs qs w (proj₂ eqs) rel ps

-- reading the related array within its range gives the original element
readArrIn : {a : ETy} (A B : ℕ × (ℕ → fromETy a)) → EqA (arr a) A B →
  (i : ℕ) → (i <ᵇ proj₁ A) ≡ true → readArr B i ≡ proj₂ A i
readArrIn (n , f) (.n , g) (refl , fg) i lt =
  trans (cong (λ b → if b then g i else dflt _) lt) (sym (fg i lt))

-- renamings of local variables agree with the runtime values of the locals
Compat : {Σ Σ' : Scope} → Ren Σ Σ' → Locals Σ → Locals Σ' → Set
Compat {Σ} ρ ls ls' = {a : ETy} (l : Local Σ a) → lookupLocal (ρ l) ls' ≡ lookupLocal l ls

-- a memoized read is valid: the value local holds the array element at the index local
RepMemo : {Σ : Scope} {a : ETy} → (ℕ × (ℕ → fromETy a)) → Locals Σ → Memo Σ a → Set
RepMemo A ls none = ⊤
RepMemo A ls (known i v m) =
  (((lookupLocal i ls) <ᵇ proj₁ A) ≡ true → lookupLocal v ls ≡ proj₂ A (lookupLocal i ls))
  × RepMemo A ls m

-- the symbolic array s (in local scope Σ, whose runtime values are ls) represents the K
-- array A: for every I environment related to e1 through a weakening, its length,
-- its elements at the loop index (Elem, whose runtime value is iv) and at any index
-- (Inl) evaluate to those of A. Elements are only claimed within the range.
RepArr : {Γ : ctxt} {Σ : Scope} {a : ETy} → Environment Γ → ℕ → (ℕ × (ℕ → fromETy a)) →
  Sym Γ Σ (arr a) → Locals Σ → Set
RepArr {Γ} {Σ} {a} e1 iv A (len' , elem , inl , memo) ls =
  ({Δ : ctxt} (w : Wk Γ Δ) (e2 : Environment Δ) → EnvRel w e1 e2 →
    ⟦ len' w ⟧ᵢₑ e2 ∅ᵥ ≡ proj₁ A)
  × ({Σ' : Scope} {Δ : ctxt} (w : Wk Γ Δ) (e2 : Environment Δ) → EnvRel w e1 e2 →
      (ie : IExp Δ Σ' int) (ls' : Locals Σ') →
      (⟦ ie ⟧ᵢₑ e2 ls' <ᵇ proj₁ A) ≡ true →
      ⟦ inl w ie ⟧ᵢₑ e2 ls' ≡ proj₂ A (⟦ ie ⟧ᵢₑ e2 ls'))
  × ({Σ' : Scope} (ρ : Ren Σ Σ') (ls' : Locals Σ') → Compat ρ ls ls' →
      {Δ : ctxt} (w : Wk Γ Δ) (e2 : Environment Δ) → EnvRel w e1 e2 →
      (j : Local Σ' int) → lookupLocal j ls' ≡ iv → (iv <ᵇ proj₁ A) ≡ true →
      ⟦ elem ρ w j ⟧ᵢₑ e2 ls' ≡ proj₂ A iv)
  × RepMemo A ls memo

RepL : {Γ : ctxt} {Σ : Scope} (τs : List ATy') → Environment Γ → ℕ → fromATy'L τs →
  SymL τs Γ Σ → Locals Σ → Set
RepL ε e1 iv tt tt ls = ⊤
RepL (arr a ◅ xs) e1 iv (A , As) (s , ss) ls = RepArr e1 iv A s ls × RepL xs e1 iv As ss ls

-- an array of the environment, read through symPtr, represents itself
repSymPtr : {Γ : ctxt} {Σ : Scope} {a : ETy} (e1 : Environment Γ) (iv : ℕ) (p : arr a ∈ Γ) (ls : Locals Σ) →
  RepArr e1 iv (lookup ATy' e1 p) (symPtr p) ls
repSymPtr e1 iv p ls =
  (λ w e2 rel → sym (proj₁ (rel p)))
  , (λ w e2 rel ie ls' inr → readArrIn _ _ (rel p) _ inr)
  , (λ ρ ls' compat w e2 rel j jv inr →
       trans (cong (readArr (lookup ATy' e2 (w p))) jv) (readArrIn _ _ (rel p) iv inr))
  , tt

repSymAllIn : {Γ : ctxt} {Σ : Scope} {τs : List ATy'} (e1 : Environment Γ) (iv : ℕ) (ixs : AllIn Γ τs) (ls : Locals Σ) →
  RepL τs e1 iv (idxAll e1 ixs) (symAllIn ixs) ls
repSymAllIn e1 iv all[] ls = tt
repSymAllIn e1 iv (all∷ {x = arr a} p ps) ls = repSymPtr e1 iv p ls , repSymAllIn e1 iv ps ls

compatId : {Σ : Scope} {ls : Locals Σ} → Compat idRen ls ls
compatId l = refl

compatComp : {Σ Σ' Σ'' : Scope} {ls : Locals Σ} {ls' : Locals Σ'} {ls'' : Locals Σ''}
  {ρ : Ren Σ Σ'} {ρ2 : Ren Σ' Σ''} → Compat ρ ls ls' → Compat ρ2 ls' ls'' →
  Compat (renComp ρ2 ρ) ls ls''
compatComp c1 c2 l = trans (c2 _) (c1 l)

repMemoRen : {Σ Σ' : Scope} {a : ETy} {A : ℕ × (ℕ → fromETy a)} {ls : Locals Σ} {ls' : Locals Σ'}
  {ρ : Ren Σ Σ'} (m : Memo Σ a) → RepMemo A ls m → Compat ρ ls ls' → RepMemo A ls' (renMemo ρ m)
repMemoRen none _ _ = tt
repMemoRen {A = A} {ρ = ρ} (known i v m) (h , rest) c =
  (λ lt → trans (c v)
            (trans (h (subst (λ z → (z <ᵇ proj₁ A) ≡ true) (c i) lt))
              (cong (proj₂ A) (sym (c i)))))
  , repMemoRen m rest c

repArrRen : {Γ : ctxt} {Σ Σ' : Scope} {a : ETy} {e1 : Environment Γ} {iv : ℕ} {A : ℕ × (ℕ → fromETy a)}
  {ls : Locals Σ} {ls' : Locals Σ'} {ρ : Ren Σ Σ'} (s : Sym Γ Σ (arr a)) →
  RepArr e1 iv A s ls → Compat ρ ls ls' → RepArr e1 iv A (renSym ρ s) ls'
repArrRen {ρ = ρ} (len' , elem , inl , memo) (hl , hi , he , hm) c =
  hl , hi
  , (λ ρ2 ls'' c2 w e2 rel j jv lt →
       he (renComp ρ2 ρ) ls'' (compatComp {ρ = ρ} {ρ2 = ρ2} c c2) w e2 rel j jv lt)
  , repMemoRen memo hm c

repLRen : {Γ : ctxt} {Σ Σ' : Scope} {τs : List ATy'} {e1 : Environment Γ} {iv : ℕ} {As : fromATy'L τs}
  {ls : Locals Σ} {ls' : Locals Σ'} {ρ : Ren Σ Σ'} (ss : SymL τs Γ Σ) →
  RepL τs e1 iv As ss ls → Compat ρ ls ls' → RepL τs e1 iv As (renSL ρ ss) ls'
repLRen {τs = ε} tt tt c = tt
repLRen {τs = arr a ◅ xs} {As = A , As} (s , ss) (h , hs) c = repArrRen s h c , repLRen ss hs c

repLi : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ}
  (x : Fusion li lo ri ro ti to) (vt : fromATy'L ti) (ss : SymL ti Γ Σ) →
  RepL ti e1 iv vt ss ls → RepL li e1 iv (⟦ x ⟧li vt) (symLi x ss) ls
repLi Base vt ss h = tt
repLi (Vertical _ f) vt ss h = repLi f vt ss h
repLi (Diagonal _ f) vt ss h = repLi f vt ss h
repLi (Horizontal {x = arr a} f) (A , vt) (s , ss) (h , hs) = h , repLi f vt ss hs
repLi (leftIn {x = arr a} f) (A , vt) (s , ss) (h , hs) = h , repLi f vt ss hs
repLi (rightIn {x = arr a} f) (A , vt) (s , ss) (h , hs) = repLi f vt ss hs
repLi (leftOut f) vt ss h = repLi f vt ss h
repLi (rightOut f) vt ss h = repLi f vt ss h

repRi : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ}
  (x : Fusion li lo ri ro ti to) (vt : fromATy'L ti) (tis : SymL ti Γ Σ)
  (vl : fromATy'L lo) (los : SymL lo Γ Σ) →
  RepL ti e1 iv vt tis ls → RepL lo e1 iv vl los ls →
  RepL ri e1 iv (⟦ x ⟧ri vt vl) (symRi x tis los) ls
repRi Base vt tis vl los ht hl = tt
repRi (Vertical {x = arr a} _ f) vt tis (A , vl) (s , los) ht (h , hl) = h , repRi f vt tis vl los ht hl
repRi (Diagonal {x = arr a} _ f) vt tis (A , vl) (s , los) ht (h , hl) = h , repRi f vt tis vl los ht hl
repRi (Horizontal {x = arr a} f) (A , vt) (s , tis) vl los (h , ht) hl = h , repRi f vt tis vl los ht hl
repRi (leftIn {x = arr a} f) (A , vt) (s , tis) vl los (h , ht) hl = repRi f vt tis vl los ht hl
repRi (rightIn {x = arr a} f) (A , vt) (s , tis) vl los (h , ht) hl = h , repRi f vt tis vl los ht hl
repRi (leftOut {x = arr a} f) vt tis (A , vl) (s , los) ht (h , hl) = repRi f vt tis vl los ht hl
repRi (rightOut f) vt tis vl los ht hl = repRi f vt tis vl los ht hl

repTo : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ}
  (x : Fusion li lo ri ro ti to) (vl : fromATy'L lo) (los : SymL lo Γ Σ)
  (vr : fromATy'L ro) (ros : SymL ro Γ Σ) →
  RepL lo e1 iv vl los ls → RepL ro e1 iv vr ros ls →
  RepL to e1 iv (⟦ x ⟧to vl vr) (symTo x los ros) ls
repTo Base vl los vr ros hl hr = tt
repTo (Vertical {x = arr a} _ f) (A , vl) (s , los) vr ros (h , hl) hr = repTo f vl los vr ros hl hr
repTo (Diagonal {x = arr a} _ f) (A , vl) (s , los) vr ros (h , hl) hr = h , repTo f vl los vr ros hl hr
repTo (Horizontal f) vl los vr ros hl hr = repTo f vl los vr ros hl hr
repTo (leftIn f) vl los vr ros hl hr = repTo f vl los vr ros hl hr
repTo (rightIn f) vl los vr ros hl hr = repTo f vl los vr ros hl hr
repTo (leftOut {x = arr a} f) (A , vl) (s , los) vr ros (h , hl) hr = h , repTo f vl los vr ros hl hr
repTo (rightOut {x = arr a} f) vl los (A , vr) (s , ros) hl (h , hr) = h , repTo f vl los vr ros hl hr

repPermute : {xs ys : List ATy'} {Γ : ctxt} {Σ : Scope} {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ}
  (p : Permutation xs ys) (vs : fromATy'L ys) (ss : SymL ys Γ Σ) →
  RepL ys e1 iv vs ss ls → RepL xs e1 iv (permute' p vs) (symPermute p ss) ls
repPermute perm-empty tt tt h = tt
repPermute (perm-keep {x = arr a} p) (A , vs) (s , ss) (h , hs) = h , repPermute p vs ss hs
repPermute (perm-swap {x = arr a} {y = arr b}) (B , (A , vs)) (sb , (sa , ss)) (hb , (ha , hs)) = ha , hb , hs
repPermute (perm-trans p q) vs ss h = repPermute p _ _ (repPermute q vs ss h)

repUnpermute : {xs ys : List ATy'} {Γ : ctxt} {Σ : Scope} {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ}
  (p : Permutation xs ys) (vs : fromATy'L ys) (ss : SymL xs Γ Σ) →
  RepL xs e1 iv (permute' p vs) ss ls → RepL ys e1 iv vs (symUnpermute p ss) ls
repUnpermute perm-empty tt tt h = tt
repUnpermute (perm-keep {x = arr a} p) (A , vs) (s , ss) (h , hs) = h , repUnpermute p vs ss hs
repUnpermute (perm-swap {x = arr a} {y = arr b}) (B , (A , vs)) (sa , (sb , ss)) (ha , (hb , hs)) = hb , ha , hs
repUnpermute (perm-trans p q) vs ss h = repUnpermute q vs _ (repUnpermute p _ ss h)

repMergeLi : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ}
  (x : Fusion li lo ri ro ti to) (vt : fromATy'L ti) (tis : SymL ti Γ Σ) (lis : SymL li Γ Σ) →
  RepL ti e1 iv vt tis ls → RepL li e1 iv (⟦ x ⟧li vt) lis ls →
  RepL ti e1 iv vt (mergeLi x lis tis) ls
repMergeLi Base vt tis lis ht hl = tt
repMergeLi (Vertical _ f) vt tis lis ht hl = repMergeLi f vt tis lis ht hl
repMergeLi (Diagonal _ f) vt tis lis ht hl = repMergeLi f vt tis lis ht hl
repMergeLi (Horizontal {x = arr a} f) (A , vt) (s , tis) (l , lis) (h , ht) (hl , hls) = hl , repMergeLi f vt tis lis ht hls
repMergeLi (leftIn {x = arr a} f) (A , vt) (s , tis) (l , lis) (h , ht) (hl , hls) = hl , repMergeLi f vt tis lis ht hls
repMergeLi (rightIn {x = arr a} f) (A , vt) (s , tis) lis (h , ht) hl = h , repMergeLi f vt tis lis ht hl
repMergeLi (leftOut f) vt tis lis ht hl = repMergeLi f vt tis lis ht hl
repMergeLi (rightOut f) vt tis lis ht hl = repMergeLi f vt tis lis ht hl

repMergeRi : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ}
  (x : Fusion li lo ri ro ti to) (vt : fromATy'L ti) (tis : SymL ti Γ Σ)
  (vl : fromATy'L lo) (ris : SymL ri Γ Σ) →
  RepL ti e1 iv vt tis ls → RepL ri e1 iv (⟦ x ⟧ri vt vl) ris ls →
  RepL ti e1 iv vt (mergeRi x ris tis) ls
repMergeRi Base vt tis vl ris ht hr = tt
repMergeRi (Vertical {x = arr a} _ f) vt tis (A , vl) (r , ris) ht (hr , hrs) = repMergeRi f vt tis vl ris ht hrs
repMergeRi (Diagonal {x = arr a} _ f) vt tis (A , vl) (r , ris) ht (hr , hrs) = repMergeRi f vt tis vl ris ht hrs
repMergeRi (Horizontal {x = arr a} f) (A , vt) (s , tis) vl (r , ris) (h , ht) (hr , hrs) = hr , repMergeRi f vt tis vl ris ht hrs
repMergeRi (leftIn {x = arr a} f) (A , vt) (s , tis) vl ris (h , ht) hr = h , repMergeRi f vt tis vl ris ht hr
repMergeRi (rightIn {x = arr a} f) (A , vt) (s , tis) vl (r , ris) (h , ht) (hr , hrs) = hr , repMergeRi f vt tis vl ris ht hrs
repMergeRi (leftOut {x = arr a} f) vt tis (A , vl) ris ht hr = repMergeRi f vt tis vl ris ht hr
repMergeRi (rightOut f) vt tis vl ris ht hr = repMergeRi f vt tis vl ris ht hr

-- guarded reads of related arrays agree everywhere, so element expressions translate soundly
readArrEq : {a : ETy} (A B : ℕ × (ℕ → fromETy a)) → EqA (arr a) A B →
  (i : ℕ) → readArr A i ≡ readArr B i
readArrEq {a} (n , f) (.n , g) (refl , fg) i with i <ᵇ n in eq
... | true = fg i eq
... | false = refl

trESound : {Γ Δ : ctxt} {Σ : Scope} {a : ETy} (w : Wk Γ Δ) (e1 : Environment Γ) (e2 : Environment Δ) →
  EnvRel w e1 e2 → (f : EOp Γ a) (ls : Locals Σ) → ⟦ trE w f ⟧ᵢₑ e2 ls ≡ ⟦ f ⟧ₑ e1
trESound w e1 e2 rel (prim x) ls = refl
trESound w e1 e2 rel (idx p i) ls =
  trans (cong (readArr (lookup ATy' e2 (w p))) (trESound w e1 e2 rel i ls))
        (sym (readArrEq _ _ (rel p) (⟦ i ⟧ₑ e1)))

compatThere : {Σ : Scope} (ls : Locals Σ) {a : ETy} (v : fromETy a) → Compat thereRen ls (ls ,ᵥ v)
compatThere ls v l = refl

-- wp-style rule for bindIn: if the continuation establishes P for every valid result
-- (renaming, loop index, inputs), then so does the bindIn code
bindInWP : {Γ Δ : ctxt} {Σ : Scope} {τs : List ATy'}
  (w : Wk Γ Δ) (j : Local Σ int) (dm : Dm τs) (ss : SymL τs Γ Σ)
  (k : {Σ' : Scope} → Ren Σ Σ' → Local Σ' int → SymL τs Γ Σ' → I Δ Δ Σ')
  (e1 : Environment Γ) (e2 : Environment Δ) → EnvRel w e1 e2 →
  (ls : Locals Σ) (iv : ℕ) → lookupLocal j ls ≡ iv →
  (vs : fromATy'L τs) → RepL τs e1 iv vs ss ls →
  (P : Environment Δ → Set) →
  ({Σ' : Scope} (ρ : Ren Σ Σ') (j' : Local Σ' int) (ss' : SymL τs Γ Σ') (ls' : Locals Σ') →
     Compat ρ ls ls' → lookupLocal j' ls' ≡ iv → RepL τs e1 iv vs ss' ls' →
     P (⟦ k ρ j' ss' ⟧ᵢ e2 ls')) →
  P (⟦ bindIn w j dm ss k ⟧ᵢ e2 ls)
bindInWP {τs = ε} w j tt tt k e1 e2 rel ls iv jv tt tt P hyp = hyp idRen j tt ls compatId jv tt
bindInWP {τs = arr a ◅ xs} w j (true , ds) ((n , e , i , m) , ss) k e1 e2 rel ls iv jv
  (A , vs) ((hl , hi , he , hm) , hs) P hyp =
  bindInWP w (there j) ds (renSL thereRen ss) _ e1 e2 rel (ls ,ᵥ ⟦ e idRen w j ⟧ᵢₑ e2 ls) iv jv vs
    (repLRen {ρ = thereRen} ss hs (compatThere ls (⟦ e idRen w j ⟧ᵢₑ e2 ls))) P
    (λ ρ j' ss' ls' c jv' R' →
      hyp (renComp ρ thereRen) j'
        ((n , (λ ρ2 _ _ → ivar (ρ2 (ρ here))) , i , renMemo (renComp ρ thereRen) m) , ss') ls'
        (compatComp {ρ = thereRen} {ρ2 = ρ}
           (compatThere ls (⟦ e idRen w j ⟧ᵢₑ e2 ls)) c) jv'
        ((hl , hi
          , (λ ρ2 ls'' c2 w' e2' rel' j2 jv2 lt →
               trans (c2 (ρ here))
                 (trans (c here) (he idRen ls compatId w e2 rel j jv lt)))
          , repMemoRen {ρ = renComp ρ thereRen} m hm
              (compatComp {ρ = thereRen} {ρ2 = ρ}
                 (compatThere ls (⟦ e idRen w j ⟧ᵢₑ e2 ls)) c))
         , R'))
bindInWP {τs = arr a ◅ xs} w j (false , ds) (s , ss) k e1 e2 rel ls iv jv (A , vs) (hA , hs) P hyp =
  bindInWP w j ds ss _ e1 e2 rel ls iv jv vs hs P
    (λ ρ j' ss' ls' c jv' R' → hyp ρ j' (renSym ρ s , ss') ls' c jv' (repArrRen s hA c , R'))

readArrSelf : {a : ETy} (n : ℕ) (f : ℕ → fromETy a) (i : ℕ) → (i <ᵇ n) ≡ true → readArr (n , f) i ≡ f i
readArrSelf n f i lt = cong (λ b → if b then f i else dflt _) lt

sameLocalSound : {Σ : Scope} {ls : Locals Σ} (x y : Local Σ int) →
  sameLocal x y ≡ true → lookupLocal x ls ≡ lookupLocal y ls
sameLocalSound here here eq = refl
sameLocalSound {ls = ls ,ᵥ _} (there x) (there y) eq = sameLocalSound x y eq
sameLocalSound here (there y) ()
sameLocalSound (there x) here ()

memoLookupSound : {Σ : Scope} {a : ETy} {A : ℕ × (ℕ → fromETy a)} {ls : Locals Σ}
  (l : Local Σ int) (m : Memo Σ a) (v : Local Σ a) →
  lookupMemo l m ≡ just v → RepMemo A ls m →
  (lookupLocal l ls <ᵇ proj₁ A) ≡ true → lookupLocal v ls ≡ proj₂ A (lookupLocal l ls)
memoLookupSound l none v () hm lt
memoLookupSound {A = A} {ls = ls} l (known i v0 m) v lk (h , rest) lt with sameLocal l i in eq | lk
... | true | refl =
  trans (h (subst (λ z → (z <ᵇ proj₁ A) ≡ true) (sameLocalSound l i eq) lt))
        (cong (proj₂ A) (sym (sameLocalSound l i eq)))
... | false | lk' = memoLookupSound l m v lk' rest lt

-- wp-style rule for withIdx: the index is held by a local whose value is the index expression
withIdxWP : {Δ : ctxt} {Σ : Scope} (E : IExp Δ Σ int)
  (k : {Σ' : Scope} → Ren Σ Σ' → Local Σ' int → I Δ Δ Σ') (e2 : Environment Δ) (ls : Locals Σ)
  (P : Environment Δ → Set) →
  ({Σ' : Scope} (ρ : Ren Σ Σ') (l : Local Σ' int) (ls' : Locals Σ') →
     Compat ρ ls ls' → lookupLocal l ls' ≡ ⟦ E ⟧ᵢₑ e2 ls → P (⟦ k ρ l ⟧ᵢ e2 ls')) →
  P (⟦ withIdx E k ⟧ᵢ e2 ls)
withIdxWP (ivar l0) k e2 ls P hyp = hyp idRen l0 ls compatId refl
withIdxWP (iprim x) k e2 ls P hyp =
  hyp thereRen here (ls ,ᵥ ⟦ iprim x ⟧ᵢₑ e2 ls) (compatThere ls (⟦ iprim x ⟧ᵢₑ e2 ls)) refl
withIdxWP (read a i) k e2 ls P hyp =
  hyp thereRen here (ls ,ᵥ ⟦ read a i ⟧ᵢₑ e2 ls) (compatThere ls (⟦ read a i ⟧ᵢₑ e2 ls)) refl
withIdxWP (len a) k e2 ls P hyp =
  hyp thereRen here (ls ,ᵥ ⟦ len a ⟧ᵢₑ e2 ls) (compatThere ls (⟦ len a ⟧ᵢₑ e2 ls)) refl
withIdxWP (iapp f x) k e2 ls P hyp =
  hyp thereRen here (ls ,ᵥ ⟦ iapp f x ⟧ᵢₑ e2 ls) (compatThere ls (⟦ iapp f x ⟧ᵢₑ e2 ls)) refl

-- wp-style rule for gatherRead: the read is either found in the memo or bound
gatherReadWP : {Γ Δ : ctxt} {Σ : Scope} {a : ETy} (w : Wk Γ Δ) (ix : Inl Γ a) (m : Memo Σ a)
  (l : Local Σ int)
  (k : {Σ' : Scope} → Ren Σ Σ' → Local Σ' a → Memo Σ' a → I Δ Δ Σ')
  (e1 : Environment Γ) (e2 : Environment Δ) → EnvRel w e1 e2 →
  (ls : Locals Σ) (A : ℕ × (ℕ → fromETy a)) →
  ({Σ' : Scope} {Δ' : ctxt} (w' : Wk Γ Δ') (e2' : Environment Δ') → EnvRel w' e1 e2' →
     (ie : IExp Δ' Σ' int) (ls' : Locals Σ') → (⟦ ie ⟧ᵢₑ e2' ls' <ᵇ proj₁ A) ≡ true →
     ⟦ ix w' ie ⟧ᵢₑ e2' ls' ≡ proj₂ A (⟦ ie ⟧ᵢₑ e2' ls')) →
  RepMemo A ls m →
  (P : Environment Δ → Set) →
  ({Σ' : Scope} (ρ : Ren Σ Σ') (v : Local Σ' a) (m' : Memo Σ' a) (ls' : Locals Σ') →
     Compat ρ ls ls' →
     ((lookupLocal l ls <ᵇ proj₁ A) ≡ true → lookupLocal v ls' ≡ proj₂ A (lookupLocal l ls)) →
     RepMemo A ls' m' → P (⟦ k ρ v m' ⟧ᵢ e2 ls')) →
  P (⟦ gatherRead w ix m l k ⟧ᵢ e2 ls)
gatherReadWP w ix m l k e1 e2 rel ls A hi hm P hyp with lookupMemo l m in eq
... | just v0 = hyp idRen v0 m ls compatId (memoLookupSound l m v0 eq hm) hm
... | nothing =
  hyp thereRen here _ (ls ,ᵥ ⟦ ix w (ivar l) ⟧ᵢₑ e2 ls) (compatThere ls (⟦ ix w (ivar l) ⟧ᵢₑ e2 ls))
    (λ lt → hi w e2 rel (ivar l) ls lt)
    ((λ lt → hi w e2 rel (ivar l) ls lt)
    , repMemoRen {ls' = ls ,ᵥ ⟦ ix w (ivar l) ⟧ᵢₑ e2 ls} {ρ = thereRen} m hm
        (compatThere ls (⟦ ix w (ivar l) ⟧ᵢₑ e2 ls)))

-- the cluster's operations read their gather sources within range
WFOp : {Γ : ctxt} {τ : ATy} → Op Γ τ → fromATy'L (AIn τ) → Set
WFOp (Map _) _ = ⊤
WFOp (Generate _ _) _ = ⊤
WFOp Gather ((m , is) , ((n , xs) , tt)) = (i : ℕ) → (i <ᵇ m) ≡ true → (is i <ᵇ n) ≡ true

-- the inline source read at a gathered index is the guarded read of the gather's source
gatherInl : {Γ : ctxt} {Σ : Scope} {a : ETy} (si : Sym Γ Σ (arr int)) (ss : Sym Γ Σ (arr a))
  {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ} {m nS : ℕ} {is : ℕ → ℕ} {xs : ℕ → fromETy a} →
  RepArr e1 iv (m , is) si ls → RepArr e1 iv (nS , xs) ss ls →
  ((i : ℕ) → (i <ᵇ m) ≡ true → (is i <ᵇ nS) ≡ true) →
  {Σ' : Scope} {Δ' : ctxt} (w' : Wk Γ Δ') (e2' : Environment Δ') → EnvRel w' e1 e2' →
  (ie : IExp Δ' Σ' int) (ls' : Locals Σ') → (⟦ ie ⟧ᵢₑ e2' ls' <ᵇ m) ≡ true →
  ⟦ proj₁ (proj₂ (proj₂ ss)) w' (proj₁ (proj₂ (proj₂ si)) w' ie) ⟧ᵢₑ e2' ls'
  ≡ readArr (nS , xs) (is (⟦ ie ⟧ᵢₑ e2' ls'))
gatherInl (ni , ei , ii , mi) (ns , es , ix , ms) {nS = nS} {is = is} {xs = xs}
  (hli , hii , hei , hmi) (hls , his , hes , hms) wf w' e2' rel' ie ls' lt =
  let q = ⟦ ie ⟧ᵢₑ e2' ls'
      iiEq = hii w' e2' rel' ie ls' lt
      rng = subst (λ z → (z <ᵇ nS) ≡ true) (sym iiEq) (wf q lt)
  in trans (his w' e2' rel' (ii w' ie) ls' rng)
           (trans (cong xs iiEq) (sym (readArrSelf nS xs (is q) (wf q lt))))

-- wp-style rule for one operation
genOpWP : {Γ Δ : ctxt} {Σ : Scope} {τ : ATy} (o : Op Γ τ) (w : Wk Γ Δ) (j : Local Σ int)
  (ins : SymL (AIn τ) Γ Σ) (dm : Dm (AOut τ)) (k : Kont Γ Δ Σ τ)
  (e1 : Environment Γ) (e2 : Environment Δ) → EnvRel w e1 e2 →
  (ls : Locals Σ) (iv : ℕ) → lookupLocal j ls ≡ iv →
  (vi : fromATy'L (AIn τ)) → RepL (AIn τ) e1 iv vi ins ls → WFOp o vi →
  (P : Environment Δ → Set) →
  ({Σ' : Scope} (ρ : Ren Σ Σ') (j' : Local Σ' int) (ins' : SymL (AIn τ) Γ Σ')
     (outs' : SymL (AOut τ) Γ Σ') (ls' : Locals Σ') →
     Compat ρ ls ls' → lookupLocal j' ls' ≡ iv →
     RepL (AIn τ) e1 iv vi ins' ls' → RepL (AOut τ) e1 iv (⟦ o ⟧ₒ e1 vi) outs' ls' →
     P (⟦ k ρ j' ins' outs' ⟧ᵢ e2 ls')) →
  P (⟦ genOp w j o ins dm k ⟧ᵢ e2 ls)
genOpWP (Map f) w j ((n , e , i , m) , tt) (true , tt) k e1 e2 rel ls iv jv ((nA , xs) , tt)
  (R@(hl , hi , he , hm) , tt) tt P hyp =
  let vEq = λ lt →
        trans (cong (λ g → g (⟦ e idRen w j ⟧ᵢₑ e2 ls)) (trESound w e1 e2 rel f ls))
              (cong (⟦ f ⟧ₑ e1) (he idRen ls compatId w e2 rel j jv lt))
  in hyp thereRen (there j) (renSL thereRen ((n , e , i , m) , tt)) _
       (ls ,ᵥ ⟦ iapp (trE w f) (e idRen w j) ⟧ᵢₑ e2 ls)
       (compatThere ls (⟦ iapp (trE w f) (e idRen w j) ⟧ᵢₑ e2 ls)) jv
       (repArrRen {ρ = thereRen} (n , e , i , m) R
          (compatThere ls (⟦ iapp (trE w f) (e idRen w j) ⟧ᵢₑ e2 ls)) , tt)
       ( ( hl
         , (λ w' e2' rel' ie ls' lt →
              trans (cong₂ (λ g x → g x) (trESound w' e1 e2' rel' f ls') (hi w' e2' rel' ie ls' lt)) refl)
         , (λ ρ2 ls2 c2 w' e2' rel' j2 jv2 lt → trans (c2 here) (vEq lt))
         , tt)
       , tt)
genOpWP (Map f) w j ((n , e , i , m) , tt) (false , tt) k e1 e2 rel ls iv jv ((nA , xs) , tt)
  (R@(hl , hi , he , hm) , tt) tt P hyp =
  hyp idRen j _ _ ls compatId jv (R , tt)
    ( ( hl
      , (λ w' e2' rel' ie ls' lt →
           cong₂ (λ g x → g x) (trESound w' e1 e2' rel' f ls') (hi w' e2' rel' ie ls' lt))
      , (λ ρ2 ls2 c2 w' e2' rel' j2 jv2 lt →
           cong₂ (λ g x → g x) (trESound w' e1 e2' rel' f ls2) (he ρ2 ls2 c2 w' e2' rel' j2 jv2 lt))
      , tt)
    , tt)
genOpWP (Generate n f) w j tt (true , tt) k e1 e2 rel ls iv jv tt tt tt P hyp =
  let vEq = trans (cong (λ g → g (lookupLocal j ls)) (trESound w e1 e2 rel f ls))
                  (cong (⟦ f ⟧ₑ e1) jv)
  in hyp thereRen (there j) tt _ (ls ,ᵥ ⟦ iapp (trE w f) (ivar j) ⟧ᵢₑ e2 ls)
       (compatThere ls (⟦ iapp (trE w f) (ivar j) ⟧ᵢₑ e2 ls)) jv tt
       ( ( (λ w' e2' rel' → trESound w' e1 e2' rel' n ∅ᵥ)
         , (λ w' e2' rel' ie ls' lt → cong (λ g → g (⟦ ie ⟧ᵢₑ e2' ls')) (trESound w' e1 e2' rel' f ls'))
         , (λ ρ2 ls2 c2 w' e2' rel' j2 jv2 lt → trans (c2 here) vEq)
         , tt)
       , tt)
genOpWP (Generate n f) w j tt (false , tt) k e1 e2 rel ls iv jv tt tt tt P hyp =
  hyp idRen j tt _ ls compatId jv tt
    ( ( (λ w' e2' rel' → trESound w' e1 e2' rel' n ∅ᵥ)
      , (λ w' e2' rel' ie ls' lt → cong (λ g → g (⟦ ie ⟧ᵢₑ e2' ls')) (trESound w' e1 e2' rel' f ls'))
      , (λ ρ2 ls2 c2 w' e2' rel' j2 jv2 lt →
           trans (cong (λ g → g (lookupLocal j2 ls2)) (trESound w' e1 e2' rel' f ls2))
                 (cong (⟦ f ⟧ₑ e1) jv2))
      , tt)
    , tt)
genOpWP Gather w j ((ni , ei , ii , mi) , ((ns , es , ix , ms) , tt)) (true , tt) k e1 e2 rel ls iv jv
  ((m , is) , ((nS , xs) , tt)) (Ri@(hli , hii , hei , hmi) , (Rs@(hls , his , hes , hms) , tt)) wf P hyp =
  withIdxWP (ei idRen w j) _ e2 ls P (λ ρ l ls1 c1 lv →
    gatherReadWP w ix (renMemo ρ ms) l _ e1 e2 rel ls1 (nS , xs) his (repMemoRen ms hms c1) P
      (λ ρ2 v m' ls2 c2 claim hm' →
        hyp (renComp ρ2 ρ) (ρ2 (ρ j)) _ _ ls2 (compatComp {ρ = ρ} {ρ2 = ρ2} c1 c2)
          (trans (c2 (ρ j)) (trans (c1 j) jv))
          ( repArrRen (ni , ei , ii , mi) Ri (compatComp {ρ = ρ} {ρ2 = ρ2} c1 c2)
          , ( ( hls , his
              , (λ ρ3 ls3 c3 w' e2' rel' j3 jv3 lt →
                   hes (renComp ρ3 (renComp ρ2 ρ)) ls3
                       (compatComp {ρ = renComp ρ2 ρ} {ρ2 = ρ3} (compatComp {ρ = ρ} {ρ2 = ρ2} c1 c2) c3)
                       w' e2' rel' j3 jv3 lt)
              , hm')
            , tt))
          ( ( hli
            , (λ w' e2' rel' ie ls' lt →
                 gatherInl (ni , ei , ii , mi) (ns , es , ix , ms) Ri Rs wf w' e2' rel' ie ls' lt)
            , (λ ρ3 ls3 c3 w' e2' rel' j3 jv3 lt →
                 let lvIs = trans lv (hei idRen ls compatId w e2 rel j jv lt)
                     lt' = subst (λ z → (z <ᵇ nS) ≡ true) (sym lvIs) (wf iv lt)
                 in trans (c3 v)
                      (trans (claim lt')
                        (trans (cong xs lvIs) (sym (readArrSelf nS xs (is iv) (wf iv lt))))))
            , tt)
          , tt)))
genOpWP Gather w j ((ni , ei , ii , mi) , ((ns , es , ix , ms) , tt)) (false , tt) k e1 e2 rel ls iv jv
  ((m , is) , ((nS , xs) , tt)) (Ri@(hli , hii , hei , hmi) , (Rs@(hls , his , hes , hms) , tt)) wf P hyp =
  hyp idRen j _ _ ls compatId jv (Ri , (Rs , tt))
    ( ( hli
      , (λ w' e2' rel' ie ls' lt →
           gatherInl (ni , ei , ii , mi) (ns , es , ix , ms) Ri Rs wf w' e2' rel' ie ls' lt)
      , (λ ρ2 ls2 c2 w' e2' rel' j2 jv2 lt →
           trans (gatherInl (ni , ei , ii , mi) (ns , es , ix , ms) Ri Rs wf w' e2' rel' (ivar j2) ls2
                    (subst (λ z → (z <ᵇ m) ≡ true) (sym jv2) lt))
                 (cong (λ z → readArr (nS , xs) (is z)) jv2))
      , tt)
    , tt)

-- well-formedness of a cluster on its input values: gathers read within range
WFCl : {Γ : ctxt} {τ : ATy} → Cluster Γ τ → Environment Γ → fromATy'L (AIn τ) → Set
WFCl (sop o) e vi = WFOp o vi
WFCl (fuse p x l r) e vi =
  WFCl l e (⟦ x ⟧li vi) × WFCl r e (permute' p (⟦ x ⟧ri vi (⟦ l ⟧ₓ e (⟦ x ⟧li vi))))

-- every cluster has outputs of one length
UnifK : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Environment Γ → Set
UnifK (var _) _ = ⊤
UnifK unit _ = ⊤
UnifK (select _) _ = ⊤
UnifK (alet b s) env = UnifK b env × UnifK s (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env)
UnifK (cluster {_} {τ} c ixs) env = Uniform (AOut τ) (⟦ c ⟧ₓ env (idxAll env ixs))

-- the gathers of every cluster read within range
GatherK : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Environment Γ → Set
GatherK (var _) _ = ⊤
GatherK unit _ = ⊤
GatherK (select _) _ = ⊤
GatherK (alet b s) env = GatherK b env × GatherK s (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env)
GatherK (cluster c ixs) env = WFCl c env (idxAll env ixs)

-- well-formedness of a K program in an environment
WF : {Γ : ctxt} {τ : List ATy'} → K Γ τ → Environment Γ → Set
WF k env = UnifK k env × GatherK k env

-- wp-style rule for a cluster
genClWP : {Γ Δ : ctxt} {Σ : Scope} {τ : ATy} (c : Cluster Γ τ) (w : Wk Γ Δ) (j : Local Σ int)
  (ins : SymL (AIn τ) Γ Σ) (dm : Dm (AOut τ)) (k : Kont Γ Δ Σ τ)
  (e1 : Environment Γ) (e2 : Environment Δ) → EnvRel w e1 e2 →
  (ls : Locals Σ) (iv : ℕ) → lookupLocal j ls ≡ iv →
  (vi : fromATy'L (AIn τ)) → RepL (AIn τ) e1 iv vi ins ls → WFCl c e1 vi →
  (P : Environment Δ → Set) →
  ({Σ' : Scope} (ρ : Ren Σ Σ') (j' : Local Σ' int) (ins' : SymL (AIn τ) Γ Σ')
     (outs' : SymL (AOut τ) Γ Σ') (ls' : Locals Σ') →
     Compat ρ ls ls' → lookupLocal j' ls' ≡ iv →
     RepL (AIn τ) e1 iv vi ins' ls' → RepL (AOut τ) e1 iv (⟦ c ⟧ₓ e1 vi) outs' ls' →
     P (⟦ k ρ j' ins' outs' ⟧ᵢ e2 ls')) →
  P (⟦ genCl w j c ins dm k ⟧ᵢ e2 ls)
genClWP (sop o) w j ins dm k e1 e2 rel ls iv jv vi R wf P hyp =
  genOpWP o w j ins dm k e1 e2 rel ls iv jv vi R wf P hyp
genClWP (fuse p x l r) w j ti dm k e1 e2 rel ls iv jv vi Rin (wfl , wfr) P hyp =
  bindInWP w j _ ti _ e1 e2 rel ls iv jv vi Rin P (λ ρ0 j0 ti' ls0 c0 jv0 R0 →
    genClWP l w j0 (symLi x ti') _ _ e1 e2 rel ls0 iv jv0 (⟦ x ⟧li vi) (repLi x vi ti' R0) wfl P
      (λ ρ1 j1 li' lo ls1 c1 jv1 Rli Rlo →
        let Rti1 = repMergeLi x vi (renSL ρ1 ti') li' (repLRen ti' R0 c1) Rli
            Rri = repPermute p (⟦ x ⟧ri vi (⟦ l ⟧ₓ e1 (⟦ x ⟧li vi)))
                    (symRi x (mergeLi x li' (renSL ρ1 ti')) lo)
                    (repRi x vi (mergeLi x li' (renSL ρ1 ti')) (⟦ l ⟧ₓ e1 (⟦ x ⟧li vi)) lo Rti1 Rlo)
        in genClWP r w j1 _ _ _ e1 e2 rel ls1 iv jv1 _ Rri wfr P
             (λ ρ2 j2 ri' ro ls2 c2 jv2 Rri' Rro →
               hyp (renComp ρ2 (renComp ρ1 ρ0)) j2 _ _ ls2
                 (compatComp {ρ = renComp ρ1 ρ0} {ρ2 = ρ2} (compatComp {ρ = ρ0} {ρ2 = ρ1} c0 c1) c2) jv2
                 (repMergeRi x vi (renSL ρ2 (mergeLi x li' (renSL ρ1 ti')))
                    (⟦ l ⟧ₓ e1 (⟦ x ⟧li vi)) (symUnpermute p ri')
                    (repLRen _ Rti1 c2) (repUnpermute p _ ri' Rri'))
                 (repTo x (⟦ l ⟧ₓ e1 (⟦ x ⟧li vi)) (renSL ρ2 lo) _ ro (repLRen lo Rlo c2) Rro))))

-- the pure symbolic evaluation of one operation represents its outputs
repSymOp : {Γ : ctxt} {Σ : Scope} {τ : ATy} (o : Op Γ τ) (ins : SymL (AIn τ) Γ Σ)
  {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ} (vi : fromATy'L (AIn τ)) →
  RepL (AIn τ) e1 iv vi ins ls → WFOp o vi → RepL (AOut τ) e1 iv (⟦ o ⟧ₒ e1 vi) (symOp o ins) ls
repSymOp (Map f) ((n , e , i , m) , tt) {e1 = e1} ((nA , xs) , tt) (R@(hl , hi , he , hm) , tt) tt =
  ( hl
  , (λ w' e2' rel' ie ls' lt →
       cong₂ (λ g x → g x) (trESound w' e1 e2' rel' f ls') (hi w' e2' rel' ie ls' lt))
  , (λ ρ2 ls2 c2 w' e2' rel' j2 jv2 lt →
       cong₂ (λ g x → g x) (trESound w' e1 e2' rel' f ls2) (he ρ2 ls2 c2 w' e2' rel' j2 jv2 lt))
  , tt)
  , tt
repSymOp (Generate n f) tt {e1 = e1} tt tt tt =
  ( (λ w' e2' rel' → trESound w' e1 e2' rel' n ∅ᵥ)
  , (λ w' e2' rel' ie ls' lt → cong (λ g → g (⟦ ie ⟧ᵢₑ e2' ls')) (trESound w' e1 e2' rel' f ls'))
  , (λ ρ2 ls2 c2 w' e2' rel' j2 jv2 lt →
       trans (cong (λ g → g (lookupLocal j2 ls2)) (trESound w' e1 e2' rel' f ls2))
             (cong (⟦ f ⟧ₑ e1) jv2))
  , tt)
  , tt
repSymOp Gather ((ni , ei , ii , mi) , ((ns , es , ix , ms) , tt)) ((m , is) , ((nS , xs) , tt))
  (Ri@(hli , hii , hei , hmi) , (Rs@(hls , his , hes , hms) , tt)) wf =
  ( hli
  , (λ w' e2' rel' ie ls' lt →
       gatherInl (ni , ei , ii , mi) (ns , es , ix , ms) Ri Rs wf w' e2' rel' ie ls' lt)
  , (λ ρ2 ls2 c2 w' e2' rel' j2 jv2 lt →
       trans (gatherInl (ni , ei , ii , mi) (ns , es , ix , ms) Ri Rs wf w' e2' rel' (ivar j2) ls2
                (subst (λ z → (z <ᵇ m) ≡ true) (sym jv2) lt))
             (cong (λ z → readArr (nS , xs) (is z)) jv2))
  , tt)
  , tt

repSymCluster : {Γ : ctxt} {Σ : Scope} {τ : ATy} (c : Cluster Γ τ) (ins : SymL (AIn τ) Γ Σ)
  {e1 : Environment Γ} {iv : ℕ} {ls : Locals Σ} (vi : fromATy'L (AIn τ)) →
  RepL (AIn τ) e1 iv vi ins ls → WFCl c e1 vi →
  RepL (AOut τ) e1 iv (⟦ c ⟧ₓ e1 vi) (symCluster c ins) ls
repSymCluster (sop o) ins vi R wf = repSymOp o ins vi R wf
repSymCluster (fuse p x l r) ti vi R (wfl , wfr) =
  let Rlo = repSymCluster l (symLi x ti) (⟦ x ⟧li vi) (repLi x vi ti R) wfl
      Rri = repPermute p (⟦ x ⟧ri vi (⟦ l ⟧ₓ _ (⟦ x ⟧li vi))) (symRi x ti (symCluster l (symLi x ti)))
              (repRi x vi ti _ _ R Rlo)
      Rro = repSymCluster r _ _ Rri wfr
  in repTo x _ _ _ _ Rlo Rro

-- depth of a pointer into a context (number of steps), to tell pointers apart
depth : {Γ : ctxt} {x : ATy'} → x ∈ Γ → ℕ
depth (done refl ◅ ε) = 0
depth (step _ ◅ p) = suc (depth p)

lenL : List ATy' → ℕ
lenL ε = 0
lenL (x ◅ xs) = suc (lenL xs)

-- the output pointers of allocAll have depths lenL-1 down to 0 (b is the base)
OutDepths : {Δ : ctxt} {τs : List ATy'} → AllIn Δ τs → ℕ → Set
OutDepths all[] b = ⊤
OutDepths (all∷ {τ = xs} p ps) b = depth p ≡ b + lenL xs × OutDepths ps b

-- the allocated arrays have the lengths of the K outputs and the default contents
InitL : (τs : List ATy') → fromATy'L τs → fromATy'L τs → Set
InitL ε tt tt = ⊤
InitL (arr a ◅ xs) (A , As) ((n , g) , gs) =
  n ≡ proj₁ A × ((j : ℕ) → g j ≡ dflt a) × InitL xs As gs

aSt : {Γ Δ : ctxt} (τs : List ATy') (w : Wk Γ Δ) (S : SymL τs Γ ∅) → I Δ (proj₁ (allocAll τs w S)) ∅
aSt τs w S = proj₁ (proj₂ (allocAll τs w S))

aOs : {Γ Δ : ctxt} (τs : List ATy') (w : Wk Γ Δ) (S : SymL τs Γ ∅) → AllIn (proj₁ (allocAll τs w S)) τs
aOs τs w S = proj₁ (proj₂ (proj₂ (allocAll τs w S)))

aPsi : {Γ Δ : ctxt} (τs : List ATy') (w : Wk Γ Δ) (S : SymL τs Γ ∅) → Wk Δ (proj₁ (allocAll τs w S))
aPsi τs w S = proj₂ (proj₂ (proj₂ (allocAll τs w S)))

allocSound : {Γ Δ : ctxt} (τs : List ATy') (w : Wk Γ Δ) (S : SymL τs Γ ∅)
  (e1 : Environment Γ) (e2 : Environment Δ) → EnvRel w e1 e2 →
  (A : fromATy'L τs) → RepL τs e1 0 A S ∅ᵥ →
  ({x : ATy'} (p : x ∈ Δ) → lookup ATy' (⟦ aSt τs w S ⟧ᵢ e2 ∅ᵥ) (aPsi τs w S p) ≡ lookup ATy' e2 p)
  × ({x : ATy'} (p : x ∈ Δ) → depth (aPsi τs w S p) ≡ lenL τs + depth p)
  × OutDepths (aOs τs w S) 0
  × InitL τs A (idxAll (⟦ aSt τs w S ⟧ᵢ e2 ∅ᵥ) (aOs τs w S))
allocSound ε w tt e1 e2 rel tt tt = (λ p → refl) , (λ p → refl) , tt , tt
allocSound (arr a ◅ xs) w (s , ss) e1 e2 rel (A , As) (hA , hs) =
  let ih = allocSound xs (λ p → pushPtr (w p)) ss e1
             (↦ (⟦ proj₁ s w ⟧ᵢₑ e2 ∅ᵥ , λ _ → dflt a) ◅ e2) (λ p → rel p) As hs
  in (λ p → proj₁ ih (pushPtr p))
     , (λ p → trans (proj₁ (proj₂ ih) (pushPtr p)) (+-suc (lenL xs) (depth p)))
     , ( trans (proj₁ (proj₂ ih) (this refl)) (+-identityʳ (lenL xs))
       , proj₁ (proj₂ (proj₂ ih)))
     , ( trans (cong proj₁ (proj₁ ih (this refl))) (proj₁ hA w e2 rel)
       , (λ j → cong (λ z → proj₂ z j) (proj₁ ih (this refl)))
       , proj₂ (proj₂ (proj₂ ih)))

-- updating one array leaves the arrays at pointers of a different depth alone
lookupUpdateOther : {Γ : ctxt} {x y : ATy'} (e : Environment Γ) (a : x ∈ Γ) (b : y ∈ Γ) (v : fromATy' x) →
  depth a ≢ depth b → lookup ATy' (updateEnv e a v) b ≡ lookup ATy' e b
lookupUpdateOther (↦ r ◅ rs) (done refl ◅ ε) (done refl ◅ ε) v ne = ⊥-elim (ne refl)
lookupUpdateOther (↦ r ◅ rs) (done refl ◅ ε) (step _ ◅ qs) v ne = refl
lookupUpdateOther (↦ r ◅ rs) (step _ ◅ ps) (done refl ◅ ε) v ne = refl
lookupUpdateOther (↦ r ◅ rs) (step _ ◅ ps) (step _ ◅ qs) v ne =
  lookupUpdateOther rs ps qs v (λ eq → ne (cong suc eq))

lookupUpdateSame : {Γ : ctxt} {x : ATy'} (e : Environment Γ) (a : x ∈ Γ) (v : fromATy' x) →
  lookup ATy' (updateEnv e a v) a ≡ v
lookupUpdateSame (↦ r ◅ rs) (done refl ◅ ε) v = refl
lookupUpdateSame (↦ r ◅ rs) (step _ ◅ ps) v = lookupUpdateSame rs ps v

-- every pointer of the list is shallower than n
AllLt : {Γ : ctxt} {τs : List ATy'} → AllIn Γ τs → ℕ → Set
AllLt all[] n = ⊤
AllLt (all∷ p ps) n = depth p < n × AllLt ps n

allLtMono : {Γ : ctxt} {τs : List ATy'} (os : AllIn Γ τs) {n m : ℕ} → AllLt os n → n ≤ m → AllLt os m
allLtMono all[] tt le = tt
allLtMono (all∷ p ps) (lt , rest) le = <-≤-trans lt le , allLtMono ps rest le

outDepthsLt : {Γ : ctxt} {τs : List ATy'} (os : AllIn Γ τs) → OutDepths os 0 → AllLt os (lenL τs)
outDepthsLt all[] tt = tt
outDepthsLt (all∷ {τ = xs} p ps) (dp , rest) =
  subst (λ z → z < suc (lenL xs)) (sym dp) (n<1+n (lenL xs))
  , allLtMono ps (outDepthsLt ps rest) (n≤1+n (lenL xs))

-- one more iteration of the loop: the written element extends the finished prefix
stepElem : {a : ETy} (A2 : ℕ → fromETy a) (k j : ℕ) (x : fromETy a) → x ≡ A2 k →
  (if j ≡ᵇ k then x else (if j <ᵇ k then A2 j else dflt a))
  ≡ (if j <ᵇ suc k then A2 j else dflt a)
stepElem A2 zero zero x eq = eq
stepElem A2 zero (suc j) x eq = refl
stepElem A2 (suc k) zero x eq = refl
stepElem A2 (suc k) (suc j) x eq = stepElem (λ i → A2 (suc i)) k j x eq

-- the output arrays hold the K outputs below k and the default above
InvOut : {Δ' : ctxt} (τs : List ATy') → fromATy'L τs → AllIn Δ' τs → Environment Δ' → ℕ → Set
InvOut ε tt all[] e k = ⊤
InvOut (arr a ◅ xs) (A , As) (all∷ q qs) e k =
  proj₁ (lookup ATy' e q) ≡ proj₁ A
  × ((j : ℕ) → proj₂ (lookup ATy' e q) j ≡ (if j <ᵇ k then proj₂ A j else dflt a))
  × InvOut xs As qs e k

invOutTransfer : {Δ' : ctxt} (τs : List ATy') (V : fromATy'L τs) (os : AllIn Δ' τs)
  {e e' : Environment Δ'} {k n : ℕ} → AllLt os n →
  ({y : ATy'} (q : y ∈ Δ') → depth q < n → lookup ATy' e' q ≡ lookup ATy' e q) →
  InvOut τs V os e k → InvOut τs V os e' k
invOutTransfer ε tt all[] lt u inv = tt
invOutTransfer (arr a ◅ xs) (A , As) (all∷ q qs) (dq , lts) u (h1 , h2 , h3) =
  trans (cong proj₁ (u q dq)) h1
  , (λ j → trans (cong (λ z → proj₂ z j) (u q dq)) (h2 j))
  , invOutTransfer xs As qs lts u h3

-- one iteration of the writes extends the finished prefix by one element and touches
-- nothing but the output arrays
writeLemma : {Γ Δ' : ctxt} {Σ' : Scope} (τs : List ATy') (os : AllIn Δ' τs) (outs' : SymL τs Γ Σ')
  (V : fromATy'L τs) (e1 : Environment Γ) (iv n : ℕ) (ls' : Locals Σ') (j' : Local Σ' int) →
  lookupLocal j' ls' ≡ iv → (iv <ᵇ n) ≡ true → AllLen n τs V → RepL τs e1 iv V outs' ls' →
  (W : Wk Γ Δ') (e : Environment Δ') → EnvRel W e1 e →
  (d : ℕ) → lenL τs ≤ d → ({x : ATy'} (p : x ∈ Γ) → d ≤ depth (W p)) → OutDepths os 0 →
  InvOut τs V os e iv →
  InvOut τs V os (⟦ writeAll os j' outs' W ⟧ᵢ e ls') (suc iv)
  × ({y : ATy'} (q : y ∈ Δ') → lenL τs ≤ depth q →
       lookup ATy' (⟦ writeAll os j' outs' W ⟧ᵢ e ls') q ≡ lookup ATy' e q)
writeLemma ε all[] tt V e1 iv n ls' j' jv lt tt tt W e relW d le ge tt tt = tt , (λ q _ → refl)
writeLemma (arr a ◅ xs) (all∷ p ps) (s , ss) (A , As) e1 iv n ls' j' jv lt (lenA , lens)
  (hA , hs) W e relW d le ge (dp , dps) (hl , hel , hrest) =
  let ltA = subst (λ z → (iv <ᵇ z) ≡ true) (sym lenA) lt
      xvEq = proj₁ (proj₂ (proj₂ hA)) idRen ls' compatId W e relW j' jv ltA
      xv = ⟦ proj₁ (proj₂ s) idRen W j' ⟧ᵢₑ e ls'
      newArr = (proj₁ (lookup ATy' e p)
               , λ jj → if jj ≡ᵇ lookupLocal j' ls' then xv else proj₂ (lookup ATy' e p) jj)
      e' = updateEnv e p newArr
      dpE : depth p ≡ lenL xs
      dpE = dp
      neLt : {y : ATy'} (q : y ∈ _) → depth q < lenL xs → depth p ≢ depth q
      neLt q lt' eq = <⇒≢ lt' (trans (sym eq) dpE)
      neGt : {y : ATy'} (q : y ∈ _) → suc (lenL xs) ≤ depth q → depth p ≢ depth q
      neGt q le' eq = <⇒≢ le' (trans (sym dpE) eq)
      relW' : EnvRel W e1 e'
      relW' q = subst (λ z → EqA _ (lookup ATy' e1 q) z)
                  (sym (lookupUpdateOther e p (W q) newArr (neGt (W q) (≤-trans le (ge q)))))
                  (relW q)
      tailInv = invOutTransfer xs As ps {n = lenL xs} (outDepthsLt ps dps)
                  (λ q lt' → lookupUpdateOther e p q newArr (neLt q lt')) hrest
      ih = writeLemma xs ps ss As e1 iv n ls' j' jv lt lens hs W e' relW' d
             (≤-trans (n≤1+n (lenL xs)) le) ge dps tailInv
      headEq = trans (proj₂ ih p (≤-reflexive (sym dpE))) (lookupUpdateSame e p newArr)
  in ( ( trans (cong proj₁ headEq) hl
       , (λ jj → trans (cong (λ z → proj₂ z jj) headEq)
                   (trans (cong (λ z → if jj ≡ᵇ z then xv else proj₂ (lookup ATy' e p) jj) jv)
                     (trans (cong (λ z → if jj ≡ᵇ iv then xv else z) (hel jj))
                            (stepElem (proj₂ A) iv jj xv xvEq))))
       , proj₁ ih)
     , (λ q leq → trans (proj₂ ih q (≤-trans (n≤1+n (lenL xs)) leq))
                    (lookupUpdateOther e p q newArr (neGt q leq))) )

ltPlusSuc : (i m : ℕ) → (i <ᵇ i + suc m) ≡ true
ltPlusSuc zero m = refl
ltPlusSuc (suc i) m = ltPlusSuc i m

-- loop invariant rule: if every iteration below n preserves Inv, the loop does
loopLemma : {S : Set} (n : ℕ) (Inv : ℕ → S → Set) (f : ℕ → S → S) →
  ((i : ℕ) (s : S) → (i <ᵇ n) ≡ true → Inv i s → Inv (suc i) (f i s)) →
  (m i : ℕ) → i + m ≡ n → (s : S) → Inv i s → Inv n (loop i m f s)
loopLemma n Inv f stp zero i eq s h = subst (λ z → Inv z s) (trans (sym (+-identityʳ i)) eq) h
loopLemma n Inv f stp (suc m) i eq s h =
  loopLemma n Inv f stp m (suc i) (trans (sym (+-suc i m)) eq) (f i s)
    (stp i s (subst (λ z → (i <ᵇ z) ≡ true) eq (ltPlusSuc i m)) h)

initToInv : {Δ' : ctxt} (τs : List ATy') (V : fromATy'L τs) (os : AllIn Δ' τs) (e : Environment Δ') →
  InitL τs V (idxAll e os) → InvOut τs V os e 0
initToInv ε tt all[] e tt = tt
initToInv (arr a ◅ xs) (A , As) (all∷ q qs) e (h1 , h2 , h3) = h1 , h2 , initToInv xs As qs e h3

invToEq : {Δ' : ctxt} (τs : List ATy') (V : fromATy'L τs) (os : AllIn Δ' τs) (e : Environment Δ') (n : ℕ) →
  AllLen n τs V → InvOut τs V os e n → EqL τs V (idxAll e os)
invToEq ε tt all[] e n tt tt = tt
invToEq (arr a ◅ xs) (A , As) (all∷ q qs) e n (lenA , lens) (hl , hel , hrest) =
  (sym hl
  , (λ j lt → sym (trans (hel j)
                (cong (λ b → if b then proj₂ A j else dflt a)
                      (subst (λ z → (j <ᵇ z) ≡ true) lenA lt)))))
  , invToEq xs As qs e n lens hrest

afunEq : {τ : ATy} (f : fromATy τ) (vi : fromATy'L (AIn τ)) → afun {τ} f vi ≡ f vi
afunEq {ret _} f vi = refl
afunEq {_ ≡> _} f vi = refl

-- the entries at depth ≥ d are those of eA
OldE : {Δ' : ctxt} → ℕ → Environment Δ' → Environment Δ' → Set
OldE {Δ'} d eA e = {y : ATy'} (q : y ∈ Δ') → d ≤ depth q → lookup ATy' e q ≡ lookup ATy' eA q

-- the whole loop: for any list of outputs, if one iteration preserves the invariant
loopFinal : {Γ Δ' : ctxt} (τs : List ATy') (os : AllIn Δ' τs) (S0 : SymL τs Γ ∅) (W' : Wk Γ Δ')
  (body : I Δ' Δ' (∅ ▸ int)) (e1 : Environment Γ) (eA : Environment Δ') (V : fromATy'L τs) →
  RepL τs e1 0 V S0 ∅ᵥ → EnvRel W' e1 eA → Uniform τs V → InvOut τs V os eA 0 →
  ((n i : ℕ) (e : Environment Δ') → (i <ᵇ n) ≡ true → AllLen n τs V → OldE (lenL τs) eA e →
     InvOut τs V os e i →
     OldE (lenL τs) eA (⟦ body ⟧ᵢ e (∅ᵥ ,ᵥ i)) × InvOut τs V os (⟦ body ⟧ᵢ e (∅ᵥ ,ᵥ i)) (suc i)) →
  EqL τs V (idxAll (⟦ loopOver os S0 W' body ⟧ᵢ eA ∅ᵥ) os)
  × OldE (lenL τs) eA (⟦ loopOver os S0 W' body ⟧ᵢ eA ∅ᵥ)
loopFinal ε all[] tt W' body e1 eA tt R0 rel uni inv0 stp = tt , (λ q _ → refl)
loopFinal (arr a ◅ xs) (all∷ q qs) (s0 , ss0) W' body e1 eA (A0 , As) (hA0 , hs0) rel uni inv0 stp =
  let n = proj₁ uni
      lenEq = trans (proj₁ hA0 W' eA rel) (proj₁ (proj₂ uni))
      alln = proj₂ uni
      Inv = λ i e → OldE (lenL (arr a ◅ xs)) eA e × InvOut (arr a ◅ xs) (A0 , As) (all∷ q qs) e i
      res = loopLemma n Inv (λ i e → ⟦ body ⟧ᵢ e (∅ᵥ ,ᵥ i))
              (λ i e lt (old , inv) → stp n i e lt alln old inv)
              (⟦ proj₁ s0 W' ⟧ᵢₑ eA ∅ᵥ) 0 lenEq eA ((λ q' _ → refl) , inv0)
  in invToEq (arr a ◅ xs) (A0 , As) (all∷ q qs) _ n alln (proj₂ res) , proj₁ res

cgSound : {Γ Δ : ctxt} {τ : List ATy'} (w : Wk Γ Δ) (k : K Γ τ)
  (e1 : Environment Γ) (e2 : Environment Δ) → EnvRel w e1 e2 → WF k e1 →
  EqL τ (⟦ k ⟧ₖ e1) (idxAll (⟦ proj₁ (proj₂ (cg w k)) ⟧ᵢ e2 ∅ᵥ) (proj₁ (proj₂ (proj₂ (cg w k)))))
  × EnvRel (proj₂ (proj₂ (proj₂ (cg w k)))) e2 (⟦ proj₁ (proj₂ (cg w k)) ⟧ᵢ e2 ∅ᵥ)
cgSound w (var p) e1 e2 rel wf = (rel p , tt) , envRefl e2
cgSound w unit e1 e2 rel wf = tt , envRefl e2
cgSound w (select ixs) e1 e2 rel wf = eqAAll rel ixs , envRefl e2
cgSound w (alet b s) e1 e2 rel ((u1 , u2) , (g1 , g2)) =
  let ih1 = cgSound w b e1 e2 rel (u1 , g1)
      relS = λ {x} p → eqATrans x (rel p) (proj₂ ih1 (w p))
      ih2 = cgSound _ s _ _ (splitRel _ _ _ (proj₁ ih1) relS) (u2 , g2)
  in proj₁ ih2 , (λ {x} p → eqATrans x (proj₂ ih1 p) (proj₂ ih2 _))
cgSound w (cluster {_} {τ} c ixs) e1 e2 rel ((uni , wfC)) =
  let vi = idxAll e1 ixs
      V = ⟦ c ⟧ₓ e1 vi
      S0 = symCluster c (symAllIn ixs)
      R0 = repSymCluster c (symAllIn ixs) vi (repSymAllIn e1 0 ixs ∅ᵥ) wfC
      al = allocSound (AOut τ) w S0 e1 e2 rel V R0
      eA = ⟦ aSt (AOut τ) w S0 ⟧ᵢ e2 ∅ᵥ
      os = aOs (AOut τ) w S0
      ψ = aPsi (AOut τ) w S0
      W' = λ {x} (p : x ∈ _) → ψ (w p)
      geD : {x : ATy'} (p : x ∈ _) → lenL (AOut τ) ≤ depth (W' p)
      geD p = subst (λ z → lenL (AOut τ) ≤ z) (sym (proj₁ (proj₂ al) (w p))) (m≤m+n _ _)
      relA : EnvRel W' e1 eA
      relA p = subst (λ z → EqA _ _ z) (sym (proj₁ al (w p))) (rel p)
      body = genCl W' here c (symAllIn ixs) (allDm (AOut τ)) (λ _ j' _ os' → writeAll os j' os' W')
      stp = λ n i e lt alln old inv →
        let relE : EnvRel W' e1 e
            relE p = subst (λ z → EqA _ _ z) (sym (old (W' p) (geD p))) (relA p)
        in genClWP c W' here (symAllIn ixs) (allDm (AOut τ))
             (λ _ j' _ os' → writeAll os j' os' W') e1 e relE (∅ᵥ ,ᵥ i) i refl vi
             (repSymAllIn e1 i ixs (∅ᵥ ,ᵥ i)) wfC
             (λ e' → OldE (lenL (AOut τ)) eA e' × InvOut (AOut τ) V os e' (suc i))
             (λ ρ j' ins' outs' ls' compat jv' Rin' Rout →
                let r = writeLemma (AOut τ) os outs' V e1 i n ls' j' jv' lt alln Rout W' e relE
                          (lenL (AOut τ)) (≤-reflexive refl) geD (proj₁ (proj₂ (proj₂ al))) inv
                in (λ q leq → trans (proj₂ r q leq) (old q leq)) , proj₁ r)
      fin = loopFinal (AOut τ) os S0 W' body e1 eA V R0 relA uni
              (initToInv (AOut τ) V os eA (proj₂ (proj₂ (proj₂ al)))) stp
  in subst (λ z → EqL (AOut τ) z (idxAll (⟦ loopOver os S0 W' body ⟧ᵢ eA ∅ᵥ) os))
           (sym (afunEq {τ} (⟦ c ⟧ₓ e1) vi)) (proj₁ fin)
     , (λ {y} p → subst (λ z → EqA y (lookup ATy' e2 p) z)
                    (sym (trans (proj₂ fin (ψ p) (subst (λ z → lenL (AOut τ) ≤ z)
                                                   (sym (proj₁ (proj₂ al) p)) (m≤m+n _ _)))
                                (proj₁ al p)))
                    (eqARefl y _))
