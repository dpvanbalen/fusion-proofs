module Fusion.Internal where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Fin using (Fin; splitAt; zero)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List; []; _∷_)
open import Data.Star.Pointer using (step; done)
open import Data.Sum using (inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl)

open import Fusion.Internal.Utils
open import Fusion.Language

data Weakening : ctxt → ctxt → Set where
  wbase : Weakening [] []
  wyes : {small big : ctxt} {a : ATy'} → Weakening small big → Weakening (a ∷ small) (a ∷ big)
  wno : {small big : ctxt} {a : ATy'} → Weakening small big → Weakening small (a ∷ big)

-- wempty = wnos wbase
wempty : {Γ : ctxt} -> Weakening [] Γ
wempty {ε} = wbase
wempty {a ◅ Γ} = wno wempty

wid : {Γ : ctxt} → Weakening Γ Γ
wid {ε} = wbase
wid {a ◅ Γ} = wyes wid

wboth : {Γ α β : ctxt} → Weakening α Γ → Weakening β Γ → Σ ctxt λ γ → Weakening γ Γ × Weakening α γ × Weakening β γ
wboth wbase wbase = [] , wbase , wbase , wbase
wboth {τ ◅ Γ} (wno a) (wno b) with wboth a b
... | xs , b , l , r = xs , wno b , l , r
wboth {τ ◅ Γ} (wyes a) (wyes b) with wboth a b
... | xs , b , l , r = τ ∷ xs , wyes b , wyes l , wyes r
wboth {τ ◅ Γ} (wno a) (wyes b) with wboth a b
... | xs , b , l , r = τ ∷ xs , wyes b , wno l , wyes r
wboth {τ ◅ Γ} (wyes a) (wno b) with wboth a b
... | xs , b , l , r = τ ∷ xs , wyes b , wyes l , wno r

ixw : {τ : ATy'} {Γ : ctxt} → τ ∈ Γ → Weakening (τ ∷ []) Γ
ixw {_} {_ ◅ Γ} (done refl ◅ _) = wyes wempty
ixw (step _ ◅ ix) = wno (ixw ix)

wnos : {τ Γ Δ : ctxt} → Weakening Γ Δ → Weakening Γ (τ ◅◅ Δ)
wnos {ε} w = w
wnos {_ ◅ _} w = wno (wnos w)

wappend' : {τ σ : ctxt} → Weakening τ (τ ◅◅ σ) × Weakening σ (τ ◅◅ σ)
wappend' {a ◅ τ} with wappend' {τ}
... | left , right = wyes left , wno right
wappend' {ε} = wempty , wid

weakenIdx : {Γ Δ : ctxt} {τ : ATy'} → τ ∈ Γ → Weakening Γ Δ → τ ∈ Δ
weakenIdx (done refl ◅ ix) (wno w) = step _ ◅ weakenIdx (done refl ◅ ix) w
weakenIdx (step _ ◅ ix) (wno w) = step _ ◅ weakenIdx (step _ ◅ ix) w
weakenIdx (done refl ◅ ε) (wyes w) = done refl ◅ ε
weakenIdx (step _ ◅ ix) (wyes w) = step _ ◅ weakenIdx ix w

weakenAllIn : {Γ Δ τ : ctxt} → AllIn Γ τ → Weakening Γ Δ → AllIn Δ τ
weakenAllIn all[] _ = all[]
weakenAllIn (all∷ ix ai) w = all∷ (weakenIdx ix w) (weakenAllIn ai w)

weakenEOp : {Γ Δ : ctxt} {τ : ETy} → EOp Γ τ → Weakening Γ Δ → EOp Δ τ
weakenEOp (prim x) w = prim x
weakenEOp (idx x e) w = idx (weakenIdx x w) (weakenEOp e w)

-- minimize the environment of an EOp or Op to only those elements that it uses
strongestEOp : {Γ : ctxt} {τ : ETy} → EOp Γ τ → Σ ctxt λ γ → EOp γ τ × Weakening γ Γ
strongestEOp (prim x) = [] , prim x , wempty
strongestEOp (idx ix e) with strongestEOp e
... | Γ , e' , w with wboth (ixw ix) w
... | Δ , b , l , r = Δ , idx (weakenIdx (done refl ◅ ε) l) (weakenEOp e' r) , b

strongestOp : {Γ : ctxt} {τ : ATy} → Op Γ τ → Σ ctxt λ γ → Op γ τ × Weakening γ Γ
strongestOp (Map f) with strongestEOp f
... | Γ , f' , w = Γ , Map f' , w
strongestOp (Generate n f) with strongestEOp n | strongestEOp f
... | Γn , n' , wn | Γf , f' , wf with wboth wn wf
... | Δ , wb , wl , wr = Δ , Generate (weakenEOp n' wl) (weakenEOp f' wr) , wb
strongestOp Gather = [] , Gather , wempty

lookupOpWithInputs :
  {Γ : ctxt} {n : ℕ} {τ : List ATy'} →
  (l : L Γ τ n) → Fin n →
  Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)
lookupOpWithInputs (alet {i = i} bnd scp) ix with splitAt i ix
... | inj₁ j = lookupOpWithInputs bnd j
... | inj₂ j = lookupOpWithInputs scp j
lookupOpWithInputs (op {τ = τ} {Γ = Γ} o ixs) zero = Γ , τ , o , ixs

selectedAllIn :
  {Γ Δ : ctxt} {a : ATy'} → AllIn Γ Δ → a ∈ Δ → a ∈ Γ
selectedAllIn (all∷ ix rest) (done refl ◅ _) = ix
selectedAllIn (all∷ ix rest) (step _ ◅ member) =
  selectedAllIn rest member

record StrongOpWithInputs (Γ : ctxt) (σ : ATy) : Set where
  field
    operationContext : ctxt
    operation : Op operationContext σ
    operationWeakening : Weakening operationContext Γ
    inputContext : ctxt
    inputs : AllIn inputContext (AIn σ)
    inputWeakening : AllIn Γ inputContext

strongOpWithInputs :
  {Γ : ctxt} {σ : ATy} →
  Op Γ σ → AllIn Γ (AIn σ) → StrongOpWithInputs Γ σ
strongOpWithInputs (Map {a = a} f) (all∷ ix all[]) =
  let opStrong = strongestOp (Map f)
  in
  record
    { operationContext = proj₁ opStrong
    ; operation = proj₁ (proj₂ opStrong)
    ; operationWeakening = proj₂ (proj₂ opStrong)
    ; inputContext = arr a ◅ ε
    ; inputs = all∷ (done refl ◅ ε) all[]
    ; inputWeakening = all∷ ix all[]
    }
strongOpWithInputs (Generate {a = a} size function) all[] =
  let opStrong = strongestOp (Generate size function)
  in
  record
    { operationContext = proj₁ opStrong
    ; operation = proj₁ (proj₂ opStrong)
    ; operationWeakening = proj₂ (proj₂ opStrong)
    ; inputContext = ε
    ; inputs = all[]
    ; inputWeakening = all[]
    }
strongOpWithInputs (Gather {a = a})
  (all∷ indices (all∷ values all[])) =
  record
    { operationContext = ε
    ; operation = Gather
    ; operationWeakening = wempty
    ; inputContext = arr int ◅ arr a ◅ ε
    ; inputs =
        all∷ (done refl ◅ ε)
          (all∷ (step _ ◅ done refl ◅ ε) all[])
    ; inputWeakening = all∷ indices (all∷ values all[])
    }

lookupStrongOpWithInputs :
  {Γ : ctxt} {n : ℕ} {τ : List ATy'} →
  (l : L Γ τ n) → (ix : Fin n) →
  Σ ctxt λ Δ → Σ ATy λ σ → StrongOpWithInputs Δ σ
lookupStrongOpWithInputs l ix
  with lookupOpWithInputs l ix
... | Δ , σ , o , ixs
  = Δ , σ , strongOpWithInputs o ixs

lookupOp : {Γ : ctxt} {n : ℕ} {τ : List ATy'} → L Γ τ n → Fin n → Σ ctxt (Σ ATy ∘ Op)
lookupOp l ix =
  proj₁ (lookupOpWithInputs l ix) ,
  proj₁ (proj₂ (lookupOpWithInputs l ix)) ,
  proj₁ (proj₂ (proj₂ (lookupOpWithInputs l ix)))
