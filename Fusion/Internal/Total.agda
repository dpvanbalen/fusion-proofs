module Fusion.Internal.Total where

import Data.List
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing; map; _>>=_)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal.Liveness
open import Fusion.Internal.LivenessSound using (mapJust; bindJust)

Flags : Set
Flags = Data.List.List Bool

-- the depth of a pointer into a context, and of the entry a deletion removes
depth : {x : ATy'} {Δ : ctxt} → x ∈ Δ → ℕ
depth (done refl ◅ ε) = 0
depth (step _ ◅ p) = suc (depth p)

delDepth : {y : ATy'} {Δ Δ' : ctxt} → Del y Δ Δ' → ℕ
delDepth delHere = 0
delDepth (delThere d) = suc (delDepth d)

flagAt : Flags → ℕ → Bool
flagAt Data.List.[] _ = false
flagAt (b Data.List.∷ bs) zero = b
flagAt (b Data.List.∷ bs) (suc n) = flagAt bs n

-- exactly n flags: the given ones, then unflagged
fit : ℕ → Flags → Flags
fit zero _ = Data.List.[]
fit (suc n) Data.List.[] = false Data.List.∷ fit n Data.List.[]
fit (suc n) (b Data.List.∷ bs) = b Data.List.∷ fit n bs

flagAtFit : (n : ℕ) (fs fl : Flags) (k : ℕ) → flagAt (fit n fs Data.List.++ fl) (n + k) ≡ flagAt fl k
flagAtFit zero fs fl k = refl
flagAtFit (suc n) Data.List.[] fl k = flagAtFit n Data.List.[] fl k
flagAtFit (suc n) (b Data.List.∷ bs) fl k = flagAtFit n bs fl k

delDepthPrefix : {y : ATy'} {Δ Δ' : ctxt} (σ : List ATy') (d : Del y Δ Δ') →
  delDepth (delPrefix σ d) ≡ listLen σ + delDepth d
delDepthPrefix ε d = refl
delDepthPrefix (x ◅ σ) d = cong suc (delDepthPrefix σ d)

delDepthAppendRight : {y : ATy'} {σ σ' Γ : ctxt} (d : Del y σ σ') →
  delDepth (delAppendRight {Γ = Γ} d) ≡ delDepth d
delDepthAppendRight delHere = refl
delDepthAppendRight (delThere d) = cong suc (delDepthAppendRight d)

trueNotFalse : {A : Set} → true ≡ false → A
trueNotFalse ()

-- a pointer that avoids the flagged entry survives its deletion
delPtrTotal : {y x : ATy'} {Δ Δ' : ctxt} (d : Del y Δ Δ') (fl : Flags) (p : x ∈ Δ) →
  flagAt fl (delDepth d) ≡ true → flagAt fl (depth p) ≡ false →
  Σ (x ∈ Δ') (λ q → delPtr d p ≡ just q)
delPtrTotal delHere fl (done refl ◅ ε) t f = trueNotFalse (trans (sym t) f)
delPtrTotal delHere fl (step _ ◅ p) t f = p , refl
delPtrTotal (delThere d) fl (done refl ◅ ε) t f = (done refl ◅ ε) , refl
delPtrTotal (delThere d) Data.List.[] (step _ ◅ p) () f
delPtrTotal (delThere d) (b Data.List.∷ bs) (step _ ◅ p) t f
  with delPtrTotal d bs p t f
... | q , e rewrite e = (step _ ◅ q) , refl

bindEq : {A B : Set} (m : Maybe A) (k : A → Maybe B) {x : A} → m ≡ just x → (m >>= k) ≡ k x
bindEq m k refl = refl

mapEq : {A B : Set} (g : A → B) (m : Maybe A) {x : A} → m ≡ just x → map g m ≡ just (g x)
mapEq g m refl = refl

-- no pointer of a program points at a flagged entry of its context
SafeE : {Δ : ctxt} {a : ETy} → Flags → EOp Δ a → Set
SafeE fl (prim x) = ⊤
SafeE fl (idx p i) = flagAt fl (depth p) ≡ false × SafeE fl i

SafeOp : {Δ : ctxt} {τ : ATy} → Flags → Op Δ τ → Set
SafeOp fl (Map f) = SafeE fl f
SafeOp fl (Generate n f) = SafeE fl n × SafeE fl f
SafeOp fl Gather = ⊤

SafeAll : {Δ : ctxt} {τs : List ATy'} → Flags → AllIn Δ τs → Set
SafeAll fl all[] = ⊤
SafeAll fl (all∷ p ps) = flagAt fl (depth p) ≡ false × SafeAll fl ps

SafeCl : {Δ : ctxt} {τ : ATy} → Flags → Cluster Δ τ → Set
SafeCl fl (sop o) = SafeOp fl o
SafeCl fl (fuse p x l r) = SafeCl fl l × SafeCl fl r

headFlags : Data.List.List Flags → Flags
headFlags Data.List.[] = Data.List.[]
headFlags (fs Data.List.∷ _) = fs

tailFlags : Data.List.List Flags → Data.List.List Flags
tailFlags Data.List.[] = Data.List.[]
tailFlags (_ Data.List.∷ fss) = fss

-- fl flags the entries of the context; fss the entries that the lets of the program bind
SafeK : {Δ : ctxt} {τ : List ATy'} → Flags → Data.List.List Flags → K Δ τ → Set
SafeK fl fss (var p) = flagAt fl (depth p) ≡ false
SafeK fl fss (alet {σ = σ} b s) =
  SafeK fl Data.List.[] b ×
  SafeK (fit (listLen σ) (headFlags fss) Data.List.++ fl) (tailFlags fss) s
SafeK fl fss unit = ⊤
SafeK fl fss (select ixs) = SafeAll fl ixs
SafeK fl fss (cluster c ixs) = SafeCl fl c × SafeAll fl ixs

strEOpTotal : {y : ATy'} {Δ Δ' : ctxt} {a : ETy} (d : Del y Δ Δ') (fl : Flags) (f : EOp Δ a) →
  flagAt fl (delDepth d) ≡ true → SafeE fl f → Σ (EOp Δ' a) (λ f' → strEOp d f ≡ just f')
strEOpTotal d fl (prim x) t s = prim x , refl
strEOpTotal d fl (idx p i) t (hp , hi)
  with delPtrTotal d fl p t hp | strEOpTotal d fl i t hi
... | q , e1 | i' , e2 =
  idx q i' , trans (bindEq (delPtr d p) _ e1) (bindEq (strEOp d i) _ e2)

strOpTotal : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} (d : Del y Δ Δ') (fl : Flags) (o : Op Δ τ) →
  flagAt fl (delDepth d) ≡ true → SafeOp fl o → Σ (Op Δ' τ) (λ o' → strOp d o ≡ just o')
strOpTotal d fl (Map f) t s with strEOpTotal d fl f t s
... | f' , e = Map f' , mapEq Map (strEOp d f) e
strOpTotal d fl (Generate n f) t (sn , sf)
  with strEOpTotal d fl n t sn | strEOpTotal d fl f t sf
... | n' , e1 | f' , e2 =
  Generate n' f' , trans (bindEq (strEOp d n) _ e1) (bindEq (strEOp d f) _ e2)
strOpTotal d fl Gather t s = Gather , refl

strAllTotal : {y : ATy'} {Δ Δ' : ctxt} {τs : List ATy'} (d : Del y Δ Δ') (fl : Flags)
  (ixs : AllIn Δ τs) → flagAt fl (delDepth d) ≡ true → SafeAll fl ixs →
  Σ (AllIn Δ' τs) (λ ixs' → strAll d ixs ≡ just ixs')
strAllTotal d fl all[] t s = all[] , refl
strAllTotal d fl (all∷ p ps) t (hp , hs)
  with delPtrTotal d fl p t hp | strAllTotal d fl ps t hs
... | q , e1 | ps' , e2 =
  all∷ q ps' , trans (bindEq (delPtr d p) _ e1) (bindEq (strAll d ps) _ e2)

strClusterTotal : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} (d : Del y Δ Δ') (fl : Flags)
  (c : Cluster Δ τ) → flagAt fl (delDepth d) ≡ true → SafeCl fl c →
  Σ (Cluster Δ' τ) (λ c' → strCluster d c ≡ just c')
strClusterTotal d fl (sop o) t s with strOpTotal d fl o t s
... | o' , e = sop o' , mapEq sop (strOp d o) e
strClusterTotal d fl (fuse p x l r) t (sl , sr)
  with strClusterTotal d fl l t sl | strClusterTotal d fl r t sr
... | l' , e1 | r' , e2 =
  fuse p x l' r' , trans (bindEq (strCluster d l) _ e1) (bindEq (strCluster d r) _ e2)

flagPrefix : {y : ATy'} {Δ Δ' : ctxt} (σ : List ATy') (d : Del y Δ Δ') (fs fl : Flags) →
  flagAt fl (delDepth d) ≡ true →
  flagAt (fit (listLen σ) fs Data.List.++ fl) (delDepth (delPrefix σ d)) ≡ true
flagPrefix σ d fs fl t =
  trans (cong (flagAt (fit (listLen σ) fs Data.List.++ fl)) (delDepthPrefix σ d))
    (trans (flagAtFit (listLen σ) fs fl (delDepth d)) t)

strKTotal : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} (d : Del y Δ Δ') (fl : Flags)
  (fss : Data.List.List Flags) (k : K Δ τ) →
  flagAt fl (delDepth d) ≡ true → SafeK fl fss k →
  Σ (K Δ' τ) (λ k' → strK d k ≡ just k')
strKTotal d fl fss (var p) t s with delPtrTotal d fl p t s
... | q , e = var q , mapEq var (delPtr d p) e
strKTotal d fl fss (alet {σ = σ} b s) t (sb , ss)
  with strKTotal d fl Data.List.[] b t sb
       | strKTotal (delPrefix σ d) _ (tailFlags fss) s
           (flagPrefix σ d (headFlags fss) fl t) ss
... | b' , e1 | s' , e2 =
  alet b' s' , trans (bindEq (strK d b) _ e1) (bindEq (strK (delPrefix σ d) s) _ e2)
strKTotal d fl fss unit t s = unit , refl
strKTotal d fl fss (select ixs) t s with strAllTotal d fl ixs t s
... | ixs' , e = select ixs' , mapEq select (strAll d ixs) e
strKTotal d fl fss (cluster c ixs) t (sc , si)
  with strClusterTotal d fl c t sc | strAllTotal d fl ixs t si
... | c' , e1 | ixs' , e2 =
  cluster c' ixs' , trans (bindEq (strCluster d c) _ e1) (bindEq (strAll d ixs) _ e2)

-- the flags that remain after deleting the entry at a depth
delFlag : ℕ → Flags → Flags
delFlag n Data.List.[] = Data.List.[]
delFlag zero (b Data.List.∷ bs) = bs
delFlag (suc n) (b Data.List.∷ bs) = b Data.List.∷ delFlag n bs

delFlagFit : (n : ℕ) (fs fl : Flags) (k : ℕ) →
  delFlag (n + k) (fit n fs Data.List.++ fl) ≡ fit n fs Data.List.++ delFlag k fl
delFlagFit zero fs fl k = refl
delFlagFit (suc n) Data.List.[] fl k = cong (false Data.List.∷_) (delFlagFit n Data.List.[] fl k)
delFlagFit (suc n) (b Data.List.∷ bs) fl k = cong (b Data.List.∷_) (delFlagFit n bs fl k)

-- a renamed pointer has the same flag
delPtrFlag : {y x : ATy'} {Δ Δ' : ctxt} (d : Del y Δ Δ') (fl : Flags) (p : x ∈ Δ) (q : x ∈ Δ') →
  delPtr d p ≡ just q → flagAt (delFlag (delDepth d) fl) (depth q) ≡ flagAt fl (depth p)
delPtrFlag delHere fl (done refl ◅ ε) q ()
delPtrFlag delHere Data.List.[] (step _ ◅ p) .p refl = refl
delPtrFlag delHere (b Data.List.∷ bs) (step _ ◅ p) .p refl = refl
delPtrFlag (delThere d) Data.List.[] (done refl ◅ ε) .(done refl ◅ ε) refl = refl
delPtrFlag (delThere d) (b Data.List.∷ bs) (done refl ◅ ε) .(done refl ◅ ε) refl = refl
delPtrFlag (delThere d) Data.List.[] (step _ ◅ p) q eq = refl
delPtrFlag (delThere d) (b Data.List.∷ bs) (step _ ◅ p) q eq
  with mapJust (λ q' → step _ ◅ q') (delPtr d p) eq
... | q' , e , refl = delPtrFlag d bs p q' e

strEOpSafe : {y : ATy'} {Δ Δ' : ctxt} {a : ETy} (d : Del y Δ Δ') (fl : Flags)
  (f : EOp Δ a) (f' : EOp Δ' a) → strEOp d f ≡ just f' →
  SafeE fl f → SafeE (delFlag (delDepth d) fl) f'
strEOpSafe d fl (prim x) f' refl s = tt
strEOpSafe d fl (idx p i) f' eq (hp , hi)
  with bindJust (delPtr d p) (λ p' → strEOp d i >>= λ i' → just (idx p' i')) eq
... | p' , e1 , eq2 with bindJust (strEOp d i) (λ i' → just (idx p' i')) eq2
...   | i' , e2 , refl = trans (delPtrFlag d fl p p' e1) hp , strEOpSafe d fl i i' e2 hi

strOpSafe : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} (d : Del y Δ Δ') (fl : Flags)
  (o : Op Δ τ) (o' : Op Δ' τ) → strOp d o ≡ just o' →
  SafeOp fl o → SafeOp (delFlag (delDepth d) fl) o'
strOpSafe d fl (Map f) o' eq s with mapJust Map (strEOp d f) eq
... | f' , e , refl = strEOpSafe d fl f f' e s
strOpSafe d fl (Generate n f) o' eq (sn , sf)
  with bindJust (strEOp d n) (λ n' → strEOp d f >>= λ f' → just (Generate n' f')) eq
... | n' , e1 , eq2 with bindJust (strEOp d f) (λ f' → just (Generate n' f')) eq2
...   | f' , e2 , refl = strEOpSafe d fl n n' e1 sn , strEOpSafe d fl f f' e2 sf
strOpSafe d fl Gather .Gather refl s = tt

strAllSafe : {y : ATy'} {Δ Δ' : ctxt} {τs : List ATy'} (d : Del y Δ Δ') (fl : Flags)
  (ixs : AllIn Δ τs) (ixs' : AllIn Δ' τs) → strAll d ixs ≡ just ixs' →
  SafeAll fl ixs → SafeAll (delFlag (delDepth d) fl) ixs'
strAllSafe d fl all[] .all[] refl s = tt
strAllSafe d fl (all∷ p ps) ixs' eq (hp , hs)
  with bindJust (delPtr d p) (λ p' → strAll d ps >>= λ ps' → just (all∷ p' ps')) eq
... | p' , e1 , eq2 with bindJust (strAll d ps) (λ ps' → just (all∷ p' ps')) eq2
...   | ps' , e2 , refl = trans (delPtrFlag d fl p p' e1) hp , strAllSafe d fl ps ps' e2 hs

strClusterSafe : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} (d : Del y Δ Δ') (fl : Flags)
  (c : Cluster Δ τ) (c' : Cluster Δ' τ) → strCluster d c ≡ just c' →
  SafeCl fl c → SafeCl (delFlag (delDepth d) fl) c'
strClusterSafe d fl (sop o) c' eq s with mapJust sop (strOp d o) eq
... | o' , e , refl = strOpSafe d fl o o' e s
strClusterSafe d fl (fuse p x l r) c' eq (sl , sr)
  with bindJust (strCluster d l) (λ l' → strCluster d r >>= λ r' → just (fuse p x l' r')) eq
... | l' , e1 , eq2 with bindJust (strCluster d r) (λ r' → just (fuse p x l' r')) eq2
...   | r' , e2 , refl = strClusterSafe d fl l l' e1 sl , strClusterSafe d fl r r' e2 sr

transportSafe : {Δ : ctxt} {τ : List ATy'} {F G : Flags} {gs : Data.List.List Flags} {k : K Δ τ} →
  F ≡ G → SafeK F gs k → SafeK G gs k
transportSafe refl h = h

strKSafe : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} (d : Del y Δ Δ') (fl : Flags)
  (fss : Data.List.List Flags) (k : K Δ τ) (k' : K Δ' τ) → strK d k ≡ just k' →
  SafeK fl fss k → SafeK (delFlag (delDepth d) fl) fss k'
strKSafe d fl fss (var p) k' eq s with mapJust var (delPtr d p) eq
... | p' , e , refl = trans (delPtrFlag d fl p p' e) s
strKSafe d fl fss (alet {σ = σ} b s) k' eq (sb , ss)
  with bindJust (strK d b) (λ b' → strK (delPrefix σ d) s >>= λ s' → just (alet b' s')) eq
... | b' , e1 , eq2 with bindJust (strK (delPrefix σ d) s) (λ s' → just (alet b' s')) eq2
...   | s' , e2 , refl =
  strKSafe d fl Data.List.[] b b' e1 sb ,
  transportSafe {k = s'}
    (trans (cong (λ n → delFlag n (fit (listLen σ) (headFlags fss) Data.List.++ fl)) (delDepthPrefix σ d))
           (delFlagFit (listLen σ) (headFlags fss) fl (delDepth d)))
    (strKSafe (delPrefix σ d) (fit (listLen σ) (headFlags fss) Data.List.++ fl)
       (tailFlags fss) s s' e2 ss)
strKSafe d fl fss unit .unit refl s = tt
strKSafe d fl fss (select ixs) k' eq s with mapJust select (strAll d ixs) eq
... | ixs' , e , refl = strAllSafe d fl ixs ixs' e s
strKSafe d fl fss (cluster c ixs) k' eq (sc , si)
  with bindJust (strCluster d c) (λ c' → strAll d ixs >>= λ ixs' → just (cluster c' ixs')) eq
... | c' , e1 , eq2 with bindJust (strAll d ixs) (λ ixs' → just (cluster c' ixs')) eq2
...   | ixs' , e2 , refl = strClusterSafe d fl c c' e1 sc , strAllSafe d fl ixs ixs' e2 si

-- Which outputs of a cluster are consumed inside it. Missing entries mean not consumed.
hdF : Flags → Bool
hdF Data.List.[] = false
hdF (b Data.List.∷ _) = b

tlF : Flags → Flags
tlF Data.List.[] = Data.List.[]
tlF (_ Data.List.∷ bs) = bs

consFusion : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → Flags → Flags → Flags
consFusion Base cl cr = Data.List.[]
consFusion (Vertical _ f) cl cr = consFusion f (tlF cl) cr
consFusion (Diagonal _ f) cl cr = true Data.List.∷ consFusion f (tlF cl) cr
consFusion (Horizontal f) cl cr = consFusion f cl cr
consFusion (leftIn f) cl cr = consFusion f cl cr
consFusion (rightIn f) cl cr = consFusion f cl cr
consFusion (leftOut f) cl cr = hdF cl Data.List.∷ consFusion f (tlF cl) cr
consFusion (rightOut f) cl cr = hdF cr Data.List.∷ consFusion f cl (tlF cr)

consVec : {Γ : ctxt} {τ : ATy} → Cluster Γ τ → Flags
consVec (sop o) = Data.List.[]
consVec (fuse p x l r) = consFusion x (consVec l) (consVec r)

-- what dropIn does to the consumption flags
OriginCons : {y : ATy'} {li lo ri ro ti to to' : List ATy'} (d : Del y to to')
  (x : Fusion li lo ri ro ti to) (cl cr : Flags) → Origin y li lo ri ro ti to' → Set
OriginCons d x cl cr (viaDiag x') = consFusion x' cl cr ≡ delFlag (delDepth d) (consFusion x cl cr)
OriginCons d x cl cr (viaLeft dl x') =
  flagAt cl (delDepth dl) ≡ true ×
  consFusion x' (delFlag (delDepth dl) cl) cr ≡ delFlag (delDepth d) (consFusion x cl cr)
OriginCons d x cl cr (viaRight dr x') =
  flagAt cr (delDepth dr) ≡ true ×
  consFusion x' cl (delFlag (delDepth dr) cr) ≡ delFlag (delDepth d) (consFusion x cl cr)

shiftLeft : (cl : Flags) (k : ℕ) → flagAt (tlF cl) k ≡ true →
  flagAt cl (suc k) ≡ true × (tlF (delFlag (suc k) cl) ≡ delFlag k (tlF cl) × hdF (delFlag (suc k) cl) ≡ hdF cl)
shiftLeft Data.List.[] k ()
shiftLeft (b Data.List.∷ bs) k h = h , refl , refl

headLemma : (cl : Flags) → hdF cl ≡ true → flagAt cl 0 ≡ true × delFlag 0 cl ≡ tlF cl
headLemma Data.List.[] ()
headLemma (b Data.List.∷ bs) h = h , refl

dropInCons : {y : ATy'} {li lo ri ro ti to to' : List ATy'} (d : Del y to to')
  (x : Fusion li lo ri ro ti to) (cl cr : Flags) →
  flagAt (consFusion x cl cr) (delDepth d) ≡ true → OriginCons d x cl cr (dropIn d x)
dropInCons () Base cl cr h
dropInCons d (Vertical o f) cl cr h with dropIn d f | dropInCons d f (tlF cl) cr h
... | viaDiag f' | eq = eq
... | viaLeft dl f' | (h1 , eq) with shiftLeft cl (delDepth dl) h1
...   | h2 , tl2 , _ = h2 , trans (cong (λ z → consFusion f' z cr) tl2) eq
dropInCons d (Vertical o f) cl cr h | viaRight dr f' | eq = eq
dropInCons delHere (Diagonal o f) cl cr h = refl
dropInCons (delThere d) (Diagonal o f) cl cr h with dropIn d f | dropInCons d f (tlF cl) cr h
... | viaDiag f' | eq = cong (true Data.List.∷_) eq
... | viaLeft dl f' | (h1 , eq) with shiftLeft cl (delDepth dl) h1
...   | h2 , tl2 , _ =
  h2 , trans (cong (λ z → true Data.List.∷ consFusion f' z cr) tl2) (cong (true Data.List.∷_) eq)
dropInCons (delThere d) (Diagonal o f) cl cr h | viaRight dr f' | (h1 , eq) =
  h1 , cong (true Data.List.∷_) eq
dropInCons d (Horizontal f) cl cr h with dropIn d f | dropInCons d f cl cr h
... | viaDiag f' | eq = eq
... | viaLeft dl f' | eq = eq
... | viaRight dr f' | eq = eq
dropInCons d (leftIn f) cl cr h with dropIn d f | dropInCons d f cl cr h
... | viaDiag f' | eq = eq
... | viaLeft dl f' | eq = eq
... | viaRight dr f' | eq = eq
dropInCons d (rightIn f) cl cr h with dropIn d f | dropInCons d f cl cr h
... | viaDiag f' | eq = eq
... | viaLeft dl f' | eq = eq
... | viaRight dr f' | eq = eq
dropInCons delHere (leftOut f) cl cr h with headLemma cl h
... | h1 , e = h1 , cong (λ z → consFusion f z cr) e
dropInCons (delThere d) (leftOut f) cl cr h with dropIn d f | dropInCons d f (tlF cl) cr h
... | viaDiag f' | eq = cong (hdF cl Data.List.∷_) eq
... | viaLeft dl f' | (h1 , eq) with shiftLeft cl (delDepth dl) h1
...   | h2 , tl2 , hd2 =
  h2 , trans (cong₂ (λ a z → a Data.List.∷ consFusion f' z cr) hd2 tl2)
             (cong (hdF cl Data.List.∷_) eq)
dropInCons (delThere d) (leftOut f) cl cr h | viaRight dr f' | (h1 , eq) =
  h1 , cong (hdF cl Data.List.∷_) eq
dropInCons delHere (rightOut f) cl cr h with headLemma cr h
... | h1 , e = h1 , cong (λ z → consFusion f cl z) e
dropInCons (delThere d) (rightOut f) cl cr h with dropIn d f | dropInCons d f cl (tlF cr) h
... | viaDiag f' | eq = cong (hdF cr Data.List.∷_) eq
... | viaLeft dl f' | (h1 , eq) = h1 , cong (hdF cr Data.List.∷_) eq
... | viaRight dr f' | (h1 , eq) with shiftLeft cr (delDepth dr) h1
...   | h2 , tl2 , hd2 =
  h2 , trans (cong₂ (λ a z → a Data.List.∷ consFusion f' cl z) hd2 tl2)
             (cong (hdF cr Data.List.∷_) eq)

dropClusterCons : {Γ : ctxt} {τ : ATy} {y : ATy'} {outs' : List ATy'} (d : Del y (AOut τ) outs')
  (c : Cluster Γ τ) → flagAt (consVec c) (delDepth d) ≡ true →
  Σ (Cluster Γ (AIn τ ≡> outs')) (λ c' →
    dropCluster d c ≡ just c' × consVec c' ≡ delFlag (delDepth d) (consVec c))
dropClusterCons d (sop o) ()
dropClusterCons d (fuse p x l r) h with dropIn d x | dropInCons d x (consVec l) (consVec r) h
... | viaDiag x' | eq = fuse p x' l r , refl , eq
... | viaLeft dl x' | (h1 , eq) with dropClusterCons dl l h1
...   | l' , e , el' rewrite e =
  fuse p x' l' r , refl ,
  trans (cong (λ z → consFusion x' z (consVec r)) el') eq
dropClusterCons d (fuse p x l r) h | viaRight dr x' | (h1 , eq) with dropClusterCons dr r h1
... | r' , e , er' rewrite e =
  fuse p x' l r' , refl ,
  trans (cong (λ z → consFusion x' (consVec l) z) er') eq

-- facts about the first flagged entry and deletions
delLen : {y : ATy'} {σ σ' : List ATy'} (d : Del y σ σ') → listLen σ ≡ suc (listLen σ')
delLen delHere = refl
delLen (delThere d) = cong suc (delLen d)

firstFlaggedInfo : (σ : List ATy') (fs : Flags) (y : ATy') (σ' : List ATy') (d : Del y σ σ')
  (fs' : Flags) → firstFlagged σ fs ≡ just ((y , σ' , d) , fs') →
  flagAt fs (delDepth d) ≡ true × fs' ≡ delFlag (delDepth d) fs
firstFlaggedInfo ε fs y σ' d fs' ()
firstFlaggedInfo (x ◅ xs) Data.List.[] y σ' d fs' ()
firstFlaggedInfo (x ◅ xs) (true Data.List.∷ bs) y .xs delHere .bs refl = refl , refl
firstFlaggedInfo (x ◅ xs) (false Data.List.∷ bs) y σ' d fs' eq
  with mapJust (λ { ((y' , ys , d') , bs') → (y' , x ◅ ys , delThere d') , (false Data.List.∷ bs') })
         (firstFlagged xs bs) eq
... | ((y' , ys , d') , bs') , e , refl with firstFlaggedInfo xs bs y' ys d' bs' e
...   | h , eq' = h , cong (false Data.List.∷_) eq'

flagAtDelFit : {y : ATy'} {σ σ' : List ATy'} (d : Del y σ σ') (fs fl : Flags) →
  flagAt fs (delDepth d) ≡ true → flagAt (fit (listLen σ) fs Data.List.++ fl) (delDepth d) ≡ true
flagAtDelFit delHere Data.List.[] fl ()
flagAtDelFit delHere (b Data.List.∷ bs) fl h = h
flagAtDelFit (delThere d) Data.List.[] fl ()
flagAtDelFit (delThere d) (b Data.List.∷ bs) fl h = flagAtDelFit d bs fl h

stepFit : {y : ATy'} {σ σ' : List ATy'} (d : Del y σ σ') (fs fl : Flags) →
  flagAt fs (delDepth d) ≡ true →
  delFlag (delDepth d) (fit (listLen σ) fs Data.List.++ fl)
  ≡ fit (listLen σ') (delFlag (delDepth d) fs) Data.List.++ fl
stepFit delHere Data.List.[] fl ()
stepFit delHere (b Data.List.∷ bs) fl h = refl
stepFit (delThere d) Data.List.[] fl ()
stepFit (delThere d) (b Data.List.∷ bs) fl h = cong (b Data.List.∷_) (stepFit d bs fl h)

-- pointwise implication of flags
Le : Flags → Flags → Set
Le fs gs = (n : ℕ) → flagAt fs n ≡ true → flagAt gs n ≡ true

skipDel : ℕ → ℕ → ℕ
skipDel zero m = suc m
skipDel (suc n) zero = zero
skipDel (suc n) (suc m) = suc (skipDel n m)

flagAtDel : (n : ℕ) (fs : Flags) (m : ℕ) → flagAt (delFlag n fs) m ≡ flagAt fs (skipDel n m)
flagAtDel n Data.List.[] m = refl
flagAtDel zero (b Data.List.∷ bs) m = refl
flagAtDel (suc n) (b Data.List.∷ bs) zero = refl
flagAtDel (suc n) (b Data.List.∷ bs) (suc m) = flagAtDel n bs m

LeDel : (n : ℕ) {fs gs : Flags} → Le fs gs → Le (delFlag n fs) (delFlag n gs)
LeDel n {fs} {gs} le m h =
  trans (flagAtDel n gs m) (le (skipDel n m) (trans (sym (flagAtDel n fs m)) h))

-- strengthening does not change which outputs of a cluster are consumed
strClusterCons : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} (d : Del y Δ Δ') (c : Cluster Δ τ)
  (c' : Cluster Δ' τ) → strCluster d c ≡ just c' → consVec c' ≡ consVec c
strClusterCons d (sop o) c' eq with mapJust sop (strOp d o) eq
... | o' , e , refl = refl
strClusterCons d (fuse p x l r) c' eq
  with bindJust (strCluster d l) (λ l' → strCluster d r >>= λ r' → just (fuse p x l' r')) eq
... | l' , e1 , eq2 with bindJust (strCluster d r) (λ r' → just (fuse p x l' r')) eq2
...   | r' , e2 , refl =
  cong₂ (consFusion x) (strClusterCons d l l' e1) (strClusterCons d r r' e2)

NoTrue : Flags → Set
NoTrue fs = (n : ℕ) → flagAt fs n ≡ false

-- the flags of the outputs of a binding that is a cluster are consumed inside it
ConsB : {Γ : ctxt} {σ : List ATy'} → Flags → K Γ σ → Set
ConsB fs (cluster c ixs) = Le fs (consVec c)
ConsB fs (var _) = NoTrue fs
ConsB fs (alet _ _) = NoTrue fs
ConsB fs unit = NoTrue fs
ConsB fs (select _) = NoTrue fs

ConsOK : {Γ : ctxt} {τ : List ATy'} → Data.List.List Flags → K Γ τ → Set
ConsOK Data.List.[] k = ⊤
ConsOK (fs Data.List.∷ fss) (alet b s) = ConsB fs b × ConsOK fss s
ConsOK (fs Data.List.∷ fss) (var _) = ⊤
ConsOK (fs Data.List.∷ fss) unit = ⊤
ConsOK (fs Data.List.∷ fss) (select _) = ⊤
ConsOK (fs Data.List.∷ fss) (cluster _ _) = ⊤

strKConsB : {y : ATy'} {Δ Δ' : ctxt} {σ : List ATy'} (d : Del y Δ Δ') (fs : Flags)
  (b : K Δ σ) (b' : K Δ' σ) → strK d b ≡ just b' → ConsB fs b → ConsB fs b'
strKConsB d fs (var p) b' eq h with mapJust var (delPtr d p) eq
... | _ , _ , refl = h
strKConsB d fs (alet {σ = σ} b s) b' eq h
  with bindJust (strK d b) (λ b' → strK (delPrefix σ d) s >>= λ s' → just (alet b' s')) eq
... | b'' , e1 , eq2 with bindJust (strK (delPrefix σ d) s) (λ s' → just (alet b'' s')) eq2
...   | s' , e2 , refl = h
strKConsB d fs unit .unit refl h = h
strKConsB d fs (select ixs) b' eq h with mapJust select (strAll d ixs) eq
... | _ , _ , refl = h
strKConsB d fs (cluster c ixs) b' eq h
  with bindJust (strCluster d c) (λ c' → strAll d ixs >>= λ ixs' → just (cluster c' ixs')) eq
... | c' , e1 , eq2 with bindJust (strAll d ixs) (λ ixs' → just (cluster c' ixs')) eq2
...   | ixs' , e2 , refl rewrite strClusterCons d c c' e1 = h

strKCons : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} (d : Del y Δ Δ') (fss : Data.List.List Flags)
  (k : K Δ τ) (k' : K Δ' τ) → strK d k ≡ just k' → ConsOK fss k → ConsOK fss k'
strKCons d Data.List.[] k k' eq h = tt
strKCons d (fs Data.List.∷ fss) (alet {σ = σ} b s) k' eq (hb , hs)
  with bindJust (strK d b) (λ b' → strK (delPrefix σ d) s >>= λ s' → just (alet b' s')) eq
... | b' , e1 , eq2 with bindJust (strK (delPrefix σ d) s) (λ s' → just (alet b' s')) eq2
...   | s' , e2 , refl = strKConsB d fs b b' e1 hb , strKCons (delPrefix σ d) fss s s' e2 hs
strKCons d (fs Data.List.∷ fss) (var p) k' eq h with mapJust var (delPtr d p) eq
... | _ , _ , refl = tt
strKCons d (fs Data.List.∷ fss) unit .unit refl h = tt
strKCons d (fs Data.List.∷ fss) (select ixs) k' eq h with mapJust select (strAll d ixs) eq
... | _ , _ , refl = tt
strKCons d (fs Data.List.∷ fss) (cluster c ixs) k' eq h
  with bindJust (strCluster d c) (λ c' → strAll d ixs >>= λ ixs' → just (cluster c' ixs')) eq
... | c' , e1 , eq2 with bindJust (strAll d ixs) (λ ixs' → just (cluster c' ixs')) eq2
...   | ixs' , e2 , refl = tt

noTrueNothing : (σ : List ATy') (fs : Flags) → NoTrue fs → firstFlagged σ fs ≡ nothing
noTrueNothing ε fs nt = refl
noTrueNothing (x ◅ xs) Data.List.[] nt = refl
noTrueNothing (x ◅ xs) (true Data.List.∷ bs) nt = trueNotFalse (nt zero)
noTrueNothing (x ◅ xs) (false Data.List.∷ bs) nt =
  cong (map (λ { ((y , ys , d) , bs') → (y , x ◅ ys , delThere d) , (false Data.List.∷ bs') }))
    (noTrueNothing xs bs (λ n → nt (suc n)))

-- the result of pruning a let: what the rest of the program needs to know
PrunedOK : {Γ : ctxt} {τ : List ATy'} → Flags → Data.List.List Flags → Pruned Γ τ → Set
PrunedOK fl fss (σ'' , b'' , s'') =
  Σ Flags (λ fs'' → SafeK (fit (listLen σ'') fs'' Data.List.++ fl) fss s'' × ConsOK fss s'')

flagEqLemma : {y : ATy'} {σ σ' : List ATy'} (d : Del y σ σ') (fs fs' fl : Flags) →
  flagAt fs (delDepth d) ≡ true → fs' ≡ delFlag (delDepth d) fs →
  delFlag (delDepth d) (fit (listLen σ) fs Data.List.++ fl) ≡ fit (listLen σ') fs' Data.List.++ fl
flagEqLemma d fs fs' fl h refl = stepFit d fs fl h

leAfter : {Γ : ctxt} {τc : ATy} {y : ATy'} {σ' : List ATy'} (d : Del y (AOut τc) σ')
  (fs fs' : Flags) (c : Cluster Γ τc) (c' : Cluster Γ (AIn τc ≡> σ')) →
  fs' ≡ delFlag (delDepth d) fs → consVec c' ≡ delFlag (delDepth d) (consVec c) →
  Le fs (consVec c) → Le fs' (consVec c')
leAfter d fs fs' c c' refl ce le =
  subst (Le (delFlag (delDepth d) fs)) (sym ce) (LeDel (delDepth d) {fs} {consVec c} le)

pruneUnfold : {Γ : ctxt} {τc : ATy} {τ : List ATy'} {y : ATy'} {σ' : List ATy'} (f : ℕ)
  (fs fs' : Flags) (c : Cluster Γ τc) (ixs : AllIn Γ (AIn τc)) (s : K (AOut τc ◅◅ Γ) τ)
  (d : Del y (AOut τc) σ') (c' : Cluster Γ (AIn τc ≡> σ')) (s' : K (σ' ◅◅ Γ) τ) →
  firstFlagged (AOut τc) fs ≡ just ((y , σ' , d) , fs') →
  dropCluster d c ≡ just c' → strK (delAppendRight d) s ≡ just s' →
  pruneAlet (suc f) fs (cluster c ixs) s ≡ pruneAlet f fs' (cluster c' ixs) s'
pruneUnfold f fs fs' c ixs s d c' s' ff e1 e2 rewrite ff | e1 | e2 = refl

pruneAletTotalC : {Γ : ctxt} {τc : ATy} {τ : List ATy'} (f : ℕ) (fs fl : Flags)
  (fss : Data.List.List Flags) (c : Cluster Γ τc) (ixs : AllIn Γ (AIn τc))
  (s : K (AOut τc ◅◅ Γ) τ) →
  listLen (AOut τc) ≤ f → Le fs (consVec c) →
  SafeK (fit (listLen (AOut τc)) fs Data.List.++ fl) fss s → ConsOK fss s →
  Σ (Pruned Γ τ) (λ r → pruneAlet f fs (cluster c ixs) s ≡ just r × PrunedOK fl fss r)
pruneAletTotalC {τc = τc} f fs fl fss c ixs s le lc safe cons
  with firstFlagged (AOut τc) fs in ff
... | nothing = (AOut τc , cluster c ixs , s) , refl , fs , safe , cons
pruneAletTotalC zero fs fl fss c ixs s le lc safe cons | just ((y , σ' , d) , fs')
  with subst (_≤ 0) (delLen d) le
... | ()
pruneAletTotalC {τc = τc} (suc f) fs fl fss c ixs s le lc safe cons | just ((y , σ' , d) , fs')
  with firstFlaggedInfo (AOut τc) fs y σ' d fs' ff
... | h1 , fsEq
  with dropClusterCons d c (lc (delDepth d) h1)
     | strKTotal (delAppendRight d) (fit (listLen (AOut τc)) fs Data.List.++ fl) fss s
         (trans (cong (flagAt (fit (listLen (AOut τc)) fs Data.List.++ fl)) (delDepthAppendRight d))
                (flagAtDelFit d fs fl h1))
         safe
... | c' , e1 , consEq | s' , e2 with subst (_≤ suc f) (delLen d) le
...   | s≤s le'
  with pruneAletTotalC f fs' fl fss c' ixs s' le'
         (leAfter d fs fs' c c' fsEq consEq lc)
         (transportSafe {gs = fss} {k = s'}
            (trans (cong (λ k → delFlag k (fit (listLen (AOut τc)) fs Data.List.++ fl))
                                  (delDepthAppendRight d))
                               (flagEqLemma d fs fs' fl h1 fsEq))
            (strKSafe (delAppendRight d) (fit (listLen (AOut τc)) fs Data.List.++ fl) fss s s' e2 safe))
         (strKCons (delAppendRight d) fss s s' e2 cons)
...     | r , eqr , ok rewrite e1 | e2 = r , eqr , ok

pruneAletTotal : {Γ : ctxt} {σ τ : List ATy'} (f : ℕ) (fs fl : Flags) (fss : Data.List.List Flags)
  (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) → listLen σ ≤ f → ConsB fs b →
  SafeK (fit (listLen σ) fs Data.List.++ fl) fss s → ConsOK fss s →
  Σ (Pruned Γ τ) (λ r → pruneAlet f fs b s ≡ just r × PrunedOK fl fss r)
pruneAletTotal f fs fl fss (cluster c ixs) s le lc safe cons =
  pruneAletTotalC f fs fl fss c ixs s le lc safe cons
pruneAletTotal {σ = σ} f fs fl fss (var p) s le nt safe cons
  rewrite noTrueNothing σ fs nt = (σ , var p , s) , refl , fs , safe , cons
pruneAletTotal {σ = σ} f fs fl fss (alet b b2) s le nt safe cons
  rewrite noTrueNothing σ fs nt = (σ , alet b b2 , s) , refl , fs , safe , cons
pruneAletTotal {σ = σ} f fs fl fss unit s le nt safe cons
  rewrite noTrueNothing σ fs nt = (σ , unit , s) , refl , fs , safe , cons
pruneAletTotal {σ = σ} f fs fl fss (select ixs) s le nt safe cons
  rewrite noTrueNothing σ fs nt = (σ , select ixs , s) , refl , fs , safe , cons

dropFusedAwayWithTotal : {Γ : ctxt} {τ : List ATy'} (fss : Data.List.List Flags) (fl : Flags)
  (k : K Γ τ) → SafeK fl fss k → ConsOK fss k →
  Σ (K Γ τ) (λ k' → dropFusedAwayWith fss k ≡ just k')
dropFusedAwayWithTotal Data.List.[] fl k safe cons = k , refl
dropFusedAwayWithTotal (fs Data.List.∷ fss) fl (alet {σ = σ} b s) (sb , ss) (hb , hs)
  with pruneAletTotal (listLen σ) fs fl fss b s ≤-refl hb ss hs
... | (σ'' , b'' , s'') , eq , fs'' , safe'' , cons''
  with dropFusedAwayWithTotal fss (fit (listLen σ'') fs'' Data.List.++ fl) s'' safe'' cons''
... | s''' , e =
  alet b'' s''' ,
  trans (bindEq (pruneAlet (listLen σ) fs b s) _ eq) (bindEq (dropFusedAwayWith fss s'') _ e)
dropFusedAwayWithTotal (fs Data.List.∷ fss) fl (var p) safe cons = var p , refl
dropFusedAwayWithTotal (fs Data.List.∷ fss) fl unit safe cons = unit , refl
dropFusedAwayWithTotal (fs Data.List.∷ fss) fl (select ixs) safe cons = select ixs , refl
dropFusedAwayWithTotal (fs Data.List.∷ fss) fl (cluster c ixs) safe cons = cluster c ixs , refl
