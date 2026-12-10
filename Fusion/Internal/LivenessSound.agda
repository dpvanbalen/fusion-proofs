module Fusion.Internal.LivenessSound where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing; map; _>>=_)
import Data.List
open import Data.Bool using (Bool)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; proj₁; proj₂)
open import Function.Base using (_∘_; case_of_)
open import Data.Star.Decoration using (↦; _◅◅◅_)
open import Data.Star.Environment using (lookup)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Data.Unit using (tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Internal.Liveness

-- helpers on Maybe
bindJust : {A B : Set} (m : Maybe A) (k : A → Maybe B) {y : B} →
  (m >>= k) ≡ just y → Σ A (λ x → m ≡ just x × k x ≡ just y)
bindJust (just x) k eq = x , refl , eq
bindJust nothing k ()

mapJust : {A B : Set} (f : A → B) (m : Maybe A) {y : B} →
  map f m ≡ just y → Σ A (λ x → m ≡ just x × f x ≡ y)
mapJust f (just x) refl = x , refl , refl

-- deleting an entry of an environment, and of a list of values
delEnv : {y : ATy'} {Δ Δ' : ctxt} → Del y Δ Δ' → Environment Δ → Environment Δ'
delEnv delHere (↦ r ◅ rs) = rs
delEnv (delThere d) (↦ r ◅ rs) = ↦ r ◅ delEnv d rs

delValues : {y : ATy'} {σ σ' : List ATy'} → Del y σ σ' → fromATy'L σ → fromATy'L σ'
delValues delHere (v , vs) = vs
delValues (delThere d) (v , vs) = v , delValues d vs

-- a renamed pointer reads the same value in the environment without the deleted entry
delPtrSound : {y x : ATy'} {Δ Δ' : ctxt} (d : Del y Δ Δ') (env : Environment Δ)
  (p : x ∈ Δ) (q : x ∈ Δ') → delPtr d p ≡ just q →
  lookup ATy' (delEnv d env) q ≡ lookup ATy' env p
delPtrSound delHere (↦ r ◅ rs) (done refl ◅ ε) q ()
delPtrSound delHere (↦ r ◅ rs) (step _ ◅ p) q refl = refl
delPtrSound (delThere d) (↦ r ◅ rs) (done refl ◅ ε) q refl = refl
delPtrSound (delThere d) (↦ r ◅ rs) (step _ ◅ p) q eq
  with mapJust (λ q' → step _ ◅ q') (delPtr d p) eq
... | q' , e , refl = delPtrSound d rs p q' e

delEnvPrefix : {y : ATy'} {Δ Δ' : ctxt} (σ : List ATy') (d : Del y Δ Δ')
  (vs : fromATy'L σ) (env : Environment Δ) →
  delEnv (delPrefix σ d) (toEnv vs ◅◅◅ env) ≡ toEnv vs ◅◅◅ delEnv d env
delEnvPrefix ε d tt env = refl
delEnvPrefix (x ◅ σ) d (v , vs) env = cong (↦ v ◅_) (delEnvPrefix σ d vs env)

delEnvAppendRight : {y : ATy'} {σ σ' Γ : ctxt} (d : Del y σ σ') (vs : fromATy'L σ) (env : Environment Γ) →
  delEnv (delAppendRight d) (toEnv vs ◅◅◅ env) ≡ toEnv (delValues d vs) ◅◅◅ env
delEnvAppendRight delHere (v , vs) env = refl
delEnvAppendRight (delThere d) (v , vs) env = cong (↦ v ◅_) (delEnvAppendRight d vs env)

-- strengthening preserves the meaning
strEOpSound : {y : ATy'} {Δ Δ' : ctxt} {a : ETy} (d : Del y Δ Δ') (env : Environment Δ)
  (f : EOp Δ a) (f' : EOp Δ' a) → strEOp d f ≡ just f' →
  ⟦ f' ⟧ₑ (delEnv d env) ≡ ⟦ f ⟧ₑ env
strEOpSound d env (prim x) f' refl = refl
strEOpSound d env (idx p i) f' eq
  with bindJust (delPtr d p) (λ p' → strEOp d i >>= λ i' → just (idx p' i')) eq
... | p' , e1 , eq2 with bindJust (strEOp d i) (λ i' → just (idx p' i')) eq2
...   | i' , e2 , refl =
  cong₂ readArr (delPtrSound d env p p' e1) (strEOpSound d env i i' e2)

strOpSound : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} (d : Del y Δ Δ') (env : Environment Δ)
  (o : Op Δ τ) (o' : Op Δ' τ) → strOp d o ≡ just o' →
  ⟦ o' ⟧ₒ (delEnv d env) ≡ ⟦ o ⟧ₒ env
strOpSound d env (Map f) o' eq with mapJust Map (strEOp d f) eq
... | f' , e , refl =
  cong (λ g → λ { ((n , xs) , tt) → (n , g ∘ xs) , tt }) (strEOpSound d env f f' e)
strOpSound d env (Generate n f) o' eq
  with bindJust (strEOp d n) (λ n' → strEOp d f >>= λ f' → just (Generate n' f')) eq
... | n' , e1 , eq2 with bindJust (strEOp d f) (λ f' → just (Generate n' f')) eq2
...   | f' , e2 , refl =
  cong₂ (λ m g → λ { tt → (m , g) , tt }) (strEOpSound d env n n' e1) (strEOpSound d env f f' e2)
strOpSound d env Gather .Gather refl = refl

strAllSound : {y : ATy'} {Δ Δ' : ctxt} {τs : List ATy'} (d : Del y Δ Δ') (env : Environment Δ)
  (ixs : AllIn Δ τs) (ixs' : AllIn Δ' τs) → strAll d ixs ≡ just ixs' →
  idxAll (delEnv d env) ixs' ≡ idxAll env ixs
strAllSound d env all[] ixs' refl = refl
strAllSound d env (all∷ p ps) ixs' eq
  with bindJust (delPtr d p) (λ p' → strAll d ps >>= λ ps' → just (all∷ p' ps')) eq
... | p' , e1 , eq2 with bindJust (strAll d ps) (λ ps' → just (all∷ p' ps')) eq2
...   | ps' , e2 , refl =
  cong₂ _,_ (delPtrSound d env p p' e1) (strAllSound d env ps ps' e2)

strClusterSound : {y : ATy'} {Δ Δ' : ctxt} {τ : ATy} (d : Del y Δ Δ') (env : Environment Δ)
  (c : Cluster Δ τ) (c' : Cluster Δ' τ) → strCluster d c ≡ just c' →
  ⟦ c' ⟧ₓ (delEnv d env) ≡ ⟦ c ⟧ₓ env
strClusterSound d env (sop o) c' eq with mapJust sop (strOp d o) eq
... | o' , e , refl = strOpSound d env o o' e
strClusterSound d env (fuse p x l r) c' eq
  with bindJust (strCluster d l) (λ l' → strCluster d r >>= λ r' → just (fuse p x l' r')) eq
... | l' , e1 , eq2 with bindJust (strCluster d r) (λ r' → just (fuse p x l' r')) eq2
...   | r' , e2 , refl =
  cong₂ (λ lf rf → λ ti →
          let lo = lf (⟦ x ⟧li ti)
              ro = rf (permute' p (⟦ x ⟧ri ti lo))
          in ⟦ x ⟧to lo ro)
        (strClusterSound d env l l' e1) (strClusterSound d env r r' e2)

strKSound : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} (d : Del y Δ Δ') (env : Environment Δ)
  (k : K Δ τ) (k' : K Δ' τ) → strK d k ≡ just k' →
  ⟦ k' ⟧ₖ (delEnv d env) ≡ ⟦ k ⟧ₖ env
strKSound d env (var p) k' eq with mapJust var (delPtr d p) eq
... | p' , e , refl = cong (λ z → z , tt) (delPtrSound d env p p' e)
strKSound d env (alet {σ = σ} b s) k' eq
  with bindJust (strK d b) (λ b' → strK (delPrefix σ d) s >>= λ s' → just (alet b' s')) eq
... | b' , e1 , eq2 with bindJust (strK (delPrefix σ d) s) (λ s' → just (alet b' s')) eq2
...   | s' , e2 , refl =
  trans
    (cong (λ E → ⟦ s' ⟧ₖ E)
      (cong₂ (λ vs E → toEnv vs ◅◅◅ E) (strKSound d env b b' e1) refl))
    (trans
      (cong (λ E → ⟦ s' ⟧ₖ E) (sym (delEnvPrefix σ d (⟦ b ⟧ₖ env) env)))
      (strKSound (delPrefix σ d) (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env) s s' e2))
strKSound d env unit .unit refl = refl
strKSound d env (select ixs) k' eq with mapJust select (strAll d ixs) eq
... | ixs' , e , refl = strAllSound d env ixs ixs' e
strKSound d env (cluster {_} {τ} c ixs) k' eq
  with bindJust (strCluster d c) (λ c' → strAll d ixs >>= λ ixs' → just (cluster c' ixs')) eq
... | c' , e1 , eq2 with bindJust (strAll d ixs) (λ ixs' → just (cluster c' ixs')) eq2
...   | ixs' , e2 , refl =
  cong₂ (λ f xs → afun {τ} f xs) (strClusterSound d env c c' e1) (strAllSound d env ixs ixs' e2)

-- What dropIn's result computes: the same left inputs, the same right inputs (for the
-- values the producers now deliver) and the same outputs but the dropped one.
OriginSound : {y : ATy'} {li lo ri ro ti to to' : List ATy'} →
  Del y to to' → Fusion li lo ri ro ti to → Origin y li lo ri ro ti to' → Set
OriginSound {lo = lo} {ro = ro} {ti = ti} d x (viaDiag x') =
  ((t : fromATy'L ti) → ⟦ x' ⟧li t ≡ ⟦ x ⟧li t)
  × ((t : fromATy'L ti) (l : fromATy'L lo) → ⟦ x' ⟧ri t l ≡ ⟦ x ⟧ri t l)
  × ((l : fromATy'L lo) (r : fromATy'L ro) → ⟦ x' ⟧to l r ≡ delValues d (⟦ x ⟧to l r))
OriginSound {lo = lo} {ro = ro} {ti = ti} d x (viaLeft dl x') =
  ((t : fromATy'L ti) → ⟦ x' ⟧li t ≡ ⟦ x ⟧li t)
  × ((t : fromATy'L ti) (l : fromATy'L lo) → ⟦ x' ⟧ri t (delValues dl l) ≡ ⟦ x ⟧ri t l)
  × ((l : fromATy'L lo) (r : fromATy'L ro) →
       ⟦ x' ⟧to (delValues dl l) r ≡ delValues d (⟦ x ⟧to l r))
OriginSound {lo = lo} {ro = ro} {ti = ti} d x (viaRight dr x') =
  ((t : fromATy'L ti) → ⟦ x' ⟧li t ≡ ⟦ x ⟧li t)
  × ((t : fromATy'L ti) (l : fromATy'L lo) → ⟦ x' ⟧ri t l ≡ ⟦ x ⟧ri t l)
  × ((l : fromATy'L lo) (r : fromATy'L ro) →
       ⟦ x' ⟧to l (delValues dr r) ≡ delValues d (⟦ x ⟧to l r))

dropInSound : {y : ATy'} {li lo ri ro ti to to' : List ATy'} (d : Del y to to')
  (x : Fusion li lo ri ro ti to) → OriginSound d x (dropIn d x)
dropInSound () Base
dropInSound d (Vertical o f) with dropIn d f | dropInSound d f
... | viaDiag f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → cong (τ ,_) (r1 t l) }) , (λ { (τ , l) r → t1 l r })
... | viaLeft dl f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → cong (τ ,_) (r1 t l) }) , (λ { (τ , l) r → t1 l r })
... | viaRight dr f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → cong (τ ,_) (r1 t l) }) , (λ { (τ , l) r → t1 l r })
dropInSound delHere (Diagonal o f) =
  (λ t → refl) , (λ t l → refl) , (λ { (τ , l) r → refl })
dropInSound (delThere d) (Diagonal o f) with dropIn d f | dropInSound d f
... | viaDiag f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → cong (τ ,_) (r1 t l) })
     , (λ { (τ , l) r → cong (τ ,_) (t1 l r) })
... | viaLeft dl f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → cong (τ ,_) (r1 t l) })
     , (λ { (τ , l) r → cong (τ ,_) (t1 l r) })
... | viaRight dr f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → cong (τ ,_) (r1 t l) })
     , (λ { (τ , l) r → cong (τ ,_) (t1 l r) })
dropInSound d (Horizontal f) with dropIn d f | dropInSound d f
... | viaDiag f' | (l1 , r1 , t1) =
  (λ { (τ , t) → cong (τ ,_) (l1 t) }) , (λ { (τ , t) l → cong (τ ,_) (r1 t l) }) , t1
... | viaLeft dl f' | (l1 , r1 , t1) =
  (λ { (τ , t) → cong (τ ,_) (l1 t) }) , (λ { (τ , t) l → cong (τ ,_) (r1 t l) }) , t1
... | viaRight dr f' | (l1 , r1 , t1) =
  (λ { (τ , t) → cong (τ ,_) (l1 t) }) , (λ { (τ , t) l → cong (τ ,_) (r1 t l) }) , t1
dropInSound d (leftIn f) with dropIn d f | dropInSound d f
... | viaDiag f' | (l1 , r1 , t1) =
  (λ { (τ , t) → cong (τ ,_) (l1 t) }) , (λ { (τ , t) l → r1 t l }) , t1
... | viaLeft dl f' | (l1 , r1 , t1) =
  (λ { (τ , t) → cong (τ ,_) (l1 t) }) , (λ { (τ , t) l → r1 t l }) , t1
... | viaRight dr f' | (l1 , r1 , t1) =
  (λ { (τ , t) → cong (τ ,_) (l1 t) }) , (λ { (τ , t) l → r1 t l }) , t1
dropInSound d (rightIn f) with dropIn d f | dropInSound d f
... | viaDiag f' | (l1 , r1 , t1) =
  (λ { (τ , t) → l1 t }) , (λ { (τ , t) l → cong (τ ,_) (r1 t l) }) , t1
... | viaLeft dl f' | (l1 , r1 , t1) =
  (λ { (τ , t) → l1 t }) , (λ { (τ , t) l → cong (τ ,_) (r1 t l) }) , t1
... | viaRight dr f' | (l1 , r1 , t1) =
  (λ { (τ , t) → l1 t }) , (λ { (τ , t) l → cong (τ ,_) (r1 t l) }) , t1
dropInSound delHere (leftOut f) =
  (λ t → refl) , (λ t l → refl) , (λ { (τ , l) r → refl })
dropInSound (delThere d) (leftOut f) with dropIn d f | dropInSound d f
... | viaDiag f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → r1 t l }) , (λ { (τ , l) r → cong (τ ,_) (t1 l r) })
... | viaLeft dl f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → r1 t l }) , (λ { (τ , l) r → cong (τ ,_) (t1 l r) })
... | viaRight dr f' | (l1 , r1 , t1) =
  l1 , (λ t → λ { (τ , l) → r1 t l }) , (λ { (τ , l) r → cong (τ ,_) (t1 l r) })
dropInSound delHere (rightOut f) =
  (λ t → refl) , (λ t l → refl) , (λ l → λ { (τ , r) → refl })
dropInSound (delThere d) (rightOut f) with dropIn d f | dropInSound d f
... | viaDiag f' | (l1 , r1 , t1) =
  l1 , r1 , (λ l → λ { (τ , r) → cong (τ ,_) (t1 l r) })
... | viaLeft dl f' | (l1 , r1 , t1) =
  l1 , r1 , (λ l → λ { (τ , r) → cong (τ ,_) (t1 l r) })
... | viaRight dr f' | (l1 , r1 , t1) =
  l1 , r1 , (λ l → λ { (τ , r) → cong (τ ,_) (t1 l r) })

dropClusterSound : {Γ : ctxt} {τ : ATy} {y : ATy'} {outs' : List ATy'}
  (d : Del y (AOut τ) outs') (env : Environment Γ) (c : Cluster Γ τ)
  (c' : Cluster Γ (AIn τ ≡> outs')) → dropCluster d c ≡ just c' →
  (ti : fromATy'L (AIn τ)) → ⟦ c' ⟧ₓ env ti ≡ delValues d (⟦ c ⟧ₓ env ti)
dropClusterSound d env (sop o) c' ()
dropClusterSound d env (fuse p x l r) c' eq ti with dropIn d x | dropInSound d x
dropClusterSound d env (fuse p x l r) c' refl ti | viaDiag x' | (l1 , r1 , t1)
  rewrite l1 ti | r1 ti (⟦ l ⟧ₓ env (⟦ x ⟧li ti)) =
  t1 (⟦ l ⟧ₓ env (⟦ x ⟧li ti)) (⟦ r ⟧ₓ env (permute' p (⟦ x ⟧ri ti (⟦ l ⟧ₓ env (⟦ x ⟧li ti)))))
dropClusterSound d env (fuse p x l r) c' eq ti | viaLeft dl x' | (l1 , r1 , t1)
  with dropCluster dl l in e
dropClusterSound d env (fuse p x l r) c' () ti | viaLeft dl x' | (l1 , r1 , t1) | nothing
dropClusterSound d env (fuse p x l r) .(fuse p x' l' r) refl ti | viaLeft dl x' | (l1 , r1 , t1) | just l'
  rewrite l1 ti | dropClusterSound dl env l l' e (⟦ x ⟧li ti)
        | r1 ti (⟦ l ⟧ₓ env (⟦ x ⟧li ti)) =
  t1 (⟦ l ⟧ₓ env (⟦ x ⟧li ti)) (⟦ r ⟧ₓ env (permute' p (⟦ x ⟧ri ti (⟦ l ⟧ₓ env (⟦ x ⟧li ti)))))
dropClusterSound d env (fuse p x l r) c' eq ti | viaRight dr x' | (l1 , r1 , t1)
  with dropCluster dr r in e
dropClusterSound d env (fuse p x l r) c' () ti | viaRight dr x' | (l1 , r1 , t1) | nothing
dropClusterSound d env (fuse p x l r) .(fuse p x' l r') refl ti | viaRight dr x' | (l1 , r1 , t1) | just r'
  rewrite l1 ti | r1 ti (⟦ l ⟧ₓ env (⟦ x ⟧li ti))
        | dropClusterSound dr env r r' e (permute' p (⟦ x ⟧ri ti (⟦ l ⟧ₓ env (⟦ x ⟧li ti)))) =
  t1 (⟦ l ⟧ₓ env (⟦ x ⟧li ti)) (⟦ r ⟧ₓ env (permute' p (⟦ x ⟧ri ti (⟦ l ⟧ₓ env (⟦ x ⟧li ti)))))

clusterDrop : {Γ : ctxt} {τ : ATy} {y : ATy'} {outs' : List ATy'}
  (d : Del y (AOut τ) outs') (env : Environment Γ) (c : Cluster Γ τ)
  (c' : Cluster Γ (AIn τ ≡> outs')) (ixs : AllIn Γ (AIn τ)) → dropCluster d c ≡ just c' →
  ⟦ cluster c' ixs ⟧ₖ env ≡ delValues d (⟦ cluster c ixs ⟧ₖ env)
clusterDrop {τ = τ} d env c c' ixs eq =
  trans (dropClusterSound d env c c' eq (idxAll env ixs)) (cong (delValues d) (afunEta {τ} (⟦ c ⟧ₓ env) (idxAll env ixs)))
  where
    afunEta : {ty : ATy} (f : fromATy ty) (xs : fromATy'L (AIn ty)) → f xs ≡ afun {ty} f xs
    afunEta {ret _} f xs = refl
    afunEta {_ ≡> _} f xs = refl

pruneAletSound : {Γ : ctxt} {σ τ : List ATy'} (f : ℕ) (fs : Data.List.List Bool)
  (env : Environment Γ) (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) (r : Pruned Γ τ) →
  pruneAlet f fs b s ≡ just r →
  ⟦ proj₂ (proj₂ r) ⟧ₖ (toEnv (⟦ proj₁ (proj₂ r) ⟧ₖ env) ◅◅◅ env)
    ≡ ⟦ s ⟧ₖ (toEnv (⟦ b ⟧ₖ env) ◅◅◅ env)
pruneAletSound {σ = σ} f fs env b s r eq with firstFlagged σ fs
pruneAletSound f fs env b s .(_ , b , s) refl | nothing = refl
pruneAletSound zero fs env b s r () | just _
pruneAletSound (suc f) fs env (cluster {_} {τc} c ixs) s r eq | just ((y , σ' , d) , fs')
  with dropCluster d c in e1 | strK (delAppendRight d) s in e2
... | nothing | _ = case eq of λ ()
... | just c' | nothing = case eq of λ ()
... | just c' | just s' =
  trans (pruneAletSound f fs' env (cluster c' ixs) s' r eq)
    (trans
      (cong (⟦ s' ⟧ₖ) (cong (λ vs → toEnv vs ◅◅◅ env) (clusterDrop d env c c' ixs e1)))
      (trans
        (cong (⟦ s' ⟧ₖ) (sym (delEnvAppendRight d (⟦ cluster c ixs ⟧ₖ env) env)))
        (strKSound (delAppendRight d) (toEnv (⟦ cluster c ixs ⟧ₖ env) ◅◅◅ env) s s' e2)))
pruneAletSound (suc f) fs env (var _) s r () | just _
pruneAletSound (suc f) fs env (alet _ _) s r () | just _
pruneAletSound (suc f) fs env unit s r () | just _
pruneAletSound (suc f) fs env (select _) s r () | just _

dropFusedAwayWithSound : {Γ : ctxt} {τ : List ATy'}
  (fss : Data.List.List (Data.List.List Bool)) (env : Environment Γ) (k k' : K Γ τ) →
  dropFusedAwayWith fss k ≡ just k' → ⟦ k' ⟧ₖ env ≡ ⟦ k ⟧ₖ env
dropFusedAwayWithSound Data.List.[] env k .k refl = refl
dropFusedAwayWithSound (fs Data.List.∷ fss) env (alet {σ = σ} b s) k' eq
  with bindJust (pruneAlet (listLen σ) fs b s)
         (λ { (σ'' , b'' , s'') → dropFusedAwayWith fss s'' >>= λ s''' → just (alet b'' s''') }) eq
... | (σ'' , b'' , s'') , e1 , eq2
  with bindJust (dropFusedAwayWith fss s'')
         (λ s''' → just (alet b'' s''')) eq2
... | s''' , e2 , refl =
  trans (dropFusedAwayWithSound fss (toEnv (⟦ b'' ⟧ₖ env) ◅◅◅ env) s'' s''' e2)
        (pruneAletSound (listLen σ) fs env b s (σ'' , b'' , s'') e1)
dropFusedAwayWithSound (fs Data.List.∷ fss) env (var _) .(var _) refl = refl
dropFusedAwayWithSound (fs Data.List.∷ fss) env unit .unit refl = refl
dropFusedAwayWithSound (fs Data.List.∷ fss) env (select _) .(select _) refl = refl
dropFusedAwayWithSound (fs Data.List.∷ fss) env (cluster c ixs) .(cluster c ixs) refl = refl
