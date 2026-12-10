module Fusion.Internal.DropCount where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing; map; _>>=_)
import Data.List
open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Correctness using (listLen; manifestArrays)
open import Fusion.Internal.LivenessSound using (mapJust; bindJust)
import Fusion.Internal.Liveness as Liveness

-- the number of unflagged entries (the entries that survive pruning)
zeros : Data.List.List Bool → ℕ
zeros Data.List.[] = zero
zeros (true Data.List.∷ bs) = zeros bs
zeros (false Data.List.∷ bs) = suc (zeros bs)

-- the flags of each pruned let line up with the arrays it binds
LetsOK : {Γ : ctxt} {τ : List ATy'} → Data.List.List (Data.List.List Bool) → K Γ τ → Set
LetsOK Data.List.[] k = ⊤
LetsOK (fs Data.List.∷ fss) (alet {σ = σ} b s) =
  (manifestArrays b ≡ listLen σ) × (Data.List.length fs ≡ listLen σ) × LetsOK fss s
LetsOK (fs Data.List.∷ fss) k = ⊤

-- the arrays that the program makes manifest once every let has been pruned
kept : {Γ : ctxt} {τ : List ATy'} → Data.List.List (Data.List.List Bool) → K Γ τ → ℕ
kept Data.List.[] k = manifestArrays k
kept (fs Data.List.∷ fss) (alet b s) = zeros fs + kept fss s
kept (fs Data.List.∷ fss) k = manifestArrays k

mapNothing : {A B : Set} (g : A → B) (m : Maybe A) → map g m ≡ nothing → m ≡ nothing
mapNothing g nothing eq = refl
mapNothing g (just x) ()

-- when nothing is flagged, every remaining entry is unflagged
ffNothing : (σ : List ATy') (fs : Data.List.List Bool) →
  Liveness.firstFlagged σ fs ≡ nothing → Data.List.length fs ≡ listLen σ → zeros fs ≡ listLen σ
ffNothing ε Data.List.[] eq _ = refl
ffNothing ε (_ Data.List.∷ _) _ ()
ffNothing (x ◅ xs) Data.List.[] eq ()
ffNothing (x ◅ xs) (true Data.List.∷ bs) () _
ffNothing (x ◅ xs) (false Data.List.∷ bs) eq lf =
  cong suc (ffNothing xs bs (mapNothing _ _ eq) (NP.suc-injective lf))

-- when something is flagged, the removal keeps the unflagged count and the length
ffJust : (σ : List ATy') (fs : Data.List.List Bool) {y : ATy'} {σ' : List ATy'}
  (d : Liveness.Del y σ σ') {fs' : Data.List.List Bool} →
  Liveness.firstFlagged σ fs ≡ just ((y , σ' , d) , fs') →
  Data.List.length fs ≡ listLen σ → (zeros fs ≡ zeros fs') × (Data.List.length fs' ≡ listLen σ')
ffJust ε fs d ()
ffJust (x ◅ xs) Data.List.[] d ()
ffJust (x ◅ xs) (true Data.List.∷ bs) d refl lf = refl , NP.suc-injective lf
ffJust (x ◅ xs) (false Data.List.∷ bs) {y} {σ'} d eq lf
  with mapJust (λ { ((y' , ys , d') , bs') → (y' , x ◅ ys , Liveness.delThere d') , (false Data.List.∷ bs') })
         (Liveness.firstFlagged xs bs) eq
... | ((y' , ys , d') , bs') , e , refl
  with ffJust xs bs d' e (NP.suc-injective lf)
... | zb , lb = cong suc zb , cong suc lb

-- stripping the body of a let keeps its manifest arrays and its flags
manifest-strK : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} (d : Liveness.Del y Δ Δ') (k : K Δ τ) (k' : K Δ' τ) →
  Liveness.strK d k ≡ just k' → manifestArrays k' ≡ manifestArrays k
manifest-strK d (var p) k' eq with mapJust var (Liveness.delPtr d p) eq
... | p' , _ , refl = refl
manifest-strK d (alet {σ = σ} b s) k' eq
  with bindJust (Liveness.strK d b) (λ b' → Liveness.strK (Liveness.delPrefix σ d) s >>= λ s' → just (alet b' s')) eq
... | b' , eb , eq2
  with bindJust (Liveness.strK (Liveness.delPrefix σ d) s) (λ s' → just (alet b' s')) eq2
... | s' , es , refl =
  trans (cong₂' (manifest-strK d b b' eb) (manifest-strK (Liveness.delPrefix σ d) s s' es)) refl
  where
    cong₂' : {a a' c c' : ℕ} → a ≡ a' → c ≡ c' → a + c ≡ a' + c'
    cong₂' refl refl = refl
manifest-strK d unit k' refl = refl
manifest-strK d (select ixs) k' eq with mapJust select (Liveness.strAll d ixs) eq
... | ixs' , _ , refl = refl
manifest-strK d (cluster c ixs) k' eq
  with bindJust (Liveness.strCluster d c) (λ c' → Liveness.strAll d ixs >>= λ ixs' → just (cluster c' ixs')) eq
... | c' , _ , eq2
  with bindJust (Liveness.strAll d ixs) (λ ixs' → just (cluster c' ixs')) eq2
... | ixs' , _ , refl = refl

-- stripping a body keeps its flags valid, and the number of kept arrays under every flag list
strK-inv : {y : ATy'} {Δ Δ' : ctxt} {τ : List ATy'} (d : Liveness.Del y Δ Δ')
  (fss : Data.List.List (Data.List.List Bool)) (k : K Δ τ) (k' : K Δ' τ) →
  Liveness.strK d k ≡ just k' → LetsOK fss k → LetsOK fss k' × (kept fss k' ≡ kept fss k)
strK-inv d Data.List.[] k k' eq _ = tt , manifest-strK d k k' eq
strK-inv d (fs Data.List.∷ fss) (var p) k' eq _
  with mapJust var (Liveness.delPtr d p) eq
... | p' , _ , refl = tt , refl
strK-inv d (fs Data.List.∷ fss) unit k' refl _ = tt , refl
strK-inv d (fs Data.List.∷ fss) (select ixs) k' eq _
  with mapJust select (Liveness.strAll d ixs) eq
... | ixs' , _ , refl = tt , refl
strK-inv d (fs Data.List.∷ fss) (cluster c ixs) k' eq _
  with bindJust (Liveness.strCluster d c) (λ c' → Liveness.strAll d ixs >>= λ ixs' → just (cluster c' ixs')) eq
... | c' , _ , eq2
  with bindJust (Liveness.strAll d ixs) (λ ixs' → just (cluster c' ixs')) eq2
... | ixs' , _ , refl = tt , refl
strK-inv d (fs Data.List.∷ fss) (alet {σ = σ} b s) k' eq (mb , lf , ls)
  with bindJust (Liveness.strK d b) (λ b' → Liveness.strK (Liveness.delPrefix σ d) s >>= λ s' → just (alet b' s')) eq
... | b' , eb , eq2
  with bindJust (Liveness.strK (Liveness.delPrefix σ d) s) (λ s' → just (alet b' s')) eq2
... | s' , es , refl with strK-inv (Liveness.delPrefix σ d) fss s s' es ls
... | ls' , kept-eq =
  (trans (manifest-strK d b b' eb) mb , lf , ls') , cong (λ x → zeros fs + x) kept-eq

nothing≢just : {A : Set} {x : A} → _≡_ {A = Maybe A} nothing (just x) → ⊥
nothing≢just ()

-- the equations of pruneAlet on the branches that give nothing
pruneAlet-nothing : {Γ : ctxt} {σ τ : List ATy'} (f : ℕ) (fs : Data.List.List Bool)
  (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) →
  Liveness.firstFlagged σ fs ≡ nothing → Liveness.pruneAlet f fs b s ≡ just (σ , b , s)
pruneAlet-nothing f fs b s ff rewrite ff = refl

pruneAlet-zero : {Γ : ctxt} {σ τ : List ATy'} (fs : Data.List.List Bool)
  (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) {x : Liveness.DelOf σ × Data.List.List Bool} →
  Liveness.firstFlagged σ fs ≡ just x → Liveness.pruneAlet zero fs b s ≡ nothing
pruneAlet-zero fs b s ff rewrite ff = refl

-- a constructor that is not a cluster is never pruned
NC : {Γ : ctxt} {σ : List ATy'} → K Γ σ → Set
NC (cluster _ _) = ⊥
NC _ = ⊤

pruneAlet-suc-nc : {Γ : ctxt} {σ τ : List ATy'} (f : ℕ) (fs : Data.List.List Bool)
  (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) {x : Liveness.DelOf σ × Data.List.List Bool} →
  Liveness.firstFlagged σ fs ≡ just x → NC b → Liveness.pruneAlet (suc f) fs b s ≡ nothing
pruneAlet-suc-nc f fs (cluster _ _) s ff ()
pruneAlet-suc-nc f fs (var _) s ff _ rewrite ff = refl
pruneAlet-suc-nc f fs (alet _ _) s ff _ rewrite ff = refl
pruneAlet-suc-nc f fs unit s ff _ = ⊥-elim (nothing≢just ff)
pruneAlet-suc-nc f fs (select _) s ff _ rewrite ff = refl

pruneAlet-cluster : {Γ : ctxt} {τc : ATy} {τ : List ATy'} {y : ATy'} {σ' : List ATy'}
  (f : ℕ) (fs fs' : Data.List.List Bool) (c : Cluster Γ τc) (ixs : AllIn Γ (AIn τc))
  (s : K (AOut τc ◅◅ Γ) τ) (d : Liveness.Del y (AOut τc) σ') →
  Liveness.firstFlagged (AOut τc) fs ≡ just ((y , σ' , d) , fs') →
  Liveness.pruneAlet (suc f) fs (cluster c ixs) s ≡
    (Liveness.dropCluster d c >>= λ c' →
     Liveness.strK (Liveness.delAppendRight d) s >>= λ s' →
     Liveness.pruneAlet f fs' (cluster c' ixs) s')
pruneAlet-cluster f fs fs' c ixs s d ff rewrite ff
  with Liveness.dropCluster d c | Liveness.strK (Liveness.delAppendRight d) s
... | just _ | just _ = refl
... | just _ | nothing = refl
... | nothing | _ = refl

-- what pruneAlet guarantees on the branch where nothing is flagged
pruneAlet-inv-nothing : {Γ : ctxt} {σ τ : List ATy'} (f : ℕ) (fs : Data.List.List Bool)
  (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) {σ'' : List ATy'} {b'' : K Γ σ''} {s'' : K (σ'' ◅◅ Γ) τ} →
  Liveness.pruneAlet f fs b s ≡ just (σ'' , b'' , s'') →
  Data.List.length fs ≡ listLen σ → manifestArrays b ≡ listLen σ →
  Liveness.firstFlagged σ fs ≡ nothing →
  (manifestArrays b'' ≡ zeros fs) × ((fss : Data.List.List (Data.List.List Bool)) →
    LetsOK fss s → LetsOK fss s'' × (kept fss s'' ≡ kept fss s))
pruneAlet-inv-nothing f fs b s eq lf mb ff with trans (sym (pruneAlet-nothing f fs b s ff)) eq
... | refl = trans mb (sym (ffNothing _ fs ff lf)) , λ _ ls → ls , refl

-- pruneAlet on a let whose first flagged array is found, by the constructor of the cluster
-- pruning with zero fuel never succeeds when something is flagged
pruneAlet-zero-⊥ : {Γ : ctxt} {σ τ : List ATy'} (fs : Data.List.List Bool)
  (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) {x : Liveness.DelOf σ × Data.List.List Bool}
  {σ'' : List ATy'} {b'' : K Γ σ''} {s'' : K (σ'' ◅◅ Γ) τ} →
  Liveness.firstFlagged σ fs ≡ just x → Liveness.pruneAlet zero fs b s ≡ just (σ'' , b'' , s'') → ⊥
pruneAlet-zero-⊥ fs b s ff eq = nothing≢just (trans (sym (pruneAlet-zero fs b s ff)) eq)

-- case split on the first flagged array, without rewriting the goal
ffCase : {A P : Set} (m : Maybe A) → (m ≡ nothing → P) → ((x : A) → m ≡ just x → P) → P
ffCase nothing h1 _ = h1 refl
ffCase (just x) _ h2 = h2 x refl

mutual
  pruneAlet-inv-suc-just : {Γ : ctxt} {σ τ : List ATy'} (f : ℕ) (fs : Data.List.List Bool)
    (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) {y : ATy'} {σ' : List ATy'} {d : Liveness.Del y σ σ'}
    {fs' : Data.List.List Bool} {σ'' : List ATy'} {b'' : K Γ σ''} {s'' : K (σ'' ◅◅ Γ) τ} →
    Liveness.firstFlagged σ fs ≡ just ((y , σ' , d) , fs') →
    Liveness.pruneAlet (suc f) fs b s ≡ just (σ'' , b'' , s'') →
    Data.List.length fs ≡ listLen σ → manifestArrays b ≡ listLen σ →
    (manifestArrays b'' ≡ zeros fs) × ((fss : Data.List.List (Data.List.List Bool)) →
      LetsOK fss s → LetsOK fss s'' × (kept fss s'' ≡ kept fss s))
  pruneAlet-inv-suc-just f fs (var p) s ff eq lf mb =
    ⊥-elim (nothing≢just (trans (sym (pruneAlet-suc-nc f fs (var p) s ff tt)) eq))
  pruneAlet-inv-suc-just f fs (alet b1 b2) s ff eq lf mb =
    ⊥-elim (nothing≢just (trans (sym (pruneAlet-suc-nc f fs (alet b1 b2) s ff tt)) eq))
  pruneAlet-inv-suc-just f fs unit s ff eq lf mb =
    ⊥-elim (nothing≢just (trans (sym (pruneAlet-suc-nc f fs unit s ff tt)) eq))
  pruneAlet-inv-suc-just f fs (select ixs) s ff eq lf mb =
    ⊥-elim (nothing≢just (trans (sym (pruneAlet-suc-nc f fs (select ixs) s ff tt)) eq))
  pruneAlet-inv-suc-just f fs (cluster {_} {τc} c ixs) s {y} {σ'} {d} ff eq lf mb
    with bindJust (Liveness.dropCluster d c)
           (λ c' → Liveness.strK (Liveness.delAppendRight d) s >>= λ s' →
                   Liveness.pruneAlet f _ (cluster c' ixs) s')
           (trans (sym (pruneAlet-cluster f fs _ c ixs s d ff)) eq)
  ... | c' , e1 , eq2
    with bindJust (Liveness.strK (Liveness.delAppendRight d) s)
           (λ s' → Liveness.pruneAlet f _ (cluster c' ixs) s') eq2
  ... | s' , e2 , eq3
    with ffJust _ fs d ff lf
  ... | zfs , lfs'
    with pruneAlet-inv f _ (cluster c' ixs) s' eq3 lfs' refl
  ... | ih1 , ih2 =
    trans ih1 (sym zfs) , λ fss ls →
    let ls' , kept-eq = strK-inv (Liveness.delAppendRight d) fss s s' e2 ls
        ls'' , ke2 = ih2 fss ls'
    in ls'' , trans ke2 kept-eq

  pruneAlet-inv : {Γ : ctxt} {σ τ : List ATy'} (f : ℕ) (fs : Data.List.List Bool)
    (b : K Γ σ) (s : K (σ ◅◅ Γ) τ) {σ'' : List ATy'} {b'' : K Γ σ''} {s'' : K (σ'' ◅◅ Γ) τ} →
    Liveness.pruneAlet f fs b s ≡ just (σ'' , b'' , s'') →
    Data.List.length fs ≡ listLen σ → manifestArrays b ≡ listLen σ →
    (manifestArrays b'' ≡ zeros fs) × ((fss : Data.List.List (Data.List.List Bool)) →
      LetsOK fss s → LetsOK fss s'' × (kept fss s'' ≡ kept fss s))
  pruneAlet-inv {σ = σ} zero fs b s eq lf mb = ffCase (Liveness.firstFlagged σ fs)
    (λ ff → pruneAlet-inv-nothing zero fs b s eq lf mb ff)
    (λ x ff → ⊥-elim (pruneAlet-zero-⊥ fs b s ff eq))
  pruneAlet-inv {σ = σ} (suc f) fs b s eq lf mb = ffCase (Liveness.firstFlagged σ fs)
    (λ ff → pruneAlet-inv-nothing (suc f) fs b s eq lf mb ff)
    (λ x ff → pruneAlet-inv-suc-just f fs b s ff eq lf mb)

-- the flags of a whole program: the kept arrays of every let are counted in order
dropFusedAwayWith-inv : {Γ : ctxt} {τ : List ATy'} (fss : Data.List.List (Data.List.List Bool))
  (k : K Γ τ) {k' : K Γ τ} → Liveness.dropFusedAwayWith fss k ≡ just k' →
  LetsOK fss k → manifestArrays k' ≡ kept fss k
dropFusedAwayWith-inv Data.List.[] k refl _ = refl
dropFusedAwayWith-inv (fs Data.List.∷ fss) (var p) refl _ = refl
dropFusedAwayWith-inv (fs Data.List.∷ fss) unit refl _ = refl
dropFusedAwayWith-inv (fs Data.List.∷ fss) (select ixs) refl _ = refl
dropFusedAwayWith-inv (fs Data.List.∷ fss) (cluster c ixs) refl _ = refl
dropFusedAwayWith-inv (fs Data.List.∷ fss) (alet {σ = σ} b s) eq (mb , lf , ls)
  with bindJust (Liveness.pruneAlet (Liveness.listLen σ) fs b s)
         (λ { (σ'' , b'' , s'') → Liveness.dropFusedAwayWith fss s'' >>= λ s''' → just (alet b'' s''') }) eq
... | (σ'' , b'' , s'') , ep , ek
  with bindJust (Liveness.dropFusedAwayWith fss s'') (λ s''' → just (alet b'' s''')) ek
... | s''' , e4 , refl
  with pruneAlet-inv (Liveness.listLen σ) fs b s ep lf mb
... | mb'' , rest
  with rest fss ls
... | ls'' , ke = cong₂ _+_ mb'' (trans (dropFusedAwayWith-inv fss s'' e4 ls'') ke)
