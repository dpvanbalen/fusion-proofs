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

-- -- utils
-- slmap : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → List A → List B
-- slmap {} {} {} {B} f as = Relation.Binary.Construct.Closure.ReflexiveTransitive.fold (Star (Relation.Binary.Construct.Constant.Const B)) (λ x xs → f x ∷ xs) []

-- just because I can type ◃ with \tw, but can't type the big one
-- _◃_ : {a : Set} → a → List a → List a
_◃_ : ∀ {A : Set} {i j k : A} {T : A → A → Set} (x : T i j) (xs : Star T j k) → Star T i k
_◃_ = _◅_ -- cons on starlist
_◃◃_ = _◅◅_ -- append on starlist
_◃◃◃_ = _◅◅◅_ -- append on environment

append-right-id : ∀ {A : Set} (xs : List A) → xs ◃◃ ε ≡ xs
append-right-id ε = refl
append-right-id (x ◅ xs) = cong (x ◅_) (append-right-id xs)

listToStar : ∀ {a} {A : Set a} {B : Set} {i : A} →
             Data.List.List B → Star (λ _ _ → B) i i
listToStar Data.List.[]       = ε
listToStar (x Data.List.∷ xs) = x ◅ listToStar xs

starToList : ∀ {a} {A : Set a} {B : Set} {i j : A} →
             Star (λ _ _ → B) i j → Data.List.List B
starToList ε = Data.List.[]
starToList (x ◅ xs) = x Data.List.∷ starToList xs

data Permutation {a : Level} {A : Set a} : List A → List A → Set a where
  perm-empty : Permutation ε ε
  perm-keep  : ∀ {x xs ys} →
               Permutation xs ys →
               Permutation (x ◅ xs) (x ◅ ys)
  perm-swap  : ∀ {x y xs} →
               Permutation (x ◅ y ◅ xs) (y ◅ x ◅ xs)
  perm-trans : ∀ {xs ys zs} →
               Permutation xs ys →
               Permutation ys zs →
               Permutation xs zs

------
-- language definitions
------
data ETy : Set where
  int : ETy
  _⇒_ : ETy → ETy → ETy

data ATy' : Set where
  arr : ETy → ATy'
  -- unt : ATy'
  -- two : ATy' → ATy' → ATy'
data ATy : Set where
  ret : List ATy' → ATy
  _≡>_ : List ATy' → List ATy' → ATy
    
fromETy : ETy → Set
fromETy int = ℕ
fromETy (x ⇒ y) = fromETy x → fromETy y
fromATy' : ATy' → Set
fromATy' (arr e) = ℕ → fromETy e -- pull array
fromATy'L : List ATy' → Set
fromATy'L ε = ⊤
fromATy'L (x ◅ xs) = fromATy' x × fromATy'L xs
Environment = Env ATy' fromATy'
ctxt = Ctxt ATy'
_∈_ : ATy' → ctxt → Set
_∈_ x y = (_∋_) ATy' y x
AIn : ATy → List ATy'
AIn (ret _) = ε
AIn (x ≡> _) = x
AOut : ATy -> List ATy'
AOut (ret x) = x
AOut (_ ≡> y) = y
fromATy : ATy → Set
fromATy xs = fromATy'L (AIn xs) → fromATy'L (AOut xs)
-- fromATy (ret x) = ⊤ → fromATy'L x
-- fromATy (x ≡> y) = fromATy'L x → fromATy'L y
afun : {ty : ATy} → fromATy ty → fromATy'L (AIn ty) → fromATy'L (AOut ty)
afun {ret _} f ⊤ = f tt
afun {x ≡> y} f xs = f xs
data AllIn (Γ : ctxt) : List ATy' → Set where -- the difference with a weakening is that this can change the order of the elements, and can duplicate them.
  all[]  : AllIn Γ ε
  all∷   : ∀ {τ x} → x ∈ Γ → AllIn Γ τ → AllIn Γ (x ◅ τ)
idxAll : {τ Γ : ctxt} → Environment Γ → AllIn Γ τ → fromATy'L τ
idxAll {ε} Γ all[] = tt
idxAll {x ◅ xs} Γ (all∷ ix ai) = lookup ATy' Γ ix , idxAll {xs} Γ ai
toEnv : {τ : ctxt} → fromATy'L τ → Environment τ
toEnv {ε} ⊤ = ε
-- toEnv {_ ◅ ε} x = ↦ x ◃ ε
toEnv {_ ◅ τ} (x , xs) = ↦ x ◃ toEnv {τ} xs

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

-- element-level expressions
data EOp : ctxt -> ETy -> Set where
  prim : {Γ : ctxt} {a : ETy} → fromETy a → EOp Γ a
  idx :  {Γ : ctxt} {a : ETy} → arr a ∈ Γ → EOp Γ int → EOp Γ a -- fusion-preventing array indexing

-- array primitives
data Op : ctxt → ATy → Set where
  Map : {Γ : ctxt} {a b : ETy}
      → EOp Γ (a ⇒ b)
      → Op Γ ((arr  a ∷ []) ≡> (arr b ∷ [] ))
  Generate : {Γ : ctxt} {a : ETy} → EOp Γ int → EOp Γ (int ⇒ a) → Op Γ (ret (arr a ∷ []))

-- pre-fusion AST
data L : ctxt → List ATy' → ℕ → Set where
  var : {τ : ATy'} {Γ : ctxt} → τ ∈ Γ → L Γ (τ ∷ []) 0
  alet : {σ τ : List ATy'} {Γ : ctxt} {i j : ℕ}
       → L Γ σ i
       → L (σ ◃◃ Γ) τ j
       → L Γ τ (i Data.Nat.+ j)
  op : {τ : ATy} {Γ : ctxt} → Op Γ τ → AllIn Γ (AIn τ) → L Γ (AOut τ) 1

data Fusion : List ATy' → List ATy' → List ATy' → List ATy' → List ATy' → List ATy' → Set where
  Base : Fusion ε ε ε ε ε ε
  Vertical : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) (x ∷ ri) ro ti to
  Diagonal : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) (x ∷ ri) ro ti (x ∷ to)
  Horizontal : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion (x ∷ li) lo (x ∷ ri) ro (x ∷ ti) to
  leftIn : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion (x ∷ li) lo ri ro (x ∷ ti) to
  rightIn : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li lo (x ∷ ri) ro (x ∷ ti) to
  leftOut : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li (x ∷ lo) ri ro ti (x ∷ to)
  rightOut : {li lo ri ro ti to : List ATy'} {x : ATy'}
           → Fusion li lo ri ro ti to
           → Fusion li lo ri (x ∷ ro) ti (x ∷ to)

leftIns : {li lo ri ro ti to li' : List ATy'} → Fusion li lo ri ro ti to → Fusion (li' ◃◃ li) lo ri ro (li' ◃◃ ti) to
leftIns {li' = ε} f = f
leftIns {li' = x ◅ xs} f = leftIn (leftIns {li' = xs} f)

rightIns : {li lo ri ro ti to ri' : List ATy'} → Fusion li lo ri ro ti to → Fusion li lo (ri' ◃◃ ri) ro (ri' ◃◃ ti) to
rightIns {ri' = ε} f = f
rightIns {ri' = x ◅ xs} f = rightIn (rightIns {ri' = xs} f)

rightOuts : {li lo ri ro ti to ro' : List ATy'} → Fusion li lo ri ro ti to → Fusion li lo ri (ro' ◃◃ ro) ti (ro' ◃◃ to)
rightOuts {ro' = ε} f = f
rightOuts {ro' = x ◅ xs} f = rightOut (rightOuts {ro' = xs} f)

leftOuts : {li lo ri ro ti to lo' : List ATy'} → Fusion li lo ri ro ti to → Fusion li (lo' ◃◃ lo) ri ro ti (lo' ◃◃ to)
leftOuts {lo' = ε} f = f
leftOuts {lo' = x ◅ xs} f = leftOut (leftOuts {lo' = xs} f)

leftInsExact :
  {lo ri ro ti to : List ATy'} →
  (xs : List ATy') →
  Fusion ε lo ri ro ti to →
  Fusion xs lo ri ro (xs ◃◃ ti) to
leftInsExact ε f = f
leftInsExact (x ◅ xs) f = leftIn (leftInsExact xs f)

rightOutsExact :
  {li lo ri ti : List ATy'} →
  (xs : List ATy') →
  Fusion li lo ri ε ti ε →
  Fusion li lo ri xs ti xs
rightOutsExact ε f = f
rightOutsExact (x ◅ xs) f = rightOut (rightOutsExact xs f)

leftOutsExact :
  {li ri ro ti to : List ATy'} →
  (xs : List ATy') →
  Fusion li ε ri ro ti to →
  Fusion li xs ri ro ti (xs ◃◃ to)
leftOutsExact ε f = f
leftOutsExact (x ◅ xs) f = leftOut (leftOutsExact xs f)

data Cluster : ctxt → ATy → Set where
  sop : {τ : ATy} {Γ : ctxt} → Op Γ τ → Cluster Γ τ
  fuse : {τₗ τᵣ τₜ : ATy} {Γ τᵣin : ctxt}
       → Permutation (AIn τᵣ) τᵣin
       → Fusion (AIn τₗ) (AOut τₗ) τᵣin (AOut τᵣ) (AIn τₜ) (AOut τₜ)
       → Cluster Γ τₗ → Cluster Γ τᵣ → Cluster Γ τₜ

-- fused AST
data K : ctxt → List ATy' → Set where
  var : {τ : ATy'} {Γ : ctxt} → τ ∈ Γ → K Γ (τ ∷ [])
  alet : {σ τ : List ATy'} {Γ : ctxt}
       → K Γ σ
       → K (σ ◃◃ Γ) τ
       → K Γ τ
  unit : {Γ : ctxt} → K Γ []
  select : {Γ : ctxt} {τ : List ATy'} → AllIn Γ τ → K Γ τ
  cluster : {Γ : ctxt} {τ : ATy} → Cluster Γ τ → AllIn Γ (AIn τ) → K Γ (AOut τ)

--------
-- interpreters
--------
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



--------------
-- utilities to analyze/traverse/build these ASTs
--------------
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

wyess : {τ Γ Δ : ctxt} → Weakening Γ Δ → Weakening (τ ◃◃ Γ) (τ ◃◃ Δ)
wyess {ε} w = w
wyess {_ ◅ _} w = wyes (wyess w)

wnos : {τ Γ Δ : ctxt} → Weakening Γ Δ → Weakening Γ (τ ◃◃ Δ)
wnos {ε} w = w
wnos {_ ◅ _} w = wno (wnos w)

wappend : {τ σ Γ Δ : ctxt} → Weakening σ τ → Weakening Γ Δ → Weakening (σ ◃◃ Γ) (τ ◃◃ Δ)
wappend wbase w = w
wappend (wyes w) w' = wyes (wappend w w')
wappend (wno w) w' = wno (wappend w w')

wappend' : {τ σ : ctxt} → Weakening τ (τ ◃◃ σ) × Weakening σ (τ ◃◃ σ)
wappend' {a ◅ τ} with wappend' {τ}
... | left , right = wyes left , wno right
wappend' {ε} = wempty , wid

wsplit : {τ Γ Δ : ctxt} → Weakening Δ (τ ◃◃ Γ) → Σ ctxt λ σ → Σ ctxt λ δ → Weakening σ τ × Weakening δ Γ × (σ ◃◃ δ ≡ Δ)
wsplit {ε} {Γ} {Δ} w = [] , Δ , wbase , w , refl
wsplit {τ ◅ _} {Γ} {Δ} (wyes w) with wsplit w
... | σ , δ , wτ , wΓ , eq = τ ∷ σ , δ , wyes wτ , wΓ , cong (_◅_ τ) eq
wsplit {τ ◅ _} {Γ} {Δ} (wno w) with wsplit w
... | σ , δ , wτ , wΓ , eq = σ , δ , wno wτ , wΓ , eq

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

weakenOp : {Γ Δ : ctxt} {τ : ATy} → Op Γ τ → Weakening Γ Δ → Op Δ τ
weakenOp (Map f) w = Map (weakenEOp f w)
weakenOp (Generate n f) w = Generate (weakenEOp n w) (weakenEOp f w)

weakenL : {Γ Δ : ctxt} {n : ℕ} {τ : List ATy'} → L Γ τ n → Weakening Γ Δ → L Δ τ n
weakenL (var x) w = var (weakenIdx x w)
weakenL (alet bnd scp) w = alet (weakenL bnd w) (weakenL scp (wyess w))
weakenL (op o ixs) w = op (weakenOp o w) (weakenAllIn ixs w)

-- minimize the environment of an EOp, Op, or L to only those elements that it uses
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

strongestAllIn : {Γ : ctxt} {τ : List ATy'} → AllIn Γ τ → Σ ctxt λ γ → AllIn γ τ × Weakening γ Γ
strongestAllIn all[] = [] , all[] , wempty
strongestAllIn (all∷ ix ai) with strongestAllIn ai
... | Γ' , ai' , w with wboth (ixw ix) w
... | Δ , wb , wl , wr = Δ , all∷ (weakenIdx (done refl ◅ ε) wl) (weakenAllIn ai' wr) , wb

strongestL : {Γ : ctxt} {n : ℕ} {τ : List ATy'} → L Γ τ n → Σ ctxt λ γ → L γ τ n × Weakening γ Γ
strongestL (var {τ} ix) = τ ∷ [] , var (done refl ◅ ε) , ixw ix
strongestL (alet bnd scp) with strongestL bnd | strongestL scp
... | Γb , b , wb | Γs , s , ws with wsplit ws
... | σ , δ , whead , wtail , refl with wboth wb wtail
... | Θ , wb , wl , wr = Θ , alet (weakenL b wl) (weakenL s (wappend whead wr)) , wb
strongestL (op o ixs) with strongestOp o | strongestAllIn ixs
... | Γ , o' , wo | Δ , ixs' , wxs with wboth wo wxs
... | Θ , wb , wl , wr = Θ , op (weakenOp o' wl) (weakenAllIn ixs' wr) , wb

lookupOpWithInputs :
  {Γ : ctxt} {n : ℕ} {τ : List ATy'} →
  (l : L Γ τ n) → Fin n →
  Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)
lookupOpWithInputs (alet {i = i} bnd scp) ix with splitAt i ix
... | inj₁ j = lookupOpWithInputs bnd j
... | inj₂ j = lookupOpWithInputs scp j
lookupOpWithInputs (op {τ = τ} {Γ = Γ} o ixs) zero = Γ , τ , o , ixs

lookupOp : {Γ : ctxt} {n : ℕ} {τ : List ATy'} → L Γ τ n → Fin n → Σ ctxt (Σ ATy ∘ Op)
lookupOp l ix =
  proj₁ (lookupOpWithInputs l ix) ,
  proj₁ (proj₂ (lookupOpWithInputs l ix)) ,
  proj₁ (proj₂ (proj₂ (lookupOpWithInputs l ix)))

data MergePlan (Γ : ctxt) :
     List ATy' → List ATy' → List ATy' → Set where
  plan[] : MergePlan Γ ε ε ε

  passOutput :
    ∀ {x outputs envInputs inputs} →
    MergePlan Γ outputs envInputs inputs →
    MergePlan Γ (x ∷ outputs) envInputs inputs

  useOutput :
    ∀ {x outputs envInputs inputs} →
    MergePlan Γ outputs envInputs inputs →
    MergePlan Γ (x ∷ outputs) envInputs (x ∷ inputs)

  useEnvironment :
    ∀ {x outputs envInputs inputs} →
    x ∈ Γ →
    MergePlan Γ outputs envInputs inputs →
    MergePlan Γ outputs (x ∷ envInputs) (x ∷ inputs)

mergePlanToFusion :
  {Γ : ctxt} {outputs envInputs inputs rightOutputs : List ATy'} →
  MergePlan Γ outputs envInputs inputs →
  Fusion ε outputs inputs rightOutputs envInputs (outputs ◃◃ rightOutputs)
mergePlanToFusion {rightOutputs = rightOutputs} plan[] =
  rightOutsExact rightOutputs Base
mergePlanToFusion (passOutput plan) = leftOut (mergePlanToFusion plan)
mergePlanToFusion (useOutput plan) = Diagonal (mergePlanToFusion plan)
mergePlanToFusion (useEnvironment _ plan) = rightIn (mergePlanToFusion plan)

allSelf : {Γ : ctxt} → AllIn Γ Γ
allSelf {ε} = all[]
allSelf {x ◅ Γ} =
  all∷ (done refl ◅ ε)
       (weakenAllIn (allSelf {Γ = Γ}) (wno wid))

mergePlanInputs :
  {Γ outputs envInputs inputs : List ATy'} →
  (plan : MergePlan Γ outputs envInputs inputs) →
  AllIn (outputs ◃◃ Γ) inputs
mergePlanInputs plan[] = all[]
mergePlanInputs {Γ = Γ} {outputs = x ◅ outputs}
                (passOutput plan) =
  weakenAllIn (mergePlanInputs plan) (wno wid)
mergePlanInputs {Γ = Γ} {outputs = x ◅ outputs}
                (useOutput plan) =
  all∷ (weakenIdx (done refl ◅ ε) (proj₁ (wappend' {τ = x ◅ outputs} {σ = Γ})))
       (weakenAllIn (mergePlanInputs plan) (wno wid))
mergePlanInputs {Γ = Γ} {outputs = outputs}
                (useEnvironment {x = x} ix plan) =
  all∷ (weakenIdx ix (proj₂ (wappend' {τ = outputs} {σ = Γ})))
       (mergePlanInputs plan)

mergePlanEnvironmentInputs :
  {Γ outputs envInputs inputs : List ATy'} →
  MergePlan Γ outputs envInputs inputs →
  AllIn Γ envInputs
mergePlanEnvironmentInputs plan[] = all[]
mergePlanEnvironmentInputs (passOutput plan) =
  mergePlanEnvironmentInputs plan
mergePlanEnvironmentInputs (useOutput plan) =
  mergePlanEnvironmentInputs plan
mergePlanEnvironmentInputs (useEnvironment ix plan) =
  all∷ ix (mergePlanEnvironmentInputs plan)

appendAllIn :
  {Γ : ctxt} {xs ys : List ATy'} →
  AllIn Γ xs → AllIn Γ ys → AllIn Γ (xs ◃◃ ys)
appendAllIn all[] ys = ys
appendAllIn (all∷ ix xs) ys = all∷ ix (appendAllIn xs ys)

unpermuteAllIn :
  {Γ : ctxt} {xs ys : List ATy'} →
  Permutation xs ys → AllIn Γ ys → AllIn Γ xs
unpermuteAllIn perm-empty all[] = all[]
unpermuteAllIn (perm-keep p) (all∷ ix inputs) =
  all∷ ix (unpermuteAllIn p inputs)
unpermuteAllIn perm-swap (all∷ iy (all∷ ix inputs)) =
  all∷ ix (all∷ iy inputs)
unpermuteAllIn (perm-trans p q) inputs =
  unpermuteAllIn p (unpermuteAllIn q inputs)

record SplitAllIn (clusterΓ prevOut : ctxt)
                  (fromCluster routedInputs allIn : List ATy')
                  : Set where
  field
    routing : MergePlan clusterΓ prevOut fromCluster routedInputs
    reorder : Permutation allIn routedInputs

mergeInToFusion : {Γ γ ρ : ctxt} {τ σ : ATy} →
  SplitAllIn Γ (AOut τ) γ ρ (AIn σ) →
  Σ ctxt λ σ₁ → Permutation (AIn σ) σ₁ × Fusion (AIn τ) (AOut τ) σ₁ (AOut σ) (AIn τ ◃◃ γ) (AOut τ ◃◃ AOut σ)
mergeInToFusion {γ = γ} {τ = τ} {σ = σ} split =
  _ , SplitAllIn.reorder split ,
  leftInsExact (AIn τ)
    (mergePlanToFusion {rightOutputs = AOut σ} (SplitAllIn.routing split))

consCluster : {Γ γ ρ : ctxt} {τ σ : ATy} → Cluster Γ τ → Op Γ σ → SplitAllIn Γ (AOut τ) γ ρ (AIn σ) → Cluster Γ ((AIn τ ◃◃ γ) ≡> (AOut τ ◃◃ AOut σ))
consCluster {_} {_} {_} {τ} {σ} c o split with mergeInToFusion {_} {_} {_} {τ} {σ} split
consCluster c o split | _ , a , b = fuse a b c (sop o)


-- todo:
-- mkCluster: combine some ops into a cluster.
-- Every operation in a cluster has the same external environment Γ. After
-- strengthening an operation to its minimal environment, that environment must
-- weaken into Γ. Its array inputs are routed separately: each comes either
-- from Γ or from an output of an earlier operation in this same cluster.

-- we don't need sorting of arguments, because of the combination of:
-- - Fusion having separate in and output argument lists
-- - Each combinator (currently) having at most 1 input and at most 1 output
-- - type system (hopefully) helping us prove this stuff

-- an equivalent to mkFused in Accelerate needs the argument lists where the inputs are tagged with source op id's,
-- as well as the id of the ops themselves (for the outputs).
-- opContextAt : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Fin n → ctxt


-- returns the output types of all ops that correspond to a smaller Fin n that maps to the same Fin m.
priorAt : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} → L Γ τ n → Fin n → (Fin n → Fin m) → ctxt
priorAt {n = n} l finn nm =
  let (Γ , τ , o) = lookupOp l finn in
  let smaller = filter (λ i → (nm i Data.Fin.≟ nm finn) ×? (i Data.Fin.<? finn)) (allFin n) in
  concat (map (λ i → AOut (proj₁ (proj₂ (lookupOp l i)))) (listToStar smaller))

opInputsAt : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Fin n → List ATy'
opInputsAt l finn = let (Γ , τ , o) = lookupOp l finn in AIn τ

clusterOutputFold :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → (c : Fin m) →
  Data.List.List (Fin n) → ctxt → ctxt
clusterOutputFold l f c Data.List.[] prefix = prefix
clusterOutputFold l f c (ix Data.List.∷ indices) prefix
  with f ix Data.Fin.≟ c
... | yes refl =
  clusterOutputFold l f c indices
    (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
... | no _ = clusterOutputFold l f c indices prefix

outputsForCluster :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (Fin n → Fin m) → Fin m → ctxt
outputsForCluster l f c =
  clusterOutputFold l f c (allFin _) ε

outputsBeforeCluster :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → Fin m → ctxt
outputsBeforeCluster l f c =
  concat
    (map (outputsForCluster l f)
      (listToStar
        (Data.List.reverse
          (filter (λ earlier → earlier Data.Fin.<? c) (allFin _)))))

allClusterOutputs :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (f : Fin n → Fin m) → ctxt
allClusterOutputs l f =
  concat
    (map (outputsForCluster l f)
      (listToStar (Data.List.reverse (allFin _))))

data ClusterSchedule {m : ℕ}
                     (gamma : Fin m → ctxt)
                     (outputs : Fin m → ctxt)
                     : Data.List.List (Fin m) → ctxt → ctxt → Set where
  scheduleDone :
    ∀ {environment} →
    ClusterSchedule gamma outputs Data.List.[] environment environment

  scheduleStep :
    ∀ {cl rest environment final} →
    gamma cl ≡ environment →
    ClusterSchedule gamma outputs rest (outputs cl ◃◃ environment) final →
    ClusterSchedule gamma outputs (cl Data.List.∷ rest) environment final

--------------
-- proofs
--------------

-- output of ILP solver: assignment of ops to clusters
data ClusterEvidence {Γ : ctxt} {τ : List ATy'} {n m : ℕ}
                     (l : L Γ τ n)
                     (clusterOf : Fin n → Fin m)
                     (gamma : Fin m → ctxt)
                     (cl : Fin m)
                     : Data.List.List (Fin n) → ctxt → ctxt → Set where
  clusterDone :
    ∀ {prefix} →
    ClusterEvidence l clusterOf gamma cl Data.List.[] prefix prefix

  clusterSkip :
    ∀ {ix indices prefix final} →
    clusterOf ix ≢ cl →
    ClusterEvidence l clusterOf gamma cl indices prefix final →
    ClusterEvidence l clusterOf gamma cl (ix Data.List.∷ indices) prefix final

  clusterAdd :
    ∀ {ix indices prefix final α β} →
    clusterOf ix ≡ cl →
    (split : SplitAllIn
      (gamma cl)
      prefix
      α
      β
      (AIn (proj₁ (proj₂ (lookupOpWithInputs l ix))))) →
    (inputEnvironment :
      Weakening
        (proj₁ (lookupOpWithInputs l ix))
        (prefix ◃◃ gamma cl)) →
    weakenAllIn
      (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l ix))))
      inputEnvironment
    ≡
    unpermuteAllIn
      (SplitAllIn.reorder split)
      (mergePlanInputs (SplitAllIn.routing split)) →
    ClusterEvidence l clusterOf gamma cl indices
      (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
      final →
    ClusterEvidence l clusterOf gamma cl (ix Data.List.∷ indices) prefix final

record Solution {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) : Set where
  field
    m : ℕ -- number of clusters
    clusterOf : Fin n → Fin m -- which cluster each op belongs to
    gamma : Fin m → ctxt -- the environment of each cluster
    -- Scalar/operator environments are shared by the whole cluster. Array
    -- inputs are handled independently by splitAllIn below.
    schedule :
      ClusterSchedule gamma (outputsForCluster l clusterOf)
        (allFin m) Γ (allClusterOutputs l clusterOf ◃◃ Γ)
    resultSelection :
      AllIn (allClusterOutputs l clusterOf ◃◃ Γ) τ
    operationEnvironment :
      (ix : Fin n) →
      Weakening
        (proj₁ (strongestOp (proj₂ (proj₂ (lookupOp l ix)))))
        (gamma (clusterOf ix))
    clusterEvidence :
      (cl : Fin m) →
      ClusterEvidence l clusterOf gamma cl (allFin n) ε
        (outputsForCluster l clusterOf cl)

weakenedOpAt :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) → (ix : Fin n) →
  Op (Solution.gamma s (Solution.clusterOf s ix))
     (proj₁ (proj₂ (lookupOp l ix)))
weakenedOpAt l s ix =
  weakenOp
    (proj₁ (proj₂ (strongestOp (proj₂ (proj₂ (lookupOp l ix))))))
    (Solution.operationEnvironment s ix)

weakenedOpAtCluster :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  Solution.clusterOf s ix ≡ cl →
  Op (Solution.gamma s cl) (proj₁ (proj₂ (lookupOp l ix)))
weakenedOpAtCluster l s .(Solution.clusterOf s ix) ix refl =
  weakenedOpAt l s ix

data BuiltCluster (Γ : ctxt) : ctxt → Set where
  noCluster :
    BuiltCluster Γ ε
  hasCluster :
    {τ : ATy} →
    Cluster Γ τ →
    AllIn Γ (AIn τ) →
    BuiltCluster Γ (AOut τ)

buildClusterScan :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  (cl : Fin (Solution.m s)) →
  {indices : Data.List.List (Fin n)} →
  {prefix final : ctxt} →
  ClusterEvidence l (Solution.clusterOf s) (Solution.gamma s) cl
    indices prefix final →
  BuiltCluster (Solution.gamma s cl) prefix →
  BuiltCluster (Solution.gamma s cl) final
buildClusterScan l s cl clusterDone built = built
buildClusterScan l s cl (clusterSkip _ rest) built =
  buildClusterScan l s cl rest built
buildClusterScan l s cl (clusterAdd {ix = ix} sameCluster split _ _ rest) noCluster =
  buildClusterScan l s cl rest
    (hasCluster
      (sop (weakenedOpAtCluster l s cl ix sameCluster))
      (unpermuteAllIn
        (SplitAllIn.reorder split)
        (mergePlanInputs (SplitAllIn.routing split))))
buildClusterScan l s cl (clusterAdd {ix = ix} sameCluster split _ _ rest) (hasCluster built inputs) =
  buildClusterScan l s cl rest
    (hasCluster
      (consCluster built (weakenedOpAtCluster l s cl ix sameCluster) split)
      (appendAllIn inputs
        (mergePlanEnvironmentInputs (SplitAllIn.routing split))))

builtClusterToK : {Γ outputs : ctxt} → BuiltCluster Γ outputs → K Γ outputs
builtClusterToK noCluster = unit
builtClusterToK (hasCluster c inputs) = cluster c inputs

buildScheduled :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  {clusters : Data.List.List (Fin (Solution.m s))}
  {environment final : ctxt} →
  ClusterSchedule
    (Solution.gamma s)
    (outputsForCluster l (Solution.clusterOf s))
    clusters environment final →
  AllIn final τ →
  K environment τ
buildScheduled l s scheduleDone results = select results
buildScheduled l s
  (scheduleStep {cl = cl} {environment = environment} env rest)
  results =
  let built = buildClusterScan l s cl (Solution.clusterEvidence s cl) noCluster
      clusterCode =
        subst
          (λ Δ → K Δ (outputsForCluster l (Solution.clusterOf s) cl))
          env
          (builtClusterToK built)
  in alet clusterCode (buildScheduled l s rest results)

-- this should eventually encode the ILP constraints
-- toAdd: 
--  - assign each (Fin m) a ctxt Γ (call this function 'foo')
--  - define a separate function 'bar' that, given a Fin n, returns a list of the result types of every *smaller* Fin n that maps to the same Fin m
--  - for every x : Fin n, Weakening (foo (clusterOf x)) (bar x ++ getUsedEnv (lookupOp x))
Constraint : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → L Γ τ n → Set₁
Constraint {Γ} {τ} {n} l = Solution l → Set



-- Graph.hs
-- makes a predicate over solutions
analyze : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (l : L Γ τ n) → Constraint l
analyze l = {!!}

-- Clustering.hs
-- Build a K from a solution carrying its schedule and per-operation routing evidence.
-- No ILP solver is implemented here; analyze remains a placeholder for future constraints.
optimize : {Γ : ctxt} {τ : List ATy'} {n : ℕ} → (p : L Γ τ n) → (s : Solution p) → K Γ τ
optimize l s =
  buildScheduled l s (Solution.schedule s) (Solution.resultSelection s)

-- the point of this whole file
-- plan: induction with outputs outermost
sound : {τ : List ATy'} {n : ℕ} → (p : L [] τ n) (s : Solution p) → (corr : analyze p s) → ⟦ p ⟧ₗ ≡ ⟦ optimize p s ⟧ₖ
sound l s p = {!!}

-----------
-- examples
-----------

-- foo = map id (generate id :: [Int])
foo : {Γ : ctxt} → L Γ (arr int ∷ []) 2
foo = alet
  (op (Generate (prim 10) (prim (λ i → i))) all[])
  (op (Map (prim (λ x → x))) (all∷ (done refl ◅ ε) all[]))

fusedfoo : {Γ : ctxt} → K Γ (arr int ∷ [])
fusedfoo = alet
  (cluster {_} {ε ≡> (arr int ∷ arr int ∷ ε)}
    (fuse
      (perm-keep perm-empty)
      (Diagonal (rightOut Base))
      (sop (Generate (prim 10) (prim (λ i → i))))
      (sop (Map (prim (λ x → x)))))
    all[])
  (select (all∷ (step _ ◅ (done refl ◅ ε)) all[]))

solutionFoo : Solution (foo {Γ = ε})
solutionFoo = record
  { m = 1
  ; clusterOf = λ where
      Fin.zero → Fin.zero
      (Fin.suc Fin.zero) → Fin.zero
  ; gamma = λ where
      Fin.zero → ε
  ; schedule = scheduleStep refl scheduleDone
  ; resultSelection = all∷ (step _ ◅ (done refl ◅ ε)) all[]
  ; operationEnvironment = λ where
      Fin.zero → wempty
      (Fin.suc Fin.zero) → wempty
  ; clusterEvidence = λ where
      Fin.zero →
        clusterAdd refl
          (record
            { routing = plan[]
            ; reorder = perm-empty
            })
          wempty refl
          (clusterAdd refl
            (record
              { routing = useOutput plan[]
              ; reorder = perm-keep perm-empty
              })
            wid refl
            clusterDone)
  }

optimizedFooIsFusedFoo :
  optimize (foo {Γ = ε}) solutionFoo ≡ fusedfoo {Γ = ε}
optimizedFooIsFusedFoo = refl
