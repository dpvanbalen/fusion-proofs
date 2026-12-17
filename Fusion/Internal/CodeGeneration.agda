module Fusion.Internal.CodeGeneration where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; true; false; _∨_; _∧_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step; this; that)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (refl)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Interpreters using (dflt)
-- Weakening of context membership: a pointer into Γ is carried into Δ.
Wk : ctxt → ctxt → Set
Wk Γ Δ = {x : ATy'} → x ∈ Γ → x ∈ Δ

-- Renaming of local variables from scope Σ to scope Σ'
Ren : Scope → Scope → Set
Ren Σ Σ' = {a : ETy} → Local Σ a → Local Σ' a

idRen : {Σ : Scope} → Ren Σ Σ
idRen l = l

renComp : {Σ Σ' Σ'' : Scope} → Ren Σ' Σ'' → Ren Σ Σ' → Ren Σ Σ''
renComp f g l = f (g l)

-- reads already bound in the current iteration: index local ↦ value local
data Memo (Σ : Scope) (a : ETy) : Set where
  none : Memo Σ a
  known : Local Σ int → Local Σ a → Memo Σ a → Memo Σ a

renMemo : {Σ Σ' : Scope} {a : ETy} → Ren Σ Σ' → Memo Σ a → Memo Σ' a
renMemo ρ none = none
renMemo ρ (known i v m) = known (ρ i) (ρ v) (renMemo ρ m)

-- two locals of the same scope are the same variable iff they are at the same position
sameLocal : {Σ : Scope} {a b : ETy} → Local Σ a → Local Σ b → Bool
sameLocal here here = true
sameLocal (there x) (there y) = sameLocal x y
sameLocal _ _ = false

lookupMemo : {Σ : Scope} {a : ETy} → Local Σ int → Memo Σ a → Maybe (Local Σ a)
lookupMemo i none = nothing
lookupMemo i (known i' v m) with sameLocal i i'
... | true = just v
... | false = lookupMemo i m

-- Symbolic values are closed over a weakening, so they can be re-targeted
-- into a larger context once allocations have extended it.
Len : ctxt → Set
Len Γ = {Δ : ctxt} → Wk Γ Δ → IExp Δ ∅ int

-- element at a loop index; may refer to locals bound in scope Σ (renamed by Ren)
Elem : ctxt → Scope → ETy → Set
Elem Γ Σ a = {Σ' : Scope} → Ren Σ Σ' → {Δ : ctxt} → Wk Γ Δ → Local Σ' int → IExp Δ Σ' a

-- element at an arbitrary index; never refers to locals, so it is safe for computed indices
Inl : ctxt → ETy → Set
Inl Γ a = {Σ : Scope} {Δ : ctxt} → Wk Γ Δ → IExp Δ Σ int → IExp Δ Σ a

Sym : ctxt → Scope → ATy' → Set
Sym Γ Σ (arr a) = Len Γ × Elem Γ Σ a × Inl Γ a × Memo Σ a

SymL : List ATy' → ctxt → Scope → Set
SymL ε Γ Σ = ⊤
SymL (x ◅ xs) Γ Σ = Sym Γ Σ x × SymL xs Γ Σ

-- continuation receiving the updated inputs and the outputs of a cluster in scope Σ'
Kont : ctxt → ctxt → Scope → ATy → Set
Kont Γ Δ Σ τ = {Σ' : Scope} → Ren Σ Σ' → Local Σ' int → SymL (AIn τ) Γ Σ' → SymL (AOut τ) Γ Σ' → I Δ Δ Σ'

trE : {Γ Δ : ctxt} {Σ : Scope} {a : ETy} → Wk Γ Δ → EOp Γ a → IExp Δ Σ a
trE w (prim x) = iprim x
trE w (idx p i) = read (w p) (trE w i)

pushPtr : {a : ETy} {Γ : ctxt} {x : ATy'} → x ∈ Γ → x ∈ (arr a ◅ Γ)
pushPtr p = that _ p

mapAllIn : {Γ Δ : ctxt} {τs : List ATy'} → Wk Γ Δ → AllIn Γ τs → AllIn Δ τs
mapAllIn w all[] = all[]
mapAllIn w (all∷ p ps) = all∷ (w p) (mapAllIn w ps)

symPtr : {Γ : ctxt} {Σ : Scope} {x : ATy'} → x ∈ Γ → Sym Γ Σ x
symPtr {_} {_} {arr a} p = (λ w → len (w p)) , (λ _ w idx → read (w p) (ivar idx)) , (λ w i → read (w p) i) , none

symAllIn : {Γ : ctxt} {Σ : Scope} {τs : List ATy'} → AllIn Γ τs → SymL τs Γ Σ
symAllIn all[] = tt
symAllIn (all∷ p ps) = symPtr p , symAllIn ps

symOp : {Γ : ctxt} {Σ : Scope} {τ : ATy} → Op Γ τ → SymL (AIn τ) Γ Σ → SymL (AOut τ) Γ Σ
symOp (Map f) ((n , e , i , _) , tt) =
  (n , (λ ρ w idx → iapp (trE w f) (e ρ w idx)) , (λ w idx → iapp (trE w f) (i w idx)) , none) , tt
symOp (Generate n f) tt =
  ((λ w → trE w n) , (λ _ w idx → iapp (trE w f) (ivar idx)) , (λ w idx → iapp (trE w f) idx) , none) , tt
symOp Gather ((ni , _ , ii , _) , ((_ , _ , ix , _) , tt)) =
  (ni , (λ _ w idx → ix w (ii w (ivar idx))) , (λ w idx → ix w (ii w idx)) , none) , tt

symPermute : {xs ys : List ATy'} {Γ : ctxt} {Σ : Scope} → Permutation xs ys → SymL ys Γ Σ → SymL xs Γ Σ
symPermute perm-empty tt = tt
symPermute (perm-keep p) (x , xs) = x , symPermute p xs
symPermute perm-swap (x , (y , xs)) = y , (x , xs)
symPermute (perm-trans p q) xs = symPermute p (symPermute q xs)

symLi : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} → Fusion li lo ri ro ti to → SymL ti Γ Σ → SymL li Γ Σ
symLi Base _ = tt
symLi (Vertical _ f) ins = symLi f ins
symLi (Diagonal _ f) ins = symLi f ins
symLi (Horizontal f) (τ , ins) = τ , symLi f ins
symLi (leftIn f) (τ , ins) = τ , symLi f ins
symLi (rightIn f) (τ , ins) = symLi f ins
symLi (leftOut f) ins = symLi f ins
symLi (rightOut f) ins = symLi f ins

symRi : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} → Fusion li lo ri ro ti to → SymL ti Γ Σ → SymL lo Γ Σ → SymL ri Γ Σ
symRi Base _ _ = tt
symRi (Vertical _ f) ti (τ , lo) = τ , symRi f ti lo
symRi (Diagonal _ f) ti (τ , lo) = τ , symRi f ti lo
symRi (Horizontal f) (τ , ti) lo = τ , symRi f ti lo
symRi (leftIn f) (τ , ti) lo = symRi f ti lo
symRi (rightIn f) (τ , ti) lo = τ , symRi f ti lo
symRi (leftOut f) ti (τ , lo) = symRi f ti lo
symRi (rightOut f) ti lo = symRi f ti lo

symTo : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} → Fusion li lo ri ro ti to → SymL lo Γ Σ → SymL ro Γ Σ → SymL to Γ Σ
symTo Base _ _ = tt
symTo (Vertical _ f) (τ , lo) ro = symTo f lo ro
symTo (Diagonal _ f) (τ , lo) ro = τ , symTo f lo ro
symTo (Horizontal f) lo ro = symTo f lo ro
symTo (leftIn f) lo ro = symTo f lo ro
symTo (rightIn f) lo ro = symTo f lo ro
symTo (leftOut f) (τ , lo) ro = τ , symTo f lo ro
symTo (rightOut f) lo (τ , ro) = τ , symTo f lo ro

symCluster : {Γ : ctxt} {Σ : Scope} {τ : ATy} → Cluster Γ τ → SymL (AIn τ) Γ Σ → SymL (AOut τ) Γ Σ
symCluster (sop o) ins = symOp o ins
symCluster (fuse p x l r) ti =
  let lo = symCluster l (symLi x ti)
      ro = symCluster r (symPermute p (symRi x ti lo))
  in symTo x lo ro

-- inverse of symPermute: reorders the symbolic values along the permutation
symUnpermute : {xs ys : List ATy'} {Γ : ctxt} {Σ : Scope} → Permutation xs ys → SymL xs Γ Σ → SymL ys Γ Σ
symUnpermute perm-empty tt = tt
symUnpermute (perm-keep p) (x , xs) = x , symUnpermute p xs
symUnpermute perm-swap (x , (y , xs)) = y , (x , xs)
symUnpermute (perm-trans p q) xs = symUnpermute q (symUnpermute p xs)

-- replaces the fusion inputs that feed the left cluster by its updated inputs
mergeLi : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} → Fusion li lo ri ro ti to → SymL li Γ Σ → SymL ti Γ Σ → SymL ti Γ Σ
mergeLi Base _ _ = tt
mergeLi (Vertical _ f) li ti = mergeLi f li ti
mergeLi (Diagonal _ f) li ti = mergeLi f li ti
mergeLi (Horizontal f) (l , li) (_ , ti) = l , mergeLi f li ti
mergeLi (leftIn f) (l , li) (_ , ti) = l , mergeLi f li ti
mergeLi (rightIn f) li (t , ti) = t , mergeLi f li ti
mergeLi (leftOut f) li ti = mergeLi f li ti
mergeLi (rightOut f) li ti = mergeLi f li ti

-- replaces the fusion inputs that feed the right cluster by its updated inputs
mergeRi : {li lo ri ro ti to : List ATy'} {Γ : ctxt} {Σ : Scope} → Fusion li lo ri ro ti to → SymL ri Γ Σ → SymL ti Γ Σ → SymL ti Γ Σ
mergeRi Base _ _ = tt
mergeRi (Vertical _ f) (_ , ri) ti = mergeRi f ri ti
mergeRi (Diagonal _ f) (_ , ri) ti = mergeRi f ri ti
mergeRi (Horizontal f) (r , ri) (_ , ti) = r , mergeRi f ri ti
mergeRi (leftIn f) ri (t , ti) = t , mergeRi f ri ti
mergeRi (rightIn f) (r , ri) (_ , ti) = r , mergeRi f ri ti
mergeRi (leftOut f) ri ti = mergeRi f ri ti
mergeRi (rightOut f) ri ti = mergeRi f ri ti

-- splits a weakening on σ ◅◅ Γ into one on the σ entries (given by outputs) and one on Γ
splitWk : {σ : List ATy'} {Γ Δ : ctxt} → AllIn Δ σ → Wk Γ Δ → Wk (σ ◅◅ Γ) Δ
splitWk all[] w p = w p
splitWk (all∷ q qs) w (done refl ◅ ε) = q
splitWk (all∷ q qs) w (step _ ◅ ps) = splitWk qs w ps

-- allocates one array per output, in order; returns the weakening of Δ into the result
allocAll : {Γ Δ : ctxt} (τs : List ATy') → Wk Γ Δ → SymL τs Γ ∅ →
  Σ ctxt (λ Δ' → I Δ Δ' ∅ × AllIn Δ' τs × Wk Δ Δ')
allocAll {_} {Δ} ε w _ = Δ , skip , all[] , (λ p → p)
allocAll (arr a ◅ xs) w (s , ss) =
  let r = allocAll xs (λ p → pushPtr (w p)) ss
  in proj₁ r , (alloc (proj₁ s w) (iprim (dflt a)) ⨾ proj₁ (proj₂ r))
     , all∷ (proj₂ (proj₂ (proj₂ r)) (this refl)) (proj₁ (proj₂ (proj₂ r)))
     , (λ p → proj₂ (proj₂ (proj₂ r)) (pushPtr p))

-- writes every output at the loop index; one loop body for the whole cluster
writeAll : {Γ Δ : ctxt} {Σ : Scope} {τs : List ATy'} → AllIn Δ τs → Local Σ int → SymL τs Γ Σ → Wk Γ Δ → I Δ Δ Σ
writeAll all[] _ _ _ = skip
writeAll (all∷ {x = arr e} p ps) j (s , ss) w =
  write p (ivar j) (proj₁ (proj₂ s) idRen w j) ⨾ writeAll ps j ss w

-- one loop over the length of the first output; assumes all outputs share it
loopOver : {Γ Δ : ctxt} {τs : List ATy'} → AllIn Δ τs → SymL τs Γ ∅ → Wk Γ Δ → I Δ Δ (∅ ▸ int) → I Δ Δ ∅
loopOver all[] _ _ _ = skip
loopOver (all∷ {x = arr e} _ _) (s , _) w body = for (proj₁ s w) body

thereRen : {Σ : Scope} {b : ETy} → Ren Σ (Σ ▸ b)
thereRen l = there l

renSym : {Γ : ctxt} {Σ Σ' : Scope} {a : ETy} → Ren Σ Σ' → Sym Γ Σ (arr a) → Sym Γ Σ' (arr a)
renSym ρ (n , e , i , m) = n , (λ ρ2 w idx → e (renComp ρ2 ρ) w idx) , i , renMemo ρ m

renSL : {Γ : ctxt} {Σ Σ' : Scope} {τs : List ATy'} → Ren Σ Σ' → SymL τs Γ Σ → SymL τs Γ Σ'
renSL {τs = ε} _ _ = tt
renSL {τs = arr a ◅ xs} ρ (s , ss) = renSym ρ s , renSL ρ ss

-- demand: which outputs of an operation are used as elements (by a write, a Map
-- or the indices of a Gather) and so are worth binding; the Gather source is not
Dm : List ATy' → Set
Dm ε = ⊤
Dm (x ◅ xs) = Bool × Dm xs

allDm : (τs : List ATy') → Dm τs
allDm ε = tt
allDm (x ◅ xs) = true , allDm xs

orDm : {τs : List ATy'} → Dm τs → Dm τs → Dm τs
orDm {ε} _ _ = tt
orDm {x ◅ xs} (a , as) (b , bs) = (a ∨ b) , orDm as bs

dmUnpermute : {xs ys : List ATy'} → Permutation xs ys → Dm xs → Dm ys
dmUnpermute perm-empty tt = tt
dmUnpermute (perm-keep p) (b , d) = b , dmUnpermute p d
dmUnpermute perm-swap (a , (b , d)) = b , (a , d)
dmUnpermute (perm-trans p q) d = dmUnpermute q (dmUnpermute p d)

-- demand on the outputs of a fusion, split over the left and right outputs
dmTo : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → Dm to → Dm lo × Dm ro
dmTo Base _ = tt , tt
dmTo (Vertical _ f) d = let (l , r) = dmTo f d in (false , l) , r
dmTo (Diagonal _ f) (b , d) = let (l , r) = dmTo f d in (b , l) , r
dmTo (Horizontal f) d = dmTo f d
dmTo (leftIn f) d = dmTo f d
dmTo (rightIn f) d = dmTo f d
dmTo (leftOut f) (b , d) = let (l , r) = dmTo f d in (b , l) , r
dmTo (rightOut f) (b , d) = let (l , r) = dmTo f d in l , (b , r)

-- demand on the left outputs induced by the demand on the right inputs
dmRi : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → Dm ri → Dm lo
dmRi Base _ = tt
dmRi (Vertical _ f) (b , d) = b , dmRi f d
dmRi (Diagonal _ f) (b , d) = b , dmRi f d
dmRi (Horizontal f) (_ , d) = dmRi f d
dmRi (leftIn f) d = dmRi f d
dmRi (rightIn f) (_ , d) = dmRi f d
dmRi (leftOut f) d = false , dmRi f d
dmRi (rightOut f) d = dmRi f d

-- demand on the fusion's inputs induced by the demand on the left inputs
dmLi : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → Dm li → Dm ti
dmLi Base _ = tt
dmLi (Vertical _ f) d = dmLi f d
dmLi (Diagonal _ f) d = dmLi f d
dmLi (Horizontal f) (b , d) = b , dmLi f d
dmLi (leftIn f) (b , d) = b , dmLi f d
dmLi (rightIn f) d = false , dmLi f d
dmLi (leftOut f) d = dmLi f d
dmLi (rightOut f) d = dmLi f d

-- demand on the fusion's inputs induced by the demand on the right inputs
dmRt : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → Dm ri → Dm ti
dmRt Base _ = tt
dmRt (Vertical _ f) (_ , d) = dmRt f d
dmRt (Diagonal _ f) (_ , d) = dmRt f d
dmRt (Horizontal f) (b , d) = b , dmRt f d
dmRt (leftIn f) d = false , dmRt f d
dmRt (rightIn f) (b , d) = b , dmRt f d
dmRt (leftOut f) d = dmRt f d
dmRt (rightOut f) d = dmRt f d

-- inputs of a fusion that are demanded by both the left and the right side
dmBoth : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → Dm li → Dm ri → Dm ti
dmBoth Base _ _ = tt
dmBoth (Vertical _ f) dl (_ , dr) = dmBoth f dl dr
dmBoth (Diagonal _ f) dl (_ , dr) = dmBoth f dl dr
dmBoth (Horizontal f) (a , dl) (b , dr) = (a ∧ b) , dmBoth f dl dr
dmBoth (leftIn f) (_ , dl) dr = false , dmBoth f dl dr
dmBoth (rightIn f) dl (_ , dr) = false , dmBoth f dl dr
dmBoth (leftOut f) dl dr = dmBoth f dl dr
dmBoth (rightOut f) dl dr = dmBoth f dl dr

-- input demand of an operation, given the demand on its outputs
dmOp : {Γ : ctxt} {τ : ATy} → Op Γ τ → Dm (AOut τ) → Dm (AIn τ)
dmOp (Map _) (b , tt) = b , tt
dmOp (Generate _ _) _ = tt
dmOp Gather (b , tt) = b , (false , tt)

dmCl : {Γ : ctxt} {τ : ATy} → Cluster Γ τ → Dm (AOut τ) → Dm (AIn τ)
dmCl (sop o) d = dmOp o d
dmCl (fuse p x l r) d =
  let dr = proj₂ (dmTo x d)
      dl = orDm (proj₁ (dmTo x d)) (dmRi x (dmUnpermute p (dmCl r dr)))
  in orDm (dmLi x (dmCl l dl)) (dmRt x (dmUnpermute p (dmCl r dr)))

-- binds the flagged input elements at the loop index, so that every consumer
-- shares one read; the continuation sees the inputs with those elements as locals
bindIn : {Γ Δ : ctxt} {Σ : Scope} {τs : List ATy'} → Wk Γ Δ → Local Σ int → Dm τs → SymL τs Γ Σ →
  ({Σ' : Scope} → Ren Σ Σ' → Local Σ' int → SymL τs Γ Σ' → I Δ Δ Σ') → I Δ Δ Σ
bindIn {τs = ε} w j tt tt k = k idRen j tt
bindIn {τs = arr a ◅ xs} w j (true , ds) ((n , e , i , m) , ss) k =
  bind (e idRen w j)
    (bindIn w (there j) ds (renSL thereRen ss)
      (λ ρ j' ss' → k (renComp ρ thereRen) j' ((n , (λ ρ2 _ _ → ivar (ρ2 (ρ here))) , i , renMemo (renComp ρ thereRen) m) , ss')))
bindIn {τs = arr a ◅ xs} w j (false , ds) (s , ss) k =
  bindIn w j ds ss (λ ρ j' ss' → k ρ j' (renSym ρ s , ss'))

-- a computed index that is already a local is used directly, not copied
withIdx : {Δ : ctxt} {Σ : Scope} → IExp Δ Σ int →
  ({Σ' : Scope} → Ren Σ Σ' → Local Σ' int → I Δ Δ Σ') → I Δ Δ Σ
withIdx (ivar l) k = k idRen l
withIdx e k = bind e (k thereRen here)

-- reads the source at an index local, unless that read was already bound
-- the lookup result is an argument, so that proofs can case-split on it
gatherReadOn : {Γ Δ : ctxt} {Σ : Scope} {a : ETy} → Wk Γ Δ → Inl Γ a → Memo Σ a → Local Σ int → Maybe (Local Σ a) →
  ({Σ' : Scope} → Ren Σ Σ' → Local Σ' a → Memo Σ' a → I Δ Δ Σ') → I Δ Δ Σ
gatherReadOn w ix m l (just v) k = k idRen v m
gatherReadOn w ix m l nothing k = bind (ix w (ivar l)) (k thereRen here (known (there l) here (renMemo thereRen m)))

gatherRead : {Γ Δ : ctxt} {Σ : Scope} {a : ETy} → Wk Γ Δ → Inl Γ a → Memo Σ a → Local Σ int →
  ({Σ' : Scope} → Ren Σ Σ' → Local Σ' a → Memo Σ' a → I Δ Δ Σ') → I Δ Δ Σ
gatherRead w ix m l k = gatherReadOn w ix m l (lookupMemo l m) k

-- the bound element is only valid at the loop index, which every consumer passes
--
-- The (false , tt) clauses below are never taken for an element that is used: the
-- demand analysis (dm*) is exact, so an output is bound exactly when some consumer
-- uses it as an element. They bind nothing and expose the inline closure as the
-- element, so if a consumer did call it anyway, the generated code would paste
-- the producer's computation (and its inputs' elements) at that use: correct,
-- but duplicating work. Nothing in the types rules this out.
genOp : {Γ Δ : ctxt} {Σ : Scope} {τ : ATy} → Wk Γ Δ → Local Σ int → Op Γ τ → SymL (AIn τ) Γ Σ → Dm (AOut τ) → Kont Γ Δ Σ τ → I Δ Δ Σ
genOp w j (Map f) (s , tt) (true , tt) k =
  bind (iapp (trE w f) (proj₁ (proj₂ s) idRen w j))
       (k thereRen (there j) (renSL thereRen (s , tt))
         ((proj₁ s , (λ ρ _ _ → ivar (ρ here)) , (λ w' i → iapp (trE w' f) (proj₁ (proj₂ (proj₂ s)) w' i)) , none) , tt))
genOp w j (Map f) ins (false , tt) k = k idRen j ins (symOp (Map f) ins)
genOp w j (Generate n f) tt (true , tt) k =
  bind (iapp (trE w f) (ivar j))
       (k thereRen (there j) tt
         (((λ w' → trE w' n) , (λ ρ _ _ → ivar (ρ here)) , (λ w' i → iapp (trE w' f) i) , none) , tt))
genOp w j (Generate n f) tt (false , tt) k = k idRen j tt (symOp (Generate n f) tt)
genOp w j Gather ins@((ni , ei , ii , mi) , ((ns , es , ix , ms) , tt)) (true , tt) k =
  withIdx (ei idRen w j) (λ ρ l →
    gatherRead w ix (renMemo ρ ms) l (λ ρ2 v m' →
      k (renComp ρ2 ρ) (ρ2 (ρ j))
        (renSym (renComp ρ2 ρ) (ni , ei , ii , mi) ,
         ((ns , (λ ρ3 w' i' → es (renComp ρ3 (renComp ρ2 ρ)) w' i') , ix , m') , tt))
        ((ni , (λ ρ3 _ _ → ivar (ρ3 v)) , (λ w' i → ix w' (ii w' i)) , none) , tt)))
genOp w j Gather ins (false , tt) k = k idRen j ins (symOp Gather ins)

genCl : {Γ Δ : ctxt} {Σ : Scope} {τ : ATy} → Wk Γ Δ → Local Σ int → Cluster Γ τ → SymL (AIn τ) Γ Σ → Dm (AOut τ) → Kont Γ Δ Σ τ → I Δ Δ Σ
genCl w j (sop o) ins dm k = genOp w j o ins dm k
genCl w j (fuse p x l r) ti dm k =
  let dr = proj₂ (dmTo x dm)
      dl = orDm (proj₁ (dmTo x dm)) (dmRi x (dmUnpermute p (dmCl r dr)))
      shared = dmBoth x (dmCl l dl) (dmUnpermute p (dmCl r dr))
  in bindIn w j shared ti (λ ρ0 j0 ti' →
    genCl w j0 l (symLi x ti') dl (λ ρ1 j1 li' lo →
      let ti1 = mergeLi x li' (renSL ρ1 ti')
      in genCl w j1 r (symPermute p (symRi x ti1 lo)) dr
        (λ ρ2 j2 ri' ro →
          k (renComp ρ2 (renComp ρ1 ρ0)) j2
            (mergeRi x (symUnpermute p ri') (renSL ρ2 ti1))
            (symTo x (renSL ρ2 lo) ro))))

cg : {Γ Δ : ctxt} {τ : List ATy'} → Wk Γ Δ → K Γ τ →
  Σ ctxt (λ Δ' → I Δ Δ' ∅ × AllIn Δ' τ × Wk Δ Δ')
cg {_} {Δ} ρ (var p) = Δ , skip , all∷ (ρ p) all[] , (λ p → p)
cg {_} {Δ} _ unit = Δ , skip , all[] , (λ p → p)
cg {_} {Δ} ρ (select ixs) = Δ , skip , mapAllIn ρ ixs , (λ p → p)
cg {Γ} {Δ} ρ (cluster {_} {τ} c ixs) =
  let al = allocAll (AOut τ) ρ (symCluster c (symAllIn ixs))
      outs = proj₁ (proj₂ (proj₂ al))
      ψ = proj₂ (proj₂ (proj₂ al))
  in proj₁ al , (proj₁ (proj₂ al) ⨾ loopOver outs (symCluster c (symAllIn ixs)) (λ p → ψ (ρ p))
                 (genCl (λ p → ψ (ρ p)) here c (symAllIn ixs) (allDm (AOut τ)) (λ _ j' _ os → writeAll outs j' os (λ p → ψ (ρ p))))) , outs , ψ
cg {Γ} {Δ} ρ (alet bnd scp) =
  let s1 = cg ρ bnd
      s2 = cg (splitWk (proj₁ (proj₂ (proj₂ s1))) (λ p → proj₂ (proj₂ (proj₂ s1)) (ρ p))) scp
  in proj₁ s2 , (proj₁ (proj₂ s1) ⨾ proj₁ (proj₂ s2)) , proj₁ (proj₂ (proj₂ s2)) , (λ p → proj₂ (proj₂ (proj₂ s2)) (proj₂ (proj₂ (proj₂ s1)) p))

-- translates fused K programs to imperative I statements; the result is the
-- final context, a statement running from Γ to it, and the entries holding τ
codegen : {Γ : ctxt} {τ : List ATy'} →
  K Γ τ →
  Σ ctxt λ Δ → I Γ Δ ∅ × AllIn Δ τ
codegen {Γ} k = let r = cg {Γ} {Γ} (λ p → p) k in proj₁ r , proj₁ (proj₂ r) , proj₁ (proj₂ (proj₂ r))
