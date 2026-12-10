module Fusion.Internal.Consumed where

import Data.List
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal using (lookupOp; lookupOpWithInputs; Weakening; wno; wid; weakenIdx; weakenAllIn; StrongOpWithInputs)
open import Fusion.Internal.Sound using (weakenIdxAppendLeft; weakenIdxAppendRight)
open import Fusion.Analyze
open import Fusion.Internal.Optimize
open import Fusion.Internal.Liveness
open import Fusion.Internal.Total
open import Fusion.Internal.Position
open import Fusion.Internal.Safety using (depthPos; leftDepthLt; notBefore)
import Data.List.Properties as LP
import Data.Nat.Properties
import Data.Nat.Properties as NatP
open import Fusion.Internal.Dataflow using (SourcesBefore; sourcesBefore[]; sourcesBefore∷; sourceBeforeAt; operationBefore; FinBefore; beforeSuc)

-- lists without duplicates
data ND {n : ℕ} : Data.List.List (Fin n) → Set where
  nd[] : ND Data.List.[]
  nd∷ : {x : Fin n} {xs : Data.List.List (Fin n)} → (FinInList x xs → ⊥) → ND xs →
        ND (x Data.List.∷ xs)

notInMapSuc : {n : ℕ} {x : Fin n} (ys : Data.List.List (Fin n)) →
  FinInList (fsuc x) (Data.List.map fsuc ys) → FinInList x ys
notInMapSuc Data.List.[] ()
notInMapSuc (y Data.List.∷ ys) (finHere refl) = finHere refl
notInMapSuc (y Data.List.∷ ys) (finThere o) = finThere (notInMapSuc ys o)

zeroNotInMapSuc : {n : ℕ} (ys : Data.List.List (Fin n)) → FinInList fzero (Data.List.map fsuc ys) → ⊥
zeroNotInMapSuc Data.List.[] ()
zeroNotInMapSuc (y Data.List.∷ ys) (finHere ())
zeroNotInMapSuc (y Data.List.∷ ys) (finThere o) = zeroNotInMapSuc ys o

ndMapSuc : {n : ℕ} {l : Data.List.List (Fin n)} → ND l → ND (Data.List.map fsuc l)
ndMapSuc nd[] = nd[]
ndMapSuc (nd∷ {x} {xs} h rest) = nd∷ (λ o → h (notInMapSuc xs o)) (ndMapSuc rest)

ndAllFin : (n : ℕ) → ND (Data.List.allFin n)
ndAllFin zero = nd[]
ndAllFin (suc m) =
  subst ND (sym (allFinSuccessor m))
    (nd∷ (zeroNotInMapSuc (Data.List.allFin m)) (ndMapSuc (ndAllFin m)))

ndAppL : {n : ℕ} (a b : Data.List.List (Fin n)) → ND (a Data.List.++ b) → ND a
ndAppL Data.List.[] b h = nd[]
ndAppL (x Data.List.∷ a) b (nd∷ hx rest) = nd∷ (λ o → hx (finInListAppendLeft o)) (ndAppL a b rest)

ndMiddle : {n : ℕ} (a b : Data.List.List (Fin n)) (x : Fin n) →
  ND (a Data.List.++ x Data.List.∷ b) → FinInList x a → ⊥
ndMiddle Data.List.[] b x h ()
ndMiddle (y Data.List.∷ a) b x (nd∷ hy rest) (finHere refl) =
  hy (finInListAppendRight {left = a} (finHere refl))
ndMiddle (y Data.List.∷ a) b x (nd∷ hy rest) (finThere o) = ndMiddle a b x rest o

ndIrrel : {n : ℕ} {x : Fin n} {l : Data.List.List (Fin n)} → ND l → (o o' : FinInList x l) → o ≡ o'
ndIrrel nd[] () ()
ndIrrel (nd∷ h rest) (finHere refl) (finHere refl) = refl
ndIrrel (nd∷ h rest) (finHere refl) (finThere o') = ⊥-elim (h o')
ndIrrel (nd∷ h rest) (finThere o) (finHere refl) = ⊥-elim (h o)
ndIrrel (nd∷ h rest) (finThere o) (finThere o') = cong finThere (ndIrrel rest o o')

appendOcc : {n : ℕ} {x : Fin n} (a b : Data.List.List (Fin n)) (o : FinInList x (a Data.List.++ b)) →
  (Σ (FinInList x a) (λ o1 → o ≡ finInListAppendLeft o1))
  ⊎ (Σ (FinInList x b) (λ o2 → o ≡ finInListAppendRight {left = a} o2))
appendOcc Data.List.[] b o = inj₂ (o , refl)
appendOcc (h Data.List.∷ a) b (finHere e) = inj₁ (finHere e , refl)
appendOcc (h Data.List.∷ a) b (finThere o) with appendOcc a b o
... | inj₁ (o1 , eq) = inj₁ (finThere o1 , cong finThere eq)
... | inj₂ (o2 , eq) = inj₂ (o2 , cong finThere eq)

-- positions in the output fold do not change when more operations are appended
posAppendL : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} (l : L Γ τ n) (f : Fin n → Fin m) (c : Fin m)
  (left right : Data.List.List (Fin n)) (prefix : ctxt) (ix : Fin n) (o : FinInList ix left)
  (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) (same : f ix ≡ c) →
  memberPosition (clusterOutputFoldContains l f c (left Data.List.++ right) prefix ix (finInListAppendLeft o) mem same)
  ≡ memberPosition (clusterOutputFoldContains l f c left prefix ix o mem same)
posAppendL l f c (h Data.List.∷ rest) right prefix .h (finHere refl) mem same
  with f h Data.Fin.≟ c
... | no ¬same = ⊥-elim (¬same same)
... | yes refl =
  trans
    (memberPositionPrefix l f _ (rest Data.List.++ right) (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h))))
      (appendRightMember mem))
    (sym (memberPositionPrefix l f _ rest (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h))))
      (appendRightMember mem)))
posAppendL l f c (h Data.List.∷ rest) right prefix ix (finThere o) mem same
  with f h Data.Fin.≟ c
... | no _ = posAppendL l f c rest right prefix ix o mem same
... | yes refl =
  posAppendL l f _ rest right (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h)))) ix o mem same

-- depths of the pointers of a list
DepthIn : {Γ : ctxt} {xs : List ATy'} → ℕ → AllIn Γ xs → Set
DepthIn d all[] = ⊥
DepthIn d (all∷ p rest) = (depth p ≡ d) ⊎ DepthIn d rest

depthInWeaken : {Γ : ctxt} {xs : List ATy'} {x : ATy'} (d : ℕ) (ixs : AllIn Γ xs) →
  DepthIn d (weakenAllIn ixs (wno {a = x} wid)) → Σ ℕ (λ d' → d ≡ suc d' × DepthIn d' ixs)
depthInWeaken d all[] ()
depthInWeaken d (all∷ p rest) (inj₁ e) = depth p , trans (sym e) (cong depth (weakenIdxUnderHead p)) , inj₁ refl
depthInWeaken d (all∷ p rest) (inj₂ r) with depthInWeaken d rest r
... | d' , e , r' = d' , e , inj₂ r'

-- the slots of the outputs that a merge plan uses
used : {Γ outputs envs inputs : List ATy'} → MergePlan Γ outputs envs inputs → Flags
used plan[] = Data.List.[]
used (passOutput plan) = false Data.List.∷ used plan
used (useOutput _ plan) = true Data.List.∷ used plan
used (useEnvironment _ plan) = used plan

notLtSelf : (ln k : ℕ) → suc (ln + k) ≤ ln → ⊥
notLtSelf zero k ()
notLtSelf (suc ln) k (s≤s h) = notLtSelf ln k h

predLe : {a b : ℕ} → suc a ≤ suc b → suc a ≤ suc b
predLe h = h

planInv : {Γ outputs envs inputs : List ATy'} (plan : MergePlan Γ outputs envs inputs) (d : ℕ) →
  DepthIn d (mergePlanInputs plan) → suc d ≤ ctxtLength outputs → flagAt (used plan) d ≡ true
planInv plan[] d () ()
planInv (passOutput plan) d r lt with depthInWeaken d _ r
... | d' , refl , r' with lt
...   | s≤s lt' = planInv plan d' r' lt'
planInv {Γ = Γ} (useOutput {x = x} {outputs = outputs} _ plan) d (inj₁ e) lt =
  subst (λ v → flagAt (true Data.List.∷ used plan) v ≡ true)
    (sym (trans (sym e)
      (trans (cong (depth {Δ = (x ◅ outputs) ◅◅ Γ}) (weakenIdxAppendLeft {left = x ◅ outputs} {right = Γ} (done refl ◅ ε)))
             (trans (depthPos {Γ = (x ◅ outputs) ◅◅ Γ} _) (memberPositionAppendLeft {Γ = x ◅ outputs} {Δ = Γ} (done refl ◅ ε))))))
    refl
planInv (useOutput _ plan) d (inj₂ r) lt with depthInWeaken d _ r
... | d' , refl , r' with lt
...   | s≤s lt' = planInv plan d' r' lt'
planInv {Γ = Γ} (useEnvironment {outputs = outputs} ix plan) d (inj₁ e) lt =
  ⊥-elim (notLtSelf (ctxtLength outputs) (depth ix)
    (subst (λ v → suc v ≤ ctxtLength outputs)
      (trans (sym e)
        (trans (cong depth (weakenIdxAppendRight {left = outputs} {right = Γ} ix))
          (trans (depthPos _)
            (trans (memberPositionAppendRight {Γ = outputs} ix)
                   (cong (ctxtLength outputs +_) (sym (depthPos ix)))))))
      lt))
planInv (useEnvironment _ plan) d (inj₂ r) lt = planInv plan d r lt

flagAtHd : (cl : Flags) → flagAt cl 0 ≡ hdF cl
flagAtHd Data.List.[] = refl
flagAtHd (b Data.List.∷ bs) = refl

flagAtTl : (cl : Flags) (k : ℕ) → flagAt (tlF cl) k ≡ flagAt cl (suc k)
flagAtTl Data.List.[] k = refl
flagAtTl (b Data.List.∷ bs) k = refl

-- a used slot, or a slot that was consumed before, is consumed in the fused cluster
planCons : {Γ outputs envs inputs ro : List ATy'} (plan : MergePlan Γ outputs envs inputs) (cl cr : Flags) (k : ℕ) →
  suc k ≤ ctxtLength outputs → (flagAt (used plan) k ≡ true ⊎ flagAt cl k ≡ true) →
  flagAt (consFusion (mergePlanToFusion {rightOutputs = ro} plan) cl cr) k ≡ true
planCons plan[] cl cr k () h
planCons (passOutput plan) cl cr zero lt (inj₁ ())
planCons (passOutput plan) cl cr zero lt (inj₂ h) = trans (sym (flagAtHd cl)) h
planCons (passOutput plan) cl cr (suc k) (s≤s lt) (inj₁ h) = planCons plan (tlF cl) cr k lt (inj₁ h)
planCons (passOutput plan) cl cr (suc k) (s≤s lt) (inj₂ h) =
  planCons plan (tlF cl) cr k lt (inj₂ (trans (flagAtTl cl k) h))
planCons (useOutput _ plan) cl cr zero lt h = refl
planCons (useOutput _ plan) cl cr (suc k) (s≤s lt) (inj₁ h) = planCons plan (tlF cl) cr k lt (inj₁ h)
planCons (useOutput _ plan) cl cr (suc k) (s≤s lt) (inj₂ h) =
  planCons plan (tlF cl) cr k lt (inj₂ (trans (flagAtTl cl k) h))
planCons (useEnvironment _ plan) cl cr k lt h = planCons plan cl cr k lt h

consLeftIns : {lo ri ro ti to : List ATy'} (xs : List ATy') (f : Fusion ε lo ri ro ti to) (cl cr : Flags) →
  consFusion (leftInsExact xs f) cl cr ≡ consFusion f cl cr
consLeftIns ε f cl cr = refl
consLeftIns (x ◅ xs) f cl cr = consLeftIns xs f cl cr

permAny : {Γ : ctxt} {xs ys : List ATy'} (d : ℕ) (p : Permutation xs ys) (ixs : AllIn Γ ys) →
  DepthIn d (unpermuteAllIn p ixs) → DepthIn d ixs
permAny d perm-empty all[] ()
permAny d (perm-keep p) (all∷ ix ixs) (inj₁ e) = inj₁ e
permAny d (perm-keep p) (all∷ ix ixs) (inj₂ r) = inj₂ (permAny d p ixs r)
permAny d perm-swap (all∷ iy (all∷ ix ixs)) (inj₁ e) = inj₂ (inj₁ e)
permAny d perm-swap (all∷ iy (all∷ ix ixs)) (inj₂ (inj₁ e)) = inj₁ e
permAny d perm-swap (all∷ iy (all∷ ix ixs)) (inj₂ (inj₂ r)) = inj₂ (inj₂ r)
permAny d (perm-trans p q) ixs r = permAny d q ixs (permAny d p (unpermuteAllIn q ixs) r)

-- a located input that is the output of an operation of the same cluster points into the prefix
ConsLoc : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (consumer : Fin n) (prior : Data.List.List (Fin n)) (prefix : ctxt)
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
  (earlier : ∀ {producer} → FinBefore producer consumer → FinInList producer prior)
  {inputs : ctxt} (ptrs : AllIn (prefix ◅◅ clusterEnvironment l s cl) inputs) (ix : Fin n) → Set
ConsLoc l s cl consumer prior prefix prefixMatch earlier ptrs ix =
  Σ (FinBefore ix consumer) λ pb → Σ ATy' λ a → Σ (a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) λ mem →
  Σ (Solution.clusterOf s ix ≡ cl) λ same → Σ ℕ λ d →
  (d ≡ memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl prior ε ix (earlier pb) mem same))
  × DepthIn d ptrs × (suc d ≤ ctxtLength prefix)

locCons1 : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (consumer : Fin n) (prior : Data.List.List (Fin n)) (prefix : ctxt)
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
  (earlier : ∀ {producer} → FinBefore producer consumer → FinInList producer prior)
  (p : a ∈ (prefix ◅◅ clusterEnvironment l s cl)) (src : ValueSource l a) →
  InputSourceLocation l s cl consumer prior prefix prefixMatch earlier p src →
  (ix : Fin n) (outs : List ATy') (m : a ∈ outs) (om : outs ≡ AOut (proj₁ (proj₂ (lookupOp l ix)))) →
  src ≡ operationSource ix outs m om → Solution.clusterOf s ix ≡ cl →
  Σ (FinBefore ix consumer) λ pb → Σ ATy' λ a' → Σ (a' ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) λ mem →
  Σ (Solution.clusterOf s ix ≡ cl) λ same →
  (depth p ≡ memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl prior ε ix (earlier pb) mem same))
  × (suc (depth p) ≤ ctxtLength prefix)
locCons1 l s cl consumer prior prefix prefixMatch earlier _ src (externalInput external .src eq') ix outs m om eq same
  with trans (sym eq') eq
... | ()
locCons1 l s cl consumer prior prefix prefixMatch earlier _ src
  (prefixInputSource producer outs' m' om' pb ps .src eq') ix outs m om eq same
  with trans (sym eq') eq
... | refl =
  pb , _ , _ , ps ,
  trans (depthPos _)
    (trans (memberPositionAppendLeft _)
      (memberPositionSubst prefixMatch _)) ,
  leftDepthLt _
locCons1 l s cl consumer prior prefix prefixMatch earlier _ src
  (priorClusterInputSource producer outs' m' om' cm consumerSame .src eq') ix outs m om eq same
  with trans (sym eq') eq
... | refl = ⊥-elim (notBefore (Solution.clusterOf s consumer) cm (trans same (sym consumerSame)))

locCons : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (consumer : Fin n) (prior : Data.List.List (Fin n)) (prefix : ctxt)
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
  (earlier : ∀ {producer} → FinBefore producer consumer → FinInList producer prior)
  {inputs : ctxt} (ptrs : AllIn (prefix ◅◅ clusterEnvironment l s cl) inputs) (srcs : Sources l inputs) →
  InputSourceLocations l s cl consumer prior prefix prefixMatch earlier ptrs srcs →
  (ix : Fin n) → AnySrc ix srcs → Solution.clusterOf s ix ≡ cl →
  ConsLoc l s cl consumer prior prefix prefixMatch earlier ptrs ix
locCons l s cl consumer prior prefix prefixMatch earlier .all[] .sources[] inputSources[] ix () same
locCons l s cl consumer prior prefix prefixMatch earlier _ _ (inputSources∷ {member = p} {source = src} loc rest) ix
  (inj₁ (outs , m , om , eq)) same
  with locCons1 l s cl consumer prior prefix prefixMatch earlier p src loc ix outs m om eq same
... | pb , a , mem , same' , e , bd = pb , a , mem , same' , depth p , e , inj₁ refl , bd
locCons l s cl consumer prior prefix prefixMatch earlier _ _ (inputSources∷ loc rest) ix (inj₂ r) same
  with locCons l s cl consumer prior prefix prefixMatch earlier _ _ rest ix r same
... | pb , a , mem , same' , d , e , dep , bd = pb , a , mem , same' , d , e , inj₂ dep , bd

anyFromEntry : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} (ix consumer : Fin n)
  (e : Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ))
  (em : lookupOpWithInputs l consumer ≡ e) (srcs : Sources l (proj₁ e)) →
  srcs ≡ subst (λ context → Sources l context) (cong proj₁ em)
           (DataflowGraph.operationContexts (dataflowGraph l) consumer) →
  AnySrc ix (selectSources (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l consumer))))
                           (DataflowGraph.operationContexts (dataflowGraph l) consumer)) →
  AnySrc ix (selectSources (proj₂ (proj₂ (proj₂ e))) srcs)
anyFromEntry {l = l} ix consumer .(lookupOpWithInputs l consumer) refl
  .(DataflowGraph.operationContexts (dataflowGraph l) consumer) refl h = h

evCons : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l}
  (cl : Fin (Solution.m s)) (consumer : Fin n) (prefix : ctxt) (prior : Data.List.List (Fin n))
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
  (earlier : ∀ {producer} → FinBefore producer consumer → FinInList producer prior)
  (sameCluster : Solution.clusterOf s consumer ≡ cl)
  (strong : StrongOpWithInputs (proj₁ (lookupOpWithInputs l consumer)) (proj₁ (proj₂ (lookupOpWithInputs l consumer)))) →
  (ev : OperationInputEvidence l s cl consumer prefix prior prefixMatch earlier sameCluster
          (lookupOpWithInputs l consumer) strong) →
  (ix : Fin n) →
  AnySrc ix (selectSources (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l consumer))))
                           (DataflowGraph.operationContexts (dataflowGraph l) consumer)) →
  Solution.clusterOf s ix ≡ cl →
  Σ (FinBefore ix consumer) λ pb → Σ ATy' λ a → Σ (a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) λ mem →
  Σ (Solution.clusterOf s ix ≡ cl) λ same → Σ ℕ λ d →
  (d ≡ memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl prior ε ix (earlier pb) mem same))
  × DepthIn d (mergePlanInputs (SplitAllIn.routing (OperationInputEvidence.inputSplit ev)))
  × (suc d ≤ ctxtLength prefix)
evCons {l = l} {s = s} cl consumer prefix prior prefixMatch earlier sameCluster strong ev ix any same
  with locCons l s cl consumer prior prefix prefixMatch earlier _ _
         (OperationInputEvidence.inputSourceLocations ev) ix
         (anyFromEntry ix consumer _ (OperationInputEvidence.entryMatch ev) _
            (OperationInputEvidence.operationSourcesMatch ev) any) same
... | pb , a , mem , same' , d , e , dep , bd =
  pb , a , mem , same' , d , e ,
  permAny d (SplitAllIn.reorder (OperationInputEvidence.inputSplit ev)) _
    (subst (DepthIn d) (OperationInputEvidence.inputRoutingAgreement ev) dep) ,
  bd

-- true flags lie inside the outputs
Bounded : ℕ → Flags → Set
Bounded k fs = (j : ℕ) → flagAt fs j ≡ true → suc j ≤ k

boundTl : (k : ℕ) (fs : Flags) → Bounded (suc k) fs → Bounded k (tlF fs)
boundTl k fs h j e with h (suc j) (trans (sym (flagAtTl fs j)) e)
... | s≤s r = r

boundHd : (k : ℕ) (fs : Flags) → Bounded (suc k) fs → hdF fs ≡ true → ⊤
boundHd k fs h e = tt

boundCons : (k : ℕ) (b : Bool) (fs : Flags) → Bounded k fs → Bounded (suc k) (b Data.List.∷ fs)
boundCons k b fs h zero e = s≤s z≤n
boundCons k b fs h (suc j) e = s≤s (h j e)

boundNil : (k : ℕ) → Bounded k Data.List.[]
boundNil k j ()

hdBound : (fs : Flags) → hdF fs ≡ true → (k : ℕ) → Bounded k fs → suc 0 ≤ k
hdBound fs e k h = h 0 (trans (flagAtHd fs) e)

boundCong : {k k' : ℕ} {fs : Flags} → k ≡ k' → Bounded k fs → Bounded k' fs
boundCong refl h = h

consFusionBound : {li lo ri ro ti to : List ATy'} (f : Fusion li lo ri ro ti to) (cl cr : Flags) →
  Bounded (ctxtLength lo) cl → Bounded (ctxtLength ro) cr → Bounded (ctxtLength to) (consFusion f cl cr)
consFusionBound Base cl cr hl hr = boundNil 0
consFusionBound (Vertical o f) cl cr hl hr = consFusionBound f (tlF cl) cr (boundTl _ cl hl) hr
consFusionBound (Diagonal o f) cl cr hl hr =
  boundCons _ true _ (consFusionBound f (tlF cl) cr (boundTl _ cl hl) hr)
consFusionBound (Horizontal f) cl cr hl hr = consFusionBound f cl cr hl hr
consFusionBound (leftIn f) cl cr hl hr = consFusionBound f cl cr hl hr
consFusionBound (rightIn f) cl cr hl hr = consFusionBound f cl cr hl hr
consFusionBound (leftOut f) cl cr hl hr =
  boundCons _ (hdF cl) _ (consFusionBound f (tlF cl) cr (boundTl _ cl hl) hr)
consFusionBound (rightOut f) cl cr hl hr =
  boundCons _ (hdF cr) _ (consFusionBound f cl (tlF cr) hl (boundTl _ cr hr))

consVecBound : {Γ : ctxt} {τ : ATy} (c : Cluster Γ τ) → Bounded (ctxtLength (AOut τ)) (consVec c)
consVecBound (sop o) = boundNil _
consVecBound (fuse p x l r) = consFusionBound x _ _ (consVecBound l) (consVecBound r)

-- sources are before their consumer
selectBefore : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {consumer : Fin n} {Δ inputs : ctxt}
  (ins : AllIn Δ inputs) (srcs : Sources l Δ) → SourcesBefore consumer srcs →
  SourcesBefore consumer (selectSources ins srcs)
selectBefore all[] srcs h = sourcesBefore[]
selectBefore (all∷ p rest) srcs h = sourcesBefore∷ (sourceBeforeAt srcs h p) (selectBefore rest srcs h)

anyBefore : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {consumer : Fin n} {Δ : ctxt} (ix : Fin n)
  (srcs : Sources l Δ) → SourcesBefore consumer srcs → AnySrc ix srcs → FinBefore ix consumer
anyBefore ix sources[] h ()
anyBefore ix (sources∷ src rest) (sourcesBefore∷ sb rb) (inj₁ (outs , m , om , refl)) with sb
... | operationBefore .m .om fb = fb
anyBefore ix (sources∷ src rest) (sourcesBefore∷ sb rb) (inj₂ r) = anyBefore ix rest rb r

beforeIrrefl : {n : ℕ} {x : Fin n} → FinBefore x x → ⊥
beforeIrrefl (beforeSuc b) = beforeIrrefl b

-- the position of an operation's output in the fold does not depend on the chosen member
foldPosMem : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a a' : ATy'} (l : L Γ τ n) (f : Fin n → Fin m) (c : Fin m)
  (indices : Data.List.List (Fin n)) (prefix : ctxt) (ix : Fin n) (o : FinInList ix indices)
  (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) (mem' : a' ∈ AOut (proj₁ (proj₂ (lookupOp l ix))))
  (same same' : f ix ≡ c) →
  memberPosition (clusterOutputFoldContains l f c indices prefix ix o mem same)
  ≡ memberPosition (clusterOutputFoldContains l f c indices prefix ix o mem' same')
foldPosMem l f c (h Data.List.∷ rest) prefix .h (finHere refl) mem mem' same same'
  with f h Data.Fin.≟ c
... | no ¬same = ⊥-elim (¬same same)
... | yes refl =
  trans
    (memberPositionPrefix l f _ rest (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h)))) (appendRightMember mem))
    (trans
      (trans (memberPositionAppendRight {Γ = prefix} mem)
        (trans (cong (ctxtLength prefix +_) (trans (outPos (proj₂ (proj₂ (lookupOp l h))) mem)
                                                   (sym (outPos (proj₂ (proj₂ (lookupOp l h))) mem'))))
               (sym (memberPositionAppendRight {Γ = prefix} mem'))))
      (sym (memberPositionPrefix l f _ rest (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h)))) (appendRightMember mem'))))
foldPosMem l f c (h Data.List.∷ rest) prefix ix (finThere o) mem mem' same same'
  with f h Data.Fin.≟ c
... | no _ = foldPosMem l f c rest prefix ix o mem mem' same same'
... | yes refl = foldPosMem l f _ rest (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h)))) ix o mem mem' same same'

consumedB : {Γ outs : ctxt} → BuiltCluster Γ outs → ℕ → Set
consumedB noCluster k = ⊥
consumedB (hasCluster c _) k = flagAt (consVec c) k ≡ true

-- every consumer that was scanned has its producers marked as consumed
InvC : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s))
  (prior : Data.List.List (Fin n)) {pre : ctxt} → BuiltCluster (clusterEnvironment l s cl) pre → Set
InvC {n = n} l s cl prior built =
  (jx : Fin n) → FinInList jx prior → Solution.clusterOf s jx ≡ cl →
  (ix : Fin n) (a : ATy') (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix))))
  (o : FinInList ix prior) (same : Solution.clusterOf s ix ≡ cl) →
  AnySrc ix (srcsOf l jx) →
  consumedB built (memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl prior ε ix o mem same))

-- the scanned operations of the cluster are closed under their predecessors
ClosedC : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s))
  (prior : Data.List.List (Fin n)) → Set
ClosedC {n = n} l s cl prior =
  (jx : Fin n) → FinInList jx prior → Solution.clusterOf s jx ≡ cl →
  (y : Fin n) → FinBefore y jx → FinInList y prior

singleOcc : {n : ℕ} {x y : Fin n} → FinInList x (y Data.List.∷ Data.List.[]) → x ≡ y
singleOcc (finHere e) = e
singleOcc (finThere ())

addStep : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s))
  (jx : Fin n) (prior : Data.List.List (Fin n))
  (earlierJ : ∀ {y} → FinBefore y jx → FinInList y prior)
  (jxNew : FinInList jx prior → ⊥) {pre pre' : ctxt}
  (built : BuiltCluster (clusterEnvironment l s cl) pre) (built' : BuiltCluster (clusterEnvironment l s cl) pre')
  (mono : (k : ℕ) → consumedB built k → consumedB built' k)
  (newCons : (ix : Fin n) (a : ATy') (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix))))
             (o : FinInList ix prior) (same : Solution.clusterOf s ix ≡ cl) →
             AnySrc ix (srcsOf l jx) →
             consumedB built' (memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl prior ε ix o mem same))) →
  ClosedC l s cl prior → InvC l s cl prior built →
  ClosedC l s cl (prior Data.List.++ Data.List.[ jx ]) × InvC l s cl (prior Data.List.++ Data.List.[ jx ]) built'
addStep l s cl jx prior earlierJ jxNew built built' mono newCons closed inv = closed' , inv'
  where
    closed' : ClosedC l s cl (prior Data.List.++ Data.List.[ jx ])
    closed' jx0 oj cj y fb with appendOcc prior Data.List.[ jx ] oj
    ... | inj₁ (oj1 , _) = finInListAppendLeft (closed jx0 oj1 cj y fb)
    ... | inj₂ (oj2 , _) with singleOcc oj2
    ...   | refl = finInListAppendLeft (earlierJ fb)

    before : (jx0 ix : Fin _) → AnySrc ix (srcsOf l jx0) → FinBefore ix jx0
    before jx0 ix any0 =
      anyBefore ix (srcsOf l jx0)
        (selectBefore _ _ (DataflowGraph.operationContextSourcesBefore (dataflowGraph l) jx0)) any0

    inv' : InvC l s cl (prior Data.List.++ Data.List.[ jx ]) built'
    inv' jx0 oj cj ix a mem o same any0 with appendOcc prior Data.List.[ jx ] oj
    inv' jx0 oj cj ix a mem o same any0 | inj₁ (oj1 , _) with appendOcc prior Data.List.[ jx ] o
    inv' jx0 oj cj ix a mem o same any0 | inj₁ (oj1 , _) | inj₁ (o1 , refl) =
      subst (consumedB built') (sym (posAppendL l (Solution.clusterOf s) cl prior Data.List.[ jx ] ε ix o1 mem same))
        (mono _ (inv jx0 oj1 cj ix a mem o1 same any0))
    inv' jx0 oj cj ix a mem o same any0 | inj₁ (oj1 , _) | inj₂ (o2 , _) with singleOcc o2
    ... | refl = ⊥-elim (jxNew (closed jx0 oj1 cj ix (before jx0 ix any0)))
    inv' jx0 oj cj ix a mem o same any0 | inj₂ (oj2 , _) with singleOcc oj2
    inv' .jx oj cj ix a mem o same any0 | inj₂ (oj2 , _) | refl with appendOcc prior Data.List.[ jx ] o
    ... | inj₁ (o1 , refl) =
      subst (consumedB built') (sym (posAppendL l (Solution.clusterOf s) cl prior Data.List.[ jx ] ε ix o1 mem same))
        (newCons ix a mem o1 same any0)
    ... | inj₂ (o2 , _) with singleOcc o2
    ...   | refl = ⊥-elim (beforeIrrefl (before jx jx any0))

-- an operation of another cluster does not change anything
skipStep : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s))
  (ix : Fin n) (prior : Data.List.List (Fin n)) → Solution.clusterOf s ix ≢ cl →
  {pre : ctxt} (built : BuiltCluster (clusterEnvironment l s cl) pre) →
  ClosedC l s cl prior → InvC l s cl prior built →
  ClosedC l s cl (prior Data.List.++ Data.List.[ ix ]) × InvC l s cl (prior Data.List.++ Data.List.[ ix ]) built
skipStep l s cl ix prior neq built closed inv = closed' , inv'
  where
    closed' : ClosedC l s cl (prior Data.List.++ Data.List.[ ix ])
    closed' jx0 oj cj y fb with appendOcc prior Data.List.[ ix ] oj
    ... | inj₁ (oj1 , _) = finInListAppendLeft (closed jx0 oj1 cj y fb)
    ... | inj₂ (oj2 , _) with singleOcc oj2
    ...   | refl = ⊥-elim (neq cj)

    inv' : InvC l s cl (prior Data.List.++ Data.List.[ ix ]) built
    inv' jx0 oj cj ix' a mem o same any0 with appendOcc prior Data.List.[ ix ] oj
    inv' jx0 oj cj ix' a mem o same any0 | inj₂ (oj2 , _) with singleOcc oj2
    ... | refl = ⊥-elim (neq cj)
    inv' jx0 oj cj ix' a mem o same any0 | inj₁ (oj1 , _) with appendOcc prior Data.List.[ ix ] o
    inv' jx0 oj cj ix' a mem o same any0 | inj₁ (oj1 , _) | inj₂ (o2 , _) with singleOcc o2
    ... | refl = ⊥-elim (neq same)
    inv' jx0 oj cj ix' a mem o same any0 | inj₁ (oj1 , _) | inj₁ (o1 , refl) =
      subst (consumedB built) (sym (posAppendL l (Solution.clusterOf s) cl prior Data.List.[ ix ] ε ix' o1 mem same))
        (inv jx0 oj1 cj ix' a mem o1 same any0)

evConsEps : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l}
  (cl : Fin (Solution.m s)) (consumer : Fin n) (prior : Data.List.List (Fin n))
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ ε)
  (earlier : ∀ {producer} → FinBefore producer consumer → FinInList producer prior)
  (sameCluster : Solution.clusterOf s consumer ≡ cl)
  (strong : StrongOpWithInputs (proj₁ (lookupOpWithInputs l consumer)) (proj₁ (proj₂ (lookupOpWithInputs l consumer)))) →
  (ev : OperationInputEvidence l s cl consumer ε prior prefixMatch earlier sameCluster
          (lookupOpWithInputs l consumer) strong) →
  (ix : Fin n) → AnySrc ix (srcsOf l consumer) → Solution.clusterOf s ix ≡ cl → ⊥
evConsEps cl consumer prior pm earlier sameCluster strong ev ix any same
  with evCons cl consumer ε prior pm earlier sameCluster strong ev ix any same
... | pb , a , mem , same' , d , e , dep , ()

-- fusing one more operation keeps the consumed slots
consMono : {Γ : ctxt} {τ σ : ATy} {γ ρ : ctxt} (c : Cluster Γ τ) (o : Op Γ σ) (split : SplitAllIn Γ (AOut τ) γ ρ (AIn σ))
  {ins : AllIn Γ _} (k : ℕ) → flagAt (consVec c) k ≡ true →
  consumedB (hasCluster (consCluster c o split) ins) k
consMono {τ = τ} c o split k h =
  trans (cong (λ z → flagAt z k) (consLeftIns (AIn τ) _ (consVec c) Data.List.[]))
        (planCons (SplitAllIn.routing split) (consVec c) Data.List.[] k (consVecBound c k h) (inj₂ h))

consNew : {Γ : ctxt} {τ σ : ATy} {γ ρ : ctxt} (c : Cluster Γ τ) (o : Op Γ σ) (split : SplitAllIn Γ (AOut τ) γ ρ (AIn σ))
  {ins : AllIn Γ _} (d : ℕ) → DepthIn d (mergePlanInputs (SplitAllIn.routing split)) → suc d ≤ ctxtLength (AOut τ) →
  consumedB (hasCluster (consCluster c o split) ins) d
consNew {τ = τ} c o split d dep bd =
  trans (cong (λ z → flagAt z d) (consLeftIns (AIn τ) _ (consVec c) Data.List.[]))
        (planCons (SplitAllIn.routing split) (consVec c) Data.List.[] d bd
          (inj₁ (planInv (SplitAllIn.routing split) d dep bd)))

hasNew : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l}
  (cl : Fin (Solution.m s)) (consumer : Fin n) {τc : ATy} (prior : Data.List.List (Fin n))
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ AOut τc)
  (earlier : ∀ {producer} → FinBefore producer consumer → FinInList producer prior)
  (sameCluster : Solution.clusterOf s consumer ≡ cl)
  (strong : StrongOpWithInputs (proj₁ (lookupOpWithInputs l consumer)) (proj₁ (proj₂ (lookupOpWithInputs l consumer)))) →
  (ev : OperationInputEvidence l s cl consumer (AOut τc) prior prefixMatch earlier sameCluster
          (lookupOpWithInputs l consumer) strong) →
  ND prior →
  (c : Cluster (clusterEnvironment l s cl) τc)
  (o : Op (clusterEnvironment l s cl) (proj₁ (proj₂ (lookupOpWithInputs l consumer)))) →
  {ins : AllIn (clusterEnvironment l s cl) _} →
  (ix : Fin n) (a : ATy') (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix))))
  (oc : FinInList ix prior) (same : Solution.clusterOf s ix ≡ cl) → AnySrc ix (srcsOf l consumer) →
  consumedB (hasCluster (consCluster c o (OperationInputEvidence.inputSplit ev)) ins)
    (memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl prior ε ix oc mem same))
hasNew {l = l} {s = s} cl consumer prior pm earlier sameCluster strong ev ndP c o {ins} ix a mem oc same any0
  with evCons cl consumer _ prior pm earlier sameCluster strong ev ix any0 same
... | pb , a0 , mem0 , same0 , d , e , dep , bd with ndIrrel ndP oc (earlier pb)
... | refl =
  subst (consumedB (hasCluster (consCluster c o (OperationInputEvidence.inputSplit ev)) ins))
    (sym (trans (foldPosMem l (Solution.clusterOf s) cl prior ε ix (earlier pb) mem mem0 same same0) (sym e)))
    (consNew c o (OperationInputEvidence.inputSplit ev) {ins} d dep bd)

scanCons : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (plan : BuildSolution l s)
  (cl : Fin (Solution.m s)) {Ls : Data.List.List (Fin n)} → ND Ls →
  {prior indices : Data.List.List (Fin n)} {pre final : ctxt} →
  prior Data.List.++ indices ≡ Ls →
  (ev : ClusterEvidence l s cl prior indices pre final)
  (built : BuiltCluster (clusterEnvironment l s cl) pre) →
  ClosedC l s cl prior → InvC l s cl prior built →
  InvC l s cl Ls (buildClusterScan l s plan cl ev built)
scanCons l s plan cl ndL {prior} H clusterDone built closed inv =
  subst (λ P → InvC l s cl P built) (trans (sym (LP.++-identityʳ prior)) H) inv
scanCons l s plan cl ndL {prior} {ix Data.List.∷ indices} H (clusterSkip neq rest) built closed inv
  with skipStep l s cl ix prior neq built closed inv
... | closed' , inv' =
  scanCons l s plan cl ndL (trans (LP.++-assoc prior Data.List.[ ix ] indices) H) rest built closed' inv'
scanCons l s plan cl ndL {prior} {jx Data.List.∷ indices} H
  (clusterAdd {prefixMatch = pm} {earlier = earlier} sameCluster evidence rest) noCluster closed inv =
  let ndP = ndAppL prior (jx Data.List.∷ indices) (subst ND (sym H) ndL)
      jxNew = ndMiddle prior indices jx (subst ND (sym H) ndL)
      step = addStep l s cl jx prior earlier jxNew noCluster
               (hasCluster (sop (weakenedOpAtCluster l s plan cl jx sameCluster))
                 (unpermuteAllIn
                   (SplitAllIn.reorder (OperationInputEvidence.inputSplit evidence))
                   (mergePlanInputs (SplitAllIn.routing (OperationInputEvidence.inputSplit evidence)))))
               (λ k ())
               (λ ix' a mem o same any0 → ⊥-elim (evConsEps cl jx prior pm earlier sameCluster _ evidence ix' any0 same))
               closed inv
  in scanCons l s plan cl ndL (trans (LP.++-assoc prior Data.List.[ jx ] indices) H) rest _
       (proj₁ step) (proj₂ step)
scanCons l s plan cl ndL {prior} {jx Data.List.∷ indices} H
  (clusterAdd {prefixMatch = pm} {earlier = earlier} sameCluster evidence rest) (hasCluster c inputs) closed inv =
  let ndP = ndAppL prior (jx Data.List.∷ indices) (subst ND (sym H) ndL)
      jxNew = ndMiddle prior indices jx (subst ND (sym H) ndL)
      insNew = appendAllIn inputs
                 (mergePlanEnvironmentInputs (SplitAllIn.routing (OperationInputEvidence.inputSplit evidence)))
      step = addStep l s cl jx prior earlier jxNew (hasCluster c inputs)
               (hasCluster
                 (consCluster c (weakenedOpAtCluster l s plan cl jx sameCluster)
                   (OperationInputEvidence.inputSplit evidence))
                 insNew)
               (λ k h → consMono c (weakenedOpAtCluster l s plan cl jx sameCluster)
                          (OperationInputEvidence.inputSplit evidence) {insNew} k h)
               (λ ix' a mem o same any0 →
                  hasNew cl jx prior pm earlier sameCluster _ evidence ndP c
                    (weakenedOpAtCluster l s plan cl jx sameCluster) {insNew} ix' a mem o same any0)
               closed inv
  in scanCons l s plan cl ndL (trans (LP.++-assoc prior Data.List.[ jx ] indices) H) rest _
       (proj₁ step) (proj₂ step)

outMem : {Δ : ctxt} {ty : ATy} (op : Op Δ ty) → Σ ATy' (λ a → a ∈ AOut ty)
outMem (Map _) = _ , (done refl ◅ ε)
outMem (Generate _ _) = _ , (done refl ◅ ε)
outMem Gather = _ , (done refl ◅ ε)

-- which operation sits at a slot of a cluster
data SlotOf {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s)) :
     Data.List.List (Fin n) → ℕ → Fin n → Set where
  slotHere : {h : Fin n} {is : Data.List.List (Fin n)} → Solution.clusterOf s h ≡ cl →
    SlotOf l s cl (h Data.List.∷ is) 0 h
  slotYes : {h ix : Fin n} {is : Data.List.List (Fin n)} {k : ℕ} → Solution.clusterOf s h ≡ cl →
    SlotOf l s cl is k ix → SlotOf l s cl (h Data.List.∷ is) (suc k) ix
  slotNo : {h ix : Fin n} {is : Data.List.List (Fin n)} {k : ℕ} → Solution.clusterOf s h ≢ cl →
    SlotOf l s cl is k ix → SlotOf l s cl (h Data.List.∷ is) k ix

slotFlags : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s))
  (indices : Data.List.List (Fin n)) (k : ℕ) → flagAt (clusterFlagsScan l s cl indices) k ≡ true →
  Σ (Fin n) λ ix → SlotOf l s cl indices k ix × (Solution.fusedAway s ix ≡ true)
slotFlags l s cl Data.List.[] k ()
slotFlags l s cl (h Data.List.∷ indices) k e with Solution.clusterOf s h Data.Fin.≟ cl
slotFlags l s cl (h Data.List.∷ indices) k e | no ¬same with slotFlags l s cl indices k e
... | ix , sl , fa = ix , slotNo ¬same sl , fa
slotFlags l s cl (h Data.List.∷ indices) zero e | yes same = h , slotHere same , e
slotFlags l s cl (h Data.List.∷ indices) (suc k) e | yes same with slotFlags l s cl indices k e
... | ix , sl , fa = ix , slotYes same sl , fa

posThereNo : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} (l : L Γ τ n) (f : Fin n → Fin m) (c : Fin m)
  (h ix : Fin n) (indices : Data.List.List (Fin n)) (prefix : ctxt) → f h ≢ c →
  (o : FinInList ix indices) (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) (same : f ix ≡ c) →
  memberPosition (clusterOutputFoldContains l f c (h Data.List.∷ indices) prefix ix (finThere o) mem same)
  ≡ memberPosition (clusterOutputFoldContains l f c indices prefix ix o mem same)
posThereNo l f c h ix indices prefix ¬q o mem same with f h Data.Fin.≟ c
... | yes q = ⊥-elim (¬q q)
... | no _ = refl

posThereYes : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} (l : L Γ τ n) (f : Fin n → Fin m) (c : Fin m)
  (h ix : Fin n) (indices : Data.List.List (Fin n)) (prefix : ctxt) → f h ≡ c →
  (o : FinInList ix indices) (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) (same : f ix ≡ c) →
  memberPosition (clusterOutputFoldContains l f c (h Data.List.∷ indices) prefix ix (finThere o) mem same)
  ≡ memberPosition (clusterOutputFoldContains l f c indices (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h)))) ix o mem same)
posThereYes l f c h ix indices prefix q o mem same with f h Data.Fin.≟ c
posThereYes l f c h ix indices prefix q o mem same | no ¬q = ⊥-elim (¬q q)
posThereYes l f c h ix indices prefix q o mem same | yes refl = refl

posHere : {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} (l : L Γ τ n) (f : Fin n → Fin m) (c : Fin m)
  (h : Fin n) (indices : Data.List.List (Fin n)) (prefix : ctxt) → f h ≡ c →
  (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l h)))) (same : f h ≡ c) →
  memberPosition (clusterOutputFoldContains l f c (h Data.List.∷ indices) prefix h (finHere refl) mem same)
  ≡ ctxtLength prefix
posHere l f c h indices prefix q mem same with f h Data.Fin.≟ c
posHere l f c h indices prefix q mem same | no ¬q = ⊥-elim (¬q q)
posHere l f c h indices prefix q mem same | yes refl =
  trans (memberPositionPrefix l f _ indices (prefix ◅◅ AOut (proj₁ (proj₂ (lookupOp l h)))) (appendRightMember mem))
    (trans (memberPositionAppendRight {Γ = prefix} mem)
      (trans (cong (ctxtLength prefix +_) (outPos (proj₂ (proj₂ (lookupOp l h))) mem))
             (NatP.+-identityʳ (ctxtLength prefix))))

-- a flagged slot of a cluster is the output of a flagged operation
slotInv : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s))
  (indices : Data.List.List (Fin n)) (k : ℕ) (ix : Fin n) → SlotOf l s cl indices k ix →
  Σ (FinInList ix indices) λ o → Σ ATy' λ a →
  Σ (a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) λ mem → Σ (Solution.clusterOf s ix ≡ cl) λ same →
  memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl indices ε ix o mem same) ≡ k
slotInv l s cl .(h Data.List.∷ is) .0 .h (slotHere {h} {is} q) =
  finHere refl , _ , proj₂ (outMem (proj₂ (proj₂ (lookupOp l h)))) , q ,
  posHere l (Solution.clusterOf s) cl h is ε q _ q
slotInv l s cl .(h Data.List.∷ is) .(suc k) ix (slotYes {h} {.ix} {is} {k} q sl)
  with slotInv l s cl is k ix sl
... | o , a , mem , same , pos =
  finThere o , a , mem , same ,
  trans (posThereYes l (Solution.clusterOf s) cl h ix is ε q o mem same)
    (trans (memberPositionFoldShift l (Solution.clusterOf s) cl is (ε ◅◅ AOut (proj₁ (proj₂ (lookupOp l h)))) ix o mem same)
      (trans (cong (λ t → t + memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl is ε ix o mem same))
                (outCtxtLen (proj₂ (proj₂ (lookupOp l h)))))
             (cong suc pos)))
slotInv l s cl .(h Data.List.∷ is) k ix (slotNo {h} {.ix} {is} {.k} ¬q sl)
  with slotInv l s cl is k ix sl
... | o , a , mem , same , pos =
  finThere o , a , mem , same , trans (posThereNo l (Solution.clusterOf s) cl h ix is ε ¬q o mem same) pos

slotOp : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (cl : Fin (Solution.m s))
  (indices : Data.List.List (Fin n)) (k : ℕ) → flagAt (clusterFlagsScan l s cl indices) k ≡ true →
  Σ (Fin n) λ ix → Σ (FinInList ix indices) λ o → Σ ATy' λ a →
  Σ (a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) λ mem → Σ (Solution.clusterOf s ix ≡ cl) λ same →
  (memberPosition (clusterOutputFoldContains l (Solution.clusterOf s) cl indices ε ix o mem same) ≡ k)
  × (Solution.fusedAway s ix ≡ true)
slotOp l s cl indices k e with slotFlags l s cl indices k e
... | ix , sl , fa with slotInv l s cl indices k ix sl
...   | o , a , mem , same , pos = ix , o , a , mem , same , pos , fa

consBGen : {Γ outs : ctxt} (fs : Flags) (b : BuiltCluster Γ outs) →
  ((k : ℕ) → flagAt fs k ≡ true → consumedB b k) → ConsB fs (builtClusterToK b)
consBGen fs noCluster h k with flagAt fs k in e
... | true = ⊥-elim (h k e)
... | false = refl
consBGen fs (hasCluster c ins) h k e = h k e

consBuilt : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (plan : BuildSolution l s)
  (cl : Fin (Solution.m s)) → ConsC l s →
  ConsB (clusterFlagsOf l s cl)
    (builtClusterToK (buildClusterScan l s plan cl (BuildSolution.clusterEvidence plan cl) noCluster))
consBuilt {n = n} l s plan cl cc =
  consBGen (clusterFlagsOf l s cl) _ λ k e →
    let ix , o , a , mem , same , pos , fa = slotOp l s cl (Data.List.allFin n) k e
        jx , cj , any = cc ix fa
        inv = scanCons l s plan cl (ndAllFin n) {prior = Data.List.[]} {indices = Data.List.allFin n} refl
                (BuildSolution.clusterEvidence plan cl) noCluster (λ jx ()) (λ jx ())
    in subst (consumedB _) pos
         (inv jx (finInAllFin jx) (trans cj same) ix a mem o same any)

consScheduled : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (plan : BuildSolution l s)
  {clusters : Data.List.List (Fin (Solution.m s))} {environment final : ctxt}
  (sched : ClusterSchedule (clusterEnvironment l s) (outputsForCluster l (Solution.clusterOf s))
             clusters environment final)
  (results : AllIn final τ) → ConsC l s →
  ConsOK (Data.List.map (clusterFlagsOf l s) clusters) (buildScheduled l s plan sched results)
consScheduled l s plan scheduleDone results cc = tt
consScheduled l s plan (scheduleStep {cl = cl} refl rest) results cc =
  consBuilt l s plan cl cc , consScheduled l s plan rest results cc

-- the cluster structure of the fused program consumes every fused-away output
optimizeCons : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) → ConsC p s →
  ConsOK (Data.List.map (clusterFlagsOf p s) (Data.List.allFin (Solution.m s))) (optimize p s corr)
optimizeCons p s corr cc =
  consScheduled p s (deriveBuildSolution p s corr) (deriveClusterSchedule p s) (deriveResultSelection p s corr) cc
