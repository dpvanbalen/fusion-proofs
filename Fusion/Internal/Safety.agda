module Fusion.Internal.Safety where

import Data.List
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_; concat; map)
import Data.Fin.Properties
import Data.Nat.Properties as NatP
import Data.List.Properties as LP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal.Core
open import Fusion.Constraint
open import Fusion.Internal.Dataflow
open import Fusion.Internal.Optimize
open import Fusion.Internal.Liveness
open import Fusion.Internal.Total
open import Fusion.Internal.Position

depthPos : {Γ : ctxt} {a : ATy'} (p : a ∈ Γ) → depth p ≡ memberPosition p
depthPos (done refl ◅ ε) = refl
depthPos (step _ ◅ p) = cong suc (depthPos p)

rep : ℕ → Flags
rep zero = Data.List.[]
rep (suc k) = false Data.List.∷ rep k

flagAtRepR : (k : ℕ) (fl : Flags) (d : ℕ) → flagAt (rep k Data.List.++ fl) (k + d) ≡ flagAt fl d
flagAtRepR zero fl d = refl
flagAtRepR (suc k) fl d = flagAtRepR k fl d

flagAtRepL : (k : ℕ) (fl : Flags) (d : ℕ) → suc d ≤ k → flagAt (rep k Data.List.++ fl) d ≡ false
flagAtRepL zero fl d ()
flagAtRepL (suc k) fl zero lt = refl
flagAtRepL (suc k) fl (suc d) (s≤s lt) = flagAtRepL k fl d lt

flagAtBeyond : (xs : Flags) (d : ℕ) → flagAt xs (Data.List.length xs + d) ≡ false
flagAtBeyond Data.List.[] d = refl
flagAtBeyond (b Data.List.∷ xs) d = flagAtBeyond xs d

-- weakening under a head shifts the depth by one
depthUnderHead : {Γ : ctxt} {a x : ATy'} (p : a ∈ Γ) → depth (weakenIdx p (wno {a = x} (wid {Γ = Γ}))) ≡ suc (depth p)
depthUnderHead p = cong depth (weakenIdxUnderHead p)

safeWeaken : {Γ : ctxt} {xs : List ATy'} {x : ATy'} (b : Bool) (F : Flags) (ixs : AllIn Γ xs) →
  SafeAll (b Data.List.∷ F) (weakenAllIn ixs (wno {a = x} wid)) → SafeAll F ixs
safeWeaken b F all[] h = tt
safeWeaken b F (all∷ p ps) (hp , hs) =
  trans (cong (flagAt (b Data.List.∷ F)) (sym (depthUnderHead p))) hp , safeWeaken b F ps hs

-- the environment inputs of a merge plan are safe when all its inputs are, where its outputs count as safe
planEnvSafe : {Γ outputs envInputs inputs : List ATy'} (plan : MergePlan Γ outputs envInputs inputs)
  (fl : Flags) →
  SafeAll (rep (ctxtLength outputs) Data.List.++ fl) (mergePlanInputs plan) →
  SafeAll fl (mergePlanEnvironmentInputs plan)
planEnvSafe plan[] fl h = tt
planEnvSafe (passOutput plan) fl h = planEnvSafe plan fl (safeWeaken false _ _ h)
planEnvSafe (useOutput _ plan) fl (_ , h) = planEnvSafe plan fl (safeWeaken false _ _ h)
planEnvSafe {Γ = Γ} {outputs = outputs} (useEnvironment {x = x} ix plan) fl (hp , h) =
  trans
    (sym (flagAtRepR (ctxtLength outputs) fl (depth ix)))
    (trans
      (sym (cong (flagAt (rep (ctxtLength outputs) Data.List.++ fl))
             (trans (cong depth (weakenIdxAppendRightMember {left = outputs} ix))
               (trans (depthPos _)
                 (trans (memberPositionAppendRight {Γ = outputs} ix)
                        (cong (ctxtLength outputs +_) (sym (depthPos ix))))))))
      hp)
  , planEnvSafe plan fl h

permSafe : {Γ : ctxt} {xs ys : List ATy'} (F : Flags) (p : Permutation xs ys) (ixs : AllIn Γ ys) →
  SafeAll F (unpermuteAllIn p ixs) → SafeAll F ixs
permSafe F perm-empty all[] h = tt
permSafe F (perm-keep p) (all∷ ix ixs) (h , hs) = h , permSafe F p ixs hs
permSafe F perm-swap (all∷ iy (all∷ ix ixs)) (h1 , h2 , hs) = h2 , h1 , hs
permSafe F (perm-trans p q) ixs h = permSafe F q ixs (permSafe F p (unpermuteAllIn q ixs) h)

-- clusters before a cluster are different from it
inMapInject : {m : ℕ} {x : Fin (suc m)} {ys : Data.List.List (Fin m)} →
  FinInList x (Data.List.map Data.Fin.inject₁ ys) →
  Σ (Fin m) (λ y → Data.Fin.toℕ x ≡ Data.Fin.toℕ y × FinInList y ys)
inMapInject {ys = Data.List.[]} ()
inMapInject {ys = y Data.List.∷ ys} (finHere refl) = y , Data.Fin.Properties.toℕ-inject₁ y , finHere refl
inMapInject {ys = y Data.List.∷ ys} (finThere occ) with inMapInject occ
... | z , e , o = z , e , finThere o

inBeforeLt : {m : ℕ} (c : Fin m) {x : Fin m} → FinInList x (clustersBefore c) →
  Data.Fin.toℕ x Data.Nat.< Data.Fin.toℕ c
inBeforeLt {m = zero} ()
inBeforeLt {m = suc m} Data.Fin.zero ()
inBeforeLt {m = suc m} (Data.Fin.suc c) (finHere refl) =
  subst (λ v → v Data.Nat.< suc (Data.Fin.toℕ c)) (sym (Data.Fin.Properties.toℕ-inject₁ c)) (NatP.n<1+n (Data.Fin.toℕ c))
inBeforeLt {m = suc m} (Data.Fin.suc c) (finThere occ) with inMapInject occ
... | y , e , o =
  subst (λ v → v Data.Nat.< suc (Data.Fin.toℕ c)) (sym e)
    (NatP.<-trans (inBeforeLt c o) (NatP.n<1+n (Data.Fin.toℕ c)))

notBefore : {m : ℕ} (c : Fin m) {x : Fin m} → FinInList x (clustersBefore c) → x ≡ c → ⊥
notBefore c occ refl = NatP.<-irrefl refl (inBeforeLt _ occ)

concatLen : {m : ℕ} (outputs : Fin m → ctxt) (g : Fin m → Flags)
  (hl : (cl : Fin m) → ctxtLength (outputs cl) ≡ Data.List.length (g cl))
  (cs : Data.List.List (Fin m)) →
  ctxtLength (concat (map outputs (listToStar cs)))
  ≡ Data.List.length (concatFlags g cs)
concatLen outputs g hl Data.List.[] = refl
concatLen outputs g hl (h Data.List.∷ cs) =
  trans (ctxtLengthAppend (outputs h) _)
    (trans (cong (_+ _) (hl h))
      (trans (cong (Data.List.length (g h) +_) (concatLen outputs g hl cs))
             (sym (LP.length-++ (g h)))))

prevFlagsLen : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) →
  ctxtLength (outputsBeforeCluster l (Solution.clusterOf s) cl) ≡ Data.List.length (prevFlags l s cl)
prevFlagsLen l s cl =
  concatLen (outputsForCluster l (Solution.clusterOf s)) (clusterFlagsOf l s)
    (clusterLenFlags l s) (clustersBefore cl)

leftDepthLt : {Γ Δ : ctxt} {b : ATy'} (x : b ∈ Γ) → suc (depth (appendLeftMember {Δ = Δ} x)) ≤ ctxtLength Γ
leftDepthLt x =
  subst (λ v → suc v ≤ _) (sym (trans (depthPos _) (memberPositionAppendLeft x))) (posLt x)

priorFlag : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} (l : L Γ τ n) (s : Solution l)
  (consumer producer : Fin n) (cl : Fin (Solution.m s)) (prefix : ctxt)
  (cm : FinInList (Solution.clusterOf s producer) (clustersBefore (Solution.clusterOf s consumer)))
  (mm : a ∈ AOut (proj₁ (proj₂ (lookupOp l producer))))
  (same : Solution.clusterOf s consumer ≡ cl) →
  flagAt (rep (ctxtLength prefix) Data.List.++ prevFlags l s cl)
    (depth (appendRightMember {Γ = prefix} {Δ = clusterEnvironment l s cl}
      (appendLeftMember {Δ = Γ}
        (subst (λ cc → a ∈ outputsBeforeCluster l (Solution.clusterOf s) cc) same
          (operationOutputBeforeCluster l (Solution.clusterOf s) consumer producer cm mm)))))
  ≡ Solution.fusedAway s producer
priorFlag l s consumer producer .(Solution.clusterOf s consumer) prefix cm mm refl =
  trans
    (cong (flagAt (rep (ctxtLength prefix) Data.List.++ prevFlags l s (Solution.clusterOf s consumer)))
      (trans (depthPos _)
        (trans (memberPositionAppendRight {Γ = prefix} _)
          (cong (ctxtLength prefix +_)
            (trans (memberPositionAppendLeft _) (sym (depthPos _)))))))
    (trans (flagAtRepR (ctxtLength prefix) _ _)
      (trans (cong (flagAt (prevFlags l s (Solution.clusterOf s consumer))) (depthPos _))
             (beforeFlag l s consumer producer cm mm)))

-- classification of one located input pointer
locSafe1 : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (consumer : Fin n) (prior : Data.List.List (Fin n)) (prefix : ctxt)
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
  (earlier : ∀ {producer} → FinBefore producer consumer → FinInList producer prior)
  (p : a ∈ (prefix ◅◅ clusterEnvironment l s cl)) (src : ValueSource l a) →
  InputSourceLocation l s cl consumer prior prefix prefixMatch earlier p src →
  ((producer : Fin n) (outs : List ATy') (m : a ∈ outs)
     (om : outs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
     src ≡ operationSource producer outs m om →
     FinInList (Solution.clusterOf s producer) (clustersBefore (Solution.clusterOf s consumer)) →
     Solution.fusedAway s producer ≡ false) →
  flagAt (rep (ctxtLength prefix) Data.List.++ prevFlags l s cl) (depth p) ≡ false
locSafe1 {Γ = Γ} l s cl consumer prior prefix prefixMatch earlier _ src
  (externalInput external .src eq) cross =
  trans
    (cong (flagAt (rep (ctxtLength prefix) Data.List.++ prevFlags l s cl))
      (trans (depthPos _)
        (trans (memberPositionAppendRight {Γ = prefix} _)
          (cong (ctxtLength prefix +_)
            (trans (memberPositionAppendRight {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl} external)
                   (cong (ctxtLength (outputsBeforeCluster l (Solution.clusterOf s) cl) +_)
                         (sym (depthPos external))))))))
    (trans (flagAtRepR (ctxtLength prefix) _ _)
      (trans (cong (λ k → flagAt (prevFlags l s cl) (k + depth external)) (prevFlagsLen l s cl))
             (flagAtBeyond (prevFlags l s cl) (depth external))))
locSafe1 l s cl consumer prior prefix prefixMatch earlier _ src
  (prefixInputSource producer outs m om pb ps .src eq) cross =
  flagAtRepL (ctxtLength prefix) _ _ (leftDepthLt _)
locSafe1 l s cl consumer prior prefix prefixMatch earlier _ src
  (priorClusterInputSource producer outs m om cm consumerSame .src eq) cross =
  trans (priorFlag l s consumer producer cl prefix cm (subst (λ ot → _ ∈ ot) om m) consumerSame)
        (cross producer outs m om eq cm)

-- an input source from another (earlier) cluster is not fused away
CrossOne : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'} →
  Solution l → Fin n → ValueSource l a → Set
CrossOne {n = n} {l = l} {a = a} s consumer src =
  (producer : Fin n) (outs : List ATy') (m : a ∈ outs)
  (om : outs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  src ≡ operationSource producer outs m om →
  FinInList (Solution.clusterOf s producer) (clustersBefore (Solution.clusterOf s consumer)) →
  Solution.fusedAway s producer ≡ false

CrossAll : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {inputs : ctxt} →
  Solution l → Fin n → Sources l inputs → Set
CrossAll s consumer sources[] = ⊤
CrossAll s consumer (sources∷ src rest) = CrossOne s consumer src × CrossAll s consumer rest

locSafe : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (consumer : Fin n) (prior : Data.List.List (Fin n)) (prefix : ctxt)
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
  (earlier : ∀ {producer} → FinBefore producer consumer → FinInList producer prior)
  {inputs : ctxt} (ptrs : AllIn (prefix ◅◅ clusterEnvironment l s cl) inputs) (srcs : Sources l inputs) →
  InputSourceLocations l s cl consumer prior prefix prefixMatch earlier ptrs srcs →
  CrossAll s consumer srcs →
  SafeAll (rep (ctxtLength prefix) Data.List.++ prevFlags l s cl) ptrs
locSafe l s cl consumer prior prefix prefixMatch earlier .all[] .sources[] inputSources[] tt = tt
locSafe l s cl consumer prior prefix prefixMatch earlier _ _ (inputSources∷ loc rest) (c1 , cs) =
  locSafe1 l s cl consumer prior prefix prefixMatch earlier _ _ loc c1 ,
  locSafe l s cl consumer prior prefix prefixMatch earlier _ _ rest cs

-- the traversal constraint makes the cross-cluster sources safe
crossFromTraversal : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {a : ATy'} (s : Solution l)
  (consumer : Fin n) (required : ℕ) (src : ValueSource l a) →
  inputTraversal s consumer required src → CrossOne s consumer src
crossFromTraversal s consumer required (externalSource _) h producer outs m om () cm
crossFromTraversal s consumer required .(operationSource producer outs m om) h producer outs m om refl cm
  with Solution.clusterOf s producer Data.Fin.≟ Solution.clusterOf s consumer | h
... | yes same | _ = ⊥-elim (notBefore _ cm same)
... | no _ | f = f

crossOpTraversal : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} (s : Solution l)
  (consumer : Fin n) {Δ : ctxt} {ty : ATy} (op : Op Δ ty) (ins : AllIn Δ (AIn ty))
  (sources : Sources l Δ) → operationTraversal s consumer op ins sources →
  CrossAll s consumer (selectSources ins sources)
crossOpTraversal s consumer (Map _) (all∷ i all[]) sources h =
  crossFromTraversal s consumer _ _ h , tt
crossOpTraversal s consumer (Generate _ _) all[] sources h = tt
crossOpTraversal s consumer Gather (all∷ i (all∷ v all[])) sources (h1 , h2 , _) =
  crossFromTraversal s consumer _ _ h1 , crossFromTraversal s consumer _ _ h2 , tt

crossFromEntry : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} (s : Solution l) (ix : Fin n)
  (e : Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ))
  (em : lookupOpWithInputs l ix ≡ e) (srcs : Sources l (proj₁ e)) →
  srcs ≡ subst (λ context → Sources l context) (cong proj₁ em)
           (DataflowGraph.operationContexts (dataflowGraph l) ix) →
  operationTraversalAt l s ix →
  CrossAll s ix (selectSources (proj₂ (proj₂ (proj₂ e))) srcs)
crossFromEntry {l = l} s ix .(lookupOpWithInputs l ix) refl .(DataflowGraph.operationContexts (dataflowGraph l) ix) refl h =
  crossOpTraversal s ix
    (proj₁ (proj₂ (proj₂ (lookupOpWithInputs l ix))))
    (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l ix))))
    (DataflowGraph.operationContexts (dataflowGraph l) ix) h

-- the inputs that an operation reads from the environment are safe
evSafe : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} {s : Solution l}
  (cl : Fin (Solution.m s)) (ix : Fin n) (prefix : ctxt) (prior : Data.List.List (Fin n))
  (prefixMatch : clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
  (earlier : ∀ {producer} → FinBefore producer ix → FinInList producer prior)
  (sameCluster : Solution.clusterOf s ix ≡ cl)
  (strong : StrongOpWithInputs (proj₁ (lookupOpWithInputs l ix)) (proj₁ (proj₂ (lookupOpWithInputs l ix)))) →
  (ev : OperationInputEvidence l s cl ix prefix prior prefixMatch earlier sameCluster
          (lookupOpWithInputs l ix) strong) →
  operationTraversalAt l s ix →
  SafeAll (rep (ctxtLength prefix) Data.List.++ prevFlags l s cl)
    (unpermuteAllIn (SplitAllIn.reorder (OperationInputEvidence.inputSplit ev))
      (mergePlanInputs (SplitAllIn.routing (OperationInputEvidence.inputSplit ev))))
  × SafeAll (prevFlags l s cl)
      (mergePlanEnvironmentInputs (SplitAllIn.routing (OperationInputEvidence.inputSplit ev)))
evSafe {l = l} {s = s} cl ix prefix prior prefixMatch earlier sameCluster strong ev trav =
  let located =
        locSafe l s cl ix prior prefix prefixMatch earlier _ _
          (OperationInputEvidence.inputSourceLocations ev)
          (crossFromEntry s ix _ (OperationInputEvidence.entryMatch ev) _
             (OperationInputEvidence.operationSourcesMatch ev) trav)
      full = subst (SafeAll _) (OperationInputEvidence.inputRoutingAgreement ev) located
  in full ,
     planEnvSafe (SplitAllIn.routing (OperationInputEvidence.inputSplit ev)) _
       (permSafe _ (SplitAllIn.reorder (OperationInputEvidence.inputSplit ev)) _ full)

extFlag : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} (l : L Γ τ n) (s : Solution l)
  (cl : Fin (Solution.m s)) (ext : a ∈ Γ) →
  flagAt (prevFlags l s cl)
    (depth (appendRightMember {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl} {Δ = Γ} ext)) ≡ false
extFlag l s cl ext =
  trans
    (cong (flagAt (prevFlags l s cl))
      (trans (depthPos _)
        (trans (memberPositionAppendRight ext) (cong (ctxtLength (outputsBeforeCluster l (Solution.clusterOf s) cl) +_) (sym (depthPos ext))))))
    (trans (cong (λ k → flagAt (prevFlags l s cl) (k + depth ext)) (prevFlagsLen l s cl))
           (flagAtBeyond (prevFlags l s cl) (depth ext)))

matAppend : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} (s : Solution l)
  (a b : Data.List.List (Fin n × Fin n)) → infusibleMaterialization s (a Data.List.++ b) →
  infusibleMaterialization s a × infusibleMaterialization s b
matAppend s Data.List.[] b h = tt , h
matAppend s (e Data.List.∷ a) b (h , hs) with matAppend s a b hs
... | h1 , h2 = (h , h1) , h2

safeRenameE : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} (s : Solution l) (consumer : Fin n)
  {Δ : ctxt} {ty : ETy} (e : EOp Δ ty) (sources : Sources l Δ)
  (order : InfusibleOrder s (scalarInfusibleEdges e sources consumer)) →
  infusibleMaterialization s (scalarInfusibleEdges e sources consumer) →
  SafeE (prevFlags l s (Solution.clusterOf s consumer)) (renameEOpAt s consumer e sources order)
safeRenameE s consumer (prim x) sources order mat = tt
safeRenameE {l = l} s consumer (idx ix e) sources order mat with sourceAt sources ix
... | externalSource external =
  extFlag l s (Solution.clusterOf s consumer) external , safeRenameE s consumer e sources order mat
... | operationSource producer outs member outsMatch with order | mat
...   | clusterMember , restOrder | (fa , restMat) =
  trans
    (cong (flagAt (prevFlags l s (Solution.clusterOf s consumer)))
      (trans (depthPos _) (memberPositionAppendLeft _)))
    (trans (beforeFlag l s consumer producer clusterMember _) fa)
  , safeRenameE s consumer e sources restOrder restMat

safeRenameOp : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n} (s : Solution l) (consumer : Fin n)
  {Δ : ctxt} {ty : ATy} (op : Op Δ ty) (sources : Sources l Δ)
  (order : InfusibleOrder s (operationScalarInfusibleEdges op sources consumer)) →
  infusibleMaterialization s (operationScalarInfusibleEdges op sources consumer) →
  SafeOp (prevFlags l s (Solution.clusterOf s consumer)) (renameOpAt s consumer op sources order)
safeRenameOp s consumer (Map f) sources order mat = safeRenameE s consumer f sources order mat
safeRenameOp s consumer (Generate size f) sources order mat
  with splitInfusibleOrderAppend s (scalarInfusibleEdges size sources consumer)
         (scalarInfusibleEdges f sources consumer) order
       | matAppend s (scalarInfusibleEdges size sources consumer) (scalarInfusibleEdges f sources consumer) mat
... | sizeOrder , functionOrder | (m1 , m2) =
  safeRenameE s consumer size sources sizeOrder m1 , safeRenameE s consumer f sources functionOrder m2
safeRenameOp s consumer Gather sources order mat = tt

safeAppendAll : {Γ : ctxt} {xs ys : List ATy'} (F : Flags) (a : AllIn Γ xs) (b : AllIn Γ ys) →
  SafeAll F a → SafeAll F b → SafeAll F (appendAllIn a b)
safeAppendAll F all[] b ha hb = hb
safeAppendAll F (all∷ p a) b (hp , ha) hb = hp , safeAppendAll F a b ha hb

SafeBuilt : {Γ outs : ctxt} → Flags → BuiltCluster Γ outs → Set
SafeBuilt F noCluster = ⊤
SafeBuilt F (hasCluster c inputs) = SafeCl F c × SafeAll F inputs

-- every cluster that is built from a plan with safe operations and inputs is safe
scanSafe : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) (plan : BuildSolution l s)
  (opSafe : (ix : Fin n) →
     SafeOp (prevFlags l s (Solution.clusterOf s ix)) (BuildSolution.operationEnvironment plan ix))
  (trav : (ix : Fin n) → operationTraversalAt l s ix)
  (cl : Fin (Solution.m s)) {indices prior : Data.List.List (Fin n)} {prefix final : ctxt}
  (ev : ClusterEvidence l s cl prior indices prefix final)
  (built : BuiltCluster (clusterEnvironment l s cl) prefix) →
  SafeBuilt (prevFlags l s cl) built →
  SafeBuilt (prevFlags l s cl) (buildClusterScan l s plan cl ev built)
scanSafe l s plan opSafe trav cl clusterDone built sb = sb
scanSafe l s plan opSafe trav cl (clusterSkip _ rest) built sb = scanSafe l s plan opSafe trav cl rest built sb
scanSafe l s plan opSafe trav cl (clusterAdd {ix = ix} refl evidence rest) noCluster sb =
  scanSafe l s plan opSafe trav cl rest _
    (opSafe ix , proj₁ (evSafe cl ix _ _ _ _ refl _ evidence (trav ix)))
scanSafe l s plan opSafe trav cl (clusterAdd {ix = ix} refl evidence rest) (hasCluster built inputs) (sc , si) =
  scanSafe l s plan opSafe trav cl rest _
    ((sc , opSafe ix) ,
     safeAppendAll _ inputs _ si (proj₂ (evSafe cl ix _ _ _ _ refl _ evidence (trav ix))))
