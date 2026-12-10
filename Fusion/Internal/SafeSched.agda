module Fusion.Internal.SafeSched where

import Data.List
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin; inject₁) renaming (zero to fzero; suc to fsuc)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.List using (List)
open import Data.Star.Pointer using (done; step)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Data.List.Properties as LP

open import Fusion.Internal.Utils
open import Fusion.Language
open import Fusion.Internal using (lookupOp; Weakening; wno; wid; wnos; weakenIdx)
open import Fusion.Analyze
open import Fusion.Internal.Optimize
open import Fusion.Internal.Liveness
open import Fusion.Internal.Total
open import Fusion.Internal.Position
open import Fusion.Internal.Safety
open import Fusion.Internal.PruneSound using (PassSucceeds; prunedProgram; fullPipelineSound)
open import Fusion.Internal.CodegenSound using (GatherK; EqL)
open import Fusion.Internal.CodeGeneration using (codegen)
open import Fusion.Interpreters

-- the flags of the environment at every step of a schedule
SchedFl : {m : ℕ} {gamma outputs : Fin m → ctxt} (G g : Fin m → Flags)
  {clusters : Data.List.List (Fin m)} {environment final : ctxt} →
  ClusterSchedule gamma outputs clusters environment final → Flags → Set
SchedFl G g scheduleDone fl = ⊤
SchedFl {outputs = outputs} G g (scheduleStep {cl = cl} eq rest) fl =
  (fl ≡ G cl) × SchedFl G g rest (fit (ctxtLength (outputs cl)) (g cl) Data.List.++ fl)

ChainFl : {m : ℕ} {gamma outputs : Fin m → ctxt} (G g : Fin m → Flags) {environment : ctxt} →
  ClusterChain gamma outputs environment → Flags → Set
ChainFl G g chainEmpty fl = ⊤
ChainFl {m = suc m} {outputs = outputs} G g (chainStep first next) fl =
  (fl ≡ G fzero) ×
  ((c : Fin m) → G (fsuc c) ≡ fit (ctxtLength (outputs (inject₁ c))) (g (inject₁ c)) Data.List.++ G (inject₁ c))

chainFlShift : {m : ℕ} {gamma outputs : Fin (suc m) → ctxt} (G g : Fin (suc m) → Flags)
  {environment : ctxt} (chain : ClusterChain gamma outputs environment) (fl : Flags) →
  ChainFl G g chain fl →
  ChainFl (λ c → G (fsuc c)) (λ c → g (fsuc c)) (shiftClusterChain chain)
    (fit (ctxtLength (outputs fzero)) (g fzero) Data.List.++ fl)
chainFlShift {m = zero} G g (chainStep first next) fl h = tt
chainFlShift {m = suc m} {outputs = outputs} G g (chainStep first next) fl (hfl , steps) =
  trans (cong (λ z → fit (ctxtLength (outputs fzero)) (g fzero) Data.List.++ z) hfl) (sym (steps fzero)) ,
  (λ c → steps (fsuc c))

shiftSchedFl : {m : ℕ} {gamma outputs : Fin (suc m) → ctxt} (G g : Fin (suc m) → Flags)
  {clusters : Data.List.List (Fin m)} {environment final : ctxt}
  (sched : ClusterSchedule (λ c → gamma (fsuc c)) (λ c → outputs (fsuc c)) clusters environment final)
  (fl : Flags) → SchedFl (λ c → G (fsuc c)) (λ c → g (fsuc c)) sched fl →
  SchedFl G g (shiftClusterSchedule {gamma = gamma} {outputs = outputs} sched) fl
shiftSchedFl G g scheduleDone fl h = tt
shiftSchedFl {gamma = gamma} {outputs = outputs} G g (scheduleStep eq next) fl (hfl , rest) =
  hfl , shiftSchedFl {gamma = gamma} {outputs = outputs} G g next _ rest

schedFlSubstFinal : {m : ℕ} {gamma outputs : Fin m → ctxt} (G g : Fin m → Flags)
  {clusters : Data.List.List (Fin m)} {environment final final' : ctxt} (eq : final ≡ final')
  (sched : ClusterSchedule gamma outputs clusters environment final) (fl : Flags) →
  SchedFl G g sched fl →
  SchedFl G g (subst (ClusterSchedule gamma outputs clusters environment) eq sched) fl
schedFlSubstFinal G g refl sched fl h = h

schedFlSubstClusters : {m : ℕ} {gamma outputs : Fin m → ctxt} (G g : Fin m → Flags)
  {clusters clusters' : Data.List.List (Fin m)} {environment final : ctxt} (eq : clusters ≡ clusters')
  (sched : ClusterSchedule gamma outputs clusters environment final) (fl : Flags) →
  SchedFl G g sched fl →
  SchedFl G g (subst (λ cs → ClusterSchedule gamma outputs cs environment final) eq sched) fl
schedFlSubstClusters G g refl sched fl h = h

chainScheduleFl : {m : ℕ} {gamma outputs : Fin m → ctxt} (G g : Fin m → Flags)
  {environment : ctxt} (chain : ClusterChain gamma outputs environment) (fl : Flags) →
  ChainFl G g chain fl → SchedFl G g (scheduleFromChain chain) fl
chainScheduleFl {m = zero} G g chainEmpty fl h = tt
chainScheduleFl {m = suc m} {gamma = gamma} {outputs = outputs} G g {environment = environment}
  chain@(chainStep first next) fl h@(hfl , steps) =
  let
    shiftedOutputs = clusterOutputsFrom (λ c → outputs (fsuc c)) (Data.List.allFin m)
    finalContextEquality =
      trans
        (sym (contextAppendAssoc shiftedOutputs (outputs fzero) environment))
        (cong (λ prefix → prefix ◅◅ environment) (sym (clusterOutputsFromSuccessor outputs)))
    stepSchedule =
      scheduleStep first (shiftClusterSchedule (scheduleFromChain (shiftClusterChain chain)))
    inner =
      hfl , shiftSchedFl {gamma = gamma} {outputs = outputs} G g _ _
        (chainScheduleFl (λ c → G (fsuc c)) (λ c → g (fsuc c)) (shiftClusterChain chain) _
          (chainFlShift G g chain fl h))
  in
  schedFlSubstFinal G g finalContextEquality _ fl
    (schedFlSubstClusters G g (sym (allFinSuccessor m)) stepSchedule fl inner)

fitId : (fs : Flags) → fit (Data.List.length fs) fs ≡ fs
fitId Data.List.[] = refl
fitId (b Data.List.∷ fs) = cong (b Data.List.∷_) (fitId fs)

concatStep : {m : ℕ} (g : Fin (suc m) → Flags) (c : Fin m) →
  concatFlags g (clustersBefore (fsuc c)) ≡ g (inject₁ c) Data.List.++ concatFlags g (clustersBefore (inject₁ c))
concatStep g c = cong (λ cs → g (inject₁ c) Data.List.++ concatFlags g cs) (sym (clustersBeforeInject₁ c))

chainFlDerived : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l) →
  ChainFl (prevFlags l s) (clusterFlagsOf l s) (clusterEnvironmentChain l s) Data.List.[]
chainFlDerived l record { m = zero } = tt
chainFlDerived l s@record { m = suc m ; clusterOf = clusterOf } =
  refl ,
  (λ c →
    trans (concatStep (clusterFlagsOf l s) c)
      (cong (λ z → z Data.List.++ prevFlags l s (inject₁ c))
        (sym (trans (cong (λ k → fit k (clusterFlagsOf l s (inject₁ c))) (clusterLenFlags l s (inject₁ c)))
                    (fitId _)))))

listLenCtxt : (σ : List ATy') → listLen σ ≡ ctxtLength σ
listLenCtxt ε = refl
listLenCtxt (x ◅ σ) = cong suc (listLenCtxt σ)

finalFl : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (clusters : Data.List.List (Fin (Solution.m s))) → Flags → Flags
finalFl l s Data.List.[] fl = fl
finalFl l s (c Data.List.∷ cs) fl =
  finalFl l s cs (fit (ctxtLength (outputsForCluster l (Solution.clusterOf s) c)) (clusterFlagsOf l s c) Data.List.++ fl)

builtSafe : {Γ outs : ctxt} (F : Flags) (fss : Data.List.List Flags) (b : BuiltCluster Γ outs) →
  SafeBuilt F b → SafeK F fss (builtClusterToK b)
builtSafe F fss noCluster sb = tt
builtSafe F fss (hasCluster c inputs) sb = sb

buildScheduledSafe : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (plan : BuildSolution l s)
  (opSafe : (ix : Fin n) →
     SafeOp (prevFlags l s (Solution.clusterOf s ix)) (BuildSolution.operationEnvironment plan ix))
  (trav : (ix : Fin n) → operationTraversalAt l s ix)
  {clusters : Data.List.List (Fin (Solution.m s))} {environment final : ctxt}
  (sched : ClusterSchedule (clusterEnvironment l s) (outputsForCluster l (Solution.clusterOf s))
             clusters environment final)
  (fl : Flags) → SchedFl (prevFlags l s) (clusterFlagsOf l s) sched fl →
  (results : AllIn final τ) → SafeAll (finalFl l s clusters fl) results →
  SafeK fl (Data.List.map (clusterFlagsOf l s) clusters) (buildScheduled l s plan sched results)
buildScheduledSafe l s plan opSafe trav scheduleDone fl tt results resSafe = resSafe
buildScheduledSafe l s plan opSafe trav (scheduleStep {cl = cl} refl rest) fl (flEq , sfl) results resSafe =
  subst (λ F → SafeK F Data.List.[] (builtClusterToK
          (buildClusterScan l s plan cl (BuildSolution.clusterEvidence plan cl) noCluster)))
        (sym flEq)
        (builtSafe _ _ _
          (scanSafe l s plan opSafe trav cl (BuildSolution.clusterEvidence plan cl) noCluster tt))
  ,
  subst (λ F → SafeK F (Data.List.map (clusterFlagsOf l s) _) (buildScheduled l s plan rest results))
        (cong (λ k → fit k (clusterFlagsOf l s cl) Data.List.++ fl)
              (sym (listLenCtxt (outputsForCluster l (Solution.clusterOf s) cl))))
        (buildScheduledSafe l s plan opSafe trav rest _ sfl results resSafe)

fromFlags : {m : ℕ} → (Fin m → Flags) → Data.List.List (Fin m) → Flags
fromFlags g Data.List.[] = Data.List.[]
fromFlags g (c Data.List.∷ cs) = fromFlags g cs Data.List.++ g c

fromLen : {m : ℕ} (outputs : Fin m → ctxt) (g : Fin m → Flags)
  (hl : (cl : Fin m) → ctxtLength (outputs cl) ≡ Data.List.length (g cl))
  (cs : Data.List.List (Fin m)) →
  ctxtLength (clusterOutputsFrom outputs cs) ≡ Data.List.length (fromFlags g cs)
fromLen outputs g hl Data.List.[] = refl
fromLen outputs g hl (c Data.List.∷ cs) =
  trans (ctxtLengthAppend (clusterOutputsFrom outputs cs) (outputs c))
    (trans (cong₂ _+_ (fromLen outputs g hl cs) (hl c)) (sym (LP.length-++ (fromFlags g cs))))

fromContainsFlag : {m : ℕ} {a : ATy'} (outputs : Fin m → ctxt) (g : Fin m → Flags)
  (hl : (cl : Fin m) → ctxtLength (outputs cl) ≡ Data.List.length (g cl))
  (cs : Data.List.List (Fin m)) (cl : Fin m) (occ : FinInList cl cs) (mem : a ∈ outputs cl) →
  flagAt (fromFlags g cs) (memberPosition (clusterOutputsFromContains outputs cs cl occ mem))
  ≡ flagAt (g cl) (memberPosition mem)
fromContainsFlag outputs g hl Data.List.[] cl () mem
fromContainsFlag outputs g hl (h Data.List.∷ rest) .h (finHere refl) mem =
  trans
    (cong (flagAt (fromFlags g rest Data.List.++ g h))
      (trans (memberPositionAppendRight {Γ = clusterOutputsFrom outputs rest} mem)
             (cong (_+ memberPosition mem) (fromLen outputs g hl rest))))
    (flagAtAppendR (fromFlags g rest) (g h) _)
fromContainsFlag outputs g hl (h Data.List.∷ rest) cl (finThere occ) mem =
  trans
    (cong (flagAt (fromFlags g rest Data.List.++ g h))
      (memberPositionAppendLeft (clusterOutputsFromContains outputs rest cl occ mem)))
    (trans
      (flagAtAppendL (fromFlags g rest) (g h) _
        (subst' (fromLen outputs g hl rest) (posLt (clusterOutputsFromContains outputs rest cl occ mem))))
      (fromContainsFlag outputs g hl rest cl occ mem))
  where
    subst' : {x y z : ℕ} → x ≡ y → z Data.Nat.≤ x → z Data.Nat.≤ y
    subst' refl p = p

-- the flag of a result pointer into the outputs of all clusters
resultFlag : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {a : ATy'} (l : L Γ τ n) (s : Solution l)
  (ix : Fin n) (mem : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) →
  flagAt (fromFlags (clusterFlagsOf l s) (Data.List.allFin (Solution.m s)))
    (memberPosition (operationOutputInAllClusters l (Solution.clusterOf s) ix mem))
  ≡ Solution.fusedAway s ix
resultFlag l s ix mem =
  trans
    (fromContainsFlag (outputsForCluster l (Solution.clusterOf s)) (clusterFlagsOf l s)
      (clusterLenFlags l s) (Data.List.allFin _) (Solution.clusterOf s ix) (finInAllFin _) _)
    (foldFlag l s (Solution.clusterOf s ix) (Data.List.allFin _) ix (finInAllFin ix) mem refl)

depthWno : {Γ Δ : ctxt} {x a : ATy'} (p : a ∈ Γ) (w : Weakening Γ Δ) →
  depth (weakenIdx p (wno {a = x} w)) ≡ suc (depth (weakenIdx p w))
depthWno (done refl ◅ ε) w = refl
depthWno (step _ ◅ q) w = refl

depthWnos : {Γ : ctxt} {a : ATy'} (O : ctxt) (p : a ∈ Γ) →
  depth (weakenIdx p (wnos {τ = O} (wid {Γ = Γ}))) ≡ ctxtLength O + depth p
depthWnos ε p = cong depth (weakenIdxIdentity p)
depthWnos (x ◅ O) p = trans (depthWno p (wnos {τ = O} wid)) (cong suc (depthWnos O p))

sourcesSafe : {Γ : ctxt} {τ : List ATy'} {n : ℕ} {Δ : ctxt} (l : L Γ τ n) (s : Solution l)
  (srcs : Sources l Δ) → ResOK s srcs →
  SafeAll (fromFlags (clusterFlagsOf l s) (Data.List.allFin (Solution.m s))) (sourcesInBuildContext l s srcs)
sourcesSafe l s sources[] tt = tt
sourcesSafe l s (sources∷ (externalSource ix) rest) (_ , rs) =
  trans
    (cong (flagAt (fromFlags (clusterFlagsOf l s) (Data.List.allFin (Solution.m s))))
      (trans (depthWnos (allClusterOutputs l (Solution.clusterOf s)) ix)
             (cong (_+ depth ix)
               (fromLen (outputsForCluster l (Solution.clusterOf s)) (clusterFlagsOf l s)
                 (clusterLenFlags l s) (Data.List.allFin _)))))
    (flagAtBeyond (fromFlags (clusterFlagsOf l s) (Data.List.allFin (Solution.m s))) (depth ix))
  , sourcesSafe l s rest rs
sourcesSafe l s (sources∷ (operationSource producer outs m om) rest) (r1 , rs) =
  trans
    (cong (flagAt (fromFlags (clusterFlagsOf l s) (Data.List.allFin (Solution.m s))))
      (trans (depthPos _) (memberPositionAppendLeft _)))
    (trans (resultFlag l s producer _) (r1 producer outs m om refl))
  , sourcesSafe l s rest rs

finalFlEq : {Γ : ctxt} {τ : List ATy'} {n : ℕ} (l : L Γ τ n) (s : Solution l)
  (cs : Data.List.List (Fin (Solution.m s))) (fl : Flags) →
  finalFl l s cs fl ≡ fromFlags (clusterFlagsOf l s) cs Data.List.++ fl
finalFlEq l s Data.List.[] fl = refl
finalFlEq l s (c Data.List.∷ cs) fl =
  trans
    (finalFlEq l s cs _)
    (trans
      (cong (λ z → fromFlags (clusterFlagsOf l s) cs Data.List.++ (z Data.List.++ fl))
        (trans (cong (λ k → fit k (clusterFlagsOf l s c)) (clusterLenFlags l s c)) (fitId _)))
      (sym (LP.++-assoc (fromFlags (clusterFlagsOf l s) cs) (clusterFlagsOf l s c) fl)))

-- the fused program of a checked solution is safe: no pointer hits a fused-away output
optimizeSafe : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  ResOK s (DataflowGraph.resultSources (dataflowGraph p)) →
  SafeK Data.List.[] (Data.List.map (clusterFlagsOf p s) (Data.List.allFin (Solution.m s))) (optimize p s corr)
optimizeSafe p s corr res =
  buildScheduledSafe p s (deriveBuildSolution p s corr)
    (λ ix → safeRenameOp s ix (proj₂ (proj₂ (lookupOp p ix)))
              (DataflowGraph.operationContexts (dataflowGraph p) ix)
              (proj₁ (proj₂ (proj₂ corr)) ix)
              (proj₁ (proj₂ (proj₂ (proj₂ (proj₁ (proj₂ (proj₂ (proj₂ corr))))))) ix))
    (proj₁ (proj₂ (proj₂ (proj₁ (proj₂ (proj₂ (proj₂ corr)))))))
    (deriveClusterSchedule p s) Data.List.[]
    (chainScheduleFl (prevFlags p s) (clusterFlagsOf p s) (clusterEnvironmentChain p s) Data.List.[]
       (chainFlDerived p s))
    (deriveResultSelection p s corr)
    (subst (λ F → SafeAll F (deriveResultSelection p s corr))
      (sym (trans (finalFlEq p s (Data.List.allFin (Solution.m s)) Data.List.[])
                  (LP.++-identityʳ _)))
      (sourcesSafe p s (DataflowGraph.resultSources (dataflowGraph p)) res))

-- the pass succeeds when the results are not fused away and every fused-away output is
-- consumed inside its cluster
passSucceeds : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s) →
  ResOK s (DataflowGraph.resultSources (dataflowGraph p)) →
  ConsOK (Data.List.map (clusterFlagsOf p s) (Data.List.allFin (Solution.m s))) (optimize p s corr) →
  PassSucceeds p s corr
passSucceeds p s corr res cons =
  dropFusedAwayWithTotal
    (Data.List.map (clusterFlagsOf p s) (Data.List.allFin (Solution.m s))) Data.List.[]
    (optimize p s corr) (optimizeSafe p s corr res) cons

-- Final theorem: no length hypothesis and no assumption that the pass succeeds. What remains are
-- the result constraint (ResOK), the consumption condition on the cluster structure (ConsOK) and
-- the gather range (GatherK).
finalPipelineSound : {τ : List ATy'} {n : ℕ} (p : L ε τ n) (s : Solution p) (corr : Constraint p s)
  (res : ResOK s (DataflowGraph.resultSources (dataflowGraph p)))
  (cons : ConsOK (Data.List.map (clusterFlagsOf p s) (Data.List.allFin (Solution.m s))) (optimize p s corr)) →
  GatherK (prunedProgram p s corr (passSucceeds p s corr res cons)) ε →
  EqL τ (⟦ p ⟧ₗ ε)
    (idxAll {τ} (⟦ proj₁ (proj₂ (codegen (prunedProgram p s corr (passSucceeds p s corr res cons)))) ⟧ᵢ ε ∅ᵥ)
                (proj₂ (proj₂ (codegen (prunedProgram p s corr (passSucceeds p s corr res cons))))))
finalPipelineSound p s corr res cons gather = fullPipelineSound p s corr (passSucceeds p s corr res cons) gather
