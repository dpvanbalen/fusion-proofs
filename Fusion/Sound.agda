{-# OPTIONS --allow-unsolved-metas #-}

module Fusion.Sound where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥-elim)
import Data.Fin
open import Data.Fin using (Fin; join; splitAt; zero; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (≟-≡-refl)
import Data.List
open import Data.List using (allFin)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Star.Decoration using (↦)
open import Data.Star.Environment using (lookup)
open import Data.Star.List using (List; [])
open import Data.Star.Pointer using (done; step)
open import Data.Unit using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (concat; map; ε; _◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; cong; refl; subst; sym; trans)
open import Relation.Nullary.Decidable using (Dec; yes; no)

open import Fusion.Utils
open import Fusion.Language
open import Fusion.Interpreters
open import Fusion.Internal
open import Fusion.Analyze
open import Fusion.Optimize

originValueSourceSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  {a : ATy'} {source : ValueSource l a} →
  (origin :
    SourceOrigin
      (programInitialSources l)
      (λ ix → ix)
      source) →
  originValue
    {whole = l} {program = l} {embed = λ ix → ix}
    (λ ix → refl) env (evaluateProgram l env) origin ≡
  sourceValue env (evaluateProgram l env) source
originValueSourceSound l env (initialOrigin member sourceMatch) =
  sym
    (cong (sourceValue env (evaluateProgram l env))
      (trans sourceMatch (programInitialSourceAt member)))
originValueSourceSound l env
  (operationOrigin ix outputs member outputsMatch) = refl

operationEnvironmentSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) → (ix : Fin n) →
  {a : ATy'} →
  (member : a ∈ proj₁ (lookupOpWithInputs l ix)) →
  lookupOperationEvaluation
    (evaluateProgram l env) ix
    member ≡
  sourceValue env (evaluateProgram l env)
    (sourceAt (DataflowGraph.operationContexts (dataflowGraph l) ix) member)
operationEnvironmentSound l env ix member =
  trans
    (DataflowSemantics.operationEnvironmentSound
      (dataflowGraphSemantics l env) ix member)
    (originValueSourceSound l env
      (sourceOriginAt
        (DataflowGraph.operationContextOrigins (dataflowGraph l) ix)
        member))

appendValues :
  {xs ys : List ATy'} →
  fromATy'L xs → fromATy'L ys → fromATy'L (xs ◃◃ ys)
appendValues {xs = ε} tt ys = ys
appendValues {xs = _ ◅ _} (x , xs) ys =
  x , appendValues xs ys

record ValueSplit
       (left right : List ATy')
       (values : fromATy'L (left ◃◃ right)) : Set where
  constructor valueSplit
  field
    leftValues : fromATy'L left
    rightValues : fromATy'L right
    rejoin : appendValues leftValues rightValues ≡ values

splitValues :
  {left right : List ATy'} →
  (values : fromATy'L (left ◃◃ right)) →
  ValueSplit left right values
splitValues {left = ε} {right = right} values =
  valueSplit tt values refl
splitValues {left = _ ◅ left} {right = right} (value , values) =
  let rest = splitValues values
  in valueSplit
       (value , ValueSplit.leftValues rest)
       (ValueSplit.rightValues rest)
       (cong (value ,_) (ValueSplit.rejoin rest))

valueAtAppendLeft :
  {xs ys : List ATy'} {a : ATy'} →
  (left : fromATy'L xs) → (right : fromATy'L ys) →
  (member : a ∈ xs) →
  valueAt (appendValues left right) (appendLeftMember member) ≡
  valueAt left member
valueAtAppendLeft (x , left) right (done refl ◅ ε) = refl
valueAtAppendLeft (x , left) right (step _ ◅ member) =
  valueAtAppendLeft left right member

valueAtAppendRight :
  {xs ys : List ATy'} {a : ATy'} →
  (left : fromATy'L xs) → (right : fromATy'L ys) →
  (member : a ∈ ys) →
  valueAt (appendValues left right) (appendRightMember member) ≡
  valueAt right member
valueAtAppendRight {xs = ε} left right member = refl
valueAtAppendRight {xs = _ ◅ _} (x , left) right member =
  valueAtAppendRight left right member

valueAtSubst :
  {left right : ctxt} {a : ATy'} →
  (values : fromATy'L right) →
  (match : left ≡ right) → (member : a ∈ left) →
  valueAt values (subst (λ context → a ∈ context) match member) ≡
  valueAt (subst fromATy'L (sym match) values) member
valueAtSubst values refl member = refl

lookupToEnv :
  {Γ : ctxt} {a : ATy'} →
  (values : fromATy'L Γ) → (member : a ∈ Γ) →
  lookup ATy' (toEnv values) member ≡ valueAt values member
lookupToEnv (x , values) (done refl ◅ ε) = refl
lookupToEnv (x , values) (step _ ◅ member) =
  lookupToEnv values member

idxAllAppend :
  {Γ : ctxt} {xs ys : List ATy'} →
  (env : Environment Γ) →
  (left : AllIn Γ xs) → (right : AllIn Γ ys) →
  idxAll env (appendAllIn left right) ≡
  appendValues (idxAll env left) (idxAll env right)
idxAllAppend env all[] right = refl
idxAllAppend env (all∷ member left) right =
  cong (_ ,_) (idxAllAppend env left right)

selectedMemberValue :
  {Γ Δ : ctxt} {a : ATy'} →
  (env : Environment Γ) → (selection : AllIn Γ Δ) →
  (member : a ∈ Δ) →
  lookup ATy' env (selectedMember selection member) ≡
  valueAt (idxAll env selection) member
selectedMemberValue env (all∷ selected rest) (done refl ◅ ε) = refl
selectedMemberValue env (all∷ selected rest) (step _ ◅ member) =
  selectedMemberValue env rest member

idxAllCompose :
  {Γ Δ inputs : ctxt} →
  (env : Environment Γ) → (selection : AllIn Γ Δ) →
  (members : AllIn Δ inputs) →
  idxAll env (composeAllIn selection members) ≡
  idxAll (toEnv (idxAll env selection)) members
idxAllCompose env selection all[] = refl
idxAllCompose env selection (all∷ member members) =
  trans
    (cong (_, idxAll env (composeAllIn selection members))
      (trans
        (selectedMemberValue env selection member)
        (sym
          (lookupToEnv (idxAll env selection) member))))
    (cong
      (lookup ATy' (toEnv (idxAll env selection)) member ,_)
      (idxAllCompose env selection members))

idxAllUnpermute :
  {Γ xs ys : ctxt} →
  (env : Environment Γ) → (permutation : Permutation xs ys) →
  (inputs : AllIn Γ ys) →
  idxAll env (unpermuteAllIn permutation inputs) ≡
  permute' permutation (idxAll env inputs)
idxAllUnpermute env perm-empty all[] = refl
idxAllUnpermute env (perm-keep permutation)
  (all∷ member inputs) =
  cong (lookup ATy' env member ,_)
    (idxAllUnpermute env permutation inputs)
idxAllUnpermute env perm-swap
  (all∷ first (all∷ second inputs)) = refl
idxAllUnpermute env (perm-trans left right) inputs =
  trans
    (idxAllUnpermute env left
      (unpermuteAllIn right inputs))
    (cong
      (permute' left)
      (idxAllUnpermute env right inputs))

lookupWeakenUnderHead :
  {Γ : ctxt} {head a : ATy'} →
  (value : fromATy' head) → (env : Environment Γ) →
  (member : a ∈ Γ) →
  lookup ATy' (↦ value ◅ env)
    (weakenIdx member (wno (wid {Γ = Γ}))) ≡
  lookup ATy' env member
lookupWeakenUnderHead value env (done refl ◅ ε) = refl
lookupWeakenUnderHead value env (step _ ◅ member)
  rewrite weakenIdxIdentity member = refl

idxAllWeakenUnderHead :
  {Γ : ctxt} {head : ATy'} {inputs : ctxt} →
  (value : fromATy' head) → (env : Environment Γ) →
  (members : AllIn Γ inputs) →
  idxAll (↦ value ◅ env) (weakenAllIn members (wno wid)) ≡
  idxAll env members
idxAllWeakenUnderHead value env all[] = refl
idxAllWeakenUnderHead value env (all∷ member members) =
  trans
    (cong
      (_, idxAll (↦ value ◅ env)
        (weakenAllIn members (wno wid)))
      (lookupWeakenUnderHead value env member))
    (cong
      (lookup ATy' env member ,_)
      (idxAllWeakenUnderHead value env members))

weakenIdxAppendLeft :
  {left right : ctxt} {a : ATy'} →
  (member : a ∈ left) →
  weakenIdx member (proj₁ (wappend' {τ = left} {σ = right})) ≡
  appendLeftMember member
weakenIdxAppendLeft {left = _ ◅ _} (done refl ◅ ε) = refl
weakenIdxAppendLeft {left = _ ◅ _} (step _ ◅ member) =
  cong (λ selected → step _ ◅ selected) (weakenIdxAppendLeft member)

weakenIdxAppendRight :
  {left right : ctxt} {a : ATy'} →
  (member : a ∈ right) →
  weakenIdx member (proj₂ (wappend' {τ = left} {σ = right})) ≡
  appendRightMember member
weakenIdxAppendRight {left = ε} member
  rewrite weakenIdxIdentity member = refl
weakenIdxAppendRight {left = _ ◅ left} (done refl ◅ ε) =
  cong (λ selected → step _ ◅ selected)
    (weakenIdxAppendRight {left = left} (done refl ◅ ε))
weakenIdxAppendRight {left = _ ◅ left} (step _ ◅ member) =
  cong (λ selected → step _ ◅ selected)
    (weakenIdxAppendRight {left = left} (step _ ◅ member))

weakenIdxWnos :
  {left right : ctxt} {a : ATy'} →
  (member : a ∈ right) →
  weakenIdx member (wnos {τ = left} (wid {Γ = right})) ≡
  appendRightMember member
weakenIdxWnos {left = ε} member
  rewrite weakenIdxIdentity member = refl
weakenIdxWnos {left = _ ◅ left} (done refl ◅ ε) =
  cong (λ selected → step _ ◅ selected)
    (weakenIdxWnos {left = left} (done refl ◅ ε))
weakenIdxWnos {left = _ ◅ left} (step _ ◅ member) =
  cong (λ selected → step _ ◅ selected)
    (weakenIdxWnos {left = left} (step _ ◅ member))

lookupAppendLeft :
  {left right : ctxt} {a : ATy'} →
  (leftValues : fromATy'L left) → (rightEnv : Environment right) →
  (member : a ∈ left) →
  lookup ATy' (toEnv leftValues ◃◃◃ rightEnv)
    (appendLeftMember member) ≡
  valueAt leftValues member
lookupAppendLeft (value , values) env (done refl ◅ ε) = refl
lookupAppendLeft (value , values) env (step _ ◅ member) =
  lookupAppendLeft values env member

lookupAppendRight :
  {left right : ctxt} {a : ATy'} →
  (leftValues : fromATy'L left) → (rightEnv : Environment right) →
  (member : a ∈ right) →
  lookup ATy' (toEnv leftValues ◃◃◃ rightEnv)
    (appendRightMember member) ≡
  lookup ATy' rightEnv member
lookupAppendRight {left = ε} leftValues env member = refl
lookupAppendRight {left = _ ◅ _} (value , values) env member =
  lookupAppendRight values env member

mergePlanRoute :
  {Γ outputs envInputs inputs : List ATy'} →
  (plan : MergePlan Γ outputs envInputs inputs) →
  (env : Environment Γ) → (outputValues : fromATy'L outputs) →
  ⟦ mergePlanToFusion plan ⟧ri
    (idxAll env (mergePlanEnvironmentInputs plan))
    outputValues ≡
  idxAll (toEnv outputValues ◃◃◃ env) (mergePlanInputs plan)
mergePlanRoute plan[] env tt = refl
mergePlanRoute (passOutput plan) env (value , outputValues) =
  trans
    (mergePlanRoute plan env outputValues)
    (sym
      (idxAllWeakenUnderHead value
        (toEnv outputValues ◃◃◃ env)
        (mergePlanInputs plan)))
mergePlanRoute (useOutput plan) env (value , outputValues) =
  trans
    (cong (value ,_)
      (mergePlanRoute plan env outputValues))
    (trans
      (cong (_, _)
        (sym
          (trans
            (cong
              (lookup ATy' (toEnv (value , outputValues) ◃◃◃ env))
              (weakenIdxAppendLeft (done refl ◅ ε)))
            (lookupAppendLeft (value , outputValues) env
              (done refl ◅ ε)))))
      (cong
        (lookup ATy' (toEnv (value , outputValues) ◃◃◃ env)
          (weakenIdx (done refl ◅ ε)
            (proj₁ (wappend' {τ = _ ◅ _}))) ,_)
        (sym
          (idxAllWeakenUnderHead value
            (toEnv outputValues ◃◃◃ env)
            (mergePlanInputs plan)))))
mergePlanRoute (useEnvironment member plan) env outputValues =
  trans
    (cong (lookup ATy' env member ,_)
      (mergePlanRoute plan env outputValues))
    (cong (_, _)
      (sym
        (trans
          (cong
            (lookup ATy' (toEnv outputValues ◃◃◃ env))
            (weakenIdxAppendRight member))
          (lookupAppendRight outputValues env member))))

mergePlanOutputs :
  {Γ outputs envInputs inputs : List ATy'} →
  (plan : MergePlan Γ outputs envInputs inputs) →
  (outputValues : fromATy'L outputs) →
  (rightValues : fromATy'L _) →
  ⟦ mergePlanToFusion plan ⟧to outputValues rightValues ≡
  appendValues outputValues rightValues
mergePlanOutputs plan[] tt rightValues = refl
mergePlanOutputs (passOutput plan) (value , outputValues) rightValues =
  cong (value ,_) (mergePlanOutputs plan outputValues rightValues)
mergePlanOutputs (useOutput plan) (value , outputValues) rightValues =
  cong (value ,_) (mergePlanOutputs plan outputValues rightValues)
mergePlanOutputs (useEnvironment member plan) outputValues rightValues =
  mergePlanOutputs plan outputValues rightValues

leftInsLeft :
  {leftInputs lo ri ro ti to : List ATy'} →
  (left : List ATy') →
  (fusion : Fusion ε lo ri ro ti to) →
  (leftValues : fromATy'L left) →
  (totalValues : fromATy'L ti) →
  ⟦ leftInsExact left fusion ⟧li
    (appendValues leftValues totalValues) ≡
  leftValues
leftInsLeft ε fusion tt totalValues = refl
leftInsLeft (x ◅ left) fusion (value , leftValues) totalValues =
  cong (value ,_)
    (leftInsLeft left fusion leftValues totalValues)

leftInsRight :
  {leftInputs lo ri ro ti to : List ATy'} →
  (left : List ATy') →
  (fusion : Fusion ε lo ri ro ti to) →
  (leftValues : fromATy'L left) →
  (totalValues : fromATy'L ti) →
  (leftOutputs : fromATy'L lo) →
  ⟦ leftInsExact left fusion ⟧ri
    (appendValues leftValues totalValues) leftOutputs ≡
  ⟦ fusion ⟧ri totalValues leftOutputs
leftInsRight ε fusion tt totalValues leftOutputs = refl
leftInsRight (x ◅ left) fusion
  (value , leftValues) totalValues leftOutputs =
  leftInsRight left fusion leftValues totalValues leftOutputs

leftInsOutputs :
  {leftInputs lo ri ro ti to : List ATy'} →
  (left : List ATy') →
  (fusion : Fusion ε lo ri ro ti to) →
  (leftOutputs : fromATy'L lo) →
  (rightOutputs : fromATy'L ro) →
  ⟦ leftInsExact left fusion ⟧to leftOutputs rightOutputs ≡
  ⟦ fusion ⟧to leftOutputs rightOutputs
leftInsOutputs ε fusion leftOutputs rightOutputs = refl
leftInsOutputs (x ◅ left) fusion leftOutputs rightOutputs =
  leftInsOutputs left fusion leftOutputs rightOutputs

fusedClusterStepSound :
  {Γ γ ρ : ctxt} {τ σ : ATy} →
  (leftCluster : Cluster Γ τ) → (operation : Op Γ σ) →
  (split : SplitAllIn Γ (AOut τ) γ ρ (AIn σ)) →
  (env : Environment Γ) →
  (leftValues : fromATy'L (AIn τ)) →
  (environmentValues : fromATy'L γ) →
  afun
    (⟦ fuse
        (SplitAllIn.reorder split)
        (leftInsExact (AIn τ)
          (mergePlanToFusion
            {rightOutputs = AOut σ}
            (SplitAllIn.routing split)))
        leftCluster (sop operation) ⟧ₓ env)
    (appendValues leftValues environmentValues) ≡
  appendValues
    (afun (⟦ leftCluster ⟧ₓ env) leftValues)
    (afun (⟦ operation ⟧ₒ env)
      (permute' (SplitAllIn.reorder split)
        (⟦ mergePlanToFusion
            {rightOutputs = AOut σ}
            (SplitAllIn.routing split) ⟧ri
          environmentValues
          (afun (⟦ leftCluster ⟧ₓ env) leftValues))))
fusedClusterStepSound leftCluster operation split env
  leftValues environmentValues =
  let
    plan = SplitAllIn.routing split
    permutation = SplitAllIn.reorder split
    totalValues = appendValues leftValues environmentValues
    leftOutput = afun (⟦ leftCluster ⟧ₓ env) leftValues
    routedInput =
      ⟦ mergePlanToFusion {rightOutputs = AOut _} plan ⟧ri
        environmentValues leftOutput
    rightOutput =
      afun (⟦ operation ⟧ₒ env) (permute' permutation routedInput)
    fusion =
      leftInsExact (AIn _)
        (mergePlanToFusion {rightOutputs = AOut _} plan)
  in
  trans
    (cong
      (λ output →
        ⟦ fusion ⟧to output
          (afun (⟦ operation ⟧ₒ env)
            (permute' permutation
              (⟦ fusion ⟧ri totalValues output))))
      (leftInsLeft (AIn _) (mergePlanToFusion plan)
        leftValues environmentValues))
    (trans
      (cong
        (λ routed →
          ⟦ fusion ⟧to leftOutput
            (afun (⟦ operation ⟧ₒ env)
              (permute' permutation routed)))
        (leftInsRight (AIn _)
          (mergePlanToFusion {rightOutputs = AOut _} plan)
          leftValues environmentValues leftOutput))
      (trans
        (leftInsOutputs (AIn _)
          (mergePlanToFusion {rightOutputs = AOut _} plan)
          leftOutput rightOutput)
        (mergePlanOutputs plan leftOutput rightOutput)))

consClusterStepSound :
  {Γ γ ρ : ctxt} {τ σ : ATy} →
  (leftCluster : Cluster Γ τ) → (operation : Op Γ σ) →
  (split : SplitAllIn Γ (AOut τ) γ ρ (AIn σ)) →
  (env : Environment Γ) →
  (leftValues : fromATy'L (AIn τ)) →
  (environmentValues : fromATy'L γ) →
  afun
    (⟦ consCluster leftCluster operation split ⟧ₓ env)
    (appendValues leftValues environmentValues) ≡
  appendValues
    (afun (⟦ leftCluster ⟧ₓ env) leftValues)
    (afun (⟦ operation ⟧ₒ env)
      (permute' (SplitAllIn.reorder split)
        (⟦ mergePlanToFusion
            {rightOutputs = AOut σ}
            (SplitAllIn.routing split) ⟧ri
          environmentValues
          (afun (⟦ leftCluster ⟧ₓ env) leftValues))))
consClusterStepSound leftCluster operation split env
  leftValues environmentValues =
  fusedClusterStepSound leftCluster operation split env
    leftValues environmentValues

passOutputsRoute :
  {Γ outputs rightOutputs : List ATy'} →
  (outputValues : fromATy'L outputs) →
  ⟦ mergePlanToFusion
      {Γ = Γ} {rightOutputs = rightOutputs}
      (passOutputs {Γ = Γ} {outputs = outputs}) ⟧ri
    tt outputValues ≡ tt
passOutputsRoute {outputs = ε} tt = refl
passOutputsRoute {outputs = _ ◅ _} (value , values) =
  passOutputsRoute values

routePrefixRoute :
  {Γ prefix rightOutputs : List ATy'} {a : ATy'} →
  (member : a ∈ prefix) →
  (outputValues : fromATy'L prefix) →
  ⟦ mergePlanToFusion
      {Γ = Γ} {rightOutputs = rightOutputs}
      (routePrefixInput {Γ = Γ} member) ⟧ri
    tt outputValues ≡
  (valueAt outputValues member , tt)
routePrefixRoute (done refl ◅ ε) (value , values) = refl
routePrefixRoute (step _ ◅ member) (value , values) =
  routePrefixRoute member values

routeEnvironmentRoute :
  {Γ prefix rightOutputs : List ATy'} {a : ATy'} →
  (member : a ∈ Γ) → (env : Environment Γ) →
  (outputValues : fromATy'L prefix) →
  ⟦ mergePlanToFusion
      {Γ = Γ} {rightOutputs = rightOutputs}
      (routeEnvironmentInput {prefix = prefix} member) ⟧ri
    (lookup ATy' env member , tt) outputValues ≡
  (lookup ATy' env member , tt)
routeEnvironmentRoute {prefix = ε} member env tt = refl
routeEnvironmentRoute {prefix = _ ◅ prefix}
  member env (value , outputValues) =
  routeEnvironmentRoute
    {prefix = prefix} member env outputValues

appendMergePlanRoute :
  {Γ leftOutputs rightOutputs leftEnvironment rightEnvironment
     right : List ATy'}
  {leftInputs rightInputs : List ATy'} →
  (left : MergePlan Γ leftOutputs leftEnvironment leftInputs) →
  (rightPlan :
    MergePlan Γ rightOutputs rightEnvironment rightInputs) →
  (leftOutputValues : fromATy'L leftOutputs) →
  (rightOutputValues : fromATy'L rightOutputs) →
  (leftEnvironmentValues : fromATy'L leftEnvironment) →
  (rightEnvironmentValues : fromATy'L rightEnvironment) →
  ⟦ mergePlanToFusion
      {rightOutputs = right}
      (appendMergePlan left rightPlan) ⟧ri
    (appendValues leftEnvironmentValues rightEnvironmentValues)
    (appendValues leftOutputValues rightOutputValues) ≡
  appendValues
    (⟦ mergePlanToFusion {rightOutputs = right} left ⟧ri
      leftEnvironmentValues leftOutputValues)
    (⟦ mergePlanToFusion {rightOutputs = right} rightPlan ⟧ri
      rightEnvironmentValues rightOutputValues)
appendMergePlanRoute plan[] rightPlan
  tt rightOutputValues tt rightEnvironmentValues = refl
appendMergePlanRoute (passOutput left) rightPlan
  (value , leftOutputValues) rightOutputValues
  leftEnvironmentValues rightEnvironmentValues =
  appendMergePlanRoute left rightPlan
    leftOutputValues rightOutputValues
    leftEnvironmentValues rightEnvironmentValues
appendMergePlanRoute (useOutput left) rightPlan
  (value , leftOutputValues) rightOutputValues
  leftEnvironmentValues rightEnvironmentValues =
  cong (value ,_)
    (appendMergePlanRoute left rightPlan
      leftOutputValues rightOutputValues
      leftEnvironmentValues rightEnvironmentValues)
appendMergePlanRoute (useEnvironment member left) rightPlan
  leftOutputValues rightOutputValues
  (value , leftEnvironmentValues) rightEnvironmentValues =
  cong (value ,_)
    (appendMergePlanRoute left rightPlan
      leftOutputValues rightOutputValues
      leftEnvironmentValues rightEnvironmentValues)

routeEnvironmentInputsRoute :
  {Γ inputs rightOutputs : List ATy'} →
  (members : AllIn Γ inputs) → (env : Environment Γ) →
  ⟦ mergePlanToFusion
      {Γ = Γ} {rightOutputs = rightOutputs}
      (routeEnvironmentInputs members) ⟧ri
    (idxAll env members) tt ≡
  idxAll env members
routeEnvironmentInputsRoute all[] env = refl
routeEnvironmentInputsRoute (all∷ member rest) env =
  cong (lookup ATy' env member ,_)
    (routeEnvironmentInputsRoute rest env)

addEnvironmentInputsRoute :
  {Γ outputs leftEnvironment extraInputs rightOutputs : List ATy'}
  {leftInputs : List ATy'} →
  (plan : MergePlan Γ outputs leftEnvironment leftInputs) →
  (members : AllIn Γ extraInputs) → (env : Environment Γ) →
  (outputValues : fromATy'L outputs) →
  (leftEnvironmentValues : fromATy'L leftEnvironment) →
  ⟦ mergePlanToFusion
      {Γ = Γ} {rightOutputs = rightOutputs}
      (addEnvironmentInputs plan members) ⟧ri
    (appendValues
      leftEnvironmentValues
      (idxAll env members))
    outputValues ≡
  appendValues
    (⟦ mergePlanToFusion
       {Γ = Γ} {rightOutputs = rightOutputs} plan ⟧ri
      leftEnvironmentValues outputValues)
    (idxAll env members)
addEnvironmentInputsRoute plan[] members env tt tt =
  routeEnvironmentInputsRoute members env
addEnvironmentInputsRoute (passOutput plan) members env
  (value , outputValues) leftEnvironmentValues =
  addEnvironmentInputsRoute plan members env
    outputValues leftEnvironmentValues
addEnvironmentInputsRoute (useOutput plan) members env
  (value , outputValues) leftEnvironmentValues =
  cong (value ,_)
    (addEnvironmentInputsRoute plan members env
      outputValues leftEnvironmentValues)
addEnvironmentInputsRoute (useEnvironment member plan) members env
  outputValues (value , leftEnvironmentValues) =
  cong (value ,_)
    (addEnvironmentInputsRoute plan members env
      outputValues leftEnvironmentValues)

routeOperationOutputMemberChoice :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} {a : ATy'} →
  (f : Fin n → Fin m) → (cl : Fin m) →
  (producer : Fin n) → (outputs : List ATy') →
  (member : a ∈ outputs) →
  outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer))) →
  f producer ≡ cl →
  {indices : Data.List.List (Fin n)} →
  (choices : ClusterChoices f cl indices) →
  FinInList producer indices →
  a ∈ clusterOutputsInOrderChoice l f cl choices
routeOperationOutputMemberChoice f cl producer outputs member outputsMatch
  sameCluster choices[] ()
routeOperationOutputMemberChoice {l = l} f cl producer outputs member
  outputsMatch sameCluster
  (choices∷ choice rest)
  (finHere refl)
  with choice
... | yes refl =
  appendLeftMember
    (subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member)
... | no different = ⊥-elim (different sameCluster)
routeOperationOutputMemberChoice {l = l} f cl producer outputs member
  outputsMatch sameCluster
  (choices∷ choice rest)
  (finThere occurrence)
  with choice
... | yes refl =
  appendRightMember
    (routeOperationOutputMemberChoice f cl producer outputs member
      outputsMatch sameCluster rest occurrence)
... | no different =
  routeOperationOutputMemberChoice f cl producer outputs member
    outputsMatch sameCluster rest occurrence

routeOperationOutputChoiceRoute :
  {environment Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  {l : L Γ τ n} {a : ATy'} →
  (f : Fin n → Fin m) → (cl : Fin m) →
  (producer : Fin n) → (outputs : List ATy') →
  (member : a ∈ outputs) →
  (outputsMatch :
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ cl) →
  {indices : Data.List.List (Fin n)} →
  (choices : ClusterChoices f cl indices) →
  (occurrence : FinInList producer indices) →
  {outputContext : List ATy'} →
  (outputValues : fromATy'L outputContext) →
  (outputMatch :
    clusterOutputsInOrderChoice l f cl choices ≡ outputContext) →
  {rightOutputs : List ATy'} →
  ⟦ mergePlanToFusion
      {rightOutputs = rightOutputs}
      (routeOperationOutputChoice f cl producer outputs member
        outputsMatch sameCluster choices occurrence) ⟧ri
    tt (subst fromATy'L (sym outputMatch) outputValues) ≡
  (valueAt outputValues
    (subst (λ context → a ∈ context) outputMatch
      (routeOperationOutputMemberChoice f cl producer outputs member
        outputsMatch sameCluster choices occurrence)) , tt)
routeOperationOutputChoiceRoute f cl producer outputs member outputsMatch
  sameCluster choices[] () outputValues outputMatch
routeOperationOutputChoiceRoute {l = l} f cl producer outputs member
  outputsMatch sameCluster (choices∷ choice rest)
  (finHere refl) outputValues outputMatch
  with choice
... | yes refl =
  let
    actualValues = subst fromATy'L (sym outputMatch) outputValues
    split = splitValues actualValues
    leftValues = ValueSplit.leftValues split
    rightValues = ValueSplit.rightValues split
    routed =
        appendMergePlanRoute
          (routePrefixInput
            (subst (λ outputTypes → _ ∈ outputTypes)
              outputsMatch member))
          (passOutputs
            {outputs = clusterOutputsInOrderChoice l f cl rest})
          leftValues rightValues tt tt
    selected =
        valueAt leftValues
          (subst (λ outputTypes → _ ∈ outputTypes)
            outputsMatch member)
  in
  trans
    (sym
      (cong
        (λ values →
          ⟦ mergePlanToFusion
              (appendMergePlan
                (routePrefixInput
                  (subst (λ outputTypes → _ ∈ outputTypes)
                    outputsMatch member))
                (passOutputs
                  {outputs =
                    clusterOutputsInOrderChoice l f cl rest})) ⟧ri
            tt values)
        (ValueSplit.rejoin split)))
    (trans
      (trans routed
        (routePrefixRoute
          (subst (λ outputTypes → _ ∈ outputTypes)
            outputsMatch member)
          leftValues))
      (cong (_, tt)
        (sym
          (trans
            (valueAtSubst outputValues outputMatch
              (appendLeftMember
                (subst (λ outputTypes → _ ∈ outputTypes)
                  outputsMatch member)))
            (trans
              (sym
                (cong
                  (λ values →
                    valueAt values
                      (appendLeftMember
                        (subst (λ outputTypes → _ ∈ outputTypes)
                          outputsMatch member)))
                  (ValueSplit.rejoin split)))
              (valueAtAppendLeft leftValues rightValues
                (subst (λ outputTypes → _ ∈ outputTypes)
                  outputsMatch member)))))))
... | no different = ⊥-elim (different sameCluster)
routeOperationOutputChoiceRoute {l = l} f cl producer outputs member
  outputsMatch sameCluster
  (choices∷ {head = head} choice rest)
  (finThere occurrence) outputValues outputMatch
  with choice
... | yes refl =
  let
    actualValues = subst fromATy'L (sym outputMatch) outputValues
    split = splitValues actualValues
    leftValues = ValueSplit.leftValues split
    rightValues = ValueSplit.rightValues split
    routed =
        appendMergePlanRoute
          (passOutputs
            {outputs = AOut (proj₁ (proj₂ (lookupOp l head)))})
          (routeOperationOutputChoice f cl producer outputs member
            outputsMatch sameCluster rest occurrence)
          leftValues rightValues tt tt
    recursive =
        routeOperationOutputChoiceRoute f cl producer outputs member
          outputsMatch sameCluster rest occurrence
          rightValues refl
  in
  trans
    (sym
      (cong
        (λ values →
          ⟦ mergePlanToFusion
              (appendMergePlan
                (passOutputs
                  {outputs =
                    AOut (proj₁ (proj₂ (lookupOp l head)))})
                (routeOperationOutputChoice f cl producer outputs member
                  outputsMatch sameCluster rest occurrence)) ⟧ri
            tt values)
        (ValueSplit.rejoin split)))
    (trans routed
      (trans recursive
        (cong (_, tt)
          (sym
            (trans
              (valueAtSubst outputValues outputMatch
                (appendRightMember
                  (routeOperationOutputMemberChoice f cl producer outputs member
                    outputsMatch sameCluster rest occurrence)))
              (trans
                (sym
                  (cong
                    (λ values →
                      valueAt values
                        (appendRightMember
                          (routeOperationOutputMemberChoice
                            f cl producer outputs member
                            outputsMatch sameCluster rest occurrence)))
                    (ValueSplit.rejoin split)))
                (valueAtAppendRight leftValues rightValues
                  (routeOperationOutputMemberChoice
                    f cl producer outputs member
                    outputsMatch sameCluster rest occurrence))))))))
... | no different =
  routeOperationOutputChoiceRoute f cl producer outputs member
    outputsMatch sameCluster rest occurrence outputValues outputMatch

record PrefixSemantics
       {Γ : ctxt} {τ : List ATy'} {n : ℕ}
       (l : L Γ τ n) (env : Environment Γ)
       (s : Solution l) (cl : Fin (Solution.m s))
       (consumer : Fin n)
       (prior : Data.List.List (Fin n)) (prefix : ctxt)
       (prefixValues : fromATy'L prefix)
       (prefixMatch :
         clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix)
       (earlier :
         ∀ {producer} →
         FinBefore producer consumer → FinInList producer prior) : Set where
  field
    sourceValueAt :
      {a : ATy'} → (producer : Fin n) →
      (outputs : List ATy') → (member : a ∈ outputs) →
      (outputsMatch :
        outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
      (producerBefore : FinBefore producer consumer) →
      (producerSame : Solution.clusterOf s producer ≡ cl) →
      valueAt prefixValues
        (operationSourceInScannedPrefix l (Solution.clusterOf s)
          cl consumer prior prefix prefixMatch earlier
          member outputsMatch producerBefore
          producerSame) ≡
      sourceValue env (evaluateProgram l env)
        (operationSource producer outputs member outputsMatch)

substValueRoundTrip :
  {left right : ctxt} → (match : left ≡ right) →
  (values : fromATy'L left) →
  subst fromATy'L (sym match)
    (subst fromATy'L match values) ≡ values
substValueRoundTrip refl values = refl

substSelf :
  {A : Set} {x : A} → (family : A → Set) →
  (match : x ≡ x) → (value : family x) →
  subst family match value ≡ value
substSelf family refl value = refl

equalityProofIrrelevant :
  {A : Set} {x y : A} → (left right : x ≡ y) → left ≡ right
equalityProofIrrelevant refl refl = refl

sourceValues :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  {l : L Γ τ n} {Δ : ctxt} →
  (env : Environment Γ) → (evaluation : ProgramEvaluation l env) →
  Sources l Δ → fromATy'L Δ
sourceValues env evaluation sources[] = tt
sourceValues env evaluation (sources∷ source rest) =
  sourceValue env evaluation source ,
  sourceValues env evaluation rest

lookupEnvironmentSubst :
  {left right : ctxt} (match : left ≡ right) →
  (env : Environment left) → {a : ATy'} →
  (member : a ∈ right) →
  lookup ATy' (subst Environment match env) member ≡
  lookup ATy' env
    (subst (λ context → a ∈ context) (sym match) member)
lookupEnvironmentSubst refl env member = refl

sourceAtSubst :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {left right : ctxt} {a : ATy'} →
  (match : left ≡ right) → (sources : Sources l left) →
  (member : a ∈ right) →
  sourceAt (subst (Sources l) match sources) member ≡
  sourceAt sources
    (subst (λ context → a ∈ context) (sym match) member)
sourceAtSubst refl sources member = refl

originValuesSourceSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  {Δ : ctxt} {sources : Sources l Δ} →
  (origins :
    SourcesOrigin
      (programInitialSources l) (λ ix → ix) sources) →
  originValues
    {whole = l} {program = l} {embed = λ ix → ix}
    (λ ix → refl) env (evaluateProgram l env) origins ≡
  sourceValues env (evaluateProgram l env) sources
originValuesSourceSound l env origins[] = refl
originValuesSourceSound l env (origins∷ origin rest) =
  trans
    (cong
      (_, originValues
        (λ ix → refl) env (evaluateProgram l env) rest)
      (originValueSourceSound l env origin))
    (cong
      (sourceValue env (evaluateProgram l env)
        _ ,_)
      (originValuesSourceSound l env rest))

programResultSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  sourceValues env (evaluateProgram l env)
    (DataflowGraph.resultSources (dataflowGraph l)) ≡
  ⟦ l ⟧ₗ env
programResultSound l env =
  trans
    (sym
      (originValuesSourceSound l env
        (DataflowGraph.resultOrigins (dataflowGraph l))))
    (DataflowSemantics.resultSound (dataflowGraphSemantics l env))

canonicalOperationEvaluation :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) → (ix : Fin n) →
  OperationEvaluation (lookupOpWithInputs l ix)
canonicalOperationEvaluation l env ix =
  transportOperationEvaluation
    (ProgramEvaluation.matchesAt (evaluateProgram l env) ix)
    (ProgramEvaluation.evaluationAt (evaluateProgram l env) ix)

operationOutputValue :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) → (ix : Fin n) →
  fromATy'L (AOut (proj₁ (proj₂ (lookupOp l ix))))
operationOutputValue l env ix =
  OperationEvaluation.output
    (canonicalOperationEvaluation l env ix)

canonicalOperationContextSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) → (ix : Fin n) →
  {a : ATy'} →
  (member : a ∈ proj₁ (lookupOpWithInputs l ix)) →
  lookup ATy'
    (OperationEvaluation.environment
      (canonicalOperationEvaluation l env ix))
    member ≡
  sourceValue env (evaluateProgram l env)
    (sourceAt
      (DataflowGraph.operationContexts (dataflowGraph l) ix)
      member)
canonicalOperationContextSound l env ix member =
  trans
    (lookupTransportOperationEvaluation
      (ProgramEvaluation.matchesAt (evaluateProgram l env) ix)
      (ProgramEvaluation.evaluationAt (evaluateProgram l env) ix)
      member)
    (operationEnvironmentSound l env ix member)

clusterOutputValues :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) → (cl : Fin m) →
  (indices : Data.List.List (Fin n)) →
  {prefix : ctxt} → (prefixValues : fromATy'L prefix) →
  fromATy'L (clusterOutputFold l f cl indices prefix)
clusterOutputValues l env f cl Data.List.[] prefixValues = prefixValues
clusterOutputValues l env f cl
  (ix Data.List.∷ indices) prefixValues
  with f ix Data.Fin.≟ cl
... | yes refl =
  clusterOutputValues l env f cl indices
    (appendValues prefixValues (operationOutputValue l env ix))
... | no different =
  clusterOutputValues l env f cl indices prefixValues

clusterOutputValuesAppend :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) → (cl : Fin m) →
  (left right : Data.List.List (Fin n)) →
  {prefix : ctxt} → (prefixValues : fromATy'L prefix) →
  subst fromATy'L
    (clusterOutputFoldAppend l f cl left right prefix)
    (clusterOutputValues l env f cl
      (left Data.List.++ right) prefixValues) ≡
  clusterOutputValues l env f cl right
    (clusterOutputValues l env f cl left prefixValues)
clusterOutputValuesAppend l env f cl Data.List.[] right prefixValues =
  refl
clusterOutputValuesAppend l env f cl
  (ix Data.List.∷ left) right prefixValues
  with f ix Data.Fin.≟ cl
... | yes refl =
  clusterOutputValuesAppend l env f cl left right
    (appendValues prefixValues (operationOutputValue l env ix))
... | no different =
  clusterOutputValuesAppend l env f cl left right prefixValues

clusterOutputPrefixValue :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) → (cl : Fin m) →
  (indices : Data.List.List (Fin n)) →
  {prefix : ctxt} → (prefixValues : fromATy'L prefix) →
  (member : a ∈ prefix) →
  valueAt (clusterOutputValues l env f cl indices prefixValues)
    (clusterOutputPrefix l f cl indices prefix member) ≡
  valueAt prefixValues member
clusterOutputPrefixValue l env f cl Data.List.[]
  prefixValues member = refl
clusterOutputPrefixValue l env f cl
  (ix Data.List.∷ indices) prefixValues member
  with f ix Data.Fin.≟ cl
... | yes refl =
  trans
    (clusterOutputPrefixValue l env f cl indices
      (appendValues prefixValues (operationOutputValue l env ix))
      (appendLeftMember member))
    (valueAtAppendLeft prefixValues
      (operationOutputValue l env ix) member)
... | no different =
  clusterOutputPrefixValue l env f cl indices prefixValues member

clusterOutputContainsValue :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) → (cl : Fin m) →
  (indices : Data.List.List (Fin n)) →
  {prefix : ctxt} → (prefixValues : fromATy'L prefix) →
  (producer : Fin n) → (occurrence : FinInList producer indices) →
  (member : a ∈ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sameCluster : f producer ≡ cl) →
  valueAt (clusterOutputValues l env f cl indices prefixValues)
    (clusterOutputFoldContains l f cl indices prefix
      producer occurrence member sameCluster) ≡
  valueAt (operationOutputValue l env producer) member
clusterOutputContainsValue l env f cl Data.List.[]
  prefixValues producer () member sameCluster
clusterOutputContainsValue l env f cl
  (head Data.List.∷ indices) prefixValues
  .head (finHere refl) member sameCluster
  with f head Data.Fin.≟ cl
... | yes refl =
  trans
    (clusterOutputPrefixValue l env f cl indices
      (appendValues prefixValues (operationOutputValue l env head))
      (appendRightMember member))
    (valueAtAppendRight prefixValues
      (operationOutputValue l env head) member)
... | no different = ⊥-elim (different sameCluster)
clusterOutputContainsValue l env f cl
  (head Data.List.∷ indices) prefixValues
  producer (finThere occurrence) member sameCluster
  with f head Data.Fin.≟ cl
... | yes refl =
  clusterOutputContainsValue l env f cl indices
    (appendValues prefixValues (operationOutputValue l env head))
    producer occurrence member sameCluster
... | no different =
  clusterOutputContainsValue l env f cl indices prefixValues
    producer occurrence member sameCluster

clusterPrefixValues :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (prior : Data.List.List (Fin n)) → (prefix : ctxt) →
  clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix →
  fromATy'L prefix
clusterPrefixValues l env s cl prior prefix prefixMatch =
  subst fromATy'L prefixMatch
    (clusterOutputValues l env (Solution.clusterOf s) cl prior tt)

clusterPrefixValuesIrrelevant :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (prior : Data.List.List (Fin n)) → (prefix : ctxt) →
  (left right :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  clusterPrefixValues l env s cl prior prefix left ≡
  clusterPrefixValues l env s cl prior prefix right
clusterPrefixValuesIrrelevant l env s cl prior prefix left right =
  cong
    (clusterPrefixValues l env s cl prior prefix)
    (equalityProofIrrelevant left right)

clusterPrefixSemantics :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (consumer : Fin n) → (prior : Data.List.List (Fin n)) →
  (prefix : ctxt) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer consumer → FinInList producer prior) →
  PrefixSemantics l env s cl consumer prior prefix
    (clusterPrefixValues l env s cl prior prefix prefixMatch)
    prefixMatch earlier
clusterPrefixSemantics l env s cl consumer prior prefix
  prefixMatch earlier =
  record
    { sourceValueAt =
        λ producer outputs member outputsMatch producerBefore
          producerSame →
        let
          rawValues =
            clusterOutputValues l env (Solution.clusterOf s) cl prior tt
          sourceMember =
            subst (λ outputTypes → _ ∈ outputTypes)
              outputsMatch member
          rawMember =
            clusterOutputFoldContains l (Solution.clusterOf s) cl
              prior ε producer (earlier producerBefore)
              sourceMember producerSame
        in
        trans
          (valueAtSubst
            (clusterPrefixValues l env s cl prior prefix prefixMatch)
            prefixMatch rawMember)
          (trans
            (cong (λ values → valueAt values rawMember)
              (substValueRoundTrip prefixMatch rawValues))
            (trans
              (clusterOutputContainsValue l env
                (Solution.clusterOf s) cl prior tt
                producer (earlier producerBefore)
                sourceMember producerSame)
              (valueAtSubst
                (operationOutputValue l env producer)
                outputsMatch member)))
    }

clusterPrefixAddValuesExact :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (prior : Data.List.List (Fin n)) → (ix : Fin n) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  appendValues
    (clusterOutputValues l env (Solution.clusterOf s) cl prior tt)
    (operationOutputValue l env ix) ≡
  clusterPrefixValues l env s cl
    (prior Data.List.++ Data.List.[ ix ])
    (clusterOutputFold l (Solution.clusterOf s) cl prior ε ◃◃
      AOut (proj₁ (proj₂ (lookupOp l ix))))
    (trans
      (clusterOutputFoldAppend l (Solution.clusterOf s) cl
        prior Data.List.[ ix ] ε)
      (clusterOutputFoldSingletonAdd l (Solution.clusterOf s)
        cl ix
        (clusterOutputFold l (Solution.clusterOf s) cl prior ε)
        sameCluster))
clusterPrefixAddValuesExact l env s .(Solution.clusterOf s ix)
  prior ix refl = {!!}

clusterPrefixAddValues :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (prior : Data.List.List (Fin n)) → (prefix : ctxt) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (ix : Fin n) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  appendValues
    (clusterPrefixValues l env s cl prior prefix prefixMatch)
    (operationOutputValue l env ix) ≡
  clusterPrefixValues l env s cl
    (prior Data.List.++ Data.List.[ ix ])
    (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
    (trans
      (clusterOutputFoldAppend l (Solution.clusterOf s) cl
        prior Data.List.[ ix ] ε)
      (trans
        (cong
          (clusterOutputFold l (Solution.clusterOf s) cl
            Data.List.[ ix ])
          prefixMatch)
        (clusterOutputFoldSingletonAdd l (Solution.clusterOf s)
          cl ix prefix sameCluster)))
clusterPrefixAddValues l env s cl prior prefix prefixMatch
  ix sameCluster with prefixMatch
... | refl =
  clusterPrefixAddValuesExact l env s cl prior ix sameCluster

clusterPrefixSkipValues :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (prior : Data.List.List (Fin n)) → (prefix : ctxt) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (ix : Fin n) →
  (different : Solution.clusterOf s ix ≢ cl) →
  clusterPrefixValues l env s cl prior prefix prefixMatch ≡
  clusterPrefixValues l env s cl
    (prior Data.List.++ Data.List.[ ix ]) prefix
    (trans
      (clusterOutputFoldAppend l (Solution.clusterOf s) cl
        prior Data.List.[ ix ] ε)
      (trans
        (cong
          (clusterOutputFold l (Solution.clusterOf s) cl
            Data.List.[ ix ])
          prefixMatch)
        (clusterOutputFoldSingletonSkip l (Solution.clusterOf s)
          cl ix prefix different)))
clusterPrefixSkipValues l env s cl prior prefix prefixMatch ix different =
  {!!}

outputsForClusterValues :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) → (cl : Fin m) →
  fromATy'L (outputsForCluster l f cl)
outputsForClusterValues l env f cl =
  clusterOutputValues l env f cl (allFin _) tt

clusterListValues :
  {m : ℕ} →
  (outputs : Fin m → ctxt) →
  (values : (cl : Fin m) → fromATy'L (outputs cl)) →
  (clusters : Data.List.List (Fin m)) →
  fromATy'L (concat (map outputs (listToStar clusters)))
clusterListValues outputs values Data.List.[] = tt
clusterListValues outputs values (cl Data.List.∷ clusters) =
  appendValues (values cl)
    (clusterListValues outputs values clusters)

clusterListValueAt :
  {m : ℕ} {a : ATy'} →
  (outputs : Fin m → ctxt) →
  (values : (cl : Fin m) → fromATy'L (outputs cl)) →
  (clusters : Data.List.List (Fin m)) →
  (cl : Fin m) → (occurrence : FinInList cl clusters) →
  (member : a ∈ outputs cl) →
  valueAt
    (clusterListValues outputs values clusters)
    (concatMapMember outputs clusters cl occurrence member) ≡
  valueAt (values cl) member
clusterListValueAt outputs values Data.List.[] cl () member
clusterListValueAt outputs values
  (head Data.List.∷ clusters) .head
  (finHere refl) member =
  valueAtAppendLeft (values head)
    (clusterListValues outputs values clusters) member
clusterListValueAt outputs values
  (head Data.List.∷ clusters) cl
  (finThere occurrence) member =
  trans
    (valueAtAppendRight (values head)
      (clusterListValues outputs values clusters)
      (concatMapMember outputs clusters cl occurrence member))
    (clusterListValueAt outputs values clusters cl occurrence member)

outputsBeforeClusterValues :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) → (cl : Fin m) →
  fromATy'L (outputsBeforeCluster l f cl)
outputsBeforeClusterValues l env f cl =
  clusterListValues
    (outputsForCluster l f)
    (outputsForClusterValues l env f)
    (clustersBefore cl)

outputsBeforeClusterValueAtTransport :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) →
  {left right : Fin m} → (match : left ≡ right) →
  (member : a ∈ outputsBeforeCluster l f left) →
  valueAt (outputsBeforeClusterValues l env f right)
    (subst
      (λ cluster →
        a ∈ outputsBeforeCluster l f cluster)
      match member) ≡
  valueAt (outputsBeforeClusterValues l env f left) member
outputsBeforeClusterValueAtTransport l env f refl member = refl

clusterOutputsFromValues :
  {m : ℕ} →
  (outputs : Fin m → ctxt) →
  (values : (cl : Fin m) → fromATy'L (outputs cl)) →
  (clusters : Data.List.List (Fin m)) →
  fromATy'L (clusterOutputsFrom outputs clusters)
clusterOutputsFromValues outputs values Data.List.[] = tt
clusterOutputsFromValues outputs values (cl Data.List.∷ clusters) =
  appendValues
    (clusterOutputsFromValues outputs values clusters)
    (values cl)

clusterOutputsFromValueAt :
  {m : ℕ} {a : ATy'} →
  (outputs : Fin m → ctxt) →
  (values : (cl : Fin m) → fromATy'L (outputs cl)) →
  (clusters : Data.List.List (Fin m)) →
  (cl : Fin m) → (occurrence : FinInList cl clusters) →
  (member : a ∈ outputs cl) →
  valueAt
    (clusterOutputsFromValues outputs values clusters)
    (clusterOutputsFromContains outputs clusters cl occurrence member) ≡
  valueAt (values cl) member
clusterOutputsFromValueAt outputs values Data.List.[]
  cl () member
clusterOutputsFromValueAt outputs values
  (head Data.List.∷ clusters) .head
  (finHere refl) member =
  valueAtAppendRight
    (clusterOutputsFromValues outputs values clusters)
    (values head) member
clusterOutputsFromValueAt outputs values
  (head Data.List.∷ clusters) cl
  (finThere occurrence) member =
  trans
    (valueAtAppendLeft
      (clusterOutputsFromValues outputs values clusters)
      (values head)
      (clusterOutputsFromContains
        outputs clusters cl occurrence member))
    (clusterOutputsFromValueAt outputs values clusters
      cl occurrence member)

allClusterValues :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) →
  fromATy'L (allClusterOutputs l f)
allClusterValues l env f =
  clusterOutputsFromValues
    (outputsForCluster l f)
    (outputsForClusterValues l env f)
    (allFin _)

operationOutputBeforeClusterValue :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) → (consumer producer : Fin n) →
  (clusterMember : FinInList (f producer) (clustersBefore (f consumer))) →
  (outputMember :
    a ∈ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  valueAt
    (outputsBeforeClusterValues l env f (f consumer))
    (operationOutputBeforeCluster l f consumer producer
      clusterMember outputMember) ≡
  valueAt (operationOutputValue l env producer) outputMember
operationOutputBeforeClusterValue l env f consumer producer
  clusterMember outputMember =
  trans
    (clusterListValueAt
      (outputsForCluster l f)
      (outputsForClusterValues l env f)
      (clustersBefore (f consumer))
      (f producer) clusterMember
      (clusterOutputFoldContains l f (f producer) (allFin _) ε
        producer (finInAllFin producer) outputMember refl))
    (clusterOutputContainsValue l env f (f producer) (allFin _) tt
      producer (finInAllFin producer) outputMember refl)

operationOutputInAllClustersValue :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (f : Fin n → Fin m) → (ix : Fin n) →
  (member : a ∈ AOut (proj₁ (proj₂ (lookupOp l ix)))) →
  valueAt
    (allClusterValues l env f)
    (operationOutputInAllClusters l f ix member) ≡
  valueAt (operationOutputValue l env ix) member
operationOutputInAllClustersValue l env f ix member =
  trans
    (clusterOutputsFromValueAt
      (outputsForCluster l f)
      (outputsForClusterValues l env f)
      (allFin _) (f ix) (finInAllFin (f ix))
      (clusterOutputFoldContains l f (f ix) (allFin _) ε
        ix (finInAllFin ix) member refl))
    (clusterOutputContainsValue l env f (f ix) (allFin _) tt
      ix (finInAllFin ix) member refl)

sourceInBuildContextValue :
  {Γ : ctxt} {τ : List ATy'} {n m : ℕ} {a : ATy'}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (source : ValueSource l a) →
  lookup ATy'
    (toEnv (allClusterValues l env (Solution.clusterOf s)) ◃◃◃ env)
    (sourceInBuildContext l s source) ≡
  sourceValue env (evaluateProgram l env) source
sourceInBuildContextValue l env s (externalSource member) =
  trans
    (cong
      (lookup ATy'
        (toEnv (allClusterValues l env (Solution.clusterOf s)) ◃◃◃ env))
      (sourceInBuildContextExternal l s member))
    (trans
      (cong
        (lookup ATy'
          (toEnv (allClusterValues l env (Solution.clusterOf s)) ◃◃◃ env))
        (weakenIdxWnos member))
      (lookupAppendRight
        (allClusterValues l env (Solution.clusterOf s)) env member))
sourceInBuildContextValue l env s
  (operationSource producer outputs member outputsMatch) =
  trans
    (lookupAppendLeft
      (allClusterValues l env (Solution.clusterOf s)) env
      (operationOutputInAllClusters l (Solution.clusterOf s) producer
        (subst (λ outputTypes → _ ∈ outputTypes)
          outputsMatch member)))
    (trans
      (operationOutputInAllClustersValue l env
        (Solution.clusterOf s) producer
        (subst (λ outputTypes → _ ∈ outputTypes)
          outputsMatch member))
      (valueAtSubst
        (operationOutputValue l env producer)
        outputsMatch member))

sourcesInBuildContextValue :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → {Δ : ctxt} → (sources : Sources l Δ) →
  idxAll
    (toEnv (allClusterValues l env (Solution.clusterOf s)) ◃◃◃ env)
    (sourcesInBuildContext l s sources) ≡
  sourceValues env (evaluateProgram l env) sources
sourcesInBuildContextValue l env s sources[] = refl
sourcesInBuildContextValue l env s (sources∷ source rest) =
  trans
    (cong (_, idxAll _ (sourcesInBuildContext l s rest))
      (sourceInBuildContextValue l env s source))
    (cong
      (sourceValue env (evaluateProgram l env) source ,_)
      (sourcesInBuildContextValue l env s rest))

clusterEnvironmentValue :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  Environment (clusterEnvironment l s cl)
clusterEnvironmentValue l env s cl =
  toEnv
    (outputsBeforeClusterValues l env (Solution.clusterOf s) cl) ◃◃◃
  env

singleInputIdentity :
  {Γ : ctxt} {a : ATy'} →
  (inputs : AllIn Γ (a ◅ ε)) →
  composeAllIn inputs (all∷ (done refl ◅ ε) all[]) ≡ inputs
singleInputIdentity (all∷ member all[]) = refl

strongOperationInputs :
  {Γ : ctxt} {ty : ATy} →
  (operation : Op Γ ty) → (inputs : AllIn Γ (AIn ty)) →
  composeAllIn
    (StrongOpWithInputs.inputWeakening
      (strongOpWithInputs operation inputs))
    (StrongOpWithInputs.inputs
      (strongOpWithInputs operation inputs)) ≡
  inputs
strongOperationInputs (Map function) (all∷ input all[]) = refl
strongOperationInputs (Generate size function) all[] = refl
strongOperationInputs Gather
  (all∷ indices (all∷ values all[])) = refl

entryStrong :
  {Γ : ctxt} →
  (entry :
    Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  StrongOpWithInputs (proj₁ entry) (proj₁ (proj₂ entry))
entryStrong entry =
  strongOpWithInputs
    (proj₁ (proj₂ (proj₂ entry)))
    (proj₂ (proj₂ (proj₂ entry)))

operationInputEvidenceSelectedSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  {l : L Γ τ n} {s : Solution l}
  (cl : Fin (Solution.m s)) (ix : Fin n) (prefix : ctxt) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (entry : Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  (evidence :
    OperationInputEvidence l s cl ix prefix
      prior prefixMatch earlier sameCluster entry
      (entryStrong entry)) →
  (combinedValues :
    Environment (prefix ◃◃ clusterEnvironment l s cl)) →
  (canonicalValues :
    Environment (proj₁ entry)) →
  idxAll combinedValues
    (OperationInputEvidence.inputEnvironment evidence) ≡
  idxAll canonicalValues
    (StrongOpWithInputs.inputWeakening
      (entryStrong entry)) →
  idxAll combinedValues
    (unpermuteAllIn
      (SplitAllIn.reorder
        (OperationInputEvidence.inputSplit evidence))
      (mergePlanInputs
        (SplitAllIn.routing
          (OperationInputEvidence.inputSplit evidence)))) ≡
  idxAll canonicalValues
    (proj₂ (proj₂ (proj₂ entry)))
operationInputEvidenceSelectedSound
  cl ix prefix prior prefixMatch earlier sameCluster entry evidence
  combinedValues canonicalValues inputEnvironmentSound =
  trans
    (cong (idxAll combinedValues)
      (sym
        (OperationInputEvidence.inputRoutingAgreement evidence)))
    (trans
      (idxAllCompose combinedValues
        (OperationInputEvidence.inputEnvironment evidence)
        (StrongOpWithInputs.inputs
          (entryStrong entry)))
      (trans
        (cong
          (λ values →
            idxAll (toEnv values)
              (StrongOpWithInputs.inputs
                (entryStrong entry)))
          inputEnvironmentSound)
        (trans
          (sym
            (idxAllCompose canonicalValues
              (StrongOpWithInputs.inputWeakening
                (entryStrong entry))
              (StrongOpWithInputs.inputs
                (entryStrong entry))))
          (cong (idxAll canonicalValues)
            (strongOperationInputs
              (proj₁ (proj₂ (proj₂ entry)))
              (proj₂ (proj₂ (proj₂ entry))))))))

{-
mapInputEvidenceValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (edgeListMatch :
    strongInputDependencies
      (StrongOpWithInputs.inputs
        (strongOpWithInputs (Map function)
          (all∷ inputIndex all[])))
      (StrongOpWithInputs.inputWeakening
        (strongOpWithInputs (Map function)
          (all∷ inputIndex all[])))
      sources ix ≡
    DataflowGraph.operationFusibleEdges (dataflowGraph l) ix) →
  (sourcesBefore : SourcesBefore ix sources) →
  (fusibleOrders :
    (consumer : Fin n) →
    FusibleOrder s
      (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (env : Environment Γ) → (canonicalEnv : Environment Δ) →
  (inputSound :
    lookup ATy' canonicalEnv inputIndex ≡
    sourceValue env (evaluateProgram l env)
      (sourceAt sources inputIndex)) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (OperationInputEvidence.inputEnvironment
      (mapInputEvidence cl ix prefix Δ function inputIndex
        sources entryMatch operationSourcesMatch
        edgeListMatch sourcesBefore fusibleOrders
        prior prefixMatch earlier sameCluster)) ≡
  idxAll canonicalEnv (all∷ inputIndex all[])
mapInputEvidenceValueSound {Γ = Γ} {l = l} {s = s}
  cl ix prefix prefixValues Δ function inputIndex
  sources edgeListMatch sourcesBefore fusibleOrders
  prior prefixMatch earlier sameCluster env canonicalEnv
  inputSound prefixSemantics
  with sourceAt sources inputIndex in sourceMatch
   | sourceBeforeAt sources sourcesBefore inputIndex
... | externalSource external | externalBefore =
  let inputExternal =
        inputSound
      selectedExternal =
        trans
          (lookupAppendRight prefixValues
            (clusterEnvironmentValue l env s cl)
            (appendRightMember
              {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
              external))
          (lookupAppendRight
            (outputsBeforeClusterValues l env
              (Solution.clusterOf s) cl)
            env external)
  in
  cong (_, tt) (trans selectedExternal (sym inputExternal))
... | operationSource producer outputs member outputsMatch
    | operationBefore .member .outputsMatch producerBefore
  with Solution.clusterOf s producer Data.Fin.≟ cl
... | yes producerSame
  rewrite sourceMatch =
  let evidence =
        mapInputEvidence cl ix prefix Δ function inputIndex
          sources edgeListMatch sourcesBefore fusibleOrders
          prior prefixMatch earlier sameCluster
      inputAgreement =
        trans
          (sym
            (singleInputIdentity
              (OperationInputEvidence.inputEnvironment evidence)))
          (OperationInputEvidence.inputRoutingAgreement evidence)
      selectedValue =
        lookupAppendLeft prefixValues
          (clusterEnvironmentValue l env s cl)
          (operationSourceInScannedPrefix l (Solution.clusterOf s)
            cl ix prior prefix prefixMatch earlier
            member outputsMatch producerBefore producerSame)
  in
  trans
    (cong
      (idxAll
        (toEnv prefixValues ◃◃◃
          clusterEnvironmentValue l env s cl))
      inputAgreement)
    (cong (_, tt)
      (trans
        selectedValue
        (trans
          (PrefixSemantics.sourceValueAt prefixSemantics
            producer outputs member outputsMatch
            producerBefore producerSame)
          (sym inputSound))))
... | no different =
  let sourceMember =
        subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member
      canonicalEdgeMember =
        subst (OperationEdgeInList (producer , ix))
          edgeListMatch (operationEdgeHere refl)
      order =
        fusibleOrderEdge s producer ix
          (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)
          canonicalEdgeMember (fusibleOrders ix)
      clusterMember =
        finBeforeClusterMember
          (finBeforeFromNatLE order
            (λ same → different (trans same sameCluster)))
      priorMember =
        subst
          (λ consumerCluster →
            _ ∈ outputsBeforeCluster l
              (Solution.clusterOf s) consumerCluster)
          sameCluster
          (operationOutputBeforeCluster l (Solution.clusterOf s)
            ix producer clusterMember sourceMember)
      gammaMember =
        appendLeftMember {Δ = Γ} priorMember
      inputOperation =
        inputSound
      priorValue =
        trans
          (lookupAppendLeft
            (outputsBeforeClusterValues l env
              (Solution.clusterOf s) cl)
            env priorMember)
          (trans
            (outputsBeforeClusterValueAtTransport
              l env (Solution.clusterOf s) sameCluster
              (operationOutputBeforeCluster l (Solution.clusterOf s)
                ix producer clusterMember sourceMember))
            (trans
              (operationOutputBeforeClusterValue l env
                (Solution.clusterOf s) ix producer clusterMember
                sourceMember)
              (valueAtSubst
                (operationOutputValue l env producer)
                outputsMatch member)))
  in
  cong (_, tt)
    (trans
      (lookupAppendRight prefixValues
        (clusterEnvironmentValue l env s cl) gammaMember)
      (trans priorValue (sym inputOperation)))

-}

{-
mapExternalEvidenceValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) → (external : arr a ∈ Γ) →
  (sources : Sources l Δ) →
  (sourceMatch :
    sourceAt sources inputIndex ≡ externalSource external) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
        Map function , all∷ inputIndex all[])) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (env : Environment Γ) → (canonicalEnv : Environment Δ) →
  (inputSound :
    lookup ATy' canonicalEnv inputIndex ≡
    sourceValue env (evaluateProgram l env) (externalSource external)) →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (OperationInputEvidence.inputEnvironment
      (mapInputEvidenceExternal
        cl ix prefix Δ function inputIndex external
        sources sourceMatch entryMatch operationSourcesMatch
        prior prefixMatch earlier sameCluster)) ≡
  (lookup ATy' canonicalEnv inputIndex , tt)
mapExternalEvidenceValueSound {Γ = Γ} {l = l} {s = s}
  cl ix prefix prefixValues Δ function inputIndex external
  sources sourceMatch entryMatch operationSourcesMatch
  prior prefixMatch earlier sameCluster env canonicalEnv inputSound =
  cong (_, tt)
    (trans
      (trans
        (lookupAppendRight prefixValues
          (clusterEnvironmentValue l env s cl)
          (appendRightMember
            {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
            external))
        (lookupAppendRight
          (outputsBeforeClusterValues l env
            (Solution.clusterOf s) cl)
          env external))
      (sym inputSound))

mapOperationEvidenceValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (producer : Fin n) → (outputs : List ATy') →
  (member : arr a ∈ outputs) →
  (outputsMatch :
    outputs ≡ AOut (proj₁ (proj₂ (lookupOp l producer)))) →
  (sourceMatch :
    sourceAt sources inputIndex ≡
      operationSource producer outputs member outputsMatch) →
  (producerBefore : FinBefore producer ix) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
        Map function , all∷ inputIndex all[])) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (choice : Dec (Solution.clusterOf s producer ≡ cl)) →
  (edgeMember :
    OperationEdgeInList (producer , ix)
      (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)) →
  (fusibleOrders :
    (consumer : Fin n) →
    FusibleOrder s
      (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {operation} →
    FinBefore operation ix → FinInList operation prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (env : Environment Γ) → (canonicalEnv : Environment Δ) →
  (inputSound :
    lookup ATy' canonicalEnv inputIndex ≡
    sourceValue env (evaluateProgram l env)
      (operationSource producer outputs member outputsMatch)) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (OperationInputEvidence.inputEnvironment
      (mapInputEvidenceOperationChoice
        cl ix prefix Δ function inputIndex
        sources producer outputs member outputsMatch sourceMatch
        producerBefore entryMatch operationSourcesMatch
        choice edgeMember fusibleOrders prior prefixMatch earlier
        sameCluster)) ≡
  (lookup ATy' canonicalEnv inputIndex , tt)
mapOperationEvidenceValueSound {Γ = Γ} {l = l} {s = s}
  cl ix prefix prefixValues Δ function inputIndex
  sources producer outputs member outputsMatch sourceMatch producerBefore
  entryMatch operationSourcesMatch
  choice edgeMember
  fusibleOrders prior prefixMatch earlier sameCluster
  env canonicalEnv inputSound prefixSemantics
  with choice
... | yes producerSame =
  let prefixValue =
        PrefixSemantics.sourceValueAt prefixSemantics
          producer outputs member outputsMatch
          producerBefore producerSame
      selectedValue =
        lookupAppendLeft prefixValues
          (clusterEnvironmentValue l env s cl)
          (operationSourceInScannedPrefix l (Solution.clusterOf s)
            cl ix prior prefix prefixMatch earlier
            member outputsMatch producerBefore producerSame)
  in
  cong (_, tt)
    (trans selectedValue
      (trans prefixValue (sym inputSound)))
... | no different =
  let sourceMember =
        subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member
      order =
        fusibleOrderEdge s producer ix
          (DataflowGraph.operationFusibleEdges (dataflowGraph l) ix)
          edgeMember (fusibleOrders ix)
      clusterMember =
        finBeforeClusterMember
          (finBeforeFromNatLE order
            (λ same → different (trans same sameCluster)))
      priorMember =
        subst
          (λ consumerCluster →
            _ ∈ outputsBeforeCluster l
              (Solution.clusterOf s) consumerCluster)
          sameCluster
          (operationOutputBeforeCluster l (Solution.clusterOf s)
            ix producer clusterMember sourceMember)
      gammaMember =
        appendLeftMember {Δ = Γ} priorMember
      priorValue =
        trans
          (lookupAppendLeft
            (outputsBeforeClusterValues l env
              (Solution.clusterOf s) cl)
            env priorMember)
          (trans
            (outputsBeforeClusterValueAtTransport
              l env (Solution.clusterOf s) sameCluster
              (operationOutputBeforeCluster l (Solution.clusterOf s)
                ix producer clusterMember sourceMember))
            (trans
              (operationOutputBeforeClusterValue l env
                (Solution.clusterOf s) ix producer clusterMember
                sourceMember)
              (valueAtSubst
                (operationOutputValue l env producer)
                outputsMatch member)))
  in
  cong (_, tt)
    (trans
      (lookupAppendRight prefixValues
        (clusterEnvironmentValue l env s cl) gammaMember)
      (trans priorValue (sym inputSound)))

mapInputEvidenceValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  {s : Solution l} {a b : ETy} →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (Δ : ctxt) → (function : EOp Δ (a ⇒ b)) →
  (inputIndex : arr a ∈ Δ) →
  (sources : Sources l Δ) →
  (entryMatch :
    lookupOpWithInputs l ix ≡
      (Δ , ((arr a ◅ ε) ≡> (arr b ◅ ε)) ,
        Map function , all∷ inputIndex all[])) →
  (operationSourcesMatch :
    sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix)) →
  (edgeListMatch :
    strongInputDependencies
      (StrongOpWithInputs.inputs
        (strongOpWithInputs (Map function)
          (all∷ inputIndex all[])))
      (StrongOpWithInputs.inputWeakening
        (strongOpWithInputs (Map function)
          (all∷ inputIndex all[])))
      sources ix ≡
    DataflowGraph.operationFusibleEdges (dataflowGraph l) ix) →
  (sourcesBefore : SourcesBefore ix sources) →
  (fusibleOrders :
    (consumer : Fin n) →
    FusibleOrder s
      (DataflowGraph.operationFusibleEdges (dataflowGraph l) consumer)) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (env : Environment Γ) → (canonicalEnv : Environment Δ) →
  (inputSound :
    lookup ATy' canonicalEnv inputIndex ≡
    sourceValue env (evaluateProgram l env)
      (sourceAt sources inputIndex)) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (OperationInputEvidence.inputEnvironment
      (mapInputEvidence cl ix prefix Δ function inputIndex
        sources entryMatch operationSourcesMatch
        edgeListMatch sourcesBefore fusibleOrders
        prior prefixMatch earlier sameCluster)) ≡
  (lookup ATy' canonicalEnv inputIndex , tt)
mapInputEvidenceValueSound {l = l} {s = s}
  cl ix prefix prefixValues Δ function inputIndex
  sources entryMatch operationSourcesMatch
  edgeListMatch sourcesBefore fusibleOrders
  prior prefixMatch earlier sameCluster
  env canonicalEnv inputSound prefixSemantics
  with sourceAt sources inputIndex in sourceMatch
   | sourceBeforeAt sources sourcesBefore inputIndex
... | externalSource external | externalBefore =
  mapExternalEvidenceValueSound
    cl ix prefix prefixValues Δ function inputIndex external
    sources sourceMatch entryMatch operationSourcesMatch
    prior prefixMatch earlier sameCluster
    env canonicalEnv inputSound
... | operationSource producer outputs member outputsMatch
    | operationBefore .member .outputsMatch producerBefore
  with Solution.clusterOf s producer Data.Fin.≟ cl in clusterDecision
... | choice =
  mapOperationEvidenceValueSound
    cl ix prefix prefixValues Δ function inputIndex
    sources producer outputs member outputsMatch sourceMatch producerBefore
    entryMatch operationSourcesMatch
    choice
    (subst (OperationEdgeInList (producer , ix))
      edgeListMatch (operationEdgeHere refl))
    fusibleOrders prior prefixMatch earlier sameCluster
    env canonicalEnv inputSound prefixSemantics

derivedOperationInputEvidenceAtValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  (valid : Constraint l s) → (env : Environment Γ) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (entry :
    Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  (lookupMatch : lookupOpWithInputs l ix ≡ entry) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (OperationInputEvidence.inputEnvironment
      (deriveOperationInputEvidenceAt l s valid cl ix prefix
        prior prefixMatch earlier sameCluster entry lookupMatch)) ≡
  idxAll
    (subst Environment (cong proj₁ lookupMatch)
      (OperationEvaluation.environment
        (canonicalOperationEvaluation l env ix)))
    (StrongOpWithInputs.inputWeakening
      (entryStrong entry))
derivedOperationInputEvidenceAtValueSound l s valid env cl ix prefix
  prefixValues
  (_ , ret outputs , Generate size function , all[])
  lookupMatch
  prior prefixMatch earlier sameCluster prefixSemantics = refl
derivedOperationInputEvidenceAtValueSound l s valid env cl ix prefix
  prefixValues
  (Δ , ((arr a ◅ ε) ≡> outputs) , Map function ,
    all∷ inputIndex all[])
  lookupMatch
  prior prefixMatch earlier sameCluster prefixSemantics =
  let
    contextMatch = cong proj₁ lookupMatch
    graphSources =
      DataflowGraph.operationContexts (dataflowGraph l) ix
    sources =
      subst (Sources l) contextMatch graphSources
    canonicalEnv =
      subst Environment contextMatch
        (OperationEvaluation.environment
          (canonicalOperationEvaluation l env ix))
    graphMember =
      subst (λ context → arr a ∈ context) (sym contextMatch)
        inputIndex
    inputSound =
      trans
        (lookupEnvironmentSubst contextMatch
          (OperationEvaluation.environment
            (canonicalOperationEvaluation l env ix))
          inputIndex)
        (trans
          (canonicalOperationContextSound l env ix graphMember)
          (cong (sourceValue env (evaluateProgram l env))
            (sym
              (sourceAtSubst contextMatch graphSources inputIndex))))
  in
  mapInputEvidenceValueSound
    cl ix prefix prefixValues Δ function inputIndex sources
    (mapEdgeListMatch ix Δ function inputIndex lookupMatch)
    (sourcesBeforeTransport
      contextMatch graphSources
      (DataflowGraph.operationContextSourcesBefore
        (dataflowGraph l) ix))
    (constraintFusibleOrders valid)
    prior prefixMatch earlier sameCluster
    env canonicalEnv inputSound prefixSemantics
derivedOperationInputEvidenceAtValueSound l s valid env cl ix prefix
  prefixValues
  (Δ , ((arr int ◅ arr value ◅ ε) ≡> (arr value ◅ ε)) ,
    Gather , all∷ indicesIndex (all∷ valuesIndex all[]))
  lookupMatch
  prior prefixMatch earlier sameCluster prefixSemantics = {!!}

derivedOperationInputEvidenceValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  (valid : Constraint l s) → (env : Environment Γ) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (OperationInputEvidence.inputEnvironment
      (deriveOperationInputEvidence l s valid cl ix prefix
        prior prefixMatch earlier sameCluster)) ≡
  idxAll
    (OperationEvaluation.environment
      (canonicalOperationEvaluation l env ix))
    (StrongOpWithInputs.inputWeakening
      (proj₂ (proj₂ (lookupStrongOpWithInputs l ix))))
derivedOperationInputEvidenceValueSound l s valid env cl ix prefix
  prefixValues prior prefixMatch earlier sameCluster prefixSemantics =
  derivedOperationInputEvidenceAtValueSound
    l s valid env cl ix prefix prefixValues
    (lookupOpWithInputs l ix) refl
    prior prefixMatch earlier sameCluster prefixSemantics
-}

inputSourceLocationValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (consumer : Fin n) → (prior : Data.List.List (Fin n)) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer consumer → FinInList producer prior) →
  PrefixSemantics l env s cl consumer prior prefix prefixValues
    prefixMatch earlier →
  {a : ATy'} →
  {member : a ∈ (prefix ◃◃ clusterEnvironment l s cl)} →
  {source : ValueSource l a} →
  InputSourceLocation l s cl consumer prior prefix prefixMatch earlier
    member source →
  lookup ATy'
    (toEnv prefixValues ◃◃◃
      clusterEnvironmentValue l env s cl)
    member ≡
  sourceValue env (evaluateProgram l env) source
inputSourceLocationValueSound {Γ = Γ} l env s cl consumer prior prefix
  prefixValues prefixMatch earlier prefixSemantics
  (externalInput external source sourceMatch) =
  trans
    (trans
      (lookupAppendRight prefixValues
        (clusterEnvironmentValue l env s cl)
        (appendRightMember
          {Γ = outputsBeforeCluster l (Solution.clusterOf s) cl}
          external))
      (lookupAppendRight
        (outputsBeforeClusterValues l env
          (Solution.clusterOf s) cl)
        env external))
    (cong (sourceValue env (evaluateProgram l env)) (sym sourceMatch))
inputSourceLocationValueSound {Γ = Γ} l env s cl consumer prior prefix
  prefixValues prefixMatch earlier prefixSemantics
  (prefixInputSource producer outputs member outputsMatch
    producerBefore producerSame source sourceMatch) =
  trans
    (lookupAppendLeft prefixValues
      (clusterEnvironmentValue l env s cl)
      (operationSourceInScannedPrefix l (Solution.clusterOf s)
        cl consumer prior prefix prefixMatch earlier
        member outputsMatch producerBefore producerSame))
    (trans
      (PrefixSemantics.sourceValueAt prefixSemantics
        producer outputs member outputsMatch
        producerBefore producerSame)
      (cong (sourceValue env (evaluateProgram l env))
        (sym sourceMatch)))
inputSourceLocationValueSound {Γ = Γ} l env s cl consumer prior prefix
  prefixValues prefixMatch earlier prefixSemantics
  (priorClusterInputSource producer outputs member outputsMatch
    clusterMember consumerSame source sourceMatch) =
  let
    outputMember =
      subst (λ outputTypes → _ ∈ outputTypes) outputsMatch member
    priorMember =
      operationOutputBeforeCluster l (Solution.clusterOf s)
        consumer producer clusterMember outputMember
    locatedMember = subst
      (λ consumerCluster →
        _ ∈ outputsBeforeCluster l (Solution.clusterOf s)
          consumerCluster)
      consumerSame priorMember
  in
  trans
    (lookupAppendRight prefixValues
      (clusterEnvironmentValue l env s cl)
      (appendLeftMember {Δ = Γ} locatedMember))
    (trans
      (lookupAppendLeft
        (outputsBeforeClusterValues l env
          (Solution.clusterOf s) cl)
        env locatedMember)
      (trans
        (outputsBeforeClusterValueAtTransport
          l env (Solution.clusterOf s) consumerSame priorMember)
        (trans
          (operationOutputBeforeClusterValue l env
            (Solution.clusterOf s) consumer producer
            clusterMember outputMember)
          (trans
            (valueAtSubst
              (operationOutputValue l env producer)
              outputsMatch member)
            (cong (sourceValue env (evaluateProgram l env))
              (sym sourceMatch))))))

inputSourceLocationsValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (cl : Fin (Solution.m s)) →
  (consumer : Fin n) → (prior : Data.List.List (Fin n)) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer consumer → FinInList producer prior) →
  PrefixSemantics l env s cl consumer prior prefix prefixValues
    prefixMatch earlier →
  {inputs : ctxt} →
  (selection :
    AllIn (prefix ◃◃ clusterEnvironment l s cl) inputs) →
  (sources : Sources l inputs) →
  InputSourceLocations l s cl consumer prior prefix prefixMatch earlier
    selection sources →
  idxAll
    (toEnv prefixValues ◃◃◃
      clusterEnvironmentValue l env s cl)
    selection ≡
  sourceValues env (evaluateProgram l env) sources
inputSourceLocationsValueSound l env s cl consumer prior prefix
  prefixValues prefixMatch earlier prefixSemantics
  all[] sources[] inputSources[] = refl
inputSourceLocationsValueSound l env s cl consumer prior prefix
  prefixValues prefixMatch earlier prefixSemantics
  (all∷ member rest) (sources∷ source sources)
  (inputSources∷ location locations) =
  trans
    (cong (_, idxAll _ rest)
      (inputSourceLocationValueSound l env s cl consumer prior prefix
        prefixValues prefixMatch earlier prefixSemantics location))
    (cong (sourceValue env (evaluateProgram l env) source ,_)
      (inputSourceLocationsValueSound l env s cl consumer prior prefix
        prefixValues prefixMatch earlier prefixSemantics
        rest sources locations))

selectedSourcesValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  {Δ inputs : ctxt} → (canonicalEnv : Environment Δ) →
  (selection : AllIn Δ inputs) → (sources : Sources l Δ) →
  (sourceSound :
    ∀ {a} (member : a ∈ Δ) →
    lookup ATy' canonicalEnv member ≡
    sourceValue env (evaluateProgram l env)
      (sourceAt sources member)) →
  sourceValues env (evaluateProgram l env)
    (selectSources selection sources) ≡
  idxAll canonicalEnv selection
selectedSourcesValueSound l env canonicalEnv all[] sources
  sourceSound = refl
selectedSourcesValueSound l env canonicalEnv
  (all∷ member rest) sources sourceSound =
  trans
    (cong (_, sourceValues env (evaluateProgram l env)
      (selectSources rest sources))
      (sym (sourceSound member)))
    (cong (lookup ATy' canonicalEnv member ,_)
      (selectedSourcesValueSound l env canonicalEnv rest sources
        sourceSound))

operationSourcesContextSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) → (ix : Fin n) →
  (entry :
    Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  (entryMatch : lookupOpWithInputs l ix ≡ entry) →
  (sources : Sources l (proj₁ entry)) →
  sources ≡
    subst (λ context → Sources l context)
      (cong proj₁ entryMatch)
      (DataflowGraph.operationContexts (dataflowGraph l) ix) →
  {a : ATy'} → (member : a ∈ proj₁ entry) →
  lookup ATy'
    (subst Environment (cong proj₁ entryMatch)
      (OperationEvaluation.environment
        (canonicalOperationEvaluation l env ix)))
    member ≡
  sourceValue env (evaluateProgram l env)
    (sourceAt sources member)
operationSourcesContextSound l env ix entry entryMatch sources
  sourcesMatch member =
  let
    contextMatch = cong proj₁ entryMatch
    canonicalEnv =
      OperationEvaluation.environment
        (canonicalOperationEvaluation l env ix)
    graphSources =
      DataflowGraph.operationContexts (dataflowGraph l) ix
    graphMember =
      subst (λ context → _ ∈ context) (sym contextMatch) member
    sourceAgreement =
      trans
        (cong (λ selected → sourceAt selected member) sourcesMatch)
        (sourceAtSubst contextMatch graphSources member)
  in
  trans
    (lookupEnvironmentSubst contextMatch canonicalEnv member)
    (trans
      (canonicalOperationContextSound l env ix graphMember)
      (cong (sourceValue env (evaluateProgram l env))
        (sym sourceAgreement)))

operationInputEvidenceInputsSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  {l : L Γ τ n} {s : Solution l} →
  (env : Environment Γ) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (entry :
    Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  (strong : StrongOpWithInputs
    (proj₁ entry) (proj₁ (proj₂ entry))) →
  (evidence :
    OperationInputEvidence l s cl ix prefix
      prior prefixMatch earlier sameCluster entry
      strong) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (unpermuteAllIn
      (SplitAllIn.reorder
        (OperationInputEvidence.inputSplit evidence))
      (mergePlanInputs
        (SplitAllIn.routing
          (OperationInputEvidence.inputSplit evidence)))) ≡
  idxAll
    (subst Environment
      (cong proj₁ (OperationInputEvidence.entryMatch evidence))
      (OperationEvaluation.environment
        (canonicalOperationEvaluation l env ix)))
    (proj₂ (proj₂ (proj₂ entry)))
operationInputEvidenceInputsSound {l = l} {s = s}
  env cl ix prefix prefixValues
  prior prefixMatch earlier sameCluster entry strong evidence
  prefixSemantics =
  let
    canonicalEnv =
      subst Environment
        (cong proj₁ (OperationInputEvidence.entryMatch evidence))
        (OperationEvaluation.environment
          (canonicalOperationEvaluation l env ix))
    routedSound =
      inputSourceLocationsValueSound l env s cl ix prior prefix
        prefixValues prefixMatch earlier prefixSemantics
        (composeAllIn
          (OperationInputEvidence.inputEnvironment evidence)
          (StrongOpWithInputs.inputs strong))
        (selectSources
          (proj₂ (proj₂ (proj₂ entry)))
          (OperationInputEvidence.operationSources evidence))
        (OperationInputEvidence.inputSourceLocations evidence)
  in
  trans
    (cong
      (λ selected →
        idxAll
          (toEnv prefixValues ◃◃◃
            clusterEnvironmentValue l env s cl)
          selected)
      (sym
        (OperationInputEvidence.inputRoutingAgreement evidence)))
    (trans routedSound
      (selectedSourcesValueSound l env canonicalEnv
        (proj₂ (proj₂ (proj₂ entry)))
        (OperationInputEvidence.operationSources evidence)
        (operationSourcesContextSound l env ix entry
          (OperationInputEvidence.entryMatch evidence)
          (OperationInputEvidence.operationSources evidence)
          (OperationInputEvidence.operationSourcesMatch evidence))))

idxAllSelfEntryTransport :
  (entry :
    Σ ctxt λ Δ → Σ ATy λ σ → Op Δ σ × AllIn Δ (AIn σ)) →
  (match : entry ≡ entry) →
  (env : Environment (proj₁ entry)) →
  (members : AllIn (proj₁ entry) _) →
  idxAll
    (subst Environment (cong proj₁ match) env)
    members ≡
  idxAll env members
idxAllSelfEntryTransport entry refl env members = refl

operationInputEvidenceLookupInputsSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  {l : L Γ τ n} {s : Solution l} →
  (env : Environment Γ) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (evidence :
    OperationInputEvidence l s cl ix prefix
      prior prefixMatch earlier sameCluster
      (lookupOpWithInputs l ix)
      (proj₂ (proj₂ (lookupStrongOpWithInputs l ix)))) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (unpermuteAllIn
      (SplitAllIn.reorder
        (OperationInputEvidence.inputSplit evidence))
      (mergePlanInputs
        (SplitAllIn.routing
          (OperationInputEvidence.inputSplit evidence)))) ≡
  idxAll
    (OperationEvaluation.environment
      (canonicalOperationEvaluation l env ix))
    (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l ix))))
operationInputEvidenceLookupInputsSound {l = l}
  env cl ix prefix prefixValues prior prefixMatch earlier sameCluster
  evidence prefixSemantics =
  trans
    (operationInputEvidenceInputsSound env cl ix prefix prefixValues
      prior prefixMatch earlier sameCluster
      (lookupOpWithInputs l ix)
      (proj₂ (proj₂ (lookupStrongOpWithInputs l ix)))
      evidence prefixSemantics)
    (idxAllSelfEntryTransport
      (lookupOpWithInputs l ix)
      (OperationInputEvidence.entryMatch evidence)
      (OperationEvaluation.environment
        (canonicalOperationEvaluation l env ix))
      (proj₂ (proj₂ (proj₂ (lookupOpWithInputs l ix)))))

{-
deriveOperationInputEvidenceValueSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (s : Solution l) →
  (valid : Constraint l s) → (env : Environment Γ) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  idxAll
    (toEnv prefixValues ◃◃◃ clusterEnvironmentValue l env s cl)
    (OperationInputEvidence.inputEnvironment
      (deriveOperationInputEvidence l s valid cl ix prefix
        prior prefixMatch earlier sameCluster)) ≡
  idxAll
    (OperationEvaluation.environment
      (canonicalOperationEvaluation l env ix))
    (StrongOpWithInputs.inputWeakening
      (proj₂ (proj₂ (lookupStrongOpWithInputs l ix))))
deriveOperationInputEvidenceValueSound l s valid env cl ix prefix
  prefixValues prior prefixMatch earlier sameCluster prefixSemantics
  with lookupOpWithInputs l ix in lookupMatch | valid
... | _ , ret outputs , Generate size function , all[] | _ = refl
... | Δ , ((arr a ◅ ε) ≡> _) , Map function ,
  all∷ inputIndex all[]
  | _ , (fusibleOrders , _) =
  let
    contextMatch = cong proj₁ lookupMatch
    graphSources =
      DataflowGraph.operationContexts (dataflowGraph l) ix
    sources =
      subst (Sources l) contextMatch graphSources
    canonicalEnv =
      subst Environment contextMatch
        (OperationEvaluation.environment
          (canonicalOperationEvaluation l env ix))
    graphMember =
      subst (λ context → arr a ∈ context) (sym contextMatch)
        inputIndex
    inputSound =
      trans
        (lookupEnvironmentSubst contextMatch
          (OperationEvaluation.environment
            (canonicalOperationEvaluation l env ix))
          inputIndex)
        (trans
          (canonicalOperationContextSound l env ix graphMember)
          (cong (sourceValue env (evaluateProgram l env))
            (sym
              (sourceAtSubst contextMatch graphSources inputIndex))))
  in
  mapInputEvidenceValueSound
    cl ix prefix prefixValues Δ function inputIndex sources
    (mapEdgeListMatch ix Δ function inputIndex lookupMatch)
    (sourcesBeforeTransport
      contextMatch graphSources
      (DataflowGraph.operationContextSourcesBefore
        (dataflowGraph l) ix))
    fusibleOrders prior prefixMatch earlier sameCluster
    env canonicalEnv inputSound prefixSemantics
... | _ , ((arr int ◅ arr value ◅ ε) ≡> (arr value ◅ ε)) ,
  Gather , all∷ indicesIndex (all∷ valuesIndex all[])
  | _ = -- Gather input-location invariant remains to be derived.
-}

renameEOpAtSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  {l : L Γ τ n} (s : Solution l) (consumer : Fin n) →
  (env : Environment Γ) →
  {Δ : ctxt} {ty : ETy} →
  (e : EOp Δ ty) → (sources : Sources l Δ) →
  (order : InfusibleOrder s (scalarInfusibleEdges e sources consumer)) →
  (localEnv : Environment Δ) →
  (∀ {a} (member : a ∈ Δ) →
    lookup ATy' localEnv member ≡
    sourceValue env (evaluateProgram l env)
      (sourceAt sources member)) →
  ⟦ renameEOpAt s consumer e sources order ⟧ₑ
    (clusterEnvironmentValue l env s (Solution.clusterOf s consumer)) ≡
  ⟦ e ⟧ₑ localEnv
renameEOpAtSound s consumer env (prim value) sources order
  localEnv localSound = refl
renameEOpAtSound {l = l} s consumer env (idx member index)
  sources order localEnv localSound
  with sourceAt sources member in sourceMatch
renameEOpAtSound {l = l} s consumer env (idx member index)
  sources order localEnv localSound
  | externalSource external =
  let indexSound =
        renameEOpAtSound s consumer env index sources order
          localEnv localSound
      arraySound =
        trans
          (lookupAppendRight
            (outputsBeforeClusterValues l env
              (Solution.clusterOf s) (Solution.clusterOf s consumer))
            env external)
          (sym
            (subst
              (λ source →
                lookup ATy' localEnv member ≡
                sourceValue env (evaluateProgram l env) source)
              sourceMatch
              (localSound member)))
      renamedIndex =
        ⟦ renameEOpAt s consumer index sources order ⟧ₑ
          (clusterEnvironmentValue l env s
            (Solution.clusterOf s consumer))
      originalArray = lookup ATy' localEnv member
  in
  trans
    (cong (λ array → array renamedIndex) arraySound)
    (cong (λ indexValue → originalArray indexValue) indexSound)
renameEOpAtSound {l = l} s consumer env (idx member index)
  sources (clusterMember , restOrder) localEnv localSound
  | operationSource producer outputs outputMember outputsMatch =
  let priorMember =
        operationOutputBeforeCluster l (Solution.clusterOf s)
          consumer producer clusterMember
          (subst (λ outputTypes → _ ∈ outputTypes)
            outputsMatch outputMember)
      originalArray = lookup ATy' localEnv member
      renamedIndex =
        ⟦ renameEOpAt s consumer index sources restOrder ⟧ₑ
          (clusterEnvironmentValue l env s
            (Solution.clusterOf s consumer))
      arraySound =
        trans
          (lookupAppendLeft
            (outputsBeforeClusterValues l env
              (Solution.clusterOf s) (Solution.clusterOf s consumer))
            env priorMember)
          (trans
            (operationOutputBeforeClusterValue l env
              (Solution.clusterOf s) consumer producer clusterMember
              (subst (λ outputTypes → _ ∈ outputTypes)
                outputsMatch outputMember))
            (trans
              (valueAtSubst
                (operationOutputValue l env producer)
                outputsMatch outputMember)
              (sym
                (subst
                  (λ source →
                    lookup ATy' localEnv member ≡
                    sourceValue env (evaluateProgram l env) source)
                  sourceMatch
                  (localSound member)))))
  in
  trans
    (cong (λ array → array renamedIndex) arraySound)
    (cong (λ indexValue → originalArray indexValue)
      (renameEOpAtSound s consumer env index sources restOrder
        localEnv localSound))

renameOpAtSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} {l : L Γ τ n}
  (s : Solution l) → (consumer : Fin n) →
  (env : Environment Γ) →
  {Δ : ctxt} {ty : ATy} →
  (operation : Op Δ ty) → (sources : Sources l Δ) →
  (order :
    InfusibleOrder s
      (operationScalarInfusibleEdges operation sources consumer)) →
  (localEnv : Environment Δ) →
  (∀ {a} (member : a ∈ Δ) →
    lookup ATy' localEnv member ≡
    sourceValue env (evaluateProgram l env)
      (sourceAt sources member)) →
  (inputValues : fromATy'L (AIn ty)) →
  afun
    (⟦ renameOpAt {l = l} s consumer
         operation sources order ⟧ₒ
      (clusterEnvironmentValue l env s
        (Solution.clusterOf s consumer)))
    inputValues ≡
  afun (⟦ operation ⟧ₒ localEnv) inputValues
renameOpAtSound s consumer env (Map function) sources order
  localEnv localSound (xs , tt) =
  cong (λ selected → (selected ∘ xs , tt))
    (renameEOpAtSound s consumer env function sources order
      localEnv localSound)
renameOpAtSound {l = l} s consumer env
  (Generate size function) sources order localEnv localSound tt
  with splitInfusibleOrderAppend s
    (scalarInfusibleEdges size sources consumer)
    (scalarInfusibleEdges function sources consumer)
    order
... | sizeOrder , functionOrder =
  cong (_, tt)
    (renameEOpAtSound s consumer env function sources functionOrder
      localEnv localSound)
renameOpAtSound s consumer env Gather sources order
  localEnv localSound (indices , (values , tt)) = refl

derivedOperationAppliedSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (valid : Constraint l s) →
  (ix : Fin n) →
  (inputValues :
    fromATy'L
      (AIn (proj₁ (proj₂ (lookupOp l ix))))) →
  afun
    (⟦ deriveOperationEnvironment l s valid ix ⟧ₒ
      (clusterEnvironmentValue l env s (Solution.clusterOf s ix)))
    inputValues ≡
  afun
    (⟦ proj₁ (proj₂ (proj₂ (lookupOpWithInputs l ix))) ⟧ₒ
      (OperationEvaluation.environment
        (canonicalOperationEvaluation l env ix)))
    inputValues
derivedOperationAppliedSound l env s
  (_ , (_ , (scalarOrders , _))) ix inputValues =
  renameOpAtSound s ix env
    (proj₁ (proj₂ (proj₂ (lookupOpWithInputs l ix))))
    (DataflowGraph.operationContexts (dataflowGraph l) ix)
    (scalarOrders ix)
    (OperationEvaluation.environment
      (canonicalOperationEvaluation l env ix))
    (canonicalOperationContextSound l env ix)
    inputValues

weakenedOperationAppliedSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ} →
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (plan : BuildSolution l s) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (inputValues :
    fromATy'L
      (AIn (proj₁ (proj₂ (lookupOp l ix))))) →
  afun
    (⟦ weakenedOpAtCluster l s plan cl ix
         sameCluster ⟧ₒ
      (clusterEnvironmentValue l env s cl))
    inputValues ≡
  afun
    (⟦ proj₁ (proj₂ (proj₂ (lookupOpWithInputs l ix))) ⟧ₒ
      (OperationEvaluation.environment
        (canonicalOperationEvaluation l env ix)))
    inputValues
weakenedOperationAppliedSound l env s plan
  .(Solution.clusterOf s ix) ix refl inputValues =
  trans
    (cong
        (λ operation →
          afun
            (⟦ operation ⟧ₒ
              (clusterEnvironmentValue l env s
                (Solution.clusterOf s ix)))
            inputValues)
        (BuildSolution.operationEnvironmentMatch plan ix))
    (derivedOperationAppliedSound l env s
        (BuildSolution.constraint plan) ix inputValues)

operationEvidenceAppliedSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  {l : L Γ τ n} {s : Solution l} →
  (env : Environment Γ) →
  (plan : BuildSolution l s) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (prefix : ctxt) → (prefixValues : fromATy'L prefix) →
  (prior : Data.List.List (Fin n)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (evidence :
    OperationInputEvidence l s cl ix prefix
        prior prefixMatch earlier sameCluster
        (lookupOpWithInputs l ix)
        (proj₂ (proj₂ (lookupStrongOpWithInputs l ix)))) →
  PrefixSemantics l env s cl ix prior prefix prefixValues
    prefixMatch earlier →
  afun
    (⟦ weakenedOpAtCluster l s plan cl ix sameCluster ⟧ₒ
        (clusterEnvironmentValue l env s cl))
    (idxAll
        (toEnv prefixValues ◃◃◃
          clusterEnvironmentValue l env s cl)
        (unpermuteAllIn
          (SplitAllIn.reorder
            (OperationInputEvidence.inputSplit evidence))
          (mergePlanInputs
            (SplitAllIn.routing
              (OperationInputEvidence.inputSplit evidence))))) ≡
  operationOutputValue l env ix
operationEvidenceAppliedSound {l = l} {s = s}
  env plan cl ix sameCluster prefix prefixValues prior
  prefixMatch earlier evidence prefixSemantics =
  let
    inputValues =
        idxAll
          (toEnv prefixValues ◃◃◃
            clusterEnvironmentValue l env s cl)
          (unpermuteAllIn
            (SplitAllIn.reorder
              (OperationInputEvidence.inputSplit evidence))
            (mergePlanInputs
              (SplitAllIn.routing
                (OperationInputEvidence.inputSplit evidence))))
    inputSound =
        operationInputEvidenceLookupInputsSound
          env cl ix prefix prefixValues prior prefixMatch earlier
          sameCluster evidence prefixSemantics
  in
  trans
    (weakenedOperationAppliedSound l env s plan cl ix
        sameCluster inputValues)
    (trans
        (cong
          (λ values →
            afun
              (⟦ proj₁ (proj₂ (proj₂ (lookupOpWithInputs l ix))) ⟧ₒ
                (OperationEvaluation.environment
                  (canonicalOperationEvaluation l env ix)))
              values)
          inputSound)
        (sym
          (OperationEvaluation.correct
            (canonicalOperationEvaluation l env ix))))

consClusterEvidenceAppliedSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  {l : L Γ τ n} {s : Solution l} →
  (env : Environment Γ) → (plan : BuildSolution l s) →
  (cl : Fin (Solution.m s)) → (ix : Fin n) →
  (sameCluster : Solution.clusterOf s ix ≡ cl) →
  (leftType : ATy) →
  (leftCluster :
    Cluster (clusterEnvironment l s cl) leftType) →
  (leftInputs :
    AllIn (clusterEnvironment l s cl) (AIn leftType)) →
  (prior : Data.List.List (Fin n)) →
  (prefixValues : fromATy'L (AOut leftType)) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡
      AOut leftType) →
  (evidencePrefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡
      AOut leftType) →
  (earlier :
    ∀ {producer} →
    FinBefore producer ix → FinInList producer prior) →
  (evidence :
    OperationInputEvidence l s cl ix (AOut leftType)
        prior evidencePrefixMatch earlier sameCluster
        (lookupOpWithInputs l ix)
        (proj₂ (proj₂ (lookupStrongOpWithInputs l ix)))) →
  PrefixSemantics l env s cl ix prior (AOut leftType) prefixValues
    evidencePrefixMatch earlier →
  afun
    (⟦ leftCluster ⟧ₓ
        (clusterEnvironmentValue l env s cl))
    (idxAll
        (clusterEnvironmentValue l env s cl)
        leftInputs) ≡ prefixValues →
  afun
    (⟦ consCluster leftCluster
           (weakenedOpAtCluster l s plan cl ix sameCluster)
           (OperationInputEvidence.inputSplit evidence) ⟧ₓ
        (clusterEnvironmentValue l env s cl))
    (idxAll
        (clusterEnvironmentValue l env s cl)
        (appendAllIn leftInputs
          (mergePlanEnvironmentInputs
            (SplitAllIn.routing
              (OperationInputEvidence.inputSplit evidence))))) ≡
  appendValues prefixValues (operationOutputValue l env ix)
consClusterEvidenceAppliedSound {l = l} {s = s}
  env plan cl ix sameCluster
  leftType leftCluster leftInputs prior prefixValues
  prefixMatch evidencePrefixMatch earlier evidence prefixSemantics
  leftSound =
  let
    gammaValues = clusterEnvironmentValue l env s cl
    split = OperationInputEvidence.inputSplit evidence
    routing = SplitAllIn.routing split
    permutation = SplitAllIn.reorder split
    operation =
        weakenedOpAtCluster l s plan cl ix sameCluster
    leftInputsValues = idxAll gammaValues leftInputs
    environmentInputsValues =
        idxAll gammaValues (mergePlanEnvironmentInputs routing)
    leftOutput =
        afun (⟦ leftCluster ⟧ₓ gammaValues) leftInputsValues
    rightInputs =
        idxAll (toEnv prefixValues ◃◃◃ gammaValues)
          (unpermuteAllIn permutation (mergePlanInputs routing))
    rightInputMatch =
        trans
          (cong
            (λ output →
              permute' permutation
                (⟦ mergePlanToFusion
                    {rightOutputs =
                      AOut (proj₁ (proj₂ (lookupOp l ix)))}
                    routing ⟧ri
                  environmentInputsValues output))
            leftSound)
          (trans
            (cong (permute' permutation)
              (mergePlanRoute routing gammaValues prefixValues))
            (sym
              (idxAllUnpermute
                (toEnv prefixValues ◃◃◃ gammaValues)
                permutation
                (mergePlanInputs routing))))
    rightSound =
        operationEvidenceAppliedSound env plan cl ix sameCluster
          (AOut leftType) prefixValues prior evidencePrefixMatch earlier
          evidence prefixSemantics
  in
  trans
    (cong
        (afun
          (⟦ consCluster leftCluster operation split ⟧ₓ gammaValues))
        (idxAllAppend gammaValues leftInputs
          (mergePlanEnvironmentInputs routing)))
    (trans
        (consClusterStepSound leftCluster operation split gammaValues
          leftInputsValues environmentInputsValues)
        (trans
          (cong
            (λ output →
              appendValues output
                (afun (⟦ operation ⟧ₒ gammaValues)
                  (permute' permutation
                    (⟦ mergePlanToFusion
                        {rightOutputs =
                          AOut (proj₁ (proj₂ (lookupOp l ix)))}
                        routing ⟧ri
                      environmentInputsValues output))))
            leftSound)
          (cong (appendValues prefixValues)
            (trans
              (cong (afun (⟦ operation ⟧ₒ gammaValues))
                rightInputMatch)
              rightSound))))

buildClusterScanSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (plan : BuildSolution l s) →
  (cl : Fin (Solution.m s)) →
  (indices : Data.List.List (Fin n)) →
  (prior : Data.List.List (Fin n)) →
  (prefix final : ctxt) →
  (evidence : ClusterEvidence l s cl prior indices prefix final) →
  (prefixMatch :
    clusterOutputFold l (Solution.clusterOf s) cl prior ε ≡ prefix) →
  (finalMatch :
    clusterOutputFold l (Solution.clusterOf s) cl indices prefix ≡ final) →
  (built : BuiltCluster (clusterEnvironment l s cl) prefix) →
  ⟦ builtClusterToK built ⟧ₖ
    (clusterEnvironmentValue l env s cl) ≡
  clusterPrefixValues l env s cl prior prefix prefixMatch →
  ⟦ builtClusterToK
      (buildClusterScan l s plan cl evidence built) ⟧ₖ
    (clusterEnvironmentValue l env s cl) ≡
  subst fromATy'L finalMatch
    (clusterOutputValues l env (Solution.clusterOf s) cl indices
      (clusterPrefixValues l env s cl prior prefix prefixMatch))
buildClusterScanSound
  l env s plan cl Data.List.[] prior prefix final
  clusterDone prefixMatch finalMatch built builtSound =
  trans builtSound
    (sym (substSelf fromATy'L finalMatch
      (clusterPrefixValues l env s cl prior prefix prefixMatch)))
buildClusterScanSound
  l env s plan cl (ix Data.List.∷ remaining) currentPrior prefix final
  (clusterSkip {ix = ix} different rest)
  prefixMatch finalMatch built builtSound
  with Solution.clusterOf s ix Data.Fin.≟ cl
... | yes same = ⊥-elim (different same)
... | no _ =
  let
    nextPrefixMatch =
      trans
        (clusterOutputFoldAppend l (Solution.clusterOf s) cl
          currentPrior Data.List.[ ix ] ε)
        (trans
          (cong
              (clusterOutputFold l (Solution.clusterOf s) cl
                Data.List.[ ix ])
              prefixMatch)
          (clusterOutputFoldSingletonSkip l (Solution.clusterOf s)
              cl ix prefix different))
    prefixSound =
      clusterPrefixSkipValues l env s cl currentPrior prefix
        prefixMatch ix different
    recursive =
      buildClusterScanSound l env s plan cl
        remaining
        (currentPrior Data.List.++ Data.List.[ ix ])
        prefix final
        rest
        nextPrefixMatch finalMatch built
        (trans builtSound prefixSound)
  in
  trans recursive
    (cong (subst fromATy'L finalMatch)
      (cong
        (clusterOutputValues l env (Solution.clusterOf s) cl
          remaining)
        (sym prefixSound)))
buildClusterScanSound
  l env s plan cl (ix Data.List.∷ remaining) currentPrior prefix final
  (clusterAdd {ix = ix}
    {prefixMatch = evidencePrefixMatch}
    {earlier = earlier} sameCluster evidence rest)
  prefixMatch finalMatch noCluster builtSound
  with Solution.clusterOf s ix Data.Fin.≟ cl
... | no different = ⊥-elim (different sameCluster)
... | yes refl =
  let
    currentValues =
      clusterPrefixValues l env s cl currentPrior prefix prefixMatch
    evidenceValues =
      clusterPrefixValues l env s cl currentPrior prefix
        evidencePrefixMatch
    evidenceSemantics =
      subst
        (λ values →
          PrefixSemantics l env s cl ix currentPrior prefix values
            evidencePrefixMatch earlier)
        (clusterPrefixValuesIrrelevant l env s cl currentPrior prefix
          evidencePrefixMatch prefixMatch)
        (clusterPrefixSemantics l env s cl ix currentPrior prefix
          evidencePrefixMatch earlier)
    operationSound =
      operationEvidenceAppliedSound env plan cl ix sameCluster
        prefix currentValues currentPrior evidencePrefixMatch earlier
        evidence evidenceSemantics
    nextPrefixMatch =
      trans
        (clusterOutputFoldAppend l (Solution.clusterOf s) cl
          currentPrior Data.List.[ ix ] ε)
        (trans
          (cong
            (clusterOutputFold l (Solution.clusterOf s) cl
              Data.List.[ ix ])
            prefixMatch)
          (clusterOutputFoldSingletonAdd l (Solution.clusterOf s)
            cl ix prefix sameCluster))
    prefixSound =
      clusterPrefixAddValues l env s cl currentPrior prefix
        prefixMatch ix sameCluster
    split = OperationInputEvidence.inputSplit evidence
    newBuilt =
      hasCluster
        (sop (weakenedOpAtCluster l s plan cl ix sameCluster))
        (unpermuteAllIn
          (SplitAllIn.reorder split)
          (mergePlanInputs (SplitAllIn.routing split)))
    newBuiltSound =
      trans operationSound prefixSound
    recursive =
      buildClusterScanSound l env s plan cl
        remaining
        (currentPrior Data.List.++ Data.List.[ ix ])
        (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
        final
        rest nextPrefixMatch finalMatch newBuilt newBuiltSound
  in
  trans recursive
    (cong (subst fromATy'L finalMatch)
      (cong
        (clusterOutputValues l env (Solution.clusterOf s) cl
          remaining)
        (sym prefixSound)))

buildClusterScanSound
  l env s plan cl (ix Data.List.∷ remaining)
  currentPrior prefix final
  (clusterAdd {ix = ix}
    {prefixMatch = evidencePrefixMatch}
    {earlier = earlier} sameCluster evidence rest)
  prefixMatch finalMatch
    (hasCluster {τ = leftType} built inputs) builtSound
  with Solution.clusterOf s ix Data.Fin.≟ cl
... | no different = ⊥-elim (different sameCluster)
... | yes refl =
  let
    currentValues =
      clusterPrefixValues l env s cl currentPrior prefix prefixMatch
    evidenceSemantics =
      subst
        (λ values →
          PrefixSemantics l env s cl ix currentPrior prefix values
            evidencePrefixMatch earlier)
        (clusterPrefixValuesIrrelevant l env s cl currentPrior prefix
          evidencePrefixMatch prefixMatch)
        (clusterPrefixSemantics l env s cl ix currentPrior prefix
          evidencePrefixMatch earlier)
    split = OperationInputEvidence.inputSplit evidence
    nextPrefixMatch =
      trans
        (clusterOutputFoldAppend l (Solution.clusterOf s) cl
          currentPrior Data.List.[ ix ] ε)
        (trans
          (cong
            (clusterOutputFold l (Solution.clusterOf s) cl
              Data.List.[ ix ])
            prefixMatch)
          (clusterOutputFoldSingletonAdd l (Solution.clusterOf s)
            cl ix prefix sameCluster))
    prefixSound =
      clusterPrefixAddValues l env s cl currentPrior prefix
        prefixMatch ix sameCluster
    operationSound =
      consClusterEvidenceAppliedSound
        env plan cl ix sameCluster leftType built inputs
        currentPrior currentValues prefixMatch evidencePrefixMatch earlier
        evidence evidenceSemantics builtSound
    newBuilt =
      hasCluster
        (consCluster built
          (weakenedOpAtCluster l s plan cl ix sameCluster)
          split)
        (appendAllIn inputs
          (mergePlanEnvironmentInputs (SplitAllIn.routing split)))
    newBuiltSound =
      trans operationSound prefixSound
    recursive =
      buildClusterScanSound l env s plan cl
        remaining
        (currentPrior Data.List.++ Data.List.[ ix ])
        (prefix ◃◃ AOut (proj₁ (proj₂ (lookupOp l ix))))
        final
        rest nextPrefixMatch finalMatch newBuilt newBuiltSound
  in
  trans recursive
    (cong (subst fromATy'L finalMatch)
      (cong
        (clusterOutputValues l env (Solution.clusterOf s) cl
          remaining)
        (sym prefixSound)))

buildClusterValuesSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (plan : BuildSolution l s) →
  (cl : Fin (Solution.m s)) →
  ⟦ builtClusterToK
      (buildClusterScan l s plan cl
        (BuildSolution.clusterEvidence plan cl)
        noCluster) ⟧ₖ
    (clusterEnvironmentValue l env s cl) ≡
  outputsForClusterValues l env (Solution.clusterOf s) cl
buildClusterValuesSound l env s plan cl =
  buildClusterScanSound l env s plan cl
    (allFin _) Data.List.[] ε
    (outputsForCluster l (Solution.clusterOf s) cl)
    (BuildSolution.clusterEvidence plan cl)
    refl refl noCluster refl

buildResultSelectionSound :
  {Γ : ctxt} {τ : List ATy'} {n : ℕ}
  (l : L Γ τ n) → (env : Environment Γ) →
  (s : Solution l) → (plan : BuildSolution l s) →
  idxAll
    (toEnv (allClusterValues l env (Solution.clusterOf s)) ◃◃◃ env)
    (BuildSolution.resultSelection plan) ≡
  ⟦ l ⟧ₗ env
buildResultSelectionSound l env s plan =
  trans
    (cong
      (idxAll
        (toEnv (allClusterValues l env (Solution.clusterOf s)) ◃◃◃ env))
      (BuildSolution.resultSelectionMatch plan))
    (trans
      (cong
        (idxAll
          (toEnv (allClusterValues l env (Solution.clusterOf s)) ◃◃◃ env))
        (deriveResultSelectionDefinition l s
          (BuildSolution.constraint plan)))
      (trans
        (sourcesInBuildContextValue l env s
          (DataflowGraph.resultSources (dataflowGraph l)))
        (programResultSound l env)))

-- the point of this whole project
-- plan: induction with outputs outermost
soundFromBuildSolution :
  {τ : List ATy'} {n : ℕ} →
  (p : L [] τ n) → (s : Solution p) →
  (corr : Constraint p s) → (plan : BuildSolution p s) →
  ⟦ p ⟧ₗ ≡
  ⟦ buildScheduled p s plan
      (BuildSolution.schedule plan)
      (BuildSolution.resultSelection plan) ⟧ₖ
soundFromBuildSolution p s corr plan = {!!}

sound :
  {τ : List ATy'} {n : ℕ} →
  (p : L [] τ n) → (s : Solution p) →
  (corr : Constraint p s) →
  ⟦ p ⟧ₗ ≡ ⟦ optimize p s corr ⟧ₖ
sound p s corr =
  soundFromBuildSolution p s corr (deriveBuildSolution p s corr)

-- Remaining soundness plan, in top-down dependency order:
--   1. evaluate both closed programs and reduce sound to a result-value proof.
--   2. prove buildScheduled from its ClusterSchedule, carrying the evaluated
--      outputs of every already-built cluster.
--   3. prove buildClusterScan by extending that cluster's output tuple one
--      operation at a time; use the MergePlan/Fusion lemmas for routing.
--   4. the remaining leaf invariant is the one to add to
--      OperationInputEvidence: the selected prefix/environment route must
--      carry the same ValueSource as the original strong operation input.
--      Derive that invariant in Optimize.agda, then discharge the leaf without
--      changing Solution or putting extra obligations on the solver oracle.
