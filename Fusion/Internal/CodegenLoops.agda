module Fusion.Internal.CodegenLoops where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Bool using (true; false)
open import Data.Product using (Σ; _×_; proj₁; proj₂; _,_)
open import Data.Star.List using (List)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)

open import Fusion.Language
open import Fusion.Correctness using (loops; clusterNodes)
import Fusion.Internal.CodeGeneration as CG

-- a list of outputs contains at least one array
NonEmpty : List ATy' → Set
NonEmpty ε = ⊥
NonEmpty (_ ◅ _) = ⊤

fuse-to-nonempty : {li lo ri ro ti to : List ATy'} → Fusion li lo ri ro ti to → NonEmpty ro → NonEmpty to
fuse-to-nonempty Base ne = ⊥-elim ne
fuse-to-nonempty (Vertical _ f) ne = fuse-to-nonempty f ne
fuse-to-nonempty (Diagonal _ _) _ = tt
fuse-to-nonempty (Horizontal f) ne = fuse-to-nonempty f ne
fuse-to-nonempty (leftIn f) ne = fuse-to-nonempty f ne
fuse-to-nonempty (rightIn f) ne = fuse-to-nonempty f ne
fuse-to-nonempty (leftOut _) _ = tt
fuse-to-nonempty (rightOut _) _ = tt

op-nonempty : {Γ : ctxt} {τ : ATy} → Op Γ τ → NonEmpty (AOut τ)
op-nonempty (Map _) = tt
op-nonempty (Generate _ _) = tt
op-nonempty Gather = tt

cluster-nonempty : {Γ : ctxt} {τ : ATy} → Cluster Γ τ → NonEmpty (AOut τ)
cluster-nonempty (sop o) = op-nonempty o
cluster-nonempty (fuse _ x _ r) = fuse-to-nonempty x (cluster-nonempty r)

-- one loop over the outputs of a cluster, whose output list is nonempty
loopOver-loops : {Γ Δ : ctxt} {τs : List ATy'} (outs : AllIn Δ τs) (s : CG.SymL τs Γ ∅) (w : CG.Wk Γ Δ)
  (body : I Δ Δ (∅ ▸ int)) → NonEmpty τs → loops (CG.loopOver outs s w body) ≡ 1 + loops body
loopOver-loops all[] _ _ _ ne = ⊥-elim ne
loopOver-loops (all∷ {x = arr _} _ _) _ _ _ _ = refl

writeAll-loops : {Γ Δ : ctxt} {Σ' : Scope} {τs : List ATy'} (ps : AllIn Δ τs) (j : Local Σ' int)
  (ss : CG.SymL τs Γ Σ') (w : CG.Wk Γ Δ) → loops (CG.writeAll ps j ss w) ≡ 0
writeAll-loops all[] _ _ _ = refl
writeAll-loops (all∷ {x = arr _} _ ps) j (_ , ss) w = writeAll-loops ps j ss w

allocAll-loops : {Γ Δ : ctxt} (τs : List ATy') (w : CG.Wk Γ Δ) (ss : CG.SymL τs Γ ∅) →
  loops (proj₁ (proj₂ (CG.allocAll τs w ss))) ≡ 0
allocAll-loops ε _ _ = refl
allocAll-loops (arr _ ◅ xs) w (_ , ss) = allocAll-loops xs _ ss

withIdx-loops : {Δ : ctxt} {Σ' : Scope} (e : IExp Δ Σ' int)
  {k : {Σ'' : Scope} → CG.Ren Σ' Σ'' → Local Σ'' int → I Δ Δ Σ''} →
  ({Σ'' : Scope} (ρ : CG.Ren Σ' Σ'') (l : Local Σ'' int) → loops (k ρ l) ≡ 0) →
  loops (CG.withIdx e k) ≡ 0
withIdx-loops (ivar l) hk = hk CG.idRen l
withIdx-loops (iprim _) hk = hk CG.thereRen here
withIdx-loops (read _ _) hk = hk CG.thereRen here
withIdx-loops (len _) hk = hk CG.thereRen here
withIdx-loops (iapp _ _) hk = hk CG.thereRen here

gatherReadOn-loops : {Γ Δ : ctxt} {Σ' : Scope} {a : ETy} (w : CG.Wk Γ Δ) (ix : CG.Inl Γ a) (m : CG.Memo Σ' a)
  (l : Local Σ' int) (mb : Maybe (Local Σ' a))
  {k : {Σ'' : Scope} → CG.Ren Σ' Σ'' → Local Σ'' a → CG.Memo Σ'' a → I Δ Δ Σ''} →
  ({Σ'' : Scope} (ρ : CG.Ren Σ' Σ'') (v : Local Σ'' a) (m' : CG.Memo Σ'' a) → loops (k ρ v m') ≡ 0) →
  loops (CG.gatherReadOn w ix m l mb k) ≡ 0
gatherReadOn-loops w ix m l (just v) hk = hk CG.idRen v m
gatherReadOn-loops w ix m l nothing hk = hk CG.thereRen here (CG.known (there l) here (CG.renMemo CG.thereRen m))

gatherRead-loops : {Γ Δ : ctxt} {Σ' : Scope} {a : ETy} (w : CG.Wk Γ Δ) (ix : CG.Inl Γ a) (m : CG.Memo Σ' a)
  (l : Local Σ' int)
  {k : {Σ'' : Scope} → CG.Ren Σ' Σ'' → Local Σ'' a → CG.Memo Σ'' a → I Δ Δ Σ''} →
  ({Σ'' : Scope} (ρ : CG.Ren Σ' Σ'') (v : Local Σ'' a) (m' : CG.Memo Σ'' a) → loops (k ρ v m') ≡ 0) →
  loops (CG.gatherRead w ix m l k) ≡ 0
gatherRead-loops w ix m l hk = gatherReadOn-loops w ix m l (CG.lookupMemo l m) hk

genOp-loops : {Γ Δ : ctxt} {Σ' : Scope} {τ : ATy} (w : CG.Wk Γ Δ) (j : Local Σ' int) (o : Op Γ τ)
  (ins : CG.SymL (AIn τ) Γ Σ') (dm : CG.Dm (AOut τ))
  {k : CG.Kont Γ Δ Σ' τ} →
  ({Σ'' : Scope} (ρ : CG.Ren Σ' Σ'') (j' : Local Σ'' int) (i : CG.SymL (AIn τ) Γ Σ'')
     (os : CG.SymL (AOut τ) Γ Σ'') → loops (k ρ j' i os) ≡ 0) →
  loops (CG.genOp w j o ins dm k) ≡ 0
genOp-loops w j (Map _) (_ , tt) (true , tt) hk = hk _ _ _ _
genOp-loops w j (Map _) ins (false , tt) hk = hk _ _ _ _
genOp-loops w j (Generate _ _) tt (true , tt) hk = hk _ _ _ _
genOp-loops w j (Generate _ _) tt (false , tt) hk = hk _ _ _ _
genOp-loops w j Gather ((_ , ei , _ , _) , ((_ , _ , ix , ms) , tt)) (true , tt) hk =
  withIdx-loops (ei CG.idRen w j) (λ ρ l → gatherRead-loops w ix (CG.renMemo ρ ms) l (λ ρ2 v m' → hk _ _ _ _))
genOp-loops w j Gather ins (false , tt) hk = hk _ _ _ _

-- the continuation is applied once, at the innermost point, so loops only come from its body
bindIn-loops : {Γ Δ : ctxt} {Σ' : Scope} {τs : List ATy'} (w : CG.Wk Γ Δ) (j : Local Σ' int) (ds : CG.Dm τs)
  (ss : CG.SymL τs Γ Σ')
  {k : {Σ'' : Scope} → CG.Ren Σ' Σ'' → Local Σ'' int → CG.SymL τs Γ Σ'' → I Δ Δ Σ''} →
  ({Σ'' : Scope} (ρ : CG.Ren Σ' Σ'') (j' : Local Σ'' int) (ss' : CG.SymL τs Γ Σ'') → loops (k ρ j' ss') ≡ 0) →
  loops (CG.bindIn w j ds ss k) ≡ 0
bindIn-loops {τs = ε} w j tt tt hk = hk CG.idRen j tt
bindIn-loops {τs = arr _ ◅ _} w j (true , ds) ((_ , _ , _ , _) , ss) hk =
  bindIn-loops w (there j) ds _ (λ ρ j' ss' → hk _ _ _)
bindIn-loops {τs = arr _ ◅ _} w j (false , ds) (_ , ss) hk =
  bindIn-loops w j ds ss (λ ρ j' ss' → hk _ _ _)


genCl-loops : {Γ Δ : ctxt} {Σ' : Scope} {τ : ATy} (w : CG.Wk Γ Δ) (j : Local Σ' int) (c : Cluster Γ τ)
  (ins : CG.SymL (AIn τ) Γ Σ') (dm : CG.Dm (AOut τ))
  {k : CG.Kont Γ Δ Σ' τ} →
  ({Σ'' : Scope} (ρ : CG.Ren Σ' Σ'') (j' : Local Σ'' int) (i : CG.SymL (AIn τ) Γ Σ'')
     (os : CG.SymL (AOut τ) Γ Σ'') → loops (k ρ j' i os) ≡ 0) →
  loops (CG.genCl w j c ins dm k) ≡ 0
genCl-loops w j (sop o) ins dm hk = genOp-loops w j o ins dm hk
genCl-loops {τ = τ} w j (fuse p x l r) ti dm hk =
  bindIn-loops {τs = AIn τ} _ _ _ _ (λ ρ0 j0 ti' →
    genCl-loops _ _ l _ _ (λ ρ1 j1 li' lo →
      genCl-loops _ _ r _ _ (λ ρ2 j2 ri' ro → hk _ _ _ _)))

-- the cluster's statement: one allocation prefix, then a single loop around the body
cg-loops : {Γ Δ : ctxt} {τ : List ATy'} (ρ : CG.Wk Γ Δ) (k : K Γ τ) →
  loops (proj₁ (proj₂ (CG.cg ρ k))) ≡ clusterNodes k
cg-loops ρ (var _) = refl
cg-loops ρ unit = refl
cg-loops ρ (select _) = refl
cg-loops ρ (cluster {τ = τ} c ixs) =
  trans (cong₂ _+_ (allocAll-loops (AOut τ) ρ sc)
    (trans (loopOver-loops outs sc (λ p → ψ (ρ p)) body (cluster-nonempty c))
      (cong (1 +_) (genCl-loops (λ p → ψ (ρ p)) here c (CG.symAllIn ixs) (CG.allDm (AOut τ))
        (λ _ _ _ _ → writeAll-loops outs _ _ _)))))
    refl
  where
    sc = CG.symCluster c (CG.symAllIn ixs)
    outs = proj₁ (proj₂ (proj₂ (CG.allocAll (AOut τ) ρ sc)))
    ψ = proj₂ (proj₂ (proj₂ (CG.allocAll (AOut τ) ρ sc)))
    body = CG.genCl (λ p → ψ (ρ p)) here c (CG.symAllIn ixs) (CG.allDm (AOut τ))
      (λ _ j' _ os → CG.writeAll outs j' os (λ p → ψ (ρ p)))
cg-loops ρ (alet bnd scp) =
  cong₂ _+_ (cg-loops ρ bnd)
    (cg-loops (CG.splitWk (proj₁ (proj₂ (proj₂ (CG.cg ρ bnd))))
      (λ p → proj₂ (proj₂ (proj₂ (CG.cg ρ bnd))) (ρ p))) scp)

codegen-loop-per-cluster : {Γ : ctxt} {τ : List ATy'} (k : K Γ τ) → loops (proj₁ (proj₂ (CG.codegen k))) ≡ clusterNodes k
codegen-loop-per-cluster k = cg-loops (λ p → p) k
