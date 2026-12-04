{-# OPTIONS --allow-unsolved-metas #-}
module Fusion.CodeGeneration where

open import Agda.Builtin.Sigma using (Σ)
open import Data.Product using (_×_)
open import Data.Star.List using (List)

open import Fusion.Language

-- translates fused K programs to imperative I statements; the result is the
-- final context, a statement running from Γ to it, and the entries holding τ
codegen : {Γ : ctxt} {τ : List ATy'} →
  K Γ τ →
  Σ ctxt λ Δ → I Γ Δ 0 × AllIn Δ τ
codegen k = {!!}
