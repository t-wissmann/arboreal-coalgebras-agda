{-# OPTIONS --without-K --safe #-}

-- Signatures: a set Σ of operation symbols with an arity for each.
module Signature where

open import Level using (Level; suc)
open import Data.Nat using (ℕ)

record Signature (ℓ : Level) : Set (suc ℓ) where
  field
    Σ  : Set ℓ
    ar : Σ → ℕ
