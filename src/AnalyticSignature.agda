{-# OPTIONS --without-K --safe #-}

-- Analytic signatures: a signature (Σ , ar) together with, for each
-- operation symbol σ, a subgroup G σ of the symmetric group on the
-- set Fin (ar σ) of argument positions of σ.
--
-- Permutations are those of Data.Fin.Permutation, which are equal iff
-- they agree pointwise (_≈_).  A subgroup is given as a predicate on
-- permutations that respects this equality and is closed under the
-- identity, composition and inverses.
module AnalyticSignature where

open import Level using (Level; suc)
open import Data.Nat using (ℕ)
open import Data.Fin.Permutation using (Permutation′; _≈_; id; flip; _∘ₚ_)
open import Relation.Unary using (Pred; _∈_)

open import Signature using (Signature)

-- G is a subgroup of the symmetric group on Fin n
record IsSubgroup {ℓ : Level} {n : ℕ} (G : Pred (Permutation′ n) ℓ) : Set ℓ where
  field
    resp     : ∀ {π ρ} → π ≈ ρ → π ∈ G → ρ ∈ G
    id∈      : id ∈ G
    ∘-closed : ∀ {π ρ} → π ∈ G → ρ ∈ G → (π ∘ₚ ρ) ∈ G
    ⁻¹-closed : ∀ {π} → π ∈ G → flip π ∈ G

record AnalyticSignature (ℓ : Level) : Set (suc ℓ) where
  field
    signature : Signature ℓ

  open Signature.Signature signature public

  field
    -- the group of symmetries of each operation symbol
    G          : (σ : Σ) → Pred (Permutation′ (ar σ)) ℓ
    isSubgroup : (σ : Σ) → IsSubgroup (G σ)

  module isSubgroup (σ : Σ) = IsSubgroup (isSubgroup σ)
