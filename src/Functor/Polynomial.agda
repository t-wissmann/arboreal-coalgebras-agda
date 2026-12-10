{-# OPTIONS --without-K --safe #-}

-- Polynomial functors on setoids.
--
-- For a signature, i.e. a set Σ of operation symbols with an arity map
-- ar : Σ → ℕ, the polynomial functor F_Σ sends a setoid X to the setoid
--
--   F_Σ X = ∐_{σ ∈ Σ} X^(ar σ)
--
-- whose elements are pairs (σ , xs) of a symbol σ and an ar σ-tuple
-- xs : Fin (ar σ) → X, and two such pairs are equal iff they have the
-- same symbol and pointwise equal arguments.  On morphisms,
-- F_Σ f (σ , xs) = (σ , f ∘ xs).
--
-- Levels: equality of symbols lives in Set s, so for Σ : Set s the
-- functor is an endofunctor on Setoids (s ⊔ c) (s ⊔ ℓ).  For a small
-- signature (Σ : Set) this is Setoids c ℓ for arbitrary c and ℓ.
open import Level using (Level; _⊔_)
open import Data.Nat using (ℕ)

module Functor.Polynomial
  {s : Level} (Σ : Set s) (ar : Σ → ℕ)
  where

open import Data.Fin using (Fin)
open import Data.Product using (Σ-syntax; _,_)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Categories.Functor using (Endofunctor)
open import Categories.Category.Instance.Setoids using (Setoids)

-- c and ℓ are not determined by s ⊔ c and s ⊔ ℓ, so everything is
-- defined for fixed (implicit) c and ℓ
module _ {c ℓ : Level} where

  ------------------------------------------------------------------------
  -- The action on objects

  module _ (X : Setoid (s ⊔ c) (s ⊔ ℓ)) where
    private
      module X = Setoid X

    -- elements of F_Σ X: a symbol with a tuple of arguments
    Term : Set (s ⊔ c)
    Term = Σ[ σ ∈ Σ ] (Fin (ar σ) → X.Carrier)

    -- pointwise equality of argument tuples, over an equality of symbols
    Pointwise : ∀ {σ σ′} → σ ≡ σ′ → (Fin (ar σ) → X.Carrier) → (Fin (ar σ′) → X.Carrier) → Set (s ⊔ ℓ)
    Pointwise refl xs ys = ∀ i → xs i X.≈ ys i

    infix 4 _≈ₜ_
    _≈ₜ_ : Term → Term → Set (s ⊔ ℓ)
    (σ , xs) ≈ₜ (σ′ , ys) = Σ[ p ∈ σ ≡ σ′ ] Pointwise p xs ys

    ≈ₜ-refl : ∀ {t} → t ≈ₜ t
    ≈ₜ-refl = refl , λ _ → X.refl

    ≈ₜ-sym : ∀ {t u} → t ≈ₜ u → u ≈ₜ t
    ≈ₜ-sym (refl , xs≈ys) = refl , λ i → X.sym (xs≈ys i)

    ≈ₜ-trans : ∀ {t u v} → t ≈ₜ u → u ≈ₜ v → t ≈ₜ v
    ≈ₜ-trans (refl , xs≈ys) (refl , ys≈zs) = refl , λ i → X.trans (xs≈ys i) (ys≈zs i)

    F₀ : Setoid (s ⊔ c) (s ⊔ ℓ)
    F₀ = record
      { Carrier       = Term
      ; _≈_           = _≈ₜ_
      ; isEquivalence = record
        { refl  = ≈ₜ-refl
        ; sym   = ≈ₜ-sym
        ; trans = ≈ₜ-trans
        }
      }

  ------------------------------------------------------------------------
  -- The action on morphisms

  F₁ : {X Y : Setoid (s ⊔ c) (s ⊔ ℓ)} → Func X Y → Func (F₀ X) (F₀ Y)
  F₁ {Y = Y} f = record
    { to   = λ (σ , xs) → σ , λ i → f ⟨$⟩ xs i
    ; cong = λ { (refl , xs≈ys) → refl , λ i → Func.cong f (xs≈ys i) }
    }

  ------------------------------------------------------------------------
  -- The polynomial functor

  F : Endofunctor (Setoids (s ⊔ c) (s ⊔ ℓ))
  F = record
    { F₀           = F₀
    ; F₁           = F₁
    ; identity     = λ {X} → ≈ₜ-refl X
    ; homomorphism = λ {X} {Y} {Z} → ≈ₜ-refl Z
    ; F-resp-≈     = λ f≈g → refl , λ _ → f≈g
    }
