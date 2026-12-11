{-# OPTIONS --without-K --safe #-}

-- For every polynomial functor F_Σ, the functor
--
--   H = F_Σ ∘ (-)⊥ : Setoids → Setoids,  H X = ∐_{σ ∈ Σ} (X ⊥)^(ar σ)
--
-- is order-enriched (cf. H_⊥ in Remark rem:old-def-of-tree of the
-- paper).  Each H Y is ordered by lifting the flat order on Y ⊥ (in
-- which ⊥ lies below everything) to terms: (σ , xs) ⊑ (σ′ , ys) iff
-- σ = σ′ and xs i ⊑ ys i for all i, i.e. ys arises from xs by
-- replacing some occurrences of ⊥.  The hom-sets Setoids [ X , H Y ]
-- are ordered pointwise.
open import Level using (Level; _⊔_)
open import Signature using (Signature)

module Functor.OrderedPolynomial
  {s : Level} (Sig : Signature s)
  where

open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsPartialOrder)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor; Endofunctor; _∘F_)
open import Categories.Category.Instance.Setoids using (Setoids)

open import Functor.Polynomial Sig using (F; Lift; Lift-map; Lift-isPartialOrder)
open import Functor.Maybe using (+⊥; map⊥; _⊑⊥_; ⊑⊥-isPartialOrder; map⊥-mono)
import OrderEnrichedFunctor.Pointwise

module _ {c ℓ : Level} where

  private
    𝒮 : Category _ _ _
    𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)
    module 𝒮 = Category 𝒮

  -- the functor
  H : Endofunctor 𝒮
  H = F {c} {ℓ} ∘F +⊥

  private
    module H = Functor H

  ----------------------------------------------------------------------
  -- The order on H Y

  module _ (Y : Setoid (s ⊔ c) (s ⊔ ℓ)) where

    infix 4 _⊑H_
    _⊑H_ : Rel (Setoid.Carrier (H.₀ Y)) (s ⊔ ℓ)
    _⊑H_ = Lift (_⊑⊥_ Y)

    ⊑H-isPartialOrder : IsPartialOrder (Setoid._≈_ (H.₀ Y)) _⊑H_
    ⊑H-isPartialOrder = Lift-isPartialOrder (⊑⊥-isPartialOrder Y)

  -- H k is monotone
  H₁-mono : ∀ {Y Y′ : Setoid (s ⊔ c) (s ⊔ ℓ)} (k : Func Y Y′) {t u} →
            _⊑H_ Y t u → _⊑H_ Y′ (H.₁ k ⟨$⟩ t) (H.₁ k ⟨$⟩ u)
  H₁-mono {Y} {Y′} k =
    Lift-map {R = _⊑⊥_ Y} {R′ = _⊑⊥_ Y′} {f = map⊥ k ⟨$⟩_} {g = map⊥ k ⟨$⟩_}
      (λ {x} {y} → map⊥-mono k {x} {y})

  ----------------------------------------------------------------------
  -- H is order-enriched, with the pointwise order on the hom-sets
  -- Setoids [ X , H Y ]

  open OrderEnrichedFunctor.Pointwise H _⊑H_ ⊑H-isPartialOrder H₁-mono public
    using (Hom-poset; Hom-⊑; ordered)
