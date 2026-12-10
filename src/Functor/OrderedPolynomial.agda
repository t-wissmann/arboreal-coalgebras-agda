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

open import Data.Product using (_,_; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
import Function.Construct.Setoid as FunSetoid
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (Setoid; Poset)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Relation.Binary.PropositionalEquality using (refl)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor; Endofunctor; _∘F_)
open import Categories.Functor.Bifunctor using (Bifunctor)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Category.Instance.Posets using (Posets)

open import Functor.Polynomial Sig using (F; Lift; Lift-map; Lift-isPartialOrder)
open import Functor.Maybe using (+⊥; map⊥; _⊑⊥_; ⊑⊥-isPartialOrder; map⊥-mono)
open import OrderEnrichedFunctor using (OrderEnrichedFunctor)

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
  -- The pointwise order on the hom-sets Setoids [ X , H Y ]

  -- The setoid part is built literally as Function.Construct.Setoid
  -- does it, which is what Setoids uses for its hom-setoids, so that
  -- the underlying setoid is Setoids [ X , H Y ] on the nose.
  Hom-poset : (X Y : Setoid (s ⊔ c) (s ⊔ ℓ)) → Poset (s ⊔ c ⊔ ℓ) (s ⊔ c ⊔ ℓ) (s ⊔ c ⊔ ℓ)
  Hom-poset X Y = record
    { Carrier        = Fun.Carrier
    ; _≈_            = Fun._≈_
    ; _≤_            = λ f g → ∀ x → _⊑H_ Y (f ⟨$⟩ x) (g ⟨$⟩ x)
    ; isPartialOrder = record
      { isPreorder = record
        { isEquivalence = Fun.isEquivalence
        ; reflexive     = λ f≈g x → ⊑.reflexive f≈g
        ; trans         = λ f≤g g≤h x → ⊑.trans (f≤g x) (g≤h x)
        }
      ; antisym    = λ f≤g g≤f {x} → ⊑.antisym (f≤g x) (g≤f x)
      }
    }
    where
      module Fun = Setoid (FunSetoid.setoid X (H.₀ Y))
      module ⊑ = IsPartialOrder (⊑H-isPartialOrder Y)

  Hom-⊑ : Bifunctor 𝒮.op 𝒮 (Posets (s ⊔ c ⊔ ℓ) (s ⊔ c ⊔ ℓ) (s ⊔ c ⊔ ℓ))
  Hom-⊑ = record
    { F₀           = λ (X , Y) → Hom-poset X Y
    ; F₁           = λ {(X , Y)} {(X′ , Y′)} (h , k) → record
      { ⟦_⟧                 = λ f → H.₁ k 𝒮.∘ f 𝒮.∘ h
      ; isOrderHomomorphism = record
        { cong = λ {f} {g} f≈g {x} → Func.cong (H.₁ k) (f≈g {h ⟨$⟩ x})
        ; mono = λ f≤g x → H₁-mono k (f≤g (h ⟨$⟩ x))
        }
      }
    ; identity     = λ {(X , Y)} {f} {x} → H.identity
    ; homomorphism = λ {f} {x} → H.homomorphism
    ; F-resp-≈     = λ {(X , Y)} {(X′ , Y′)} {(h , k)} {(h′ , k′)} (h≈h′ , k≈k′) {f} {x} →
        Setoid.trans (H.₀ Y′) (H.F-resp-≈ k≈k′) (Func.cong (H.₁ k′) (Func.cong f h≈h′))
    }

  ----------------------------------------------------------------------
  -- H is order-enriched

  ordered : OrderEnrichedFunctor 𝒮 (s ⊔ c ⊔ ℓ)
  ordered = record
    { F              = H
    ; Hom-⊑          = Hom-⊑
    ; Hom-⊑-over-Hom = record
      { eq₀ = λ _ → refl
      ; eq₁ = λ {XY} {X′Y′} _ {f} → Setoid.refl (H.₀ (proj₂ X′Y′))
      }
    }
