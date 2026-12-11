{-# OPTIONS --without-K --safe #-}

-- Order-enriched functors on setoids with the pointwise order.
--
-- Let F be an endofunctor on Setoids such that every F Y carries a
-- partial order ≤_Y (compatible with the equality of F Y) and every
-- F k is monotone.  Then F is order-enriched: the hom-sets
-- Setoids [ X , F Y ] are ordered pointwise,
--
--   f ⊑ g  iff  f x ≤_Y g x for all x ∈ X.
--
-- The setoid part of each hom-poset is built literally as
-- Function.Construct.Setoid does it, which is what Setoids uses for
-- its hom-setoids, so that the underlying setoid is
-- Setoids [ X , F Y ] on the nose.
open import Level using (Level; _⊔_)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Categories.Functor using (Functor; Endofunctor)
open import Categories.Category.Instance.Setoids using (Setoids)

module OrderEnrichedFunctor.Pointwise
  {c ℓ ℓ⊑ : Level}
  (F : Endofunctor (Setoids c ℓ))
  (let module F = Functor F)
  (≤ : ∀ Y → Rel (Setoid.Carrier (F.₀ Y)) ℓ⊑)
  (≤-isPartialOrder : ∀ Y → IsPartialOrder (Setoid._≈_ (F.₀ Y)) (≤ Y))
  (F₁-mono : ∀ {Y Y′} (k : Func Y Y′) {t u} → ≤ Y t u → ≤ Y′ (F.₁ k ⟨$⟩ t) (F.₁ k ⟨$⟩ u))
  where

open import Data.Product using (_,_; proj₂)
import Function.Construct.Setoid as FunSetoid
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.PropositionalEquality using (refl)

open import Categories.Category using (Category)
open import Categories.Functor.Bifunctor using (Bifunctor)
open import Categories.Category.Instance.Posets using (Posets)

open import OrderEnrichedFunctor using (OrderEnrichedFunctor)

private
  𝒮 : Category _ _ _
  𝒮 = Setoids c ℓ
  module 𝒮 = Category 𝒮

-- the pointwise order on Setoids [ X , F Y ]
Hom-poset : (X Y : Setoid c ℓ) → Poset (c ⊔ ℓ) (c ⊔ ℓ) (c ⊔ ℓ⊑)
Hom-poset X Y = record
  { Carrier        = Fun.Carrier
  ; _≈_            = Fun._≈_
  ; _≤_            = λ f g → ∀ x → ≤ Y (f ⟨$⟩ x) (g ⟨$⟩ x)
  ; isPartialOrder = record
    { isPreorder = record
      { isEquivalence = Fun.isEquivalence
      ; reflexive     = λ f≈g x → ≤′.reflexive f≈g
      ; trans         = λ f≤g g≤h x → ≤′.trans (f≤g x) (g≤h x)
      }
    ; antisym    = λ f≤g g≤f {x} → ≤′.antisym (f≤g x) (g≤f x)
    }
  }
  where
    module Fun = Setoid (FunSetoid.setoid X (F.₀ Y))
    module ≤′ = IsPartialOrder (≤-isPartialOrder Y)

Hom-⊑ : Bifunctor 𝒮.op 𝒮 (Posets (c ⊔ ℓ) (c ⊔ ℓ) (c ⊔ ℓ⊑))
Hom-⊑ = record
  { F₀           = λ (X , Y) → Hom-poset X Y
  ; F₁           = λ {(X , Y)} {(X′ , Y′)} (h , k) → record
    { ⟦_⟧                 = λ f → F.₁ k 𝒮.∘ f 𝒮.∘ h
    ; isOrderHomomorphism = record
      { cong = λ {f} {g} f≈g {x} → Func.cong (F.₁ k) (f≈g {h ⟨$⟩ x})
      ; mono = λ f≤g x → F₁-mono k (f≤g (h ⟨$⟩ x))
      }
    }
  ; identity     = λ {(X , Y)} {f} {x} → F.identity
  ; homomorphism = λ {f} {x} → F.homomorphism
  ; F-resp-≈     = λ {(X , Y)} {(X′ , Y′)} {(h , k)} {(h′ , k′)} (h≈h′ , k≈k′) {f} {x} →
      Setoid.trans (F.₀ Y′) (F.F-resp-≈ k≈k′) (Func.cong (F.₁ k′) (Func.cong f h≈h′))
  }

ordered : OrderEnrichedFunctor 𝒮 (c ⊔ ℓ⊑)
ordered = record
  { F              = F
  ; Hom-⊑          = Hom-⊑
  ; Hom-⊑-over-Hom = record
    { eq₀ = λ _ → refl
    ; eq₁ = λ {XY} {X′Y′} _ {f} → Setoid.refl (F.₀ (proj₂ X′Y′))
    }
  }
