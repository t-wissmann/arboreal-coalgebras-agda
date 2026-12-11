{-# OPTIONS --without-K --safe #-}

-- For every analytic functor A_Σ, a complete-lattice-ordered variant
-- of the order-enriched functor H = A_Σ ∘ (-)⊥ from
-- Functor.OrderedAnalytic (H_⊥ in Remark rem:old-def-of-tree of the
-- paper), generalizing Functor.OrderedPolynomialCSL:
--
--   H⊤ X = (∐_{σ ∈ Σ} (X ⊥)^(ar σ) / G σ) / ~  +  {⊤}
--
-- where ~ identifies all all-bottom terms (σ , ⊥ , … , ⊥), in
-- particular all nullary symbols.  The order on H⊤ Y extends that of
-- H Y: the (unique) all-bottom element is the least element, the new
-- element ⊤ is the greatest one, and otherwise t ⊑ u iff t ⊑ u in
-- H Y.  The hom-sets Setoids [ X , H⊤ Y ] are ordered pointwise.
--
-- Elements of H⊤ Y are represented as top or ⌜ t ⌝ for t ∈ H Y; the
-- identification ~ is part of the setoid equality.
--
-- The inclusion ι : H → H⊤, t ↦ ⌜ t ⌝, is natural and monotone, and
-- composing it with γ : A_Σ → H gives the natural transformation
-- σ : A_Σ → H⊤ of the paper.
open import Level using (Level; _⊔_)
open import AnalyticSignature using (AnalyticSignature)

module Functor.OrderedAnalyticCSL
  {s : Level} (ASig : AnalyticSignature s)
  where

open import Data.Empty using () renaming (⊥ to ⊥₀; ⊥-elim to ⊥₀-elim)
open import Data.Empty.Polymorphic using (⊥-elim) renaming (⊥ to Empty)
open import Data.Fin using (Fin; cast)
open import Data.Fin.Permutation using (_⟨$⟩ʳ_; _⟨$⟩ˡ_; inverseʳ)
open import Data.Fin.Properties using (all?)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_; proj₁; proj₂; _×_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using () renaming (⊤ to ⊤₀; tt to tt₀)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsEquivalence; IsPartialOrder)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor; Endofunctor)
open import Categories.NaturalTransformation using (NaturalTransformation; _∘ᵥ_)
open import Categories.Category.Instance.Setoids using (Setoids)

open import Functor.Analytic ASig using (A; Σ; Term; _▸_; Perm; _∶_▸_; Lift⇒Perm; ar)
open import Functor.Maybe using (_≈⊥_; ≈⊥-sym; _⊑⊥_; map⊥; γ)
open import Functor.OrderedAnalytic ASig public using (H; _⊑H_; ⊑H-isPartialOrder; H₁-mono)
import OrderEnrichedFunctor.Pointwise

------------------------------------------------------------------------
-- All-bottom terms

module _ {a} {A : Set a} where

  IsBot : Maybe A → Set
  IsBot nothing  = ⊤₀
  IsBot (just _) = ⊥₀

  IsBot? : ∀ x → Dec (IsBot x)
  IsBot? nothing  = yes tt₀
  IsBot? (just _) = no λ ()

  -- all arguments are ⊥ (for nullary symbols: always)
  AllBot : Term (Maybe A) → Set
  AllBot t = ∀ i → IsBot (proj₂ t i)

  AllBot? : ∀ t → Dec (AllBot t)
  AllBot? t = all? (λ i → IsBot? (proj₂ t i))

  -- the all-bottom term with symbol σ
  ⊥-term : Σ → Term (Maybe A)
  ⊥-term σ = σ , λ _ → nothing

  ⊥-term-AllBot : ∀ σ → AllBot (⊥-term σ)
  ⊥-term-AllBot σ i = tt₀

  -- if t is related to an all-bottom term (in a relation that relates
  -- only ⊥ to ⊥), then t is all-bottom
  AllBot-back : ∀ {r} {R : Rel (Maybe A) r} → (∀ {x y} → R x y → IsBot y → IsBot x) →
                ∀ {t u} → Perm R t u → AllBot u → AllBot t
  AllBot-back back {σ , xs} (π ∶ _ ▸ (p ▸ pw)) bu i =
    subst (λ j → IsBot (xs j)) (inverseʳ π) (back (pw (π ⟨$⟩ˡ i)) (bu (cast _ (π ⟨$⟩ˡ i))))

------------------------------------------------------------------------
-- The setoid H⊤ Y and its order

-- adjoining a top element
data Top⁺ {a} (A : Set a) : Set a where
  top : Top⁺ A
  ⌜_⌝ : A → Top⁺ A

-- c and ℓ are not determined by s ⊔ c and s ⊔ ℓ (cf. Functor.Analytic)
module _ {c ℓ : Level} where

  private
    𝒮 : Category _ _ _
    𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)
    module 𝒮 = Category 𝒮
    module A = Functor (A {c} {ℓ})
    module H = Functor (H {c} {ℓ})

  module _ (Y : Setoid (s ⊔ c) (s ⊔ ℓ)) where
    private
      module HY = Setoid (H.₀ Y)
      module ⊑H = IsPartialOrder (⊑H-isPartialOrder {c} {ℓ} Y)

    ⊑⊥-back : ∀ {x y} → _⊑⊥_ Y x y → IsBot y → IsBot x
    ⊑⊥-back {nothing}            _   _  = tt₀
    ⊑⊥-back {just _} {nothing} x⊑y _  = ⊥-elim x⊑y
    ⊑⊥-back {just _} {just _}  _   ()

    ≈⊥-back : ∀ {x y} → _≈⊥_ Y x y → IsBot y → IsBot x
    ≈⊥-back {nothing} {nothing} _   _  = tt₀
    ≈⊥-back {nothing} {just _}  x≈y _  = ⊥-elim x≈y
    ≈⊥-back {just _}  {nothing} x≈y _  = ⊥-elim x≈y
    ≈⊥-back {just _}  {just _}  _   ()

    -- all-bottomness is downwards closed and invariant under ≈
    AllBot-⊑ : ∀ {t u} → _⊑H_ {c} {ℓ} Y t u → AllBot u → AllBot t
    AllBot-⊑ = AllBot-back (λ {x} {y} → ⊑⊥-back {x} {y})

    AllBot-≈ : ∀ {t u} → t HY.≈ u → AllBot t → AllBot u
    AllBot-≈ {t} {u} t≈u = AllBot-back {R = _≈⊥_ Y} (λ {x} {y} → ≈⊥-back {x} {y})
                             {u} {t} (HY.sym t≈u)

    -- all-bottom terms with the same symbol are equal, and an
    -- all-bottom term is below every term with the same symbol
    AllBot-unique : ∀ {t u} → proj₁ t ≡ proj₁ u → AllBot t → AllBot u → t HY.≈ u
    AllBot-unique p bt bu = Lift⇒Perm (p ▸ λ i → bot≈ (bt i) (bu _))
      where
        bot≈ : ∀ {x y} → IsBot x → IsBot y → _≈⊥_ Y x y
        bot≈ {nothing} {nothing} _ _  = tt
        bot≈ {nothing} {just _}  _ ()
        bot≈ {just _}            () _

    AllBot-least : ∀ {t u} → proj₁ t ≡ proj₁ u → AllBot t → _⊑H_ {c} {ℓ} Y t u
    AllBot-least p bt = Lift⇒Perm (p ▸ λ i → bot⊑ (bt i))
      where
        bot⊑ : ∀ {x y} → IsBot x → _⊑⊥_ Y x y
        bot⊑ {nothing} _  = tt
        bot⊑ {just _}  ()

    -- the equality of H⊤ Y: all-bottom terms are identified
    infix 4 _≈⊤_
    _≈⊤_ : Rel (Top⁺ HY.Carrier) (s ⊔ ℓ)
    top   ≈⊤ top   = ⊤
    top   ≈⊤ ⌜ _ ⌝ = Empty
    ⌜ _ ⌝ ≈⊤ top   = Empty
    ⌜ t ⌝ ≈⊤ ⌜ u ⌝ = t HY.≈ u ⊎ (AllBot t × AllBot u)

    -- the order of H⊤ Y: all-bottom terms are least, top is greatest
    infix 4 _⊑⊤_
    _⊑⊤_ : Rel (Top⁺ HY.Carrier) (s ⊔ ℓ)
    _     ⊑⊤ top   = ⊤
    top   ⊑⊤ ⌜ _ ⌝ = Empty
    ⌜ t ⌝ ⊑⊤ ⌜ u ⌝ = _⊑H_ {c} {ℓ} Y t u ⊎ AllBot t

    ≈⊤-isEquivalence : IsEquivalence _≈⊤_
    ≈⊤-isEquivalence = record
      { refl  = λ {x} → refl′ {x}
      ; sym   = λ {x} {y} → sym′ {x} {y}
      ; trans = λ {x} {y} {z} → trans′ {x} {y} {z}
      }
      where
        refl′ : ∀ {x} → x ≈⊤ x
        refl′ {top}   = tt
        refl′ {⌜ t ⌝} = inj₁ HY.refl

        sym′ : ∀ {x y} → x ≈⊤ y → y ≈⊤ x
        sym′ {top}   {top}   _                = tt
        sym′ {⌜ t ⌝} {⌜ u ⌝} (inj₁ t≈u)       = inj₁ (HY.sym t≈u)
        sym′ {⌜ t ⌝} {⌜ u ⌝} (inj₂ (bt , bu)) = inj₂ (bu , bt)

        trans′ : ∀ {x y z} → x ≈⊤ y → y ≈⊤ z → x ≈⊤ z
        trans′ {top}   {top}   {top}   _                _                = tt
        trans′ {⌜ t ⌝} {⌜ u ⌝} {⌜ v ⌝} (inj₁ t≈u)       (inj₁ u≈v)       = inj₁ (HY.trans t≈u u≈v)
        trans′ {⌜ t ⌝} {⌜ u ⌝} {⌜ v ⌝} (inj₁ t≈u)       (inj₂ (bu , bv)) =
          inj₂ (AllBot-≈ (HY.sym t≈u) bu , bv)
        trans′ {⌜ t ⌝} {⌜ u ⌝} {⌜ v ⌝} (inj₂ (bt , bu)) (inj₁ u≈v)       =
          inj₂ (bt , AllBot-≈ u≈v bu)
        trans′ {⌜ t ⌝} {⌜ u ⌝} {⌜ v ⌝} (inj₂ (bt , _))  (inj₂ (_ , bv))  = inj₂ (bt , bv)

    ⊑⊤-isPartialOrder : IsPartialOrder _≈⊤_ _⊑⊤_
    ⊑⊤-isPartialOrder = record
      { isPreorder = record
        { isEquivalence = ≈⊤-isEquivalence
        ; reflexive     = λ {x} {y} → reflexive {x} {y}
        ; trans         = λ {x} {y} {z} → trans″ {x} {y} {z}
        }
      ; antisym    = λ {x} {y} → antisym {x} {y}
      }
      where
        reflexive : ∀ {x y} → x ≈⊤ y → x ⊑⊤ y
        reflexive {top}   {top}   _               = tt
        reflexive {⌜ t ⌝} {⌜ u ⌝} (inj₁ t≈u)      = inj₁ (⊑H.reflexive t≈u)
        reflexive {⌜ t ⌝} {⌜ u ⌝} (inj₂ (bt , _)) = inj₂ bt

        trans″ : ∀ {x y z} → x ⊑⊤ y → y ⊑⊤ z → x ⊑⊤ z
        trans″ {x}     {y}     {top}   _          _          = tt
        trans″ {⌜ t ⌝} {⌜ u ⌝} {⌜ v ⌝} (inj₁ t⊑u) (inj₁ u⊑v) = inj₁ (⊑H.trans t⊑u u⊑v)
        trans″ {⌜ t ⌝} {⌜ u ⌝} {⌜ v ⌝} (inj₁ t⊑u) (inj₂ bu)  = inj₂ (AllBot-⊑ t⊑u bu)
        trans″ {⌜ t ⌝} {⌜ u ⌝} {⌜ v ⌝} (inj₂ bt)  _          = inj₂ bt

        antisym : ∀ {x y} → x ⊑⊤ y → y ⊑⊤ x → x ≈⊤ y
        antisym {top}   {top}   _          _          = tt
        antisym {⌜ t ⌝} {⌜ u ⌝} (inj₁ t⊑u) (inj₁ u⊑t) = inj₁ (⊑H.antisym t⊑u u⊑t)
        antisym {⌜ t ⌝} {⌜ u ⌝} (inj₁ t⊑u) (inj₂ bu)  = inj₂ (AllBot-⊑ t⊑u bu , bu)
        antisym {⌜ t ⌝} {⌜ u ⌝} (inj₂ bt)  (inj₁ u⊑t) = inj₂ (bt , AllBot-⊑ u⊑t bt)
        antisym {⌜ t ⌝} {⌜ u ⌝} (inj₂ bt)  (inj₂ bu)  = inj₂ (bt , bu)

    H⊤₀ : Setoid (s ⊔ c) (s ⊔ ℓ)
    H⊤₀ = record
      { Carrier       = Top⁺ HY.Carrier
      ; _≈_           = _≈⊤_
      ; isEquivalence = ≈⊤-isEquivalence
      }

  ----------------------------------------------------------------------
  -- The functor H⊤

  -- H k preserves and reflects all-bottomness
  module _ {Y Y′ : Setoid (s ⊔ c) (s ⊔ ℓ)} (k : Func Y Y′) where

    map⊥-IsBot : ∀ {x} → IsBot x → IsBot (map⊥ k ⟨$⟩ x)
    map⊥-IsBot {nothing} _  = tt₀
    map⊥-IsBot {just _}  ()

    map⊥-IsBot⁻ : ∀ {x} → IsBot (map⊥ k ⟨$⟩ x) → IsBot x
    map⊥-IsBot⁻ {nothing} _  = tt₀
    map⊥-IsBot⁻ {just _}  ()

    H₁-AllBot : ∀ {t} → AllBot t → AllBot (H.₁ k ⟨$⟩ t)
    H₁-AllBot bt i = map⊥-IsBot (bt i)

    H₁-AllBot⁻ : ∀ {t} → AllBot (H.₁ k ⟨$⟩ t) → AllBot t
    H₁-AllBot⁻ bt i = map⊥-IsBot⁻ (bt i)

    H⊤₁ : Func (H⊤₀ Y) (H⊤₀ Y′)
    H⊤₁ = record
      { to   = to
      ; cong = λ {x} {y} → cong {x} {y}
      }
      where
        to : Top⁺ (Setoid.Carrier (H.₀ Y)) → Top⁺ (Setoid.Carrier (H.₀ Y′))
        to top     = top
        to ⌜ t ⌝   = ⌜ H.₁ k ⟨$⟩ t ⌝

        cong : ∀ {x y} → _≈⊤_ Y x y → _≈⊤_ Y′ (to x) (to y)
        cong {top}   {top}   _                = tt
        cong {⌜ t ⌝} {⌜ u ⌝} (inj₁ t≈u)       = inj₁ (Func.cong (H.₁ k) t≈u)
        cong {⌜ t ⌝} {⌜ u ⌝} (inj₂ (bt , bu)) = inj₂ (H₁-AllBot bt , H₁-AllBot bu)

    H⊤₁-mono : ∀ {x y} → _⊑⊤_ Y x y → _⊑⊤_ Y′ (H⊤₁ ⟨$⟩ x) (H⊤₁ ⟨$⟩ y)
    H⊤₁-mono {x}     {top}   _          = tt
    H⊤₁-mono {⌜ t ⌝} {⌜ u ⌝} (inj₁ t⊑u) = inj₁ (H₁-mono {c} {ℓ} k t⊑u)
    H⊤₁-mono {⌜ t ⌝} {⌜ u ⌝} (inj₂ bt)  = inj₂ (H₁-AllBot bt)

  H⊤ : Endofunctor 𝒮
  H⊤ = record
    { F₀           = H⊤₀
    ; F₁           = H⊤₁
    ; identity     = λ {X} {x} → identity {X} {x}
    ; homomorphism = λ {X} {Y} {Z} {f} {g} {x} → homomorphism {X} {Y} {Z} {f} {g} {x}
    ; F-resp-≈     = λ {X} {Y} {f} {g} f≈g {x} → resp {X} {Y} {f} {g} f≈g {x}
    }
    where
      identity : ∀ {X} {x} → _≈⊤_ X (H⊤₁ (𝒮.id {X}) ⟨$⟩ x) x
      identity {X} {top}   = tt
      identity {X} {⌜ t ⌝} = inj₁ (H.identity {X})

      homomorphism : ∀ {X Y Z} {f : Func X Y} {g : Func Y Z} {x} →
                     _≈⊤_ Z (H⊤₁ (g 𝒮.∘ f) ⟨$⟩ x) (H⊤₁ g ⟨$⟩ (H⊤₁ f ⟨$⟩ x))
      homomorphism {x = top}   = tt
      homomorphism {X} {Y} {Z} {f} {g} {⌜ t ⌝} = inj₁ (H.homomorphism {X} {Y} {Z} {f} {g} {t})

      resp : ∀ {X Y} {f g : Func X Y} → f 𝒮.≈ g → ∀ {x} → _≈⊤_ Y (H⊤₁ f ⟨$⟩ x) (H⊤₁ g ⟨$⟩ x)
      resp f≈g {top}   = tt
      resp {X} {Y} {f} {g} f≈g {⌜ t ⌝} = inj₁ (H.F-resp-≈ {X} {Y} {f} {g} f≈g {t})

  ----------------------------------------------------------------------
  -- H⊤ is order-enriched, with the pointwise order on the hom-sets
  -- Setoids [ X , H⊤ Y ]

  open OrderEnrichedFunctor.Pointwise H⊤ _⊑⊤_ ⊑⊤-isPartialOrder H⊤₁-mono public
    using () renaming (Hom-poset to Hom-poset⊤; Hom-⊑ to Hom-⊑⊤; ordered to ordered⊤)

  ----------------------------------------------------------------------
  -- The natural transformations ι : H → H⊤ and σ : A_Σ → H⊤

  ι : NaturalTransformation (H {c} {ℓ}) H⊤
  ι = record
    { η           = λ X → record { to = ⌜_⌝ ; cong = inj₁ }
    ; commute     = λ {_} {Y} _ → inj₁ (Setoid.refl (H.₀ Y))
    ; sym-commute = λ {_} {Y} _ → inj₁ (Setoid.refl (H.₀ Y))
    }

  ι-mono : ∀ {Y} {t u} → _⊑H_ {c} {ℓ} Y t u → _⊑⊤_ Y ⌜ t ⌝ ⌜ u ⌝
  ι-mono = inj₁

  -- ι is injective on terms with the same symbol
  ι-reflect : ∀ {Y} {t u} → proj₁ t ≡ proj₁ u → _≈⊤_ Y ⌜ t ⌝ ⌜ u ⌝ → Setoid._≈_ (H.₀ Y) t u
  ι-reflect     p (inj₁ t≈u)       = t≈u
  ι-reflect {Y} p (inj₂ (bt , bu)) = AllBot-unique Y p bt bu

  σ : NaturalTransformation (A {c} {ℓ}) H⊤
  σ = ι ∘ᵥ γ (A {c} {ℓ})
