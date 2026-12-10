{-# OPTIONS --without-K --safe #-}

-- The Maybe functor (-)⊥ : Setoids → Setoids.
--
-- It adjoins a new element ⊥ to a setoid: X ⊥ = X + 1 = X ∪ {⊥},
-- also known as the option or lifting functor.  Elements are
-- represented by the stdlib's Maybe, with nothing playing the role
-- of ⊥; on morphisms, f ⊥ (just x) = just (f x) and
-- f ⊥ nothing = nothing.
--
-- The equality on X ⊥ is defined by recursion (rather than with the
-- stdlib's Data.Maybe.Relation.Binary.Pointwise, which lives one level
-- higher), so that Maybe is an endofunctor on Setoids c ℓ.
module Functor.Maybe where

open import Level using (Level)
open import Data.Empty.Polymorphic using () renaming (⊥ to Empty)
open import Data.Unit.Polymorphic using (⊤; tt)
import Data.Maybe as M
open M using (just; nothing)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsPartialOrder)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor; Endofunctor; _∘F_) renaming (id to idF)
open import Categories.Functor.Properties using ([_]-resp-square)
open import Categories.NaturalTransformation using (NaturalTransformation)
open import Categories.Category.Instance.Setoids using (Setoids)

private
  variable
    c ℓ : Level

------------------------------------------------------------------------
-- The action on objects

module _ (X : Setoid c ℓ) where
  private
    module X = Setoid X

  infix 4 _≈⊥_
  _≈⊥_ : M.Maybe X.Carrier → M.Maybe X.Carrier → Set ℓ
  just x  ≈⊥ just y  = x X.≈ y
  nothing ≈⊥ nothing = ⊤
  just _  ≈⊥ nothing = Empty
  nothing ≈⊥ just _  = Empty

  ≈⊥-refl : ∀ {x} → x ≈⊥ x
  ≈⊥-refl {just x}  = X.refl
  ≈⊥-refl {nothing} = tt

  ≈⊥-sym : ∀ {x y} → x ≈⊥ y → y ≈⊥ x
  ≈⊥-sym {just x}  {just y}  x≈y = X.sym x≈y
  ≈⊥-sym {nothing} {nothing} _   = tt

  ≈⊥-trans : ∀ {x y z} → x ≈⊥ y → y ≈⊥ z → x ≈⊥ z
  ≈⊥-trans {just x}  {just y}  {just z}  x≈y y≈z = X.trans x≈y y≈z
  ≈⊥-trans {nothing} {nothing} {nothing} _   _   = tt

  infixl 10 _⊥
  _⊥ : Setoid c ℓ
  _⊥ = record
    { Carrier       = M.Maybe X.Carrier
    ; _≈_           = _≈⊥_
    ; isEquivalence = record
      { refl  = λ {x} → ≈⊥-refl {x}
      ; sym   = λ {x} {y} → ≈⊥-sym {x} {y}
      ; trans = λ {x} {y} {z} → ≈⊥-trans {x} {y} {z}
      }
    }

------------------------------------------------------------------------
-- The action on morphisms

map⊥ : {X Y : Setoid c ℓ} → Func X Y → Func (X ⊥) (Y ⊥)
map⊥ {X = X} {Y} f = record
  { to   = to
  ; cong = λ {x} {y} → cong {x} {y}
  }
  where
    to : M.Maybe (Setoid.Carrier X) → M.Maybe (Setoid.Carrier Y)
    to (just x) = just (f ⟨$⟩ x)
    to nothing  = nothing

    cong : ∀ {x y} → _≈⊥_ X x y → _≈⊥_ Y (to x) (to y)
    cong {just x}  {just y}  x≈y = Func.cong f x≈y
    cong {nothing} {nothing} _   = tt

------------------------------------------------------------------------
-- The Maybe functor

+⊥ : Endofunctor (Setoids c ℓ)
+⊥ = record
  { F₀           = _⊥
  ; F₁           = map⊥
  ; identity     = λ {X} {x} → ident {X = X} {x = x}
  ; homomorphism = λ {X} {Y} {Z} {f} {g} {x} → hom {X = X} {Y} {Z} {f} {g} {x}
  ; F-resp-≈     = λ {X} {Y} {f} {g} f≈g {x} → resp {X = X} {Y} {f} {g} f≈g {x}
  }
  where
    ident : ∀ {X : Setoid c ℓ} {x} →
            _≈⊥_ X (map⊥ (Category.id (Setoids c ℓ) {X}) ⟨$⟩ x) x
    ident {X = X} {x = just x}  = Setoid.refl X
    ident         {x = nothing} = tt

    hom : ∀ {X Y Z : Setoid c ℓ} {f : Func X Y} {g : Func Y Z} {x} →
          _≈⊥_ Z (map⊥ (Category._∘_ (Setoids c ℓ) g f) ⟨$⟩ x) (map⊥ g ⟨$⟩ (map⊥ f ⟨$⟩ x))
    hom {Z = Z} {x = just x}  = Setoid.refl Z
    hom         {x = nothing} = tt

    resp : ∀ {X Y : Setoid c ℓ} {f g : Func X Y} →
           (∀ {x} → Setoid._≈_ Y (f ⟨$⟩ x) (g ⟨$⟩ x)) →
           ∀ {x} → _≈⊥_ Y (map⊥ f ⟨$⟩ x) (map⊥ g ⟨$⟩ x)
    resp f≈g {x = just x}  = f≈g
    resp f≈g {x = nothing} = tt

------------------------------------------------------------------------
-- The flat order on X ⊥: ⊥ is below everything, and otherwise
-- elements are only related when they are equal

module _ (X : Setoid c ℓ) where
  private
    module X = Setoid X

  infix 4 _⊑⊥_
  _⊑⊥_ : M.Maybe X.Carrier → M.Maybe X.Carrier → Set ℓ
  nothing ⊑⊥ _       = ⊤
  just x  ⊑⊥ just y  = x X.≈ y
  just _  ⊑⊥ nothing = Empty

  ⊑⊥-reflexive : ∀ {x y} → _≈⊥_ X x y → x ⊑⊥ y
  ⊑⊥-reflexive {just x}  {just y}  x≈y = x≈y
  ⊑⊥-reflexive {nothing} {nothing} _   = tt

  ⊑⊥-trans : ∀ {x y z} → x ⊑⊥ y → y ⊑⊥ z → x ⊑⊥ z
  ⊑⊥-trans {nothing}                     _   _   = tt
  ⊑⊥-trans {just x}  {just y}  {just z}  x≈y y≈z = X.trans x≈y y≈z

  ⊑⊥-antisym : ∀ {x y} → x ⊑⊥ y → y ⊑⊥ x → _≈⊥_ X x y
  ⊑⊥-antisym {just x}  {just y}  x≈y _ = x≈y
  ⊑⊥-antisym {nothing} {nothing} _   _ = tt

  ⊑⊥-isPartialOrder : IsPartialOrder (_≈⊥_ X) _⊑⊥_
  ⊑⊥-isPartialOrder = record
    { isPreorder = record
      { isEquivalence = Setoid.isEquivalence (X ⊥)
      ; reflexive     = λ {x} {y} → ⊑⊥-reflexive {x} {y}
      ; trans         = λ {x} {y} {z} → ⊑⊥-trans {x} {y} {z}
      }
    ; antisym    = λ {x} {y} → ⊑⊥-antisym {x} {y}
    }

-- map⊥ f is monotone
map⊥-mono : {X Y : Setoid c ℓ} (f : Func X Y) →
            ∀ {x y} → _⊑⊥_ X x y → _⊑⊥_ Y (map⊥ f ⟨$⟩ x) (map⊥ f ⟨$⟩ y)
map⊥-mono f {x = nothing}             _   = tt
map⊥-mono f {x = just x} {y = just y} x≈y = Func.cong f x≈y

------------------------------------------------------------------------
-- The unit of +⊥: every element is a defined element, x ↦ just x

η⊥ : NaturalTransformation (idF {C = Setoids c ℓ}) +⊥
η⊥ {c} {ℓ} = record
  { η           = λ X → record { to = just ; cong = λ x≈y → x≈y }
  ; commute     = λ {_} {Y} _ → Setoid.refl Y
  ; sym-commute = λ {_} {Y} _ → Setoid.refl Y
  }

-- For every endofunctor H, the natural transformation
-- γ = H η⊥ : H → H ∘ +⊥, which maps H X into H (X ⊥) by applying H to
-- the inclusion X → X ⊥.
γ : (H : Endofunctor (Setoids c ℓ)) → NaturalTransformation H (H ∘F +⊥)
γ H = record
  { η           = λ X → H.F₁ (η X)
  ; commute     = λ f → [ H ]-resp-square (commute f)
  ; sym-commute = λ f → [ H ]-resp-square (sym-commute f)
  }
  where
    module H = Functor H
    open NaturalTransformation η⊥
