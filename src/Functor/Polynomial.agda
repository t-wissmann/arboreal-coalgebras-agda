{-# OPTIONS --without-K --safe #-}

-- Polynomial functors on setoids.
--
-- For a signature (Σ , ar), the polynomial functor F_Σ sends a setoid X
-- to the setoid
--
--   F_Σ X = ∐_{σ ∈ Σ} X^(ar σ)
--
-- whose elements are pairs (σ , xs) of a symbol σ and an ar σ-tuple
-- xs : Fin (ar σ) → X, and two such pairs are equal iff they have the
-- same symbol and pointwise equal arguments.  On morphisms,
-- F_Σ f (σ , xs) = (σ , f ∘ xs).
--
-- The equality is an instance of the relation lifting Lift R, which
-- lifts any relation R on A to terms over A: (σ , xs) and (σ′ , ys)
-- are related iff σ ≡ σ′ and the arguments are pointwise related.
-- Lifting preserves reflexivity, symmetry, transitivity and
-- antisymmetry, so it also lifts partial orders (Lift-isPartialOrder).
--
-- Comparing arguments along p : σ ≡ σ′ is done with Fin.cast over
-- cong ar p, which is irrelevant in its equality proof; this makes
-- antisymmetry provable without K (no need to identify p with refl).
--
-- Levels: equality of symbols lives in Set s, so for Σ : Set s the
-- functor is an endofunctor on Setoids (s ⊔ c) (s ⊔ ℓ).  For a small
-- signature (Σ : Set) this is Setoids c ℓ for arbitrary c and ℓ.
open import Level using (Level; _⊔_)
open import Signature using (Signature)

module Functor.Polynomial
  {s : Level} (Sig : Signature s)
  where

open import Data.Fin using (Fin; cast)
open import Data.Fin.Properties using (cast-is-id)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Core using (Rel; _⇒_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Reflexive; Sym; Trans; Antisym)
open import Relation.Binary.Structures using (IsEquivalence; IsPartialOrder)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; subst) renaming (sym to ≡-sym)

open import Categories.Functor using (Endofunctor)
open import Categories.Category.Instance.Setoids using (Setoids)

open Signature.Signature Sig public

------------------------------------------------------------------------
-- Terms of depth one over a type

Term : ∀ {a} → Set a → Set (s ⊔ a)
Term A = Σ[ σ ∈ Σ ] (Fin (ar σ) → A)

map : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → Term A → Term B
map f (σ , xs) = σ , λ i → f (xs i)

------------------------------------------------------------------------
-- Relation lifting

module _ {a r} {A : Set a} (R : Rel A r) where

  -- pointwise relatedness of argument tuples, over an equality of symbols
  Pointwise : ∀ {σ σ′} → σ ≡ σ′ → (Fin (ar σ) → A) → (Fin (ar σ′) → A) → Set r
  Pointwise p xs ys = ∀ i → R (xs i) (ys (cast (cong ar p) i))

  -- (a record, so that Lift R t u determines R, t and u)
  infix 4 _▸_
  record Lift (t u : Term A) : Set (s ⊔ r) where
    constructor _▸_
    field
      symbol    : proj₁ t ≡ proj₁ u
      arguments : Pointwise symbol (proj₂ t) (proj₂ u)

  -- over a loop p : σ ≡ σ, Pointwise p is plain pointwise relatedness
  Pointwise-loop⁻ : ∀ {σ} (p : σ ≡ σ) {xs ys : Fin (ar σ) → A} →
                    Pointwise p xs ys → ∀ i → R (xs i) (ys i)
  Pointwise-loop⁻ p {xs} {ys} pw i =
    subst (λ j → R (xs i) (ys j)) (cast-is-id (cong ar p) i) (pw i)

  Pointwise-loop⁺ : ∀ {σ} (p : σ ≡ σ) {xs ys : Fin (ar σ) → A} →
                    (∀ i → R (xs i) (ys i)) → Pointwise p xs ys
  Pointwise-loop⁺ p {xs} {ys} pw i =
    subst (λ j → R (xs i) (ys j)) (≡-sym (cast-is-id (cong ar p) i)) (pw i)

module _ {a} {A : Set a} where

  Lift-refl : ∀ {r} {R : Rel A r} → Reflexive R → Reflexive (Lift R)
  Lift-refl {R = R} R-refl {_ , xs} = refl ▸ Pointwise-loop⁺ R refl {xs} {xs} (λ _ → R-refl)

  Lift-sym : ∀ {r r′} {R : Rel A r} {R′ : Rel A r′} →
             Sym R R′ → Sym (Lift R) (Lift R′)
  Lift-sym {R = R} {R′} R-sym {_ , xs} {_ , ys} (refl ▸ pw) =
    refl ▸ Pointwise-loop⁺ R′ refl {ys} {xs}
             (λ i → R-sym (Pointwise-loop⁻ R refl {xs} {ys} pw i))

  Lift-trans : ∀ {r r′ r″} {R : Rel A r} {R′ : Rel A r′} {R″ : Rel A r″} →
               Trans R R′ R″ → Trans (Lift R) (Lift R′) (Lift R″)
  Lift-trans {R = R} {R′} {R″} R-trans {_ , xs} {_ , ys} {_ , zs} (refl ▸ pw) (refl ▸ pw′) =
    refl ▸ Pointwise-loop⁺ R″ refl {xs} {zs}
             (λ i → R-trans (Pointwise-loop⁻ R refl {xs} {ys} pw i)
                            (Pointwise-loop⁻ R′ refl {ys} {zs} pw′ i))

  -- the second symbol equality is a loop σ ≡ σ, which (without K) we
  -- cannot match on; Pointwise-loop⁻ handles it anyway
  Lift-antisym : ∀ {r r′ e} {R : Rel A r} {R′ : Rel A r′} {E : Rel A e} →
                 Antisym R R′ E → Antisym (Lift R) (Lift R′) (Lift E)
  Lift-antisym {R = R} {R′} {E} R-antisym {_ , xs} {_ , ys} (refl ▸ pw) (q ▸ pw′) =
    refl ▸ Pointwise-loop⁺ E refl {xs} {ys}
             (λ i → R-antisym (Pointwise-loop⁻ R refl {xs} {ys} pw i)
                              (Pointwise-loop⁻ R′ q {ys} {xs} pw′ i))

  -- lifting is monotone in the relation
  Lift-mono : ∀ {r r′} {R : Rel A r} {R′ : Rel A r′} → R ⇒ R′ → Lift R ⇒ Lift R′
  Lift-mono R⇒R′ (p ▸ pw) = p ▸ λ i → R⇒R′ (pw i)

  Lift-isEquivalence : ∀ {r} {R : Rel A r} → IsEquivalence R → IsEquivalence (Lift R)
  Lift-isEquivalence R-equiv = record
    { refl  = Lift-refl R.refl
    ; sym   = Lift-sym R.sym
    ; trans = Lift-trans R.trans
    }
    where module R = IsEquivalence R-equiv

  Lift-isPartialOrder : ∀ {e r} {E : Rel A e} {R : Rel A r} →
                        IsPartialOrder E R → IsPartialOrder (Lift E) (Lift R)
  Lift-isPartialOrder R-po = record
    { isPreorder = record
      { isEquivalence = Lift-isEquivalence R.isEquivalence
      ; reflexive     = Lift-mono R.reflexive
      ; trans         = Lift-trans R.trans
      }
    ; antisym    = Lift-antisym R.antisym
    }
    where module R = IsPartialOrder R-po

-- map preserves lifted relations
Lift-map : ∀ {a b r r′} {A : Set a} {B : Set b} {R : Rel A r} {R′ : Rel B r′}
           {f g : A → B} → (∀ {x y} → R x y → R′ (f x) (g y)) →
           ∀ {t u} → Lift R t u → Lift R′ (map f t) (map g u)
Lift-map h (p ▸ pw) = p ▸ λ i → h (pw i)

------------------------------------------------------------------------
-- The polynomial functor

-- c and ℓ are not determined by s ⊔ c and s ⊔ ℓ, so everything is
-- defined for fixed (implicit) c and ℓ
module _ {c ℓ : Level} where

  F₀ : Setoid (s ⊔ c) (s ⊔ ℓ) → Setoid (s ⊔ c) (s ⊔ ℓ)
  F₀ X = record
    { Carrier       = Term X.Carrier
    ; _≈_           = Lift X._≈_
    ; isEquivalence = Lift-isEquivalence X.isEquivalence
    }
    where module X = Setoid X

  F₁ : {X Y : Setoid (s ⊔ c) (s ⊔ ℓ)} → Func X Y → Func (F₀ X) (F₀ Y)
  F₁ f = record
    { to   = map (f ⟨$⟩_)
    ; cong = Lift-map (Func.cong f)
    }

  F : Endofunctor (Setoids (s ⊔ c) (s ⊔ ℓ))
  F = record
    { F₀           = F₀
    ; F₁           = F₁
    ; identity     = λ {X} → Setoid.refl (F₀ X)
    ; homomorphism = λ {X} {Y} {Z} → Setoid.refl (F₀ Z)
    ; F-resp-≈     = λ {X} {Y} {f} {g} f≈g →
        Lift-map {R = Setoid._≈_ X} {R′ = Setoid._≈_ Y} {f = f ⟨$⟩_} {g = g ⟨$⟩_}
          (λ x≈y → Setoid.trans Y f≈g (Func.cong g x≈y)) (Setoid.refl (F₀ X))
    }
