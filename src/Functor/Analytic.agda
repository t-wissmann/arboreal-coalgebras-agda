{-# OPTIONS --without-K --safe #-}

-- Analytic functors on setoids.
--
-- For an analytic signature (Σ , ar , G), the analytic functor A_Σ is
-- the quotient of the polynomial functor F_Σ (Functor.Polynomial) that
-- identifies argument tuples up to the symmetries in G:
--
--   A_Σ X = ∐_{σ ∈ Σ} X^(ar σ) / G σ
--
-- i.e. (σ , xs) and (σ′ , ys) are equal iff σ = σ′ and there is a
-- permutation π ∈ G σ with xs (π i) = ys i for all i.  On morphisms,
-- A_Σ f (σ , xs) = (σ , f ∘ xs), as for F_Σ.
--
-- As for F_Σ, this is phrased as a relation lifting Perm R, which
-- relates (σ , xs) and u iff (σ , xs ∘ π) and u are related by
-- Lift R for some π ∈ G σ.  Since the identity is in G σ, Lift R is
-- contained in Perm R, which yields the quotient map F_Σ ⇒ A_Σ.
open import Level using (Level; _⊔_)
open import AnalyticSignature using (AnalyticSignature)

module Functor.Analytic
  {s : Level} (ASig : AnalyticSignature s)
  where

open import Data.Fin using (Fin; cast)
open import Data.Fin.Properties using (cast-involutive)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_; _⟨$⟩ˡ_; flip; _∘ₚ_; inverseʳ; inverseˡ)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Core using (Rel; _⇒_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Reflexive; Sym; Trans)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; sym; trans)
open import Relation.Unary using (_∈_)

open import Categories.Functor using (Endofunctor)
open import Categories.NaturalTransformation using (NaturalTransformation)
open import Categories.Category.Instance.Setoids using (Setoids)

open AnalyticSignature.AnalyticSignature ASig public
  using (signature; G; isSubgroup; module isSubgroup)

open import Functor.Polynomial signature as P public
  using (Σ; ar; Term; map; Lift; _▸_; Pointwise-loop⁺; Pointwise-loop⁻; Lift-refl; Lift-map; Lift-mono)

------------------------------------------------------------------------
-- Permuting the arguments of a term

-- permute π (σ , xs) = (σ , xs ∘ π)
permute : ∀ {a} {A : Set a} (t : Term A) → Permutation′ (ar (proj₁ t)) → Term A
permute (σ , xs) π = σ , λ i → xs (π ⟨$⟩ʳ i)

------------------------------------------------------------------------
-- Relation lifting up to symmetries

module _ {a r} {A : Set a} (R : Rel A r) where

  infix 4 _∶_▸_
  record Perm (t u : Term A) : Set (s ⊔ r) where
    constructor _∶_▸_
    field
      perm   : Permutation′ (ar (proj₁ t))
      perm∈G : perm ∈ G (proj₁ t)
      lifted : Lift R (permute t perm) u

module _ {a} {A : Set a} where

  -- related terms have the same symbol
  Perm-symbol : ∀ {r} {R : Rel A r} {t u} → Perm R t u → proj₁ t ≡ proj₁ u
  Perm-symbol (_ ∶ _ ▸ l) = Lift.symbol l

  -- every lifted relation is one up to symmetries (by the identity)
  Lift⇒Perm : ∀ {r} {R : Rel A r} → Lift R ⇒ Perm R
  Lift⇒Perm {x = σ , _} l = _ ∶ isSubgroup.id∈ σ ▸ l

  Perm-refl : ∀ {r} {R : Rel A r} → Reflexive R → Reflexive (Perm R)
  Perm-refl R-refl = Lift⇒Perm (Lift-refl R-refl)

  -- from xs ∘ π ~ ys to ys ∘ π⁻¹ ~ xs
  Perm-sym : ∀ {r r′} {R : Rel A r} {R′ : Rel A r′} →
             Sym R R′ → Sym (Perm R) (Perm R′)
  Perm-sym {R = R} {R′} R-sym {σ , xs} {_ , ys} (π ∶ π∈G ▸ (refl ▸ pw)) =
    flip π ∶ isSubgroup.⁻¹-closed σ π∈G ▸ (refl ▸ Pointwise-loop⁺ R′ refl {ys∘π⁻¹} {xs} pw⁻¹)
    where
      xs∘π ys∘π⁻¹ : Fin (ar σ) → A
      xs∘π    i = xs (π ⟨$⟩ʳ i)
      ys∘π⁻¹  i = ys (flip π ⟨$⟩ʳ i)

      pw⁻¹ : ∀ i → R′ (ys∘π⁻¹ i) (xs i)
      pw⁻¹ i = subst (λ j → R′ (ys∘π⁻¹ i) (xs j)) (inverseʳ π)
                 (R-sym (Pointwise-loop⁻ R refl {xs∘π} {ys} pw (flip π ⟨$⟩ʳ i)))

  -- from xs ∘ π ~ ys and ys ∘ ρ ~ zs to xs ∘ π ∘ ρ ~ zs
  Perm-trans : ∀ {r r′ r″} {R : Rel A r} {R′ : Rel A r′} {R″ : Rel A r″} →
               Trans R R′ R″ → Trans (Perm R) (Perm R′) (Perm R″)
  Perm-trans {R = R} {R′} {R″} R-trans {σ , xs} {_ , ys} {_ , zs}
             (π ∶ π∈G ▸ (refl ▸ pw)) (ρ ∶ ρ∈G ▸ (refl ▸ pw′)) =
    ρ ∘ₚ π ∶ isSubgroup.∘-closed σ ρ∈G π∈G ▸ (refl ▸ Pointwise-loop⁺ R″ refl {xs∘π∘ρ} {zs} pw″)
    where
      xs∘π ys∘ρ xs∘π∘ρ : Fin (ar σ) → A
      xs∘π   i = xs (π ⟨$⟩ʳ i)
      ys∘ρ   i = ys (ρ ⟨$⟩ʳ i)
      xs∘π∘ρ i = xs∘π (ρ ⟨$⟩ʳ i)

      pw″ : ∀ i → R″ (xs∘π∘ρ i) (zs i)
      pw″ i = R-trans (Pointwise-loop⁻ R refl {xs∘π} {ys} pw (ρ ⟨$⟩ʳ i))
                      (Pointwise-loop⁻ R′ refl {ys∘ρ} {zs} pw′ i)

  -- lifting up to symmetries is monotone in the relation
  Perm-mono : ∀ {r r′} {R : Rel A r} {R′ : Rel A r′} → R ⇒ R′ → Perm R ⇒ Perm R′
  Perm-mono R⇒R′ (π ∶ π∈G ▸ l) = π ∶ π∈G ▸ Lift-mono R⇒R′ l

  Perm-isEquivalence : ∀ {r} {R : Rel A r} → IsEquivalence R → IsEquivalence (Perm R)
  Perm-isEquivalence R-equiv = record
    { refl  = Perm-refl R.refl
    ; sym   = Perm-sym R.sym
    ; trans = Perm-trans R.trans
    }
    where module R = IsEquivalence R-equiv

------------------------------------------------------------------------
-- Corresponding positions
--
-- If Perm R t u, then every argument position i of t corresponds to an
-- argument position Perm-to P i of u, such that the arguments at i and
-- at Perm-to P i are related.  This correspondence is a bijection.

module _ {a r} {A : Set a} {R : Rel A r} where

  Perm-to : ∀ {t u} → Perm R t u → Fin (ar (proj₁ t)) → Fin (ar (proj₁ u))
  Perm-to (π ∶ _ ▸ l) i = cast (cong ar (Lift.symbol l)) (π ⟨$⟩ˡ i)

  Perm-to-rel : ∀ {t u} (P : Perm R t u) i → R (proj₂ t i) (proj₂ u (Perm-to P i))
  Perm-to-rel {σ , xs} {_ , ys} (π ∶ _ ▸ (q ▸ pw)) i =
    subst (λ j → R (xs j) (ys (cast (cong ar q) (π ⟨$⟩ˡ i)))) (inverseʳ π) (pw (π ⟨$⟩ˡ i))

  Perm-to-injective : ∀ {t u} (P : Perm R t u) {i j} → Perm-to P i ≡ Perm-to P j → i ≡ j
  Perm-to-injective (π ∶ _ ▸ (q ▸ _)) {i} {j} e =
    trans (sym (inverseʳ π))
      (trans (cong (π ⟨$⟩ʳ_)
               (trans (sym (cast-involutive (sym (cong ar q)) (cong ar q) (π ⟨$⟩ˡ i)))
                 (trans (cong (cast (sym (cong ar q))) e)
                        (cast-involutive (sym (cong ar q)) (cong ar q) (π ⟨$⟩ˡ j)))))
             (inverseʳ π))

  Perm-to-onto : ∀ {t u} (P : Perm R t u) j → Σ[ i ∈ Fin (ar (proj₁ t)) ] Perm-to P i ≡ j
  Perm-to-onto (π ∶ _ ▸ (q ▸ _)) j =
    π ⟨$⟩ʳ cast (sym (cong ar q)) j ,
    trans (cong (cast (cong ar q)) (inverseˡ π)) (cast-involutive (cong ar q) (sym (cong ar q)) j)

  -- relating other arguments along the same correspondence
  Perm-reindex : ∀ {b r′} {B : Set b} {R′ : Rel B r′} {σ σ′ xs ys} (P : Perm R (σ , xs) (σ′ , ys)) →
                 {xs′ : Fin (ar σ) → B} {ys′ : Fin (ar σ′) → B} →
                 (∀ i → R′ (xs′ i) (ys′ (Perm-to P i))) → Perm R′ (σ , xs′) (σ′ , ys′)
  Perm-reindex {R′ = R′} (π ∶ π∈G ▸ (q ▸ _)) {xs′} {ys′} h =
    π ∶ π∈G ▸ (q ▸ λ i → subst (λ k → R′ (xs′ (π ⟨$⟩ʳ i)) (ys′ (cast (cong ar q) k)))
                            (inverseˡ π) (h (π ⟨$⟩ʳ i)))

-- map preserves relations up to symmetries
Perm-map : ∀ {a b r r′} {A : Set a} {B : Set b} {R : Rel A r} {R′ : Rel B r′}
           {f g : A → B} → (∀ {x y} → R x y → R′ (f x) (g y)) →
           ∀ {t u} → Perm R t u → Perm R′ (map f t) (map g u)
Perm-map {R = R} {R′} {f} {g} h {_ , _} (π ∶ π∈G ▸ l) =
  π ∶ π∈G ▸ Lift-map {R = R} {R′ = R′} {f = f} {g = g} h l

------------------------------------------------------------------------
-- The analytic functor

module _ {c ℓ : Level} where

  A₀ : Setoid (s ⊔ c) (s ⊔ ℓ) → Setoid (s ⊔ c) (s ⊔ ℓ)
  A₀ X = record
    { Carrier       = Term X.Carrier
    ; _≈_           = Perm X._≈_
    ; isEquivalence = Perm-isEquivalence X.isEquivalence
    }
    where module X = Setoid X

  A₁ : {X Y : Setoid (s ⊔ c) (s ⊔ ℓ)} → Func X Y → Func (A₀ X) (A₀ Y)
  A₁ f = record
    { to   = map (f ⟨$⟩_)
    ; cong = Perm-map (Func.cong f)
    }

  A : Endofunctor (Setoids (s ⊔ c) (s ⊔ ℓ))
  A = record
    { F₀           = A₀
    ; F₁           = A₁
    ; identity     = λ {X} → Setoid.refl (A₀ X)
    ; homomorphism = λ {X} {Y} {Z} → Setoid.refl (A₀ Z)
    ; F-resp-≈     = λ {X} {Y} {f} {g} f≈g →
        Lift⇒Perm
          (Lift-map {R = Setoid._≈_ X} {R′ = Setoid._≈_ Y} {f = f ⟨$⟩_} {g = g ⟨$⟩_}
            (λ x≈y → Setoid.trans Y f≈g (Func.cong g x≈y)) (Setoid.refl (P.F₀ {c} {ℓ} X)))
    }

  -- the quotient map F_Σ ⇒ A_Σ, the identity on terms
  quotient : NaturalTransformation (P.F {c} {ℓ}) A
  quotient = record
    { η           = λ X → record { to = λ t → t ; cong = Lift⇒Perm }
    ; commute     = λ {X} {Y} f → Setoid.refl (A₀ Y)
    ; sym-commute = λ {X} {Y} f → Setoid.refl (A₀ Y)
    }
