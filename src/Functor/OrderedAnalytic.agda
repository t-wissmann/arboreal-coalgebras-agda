{-# OPTIONS --without-K --safe #-}

-- For every analytic functor A_Σ, the functor
--
--   H = A_Σ ∘ (-)⊥ : Setoids → Setoids,
--   H X = ∐_{σ ∈ Σ} (X ⊥)^(ar σ) / G σ
--
-- is order-enriched.  This generalizes Functor.OrderedPolynomial,
-- which is the case of trivial groups G σ.  Each H Y is ordered by
-- lifting the flat order on Y ⊥ up to symmetries:
-- (σ , xs) ⊑ (σ′ , ys) iff σ = σ′ and there is π ∈ G σ with
-- xs (π i) ⊑ ys i for all i.  The hom-sets Setoids [ X , H Y ] are
-- ordered pointwise.
--
-- Antisymmetry needs a counting argument: if (σ , xs ∘ π) ⊑ (σ , ys)
-- and (σ , ys ∘ ρ) ⊑ (σ , xs), then xs and ys have the same number of
-- defined arguments (sums are invariant under permutations), so
-- xs ∘ π and ys agree on which arguments are ⊥.
open import Level using (Level; _⊔_)
open import AnalyticSignature using (AnalyticSignature)

module Functor.OrderedAnalytic
  {s : Level} (ASig : AnalyticSignature s)
  where

open import Data.Empty.Polymorphic using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Permutation using (_⟨$⟩ʳ_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; z≤n; s≤s)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; ≤-antisym; ≤-reflexive; +-mono-≤; +-cancelˡ-≤; +-cancelʳ-≤; +-0-commutativeMonoid)
open import Data.Product using (_,_)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor; Endofunctor; _∘F_)
open import Categories.Category.Instance.Setoids using (Setoids)

open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum; sum-permute)

open import Functor.Analytic ASig
  using (A; Perm; _∶_▸_; Perm-mono; Perm-trans; Perm-map;
         _▸_; Pointwise-loop⁺; Pointwise-loop⁻)
open import Functor.Maybe using (+⊥; map⊥; _≈⊥_; _⊑⊥_; ⊑⊥-isPartialOrder; map⊥-mono)
import OrderEnrichedFunctor.Pointwise

------------------------------------------------------------------------
-- Counting defined arguments

private
  def : ∀ {a} {X : Set a} → Maybe X → ℕ
  def (just _) = 1
  def nothing  = 0

  sum-mono : ∀ {k} {f g : Fin k → ℕ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
  sum-mono {zero}  _ = z≤n
  sum-mono {suc k} h = +-mono-≤ (h zero) (sum-mono (λ i → h (suc i)))

  -- if f ≤ g pointwise and the sums agree, then f = g
  sum-tight : ∀ {k} {f g : Fin k → ℕ} → (∀ i → f i ≤ g i) → sum g ≤ sum f → ∀ i → f i ≡ g i
  sum-tight {suc k} {f} {g} h le zero =
    ≤-antisym (h zero) (+-cancelʳ-≤ (sum (λ i → g (suc i))) (g zero) (f zero)
      (≤-trans le (+-mono-≤ (≤-refl {f zero}) (sum-mono (λ i → h (suc i))))))
  sum-tight {suc k} {f} {g} h le (suc i) =
    sum-tight (λ j → h (suc j))
      (+-cancelˡ-≤ (g zero) (sum (λ j → g (suc j))) (sum (λ j → f (suc j)))
        (≤-trans le (+-mono-≤ (h zero) (≤-refl {sum (λ j → f (suc j))}))))
      i

module _ {c ℓ} (Y : Setoid c ℓ) where
  private
    def-mono : ∀ {x y} → _⊑⊥_ Y x y → def x ≤ def y
    def-mono {nothing}           _ = z≤n
    def-mono {just _} {just _}   _ = ≤-refl
    def-mono {just _} {nothing}  e = ⊥-elim e

    def-tight : ∀ {x y} → _⊑⊥_ Y x y → def x ≡ def y → _≈⊥_ Y x y
    def-tight {nothing} {nothing} _ _  = _
    def-tight {nothing} {just _}  _ ()
    def-tight {just _}  {just _}  e _  = e
    def-tight {just _}  {nothing} e _  = ⊥-elim e

  -- the flat order lifted up to symmetries is antisymmetric
  Perm-⊑⊥-antisym : ∀ {t u} → Perm (_⊑⊥_ Y) t u → Perm (_⊑⊥_ Y) u t → Perm (_≈⊥_ Y) t u
  Perm-⊑⊥-antisym {σ , xs} {_ , ys} (π ∶ π∈G ▸ (refl ▸ pw)) (ρ ∶ _ ▸ (q ▸ pw′)) =
    π ∶ π∈G ▸ (refl ▸ Pointwise-loop⁺ (_≈⊥_ Y) refl {xs∘π} {ys}
                        (λ i → def-tight (le i) (tight i)))
    where
      xs∘π ys∘ρ : Fin _ → Maybe (Setoid.Carrier Y)
      xs∘π i = xs (π ⟨$⟩ʳ i)
      ys∘ρ i = ys (ρ ⟨$⟩ʳ i)

      le : ∀ i → _⊑⊥_ Y (xs∘π i) (ys i)
      le = Pointwise-loop⁻ (_⊑⊥_ Y) refl {xs∘π} {ys} pw

      le′ : ∀ i → _⊑⊥_ Y (ys∘ρ i) (xs i)
      le′ = Pointwise-loop⁻ (_⊑⊥_ Y) q {ys∘ρ} {xs} pw′

      weight : sum (λ i → def (ys i)) ≤ sum (λ i → def (xs∘π i))
      weight = ≤-trans (≤-reflexive (sum-permute (λ i → def (ys i)) ρ))
                 (≤-trans (sum-mono (λ i → def-mono (le′ i)))
                   (≤-reflexive (sum-permute (λ i → def (xs i)) π)))

      tight : ∀ i → def (xs∘π i) ≡ def (ys i)
      tight = sum-tight (λ i → def-mono (le i)) weight

module _ {c ℓ : Level} where

  private
    𝒮 : Category _ _ _
    𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)

  -- the functor
  H : Endofunctor 𝒮
  H = A {c} {ℓ} ∘F +⊥

  private
    module H = Functor H

  ----------------------------------------------------------------------
  -- The order on H Y

  module _ (Y : Setoid (s ⊔ c) (s ⊔ ℓ)) where

    infix 4 _⊑H_
    _⊑H_ : Rel (Setoid.Carrier (H.₀ Y)) (s ⊔ ℓ)
    _⊑H_ = Perm (_⊑⊥_ Y)

    ⊑H-isPartialOrder : IsPartialOrder (Setoid._≈_ (H.₀ Y)) _⊑H_
    ⊑H-isPartialOrder = record
      { isPreorder = record
        { isEquivalence = Setoid.isEquivalence (H.₀ Y)
        ; reflexive     = Perm-mono (λ {x} {y} → ⊑⊥.reflexive {x} {y})
        ; trans         = Perm-trans (λ {x} {y} {z} → ⊑⊥.trans {x} {y} {z})
        }
      ; antisym    = Perm-⊑⊥-antisym Y
      }
      where
        module ⊑⊥ = IsPartialOrder (⊑⊥-isPartialOrder Y)

  -- H k is monotone
  H₁-mono : ∀ {Y Y′ : Setoid (s ⊔ c) (s ⊔ ℓ)} (k : Func Y Y′) {t u} →
            _⊑H_ Y t u → _⊑H_ Y′ (H.₁ k ⟨$⟩ t) (H.₁ k ⟨$⟩ u)
  H₁-mono {Y} {Y′} k =
    Perm-map {R = _⊑⊥_ Y} {R′ = _⊑⊥_ Y′} {f = map⊥ k ⟨$⟩_} {g = map⊥ k ⟨$⟩_}
      (λ {x} {y} → map⊥-mono k {x} {y})

  ----------------------------------------------------------------------
  -- H is order-enriched, with the pointwise order on the hom-sets
  -- Setoids [ X , H Y ]

  open OrderEnrichedFunctor.Pointwise H _⊑H_ ⊑H-isPartialOrder H₁-mono public
    using (Hom-poset; Hom-⊑; ordered)
