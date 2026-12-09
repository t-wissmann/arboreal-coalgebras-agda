{-# OPTIONS --without-K --safe #-}

-- Trees for order-enriched functors (Definition def:tree of the
-- arboreal-coalgebras paper).
--
-- A pointed H-coalgebra (T , t , *) is a tree if it is reachable (see
-- PointedCoalgebra.IsReachable) and no pointed coalgebra (T , t̄ , *)
-- with the same carrier and point and strictly smaller structure
-- t̄ ⊏ t is reachable.
open import Level using (Level; _⊔_)
open import Categories.Category using (Category)
open import OrderEnrichedFunctor using (OrderEnrichedFunctor; module OrderEnriched)

module Tree.OrderEnriched
  {o ℓ e ℓ⊑ : Level} {𝒞 : Category o ℓ e}
  (H : OrderEnrichedFunctor 𝒞 ℓ⊑)
  (I : Category.Obj 𝒞)
  where

open import Data.Product using (_×_)
open import Relation.Nullary using (¬_)
open import Categories.Functor using (Functor)
open import Categories.Functor.Coalgebra using (F-Coalgebra-on)

open OrderEnriched H using (F; _⊑_)
open import PointedCoalgebra F I

private
  module 𝒞 = Category 𝒞
  module F = Functor F

open 𝒞 using (_⇒_; _≈_)

-- strictly smaller structure
infix 4 _⊏_
_⊏_ : ∀ {X Y} (f g : X ⇒ F.₀ Y) → Set (ℓ⊑ ⊔ e)
f ⊏ g = f ⊑ g × ¬ (f ≈ g)

-- the pointed coalgebra (T , t̄ , *): same carrier and point as T
_[α≔_] : (T : PointedCoalgebra) → F-Coalgebra-on F (PointedCoalgebra.A T) → PointedCoalgebra
T [α≔ t̄ ] = pointed (PointedCoalgebra.A T) t̄ (PointedCoalgebra.point T)

IsTree : PointedCoalgebra → Set (o ⊔ ℓ ⊔ e ⊔ ℓ⊑)
IsTree T =
  IsReachable T ×
  (∀ (t̄ : F-Coalgebra-on F T.A) → t̄ ⊏ T.α → ¬ IsReachable (T [α≔ t̄ ]))
  where module T = PointedCoalgebra T
