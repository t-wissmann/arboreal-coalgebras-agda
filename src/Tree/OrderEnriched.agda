{-# OPTIONS --without-K --safe #-}

-- Trees for order-enriched functors (Definition def:tree of the
-- arboreal-coalgebras paper).
--
-- A pointed H-coalgebra (T , t , *) is a tree if it is reachable (see
-- PointedCoalgebra.IsReachable) and no pointed coalgebra (T , t′ , *)
-- with the same carrier and point and strictly smaller structure
-- t′ ⊏ t is reachable.
--
-- We state this positively: t is minimal among the reachable
-- structures on (T , *), i.e. every reachable t′ ⊑ t satisfies t ⊑ t′.
-- This implies the formulation of the paper and is equivalent to it
-- classically.
open import Level using (Level; _⊔_)
open import Categories.Category using (Category)
open import OrderEnrichedFunctor using (OrderEnrichedFunctor; module OrderEnriched)

module Tree.OrderEnriched
  {o ℓ e ℓ⊑ : Level} {𝒞 : Category o ℓ e}
  (H : OrderEnrichedFunctor 𝒞 ℓ⊑)
  (I : Category.Obj 𝒞)
  where

open import Data.Product using (_×_)
open import Categories.Functor using (Functor)
open import Categories.Functor.Coalgebra using (F-Coalgebra-on)

open OrderEnriched H using (F; _⊑_)
open import PointedCoalgebra F I

private
  module F = Functor F

-- the pointed coalgebra (T , t′ , *): same carrier and point as T
_[α≔_] : (T : PointedCoalgebra) → F-Coalgebra-on F (PointedCoalgebra.A T) → PointedCoalgebra
T [α≔ t′ ] = pointed (PointedCoalgebra.A T) t′ (PointedCoalgebra.point T)

IsTree : PointedCoalgebra → Set (o ⊔ ℓ ⊔ e ⊔ ℓ⊑)
IsTree T =
  IsReachable T ×
  (∀ (t′ : F-Coalgebra-on F T.A) → IsReachable (T [α≔ t′ ]) → t′ ⊑ T.α → T.α ⊑ t′)
  where module T = PointedCoalgebra T
