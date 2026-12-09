{-# OPTIONS --without-K --safe #-}

-- The coalgebraic notion of tree of Wißmann et al. [WKRT25], as used in
-- Remark rem:old-def-of-tree of the paper.
--
-- A pointed F-coalgebra (T , t , *) is a tree if every morphism
-- h : (C , c , *) → (T , t , *) of pointed coalgebras is a split
-- epimorphism in PCoalgebras.  This needs no order on F; it captures
-- the tree-shaped coalgebras for analytic (e.g. polynomial) functors,
-- but for F = 𝒫 only the trivial one-node tree [WKRT25, Ex. 5.17].
open import Level using (Level; _⊔_)
open import Categories.Category using (Category)
open import Categories.Functor using (Endofunctor)

module Tree.SplitEpi
  {o ℓ e : Level} {𝒞 : Category o ℓ e}
  (F : Endofunctor 𝒞)
  (I : Category.Obj 𝒞)
  where

open import Data.Product using (Σ-syntax)

open import PointedCoalgebra F I

open Category PCoalgebras using (_⇒_; _∘_; _≈_; id)

-- h is a split epimorphism in PCoalgebras
SplitEpi : {X Y : PointedCoalgebra} → X ⇒ Y → Set (ℓ ⊔ e)
SplitEpi {X} {Y} h = Σ[ s ∈ Y ⇒ X ] h ∘ s ≈ id

-- every ingoing morphism is a split epimorphism
IsTree : PointedCoalgebra → Set (o ⊔ ℓ ⊔ e)
IsTree T = ∀ {C : PointedCoalgebra} (h : C ⇒ T) → SplitEpi h
