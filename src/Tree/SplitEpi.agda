{-# OPTIONS --without-K --safe #-}

-- The coalgebraic notion of tree of Wißmann et al. [WKRT25], as used in
-- Remark rem:old-def-of-tree of the paper.
--
-- An object T of a category 𝒞 is a tree if every morphism into T is a
-- split epimorphism.  Instantiated with 𝒞 := PCoalgebras (from the
-- module PointedCoalgebra F I), a pointed F-coalgebra (T , t , *) is a
-- tree if every morphism h : (C , c , *) → (T , t , *) of pointed
-- coalgebras is a split epimorphism in PCoalgebras.  This needs no
-- order on F; it captures the tree-shaped coalgebras for analytic
-- (e.g. polynomial) functors, but for F = 𝒫 only the trivial one-node
-- tree [WKRT25, Ex. 5.17].
open import Level using (Level; _⊔_)
open import Categories.Category using (Category)

module Tree.SplitEpi
  {o ℓ e : Level} (𝒞 : Category o ℓ e)
  where

open import Data.Product using (Σ-syntax)

open Category 𝒞 using (Obj; _⇒_; _∘_; _≈_; id)

-- h is a split epimorphism
SplitEpi : {X Y : Obj} → X ⇒ Y → Set (ℓ ⊔ e)
SplitEpi {X} {Y} h = Σ[ s ∈ Y ⇒ X ] h ∘ s ≈ id

-- every ingoing morphism is a split epimorphism
IsTree : Obj → Set (o ⊔ ℓ ⊔ e)
IsTree T = ∀ {C : Obj} (h : C ⇒ T) → SplitEpi h
