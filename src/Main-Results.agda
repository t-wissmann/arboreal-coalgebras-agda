open import Level using (Level; _⊔_)
open import Function.Bundles using (Func)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Decidable)
open import Categories.Category using (Category)
open import Categories.NaturalTransformation using (NaturalTransformation)
open import Categories.Category.Instance.Setoids using (Setoids)
open import AnalyticSignature using (AnalyticSignature)

module Main-Results where

-- For an analytic functor A_Σ (in particular, a polynomial functor), a
-- pointed A_Σ-coalgebra (C , c , *) is a tree in the sense of
-- Tree.SplitEpi iff (C , σ ∘ c , *) is a tree in the sense of
-- Tree.OrderEnriched (Remark rem:old-def-of-tree), where
-- σ = ι ∘ γ : A_Σ → H⊤ and H⊤ is the ordered functor H_⊥ of the paper
-- (Functor.OrderedAnalyticCSL); the converse direction assumes
-- decidable equality on C.  See Tree.Analytical and
-- Tree.AnalyticalCSL; further results are in Minor-Results.
module _ {s : Level} (ASig : AnalyticSignature s) {c ℓ : Level} where
  open import Functor.Analytic ASig using (A; signature)
  open import Tree.Paths signature {c} {ℓ} using (𝟙)
  import PointedCoalgebra
  import Tree.SplitEpi
  import Tree.OrderEnriched
  import Tree.Analytical ASig {c} {ℓ} as TA

  -- the category Setoids, on which A_Σ and H⊤ act
  𝒮 : Category _ _ _
  𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)

  -- pointed A_Σ-coalgebras (point: 𝟙 ⇒ C)
  module PA = PointedCoalgebra (A {c} {ℓ}) 𝟙

  -- split-epi trees: objects of the category Coalg_*(A_Σ) all of whose
  -- ingoing morphisms are split epi
  module SE = Tree.SplitEpi PA.PCoalgebras

  -- the ordered functor H⊤ (H_⊥ in the paper), with σ = ι ∘ γ : A_Σ → H⊤
  open import Functor.OrderedAnalyticCSL ASig using (H⊤; ordered⊤; σ)
  import Tree.AnalyticalCSL ASig {c} {ℓ} 𝟙 as TAC

  module PH⊤ = PointedCoalgebra (H⊤ {c} {ℓ}) 𝟙
  -- order trees: for the order-enriched functor H⊤ with point 𝟙
  module OT⊤ = Tree.OrderEnriched (ordered⊤ {c} {ℓ}) 𝟙

  -- (C , c , *) ↦ (C , σ_C ∘ c , *)
  σ⟨_⟩ : PA.PointedCoalgebra → PH⊤.PointedCoalgebra
  σ⟨ T ⟩ = PH⊤.pointed T.A (σ[ T.A ] ∘ T.α) T.point
    where
      module T = PA.PointedCoalgebra T
      open Category 𝒮 using (_∘_)
      σ[_] : (X : Setoid (s ⊔ c) (s ⊔ ℓ)) → Func _ _
      σ[_] = NaturalTransformation.η (σ {c} {ℓ})

  splitEpi⇒ordered⊤ : (T : PA.PointedCoalgebra)
                    → SE.IsTree T → OT⊤.IsTree σ⟨ T ⟩
  splitEpi⇒ordered⊤ T tree = TAC.tree⇒ (TA.γ⟨ T ⟩) (TA.splitEpi⇒ordered T tree)

  ordered⊤⇒splitEpi : (T : PA.PointedCoalgebra)
                    → Decidable (Setoid._≈_ (PA.PointedCoalgebra.A T))
                    → OT⊤.IsTree σ⟨ T ⟩ → SE.IsTree T
  ordered⊤⇒splitEpi T dec tree = TA.ordered⇒splitEpi T dec (TAC.tree⇐ (TA.γ⟨ T ⟩) tree)
