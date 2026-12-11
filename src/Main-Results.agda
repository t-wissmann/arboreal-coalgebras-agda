


open import Level using (Level; _⊔_)
open import Function.Bundles using (Func)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Decidable)
open import Categories.Category using (Category)
open import Categories.NaturalTransformation using (NaturalTransformation)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Signature using (Signature)
open import AnalyticSignature using (AnalyticSignature)

module Main-Results where

-- For an analytic functor A_Σ, a pointed A_Σ-coalgebra (C , c , *) is
-- a tree in the sense of Tree.SplitEpi iff (C , γ ∘ c , *) is a tree in
-- the sense of Tree.OrderEnriched, for H = A_Σ ∘ (-)⊥ ordered up to the
-- symmetries of A_Σ (Functor.OrderedAnalytic); the converse direction
-- assumes decidable equality on C (Tree.Analytical).  The same holds for
-- the variant H⊤ of H (Functor.OrderedAnalyticCSL, Tree.AnalyticalCSL).
--
-- Polynomial functors are the analytic functors with trivial symmetry
-- groups; for them, the results are also stated below with F_Σ itself.
module Analytic {s : Level} (ASig : AnalyticSignature s) {c ℓ : Level} where
  open import Functor.Analytic ASig using (A; signature)
  open import Functor.OrderedAnalytic ASig using (H; ordered)
  open import Functor.Maybe using (γ)
  open import Tree.Paths signature {c} {ℓ} using (𝟙)
  import PointedCoalgebra
  import Tree.SplitEpi
  import Tree.OrderEnriched
  import Tree.Analytical ASig {c} {ℓ} as TA

  -- the category Setoids, on which A_Σ and H = A_Σ ∘ (-)⊥ act
  𝒮 : Category _ _ _
  𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)

  -- pointed A_Σ-coalgebras and pointed H-coalgebras (point: 𝟙 ⇒ C)
  module PA = PointedCoalgebra (A {c} {ℓ}) 𝟙
  module PH = PointedCoalgebra (H {c} {ℓ}) 𝟙

  -- split-epi trees: objects of the category Coalg_*(A_Σ) all of whose
  -- ingoing morphisms are split epi
  module SE = Tree.SplitEpi PA.PCoalgebras

  -- order trees: for the order-enriched functor H with point 𝟙
  module OT = Tree.OrderEnriched (ordered {c} {ℓ}) 𝟙

  -- (C , c , *) ↦ (C , γ_C ∘ c , *)
  γ⟨_⟩ : PA.PointedCoalgebra → PH.PointedCoalgebra
  γ⟨ T ⟩ = PH.pointed T.A (γ[ T.A ] ∘ T.α) T.point
    where
      module T = PA.PointedCoalgebra T
      open Category 𝒮 using (_∘_)
      γ[_] : (X : Setoid (s ⊔ c) (s ⊔ ℓ)) → Func _ _
      γ[_] = NaturalTransformation.η (γ (A {c} {ℓ}))

  splitEpi⇒ordered : (T : PA.PointedCoalgebra)
                   → SE.IsTree T → OT.IsTree γ⟨ T ⟩
  splitEpi⇒ordered = TA.splitEpi⇒ordered

  ordered⇒splitEpi : (T : PA.PointedCoalgebra)
                   → Decidable (Setoid._≈_ (PA.PointedCoalgebra.A T))
                   → OT.IsTree γ⟨ T ⟩ → SE.IsTree T
  ordered⇒splitEpi = TA.ordered⇒splitEpi

  -- the variant H⊤, with σ = ι ∘ γ : A_Σ → H⊤
  open import Functor.OrderedAnalyticCSL ASig using (H⊤; ordered⊤; σ)
  import Tree.AnalyticalCSL ASig {c} {ℓ} 𝟙 as TAC

  module PH⊤ = PointedCoalgebra (H⊤ {c} {ℓ}) 𝟙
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

-- For a polynomial functor F_Σ, a pointed F_Σ-coalgebra (C , c , *) is
-- a tree in the sense of Tree.SplitEpi iff (C , γ ∘ c , *) is a tree in
-- the sense of Tree.OrderEnriched (Remark rem:old-def-of-tree); the
-- converse direction assumes decidable equality on C.
module _ {s : Level} (Sig : Signature s) {c ℓ : Level} where
  open import Functor.Polynomial Sig using (F)
  open import Functor.OrderedPolynomial Sig using (H; ordered)
  open import Functor.Maybe using (γ)
  open import Tree.Paths Sig {c} {ℓ} using (𝟙)
  import PointedCoalgebra
  import Tree.SplitEpi
  import Tree.OrderEnriched
  import Tree.Polynomial Sig {c} {ℓ} as TP

  -- the category Setoids, on which F_Σ and H = F_Σ ∘ (-)⊥ act
  𝒮 : Category _ _ _
  𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)

  -- pointed F_Σ-coalgebras and pointed H-coalgebras (point: 𝟙 ⇒ C)
  module PF = PointedCoalgebra (F {c} {ℓ}) 𝟙
  module PH = PointedCoalgebra (H {c} {ℓ}) 𝟙

  -- split-epi trees: objects of the category Coalg_*(F_Σ) all of whose
  -- ingoing morphisms are split epi
  module SE = Tree.SplitEpi PF.PCoalgebras

  -- order trees: for the order-enriched functor H with point 𝟙
  module OT = Tree.OrderEnriched (ordered {c} {ℓ}) 𝟙

  -- (C , c , *) ↦ (C , γ_C ∘ c , *)
  γ⟨_⟩ : PF.PointedCoalgebra → PH.PointedCoalgebra
  γ⟨ T ⟩ = PH.pointed T.A (γ[ T.A ] ∘ T.α) T.point
    where
      module T = PF.PointedCoalgebra T
      open Category 𝒮 using (_∘_)
      γ[_] : (X : Setoid (s ⊔ c) (s ⊔ ℓ)) → Func _ _
      γ[_] = NaturalTransformation.η (γ (F {c} {ℓ}))

  splitEpi⇒ordered : (T : PF.PointedCoalgebra)
                   → SE.IsTree T → OT.IsTree γ⟨ T ⟩
  splitEpi⇒ordered = TP.splitEpi⇒ordered

  ordered⇒splitEpi : (T : PF.PointedCoalgebra)
                   → Decidable (Setoid._≈_ (PF.PointedCoalgebra.A T))
                   → OT.IsTree γ⟨ T ⟩ → SE.IsTree T
  ordered⇒splitEpi = TP.ordered⇒splitEpi

  -- The same holds for the variant H⊤ of H in which all all-bottom
  -- terms (in particular all nullary symbols) are identified and a top
  -- element is added (H_⊥ in Remark rem:old-def-of-tree), with the
  -- natural transformation σ = ι ∘ γ : F_Σ → H⊤ in place of γ.  This
  -- reduces to the above, because trees for H and H⊤ agree along
  -- ι : H → H⊤ (Tree.PolynomialCSL).
  open import Functor.OrderedPolynomialCSL Sig using (H⊤; ordered⊤; σ)
  import Tree.PolynomialCSL Sig {c} {ℓ} 𝟙 as TPC

  module PH⊤ = PointedCoalgebra (H⊤ {c} {ℓ}) 𝟙
  module OT⊤ = Tree.OrderEnriched (ordered⊤ {c} {ℓ}) 𝟙

  -- (C , c , *) ↦ (C , σ_C ∘ c , *)
  σ⟨_⟩ : PF.PointedCoalgebra → PH⊤.PointedCoalgebra
  σ⟨ T ⟩ = PH⊤.pointed T.A (σ[ T.A ] ∘ T.α) T.point
    where
      module T = PF.PointedCoalgebra T
      open Category 𝒮 using (_∘_)
      σ[_] : (X : Setoid (s ⊔ c) (s ⊔ ℓ)) → Func _ _
      σ[_] = NaturalTransformation.η (σ {c} {ℓ})

  splitEpi⇒ordered⊤ : (T : PF.PointedCoalgebra)
                    → SE.IsTree T → OT⊤.IsTree σ⟨ T ⟩
  splitEpi⇒ordered⊤ T tree = TPC.tree⇒ (TP.γ⟨ T ⟩) (TP.splitEpi⇒ordered T tree)

  ordered⊤⇒splitEpi : (T : PF.PointedCoalgebra)
                    → Decidable (Setoid._≈_ (PF.PointedCoalgebra.A T))
                    → OT⊤.IsTree σ⟨ T ⟩ → SE.IsTree T
  ordered⊤⇒splitEpi T dec tree = TP.ordered⇒splitEpi T dec (TPC.tree⇐ (TP.γ⟨ T ⟩) tree)
