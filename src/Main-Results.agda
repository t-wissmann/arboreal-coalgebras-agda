

import Categories.Category

open import Level using (Level)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Decidable)
open import Signature using (Signature)

-- For a polynomial functor F_Σ, a pointed F_Σ-coalgebra (C , c , *) is
-- a tree in the sense of Tree.SplitEpi iff (C , γ ∘ c , *) is a tree in
-- the sense of Tree.OrderEnriched (Remark rem:old-def-of-tree); the
-- converse direction assumes decidable equality on C.
module _ {s : Level} (Sig : Signature s) {c ℓ : Level} where
  import Tree.Polynomial Sig {c} {ℓ} as TP
  open TP using (module PF; module SE; module OT; γ⟨_⟩)

  splitEpi⇒ordered : (T : PF.PointedCoalgebra)
                   → SE.IsTree T → OT.IsTree γ⟨ T ⟩
  splitEpi⇒ordered = TP.splitEpi⇒ordered

  ordered⇒splitEpi : (T : PF.PointedCoalgebra)
                   → Decidable (Setoid._≈_ (PF.PointedCoalgebra.A T))
                   → OT.IsTree γ⟨ T ⟩ → SE.IsTree T
  ordered⇒splitEpi = TP.ordered⇒splitEpi


