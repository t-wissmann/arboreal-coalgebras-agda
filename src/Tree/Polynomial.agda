{-# OPTIONS --without-K --safe #-}

-- For polynomial functors, the two notions of tree agree
-- (Remark rem:old-def-of-tree of the paper).
--
-- Let F = F_Σ be a polynomial functor, H = F ∘ (-)⊥ the order-enriched
-- functor from Functor.OrderedPolynomial and γ : F → H the natural
-- transformation from Functor.Maybe (γ_X = F η⊥_X).  A pointed
-- F-coalgebra (C , c , *) induces the pointed H-coalgebra
-- γ⟨ C , c , * ⟩ = (C , γ_C ∘ c , *).  Then:
--
--   splitEpi⇒ordered: if (C , c , *) is a tree in the sense of
--     Tree.SplitEpi (every ingoing morphism is split epi), then
--     γ⟨ C , c , * ⟩ is a tree in the sense of Tree.OrderEnriched.
--
--   ordered⇒splitEpi: conversely, provided that the equality on C is
--     decidable.
--
-- Both directions go via paths (Tree.Paths).
--
-- ⇒: The paths in (C , c , *) form a pointed coalgebra (Path-coalgebra),
--    and taking the end of a path is a coalgebra morphism into C.  A
--    section of it assigns to every node one path, and every path is
--    the one assigned to its end (Section.unique).  So every node has
--    a path (reachability), and paths are unique.  If t′ ⊑ γ ∘ c
--    replaced a child y of x by ⊥ and was still reachable, then y
--    would have a t′-path, and also the path through x: two paths.
--
-- ⇐: Reachability gives a path to every node.  To make the choice of
--    paths respect ≈, they must be unique up to ≈ (Ordered.unique).
--    Given two different paths into a node, we find a path p and an
--    edge e = (x′ , n′) into the same node that p does not use.  The
--    structure t′ is γ ∘ c with e deleted.  It is still reachable:
--    every path that uses e can be rerouted through p.  Since
--    t′ ⊏ γ ∘ c, this contradicts minimality.  Defining t′ requires
--    deciding x ≈ x′, which is where decidability is needed.
--    Given unique paths, a section of h : (D , d , *) → (C , c , *)
--    maps a node y to the end of the path to y, walked in D.
open import Level using (Level; _⊔_)
open import Signature using (Signature)

module Tree.Polynomial
  {s : Level} (Sig : Signature s) {c ℓ : Level}
  where

open import Level using (lift; lower) renaming (Lift to ↑)
open import Data.Empty using () renaming (⊥ to ⊥₀; ⊥-elim to ⊥₀-elim)
open import Data.Empty.Polymorphic using (⊥-elim) renaming (⊥ to Empty)
open import Data.Nat using (ℕ; zero; suc; _<_; s≤s; z≤n; _≟_)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n; ≤-<-trans)
open import Data.Fin using (Fin; toℕ; cast)
open import Data.Fin.Properties using (toℕ-cast)
open import Data.List using (List; []; _∷_; length)
open import Data.List.Properties using (≡-dec)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_; mk⇔)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (_×-dec_)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)
open import Categories.NaturalTransformation using (NaturalTransformation)
open import Categories.Category.Instance.Setoids using (Setoids)

open import Functor.Polynomial Sig using (F; Term; Lift; _▸_; ar; Pointwise-loop⁺)
open import Functor.Maybe using (_≈⊥_; ≈⊥-refl; ≈⊥-sym; ≈⊥-trans; _⊑⊥_; map⊥; γ)
open import Functor.OrderedPolynomial Sig using (H; _⊑H_; ⊑H-isPartialOrder; ordered)
open import Tree.Paths Sig {c} {ℓ}
import PointedCoalgebra
import Tree.SplitEpi
import Tree.OrderEnriched

private
  𝒮 : Category _ _ _
  𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)
  module 𝒮 = Category 𝒮
  module F = Functor (F {c} {ℓ})
  module H = Functor (H {c} {ℓ})

  γ[_] : (X : Setoid (s ⊔ c) (s ⊔ ℓ)) → Func (F.₀ X) (H.₀ X)
  γ[_] = NaturalTransformation.η (γ (F {c} {ℓ}))

-- pointed F- and H-coalgebras, and the two notions of tree
module PF = PointedCoalgebra (F {c} {ℓ}) 𝟙
module PH = PointedCoalgebra (H {c} {ℓ}) 𝟙
module SE = Tree.SplitEpi PF.PCoalgebras
module OT = Tree.OrderEnriched (ordered {c} {ℓ}) 𝟙

-- (C , c , *) ↦ (C , γ_C ∘ c , *)
γ⟨_⟩ : PF.PointedCoalgebra → PH.PointedCoalgebra
γ⟨ T ⟩ = PH.pointed T.A (γ[ T.A ] 𝒮.∘ T.α) T.point
  where module T = PF.PointedCoalgebra T

module _ (T : PF.PointedCoalgebra) where
  private
    module T  = PF.PointedCoalgebra T
    module C  = Setoid T.A
    module FC = Setoid (F.₀ T.A)
    module HC = Setoid (H.₀ T.A)
    module ⊑H = IsPartialOrder (⊑H-isPartialOrder {c} {ℓ} T.A)

    c₀ : C.Carrier → Term C.Carrier
    c₀ = T.α ⟨$⟩_

    U : PH.PointedCoalgebra
    U = γ⟨ T ⟩

    u : Func T.A (H.₀ T.A)
    u = PH.PointedCoalgebra.α U

    r : C.Carrier
    r = T.point ⟨$⟩ tt

    W : List ℕ → Maybe C.Carrier
    W = walkT U

    infix 4 _≈⊥C_
    _≈⊥C_ : Maybe C.Carrier → Maybe C.Carrier → Set (s ⊔ ℓ)
    _≈⊥C_ = _≈⊥_ T.A

    ≡⇒≈⊥ : ∀ {w w′} → w ≡ w′ → w ≈⊥C w′
    ≡⇒≈⊥ {w} refl = ≈⊥-refl T.A {w}

    -- the arguments of u x are those of c x
    child-u : ∀ x (i : Fin (ar (proj₁ (c₀ x)))) → child (u ⟨$⟩ x) (toℕ i) ≡ just (proj₂ (c₀ x) i)
    child-u x i = lookup-toℕ (λ j → just (proj₂ (c₀ x) j)) i

    path-child : ∀ ns {x} → W ns ≈⊥C just x → ∀ i → W (toℕ i ∷ ns) ≈⊥C just (proj₂ (c₀ x) i)
    path-child ns {x} e i =
      ≈⊥-trans T.A {W (toℕ i ∷ ns)} {child (u ⟨$⟩ x) (toℕ i)} {just (proj₂ (c₀ x) i)}
        (step-cong T.A u (toℕ i) {W ns} {just x} e) (≡⇒≈⊥ (child-u x i))

  ----------------------------------------------------------------------
  -- The coalgebra of paths

  private
    PNode : Set (s ⊔ c)
    PNode = Σ[ ns ∈ List ℕ ] Σ[ y ∈ C.Carrier ] W ns ≡ just y

    PNodes : Setoid (s ⊔ c) (s ⊔ ℓ)
    PNodes = record
      { Carrier       = PNode
      ; _≈_           = λ a b → ↑ (s ⊔ ℓ) (proj₁ a ≡ proj₁ b)
      ; isEquivalence = record
        { refl  = lift refl
        ; sym   = λ e → lift (sym (lower e))
        ; trans = λ e e′ → lift (trans (lower e) (lower e′))
        }
      }

    end-cong : ∀ {a b : PNode} → ↑ (s ⊔ ℓ) (proj₁ a ≡ proj₁ b) → proj₁ (proj₂ a) C.≈ proj₁ (proj₂ b)
    end-cong {ns , y , p} {ns′ , y′ , p′} (lift refl) = C.reflexive (just-injective (trans (sym p) p′))

    endF : Func PNodes T.A
    endF = record { to = λ a → proj₁ (proj₂ a) ; cong = λ {a} {b} → end-cong {a} {b} }

    child-path : ∀ ns {y} → W ns ≡ just y → ∀ i → W (toℕ i ∷ ns) ≡ just (proj₂ (c₀ y) i)
    child-path ns {y} p i = trans (cong (step (u ⟨$⟩_) (toℕ i)) p) (child-u y i)

    δ₀ : PNode → Term PNode
    δ₀ (ns , y , p) = proj₁ (c₀ y) , λ i → toℕ i ∷ ns , proj₂ (c₀ y) i , child-path ns p i

    δ-cong : ∀ {a b : PNode} → ↑ (s ⊔ ℓ) (proj₁ a ≡ proj₁ b) → Setoid._≈_ (F.₀ PNodes) (δ₀ a) (δ₀ b)
    δ-cong {ns , y , p} {ns′ , y′ , p′} (lift refl)
      with Func.cong T.α (C.reflexive (just-injective (trans (sym p) p′)))
    ... | q ▸ _ = q ▸ λ i → lift (cong (_∷ ns) (sym (toℕ-cast (cong ar q) i)))

    Path-coalgebra : PF.PointedCoalgebra
    Path-coalgebra = PF.pointed PNodes (record { to = δ₀ ; cong = δ-cong })
                                       (record { to = λ _ → [] , r , refl ; cong = λ _ → lift refl })

    end : PF.PointedCoalgebra-Morphism Path-coalgebra T
    end = record
      { morphism        = record { f = endF ; commutes = λ {a} → FC.refl {c₀ (proj₁ (proj₂ a))} }
      ; preserves-point = C.refl
      }

  -- a section of end picks the unique path to each node
  module Section (sec : SE.SplitEpi end) where
    private
      sm = proj₁ sec
      module sm = PF.PointedCoalgebra-Morphism sm

    s₀ : C.Carrier → List ℕ
    s₀ y = proj₁ (sm.f ⟨$⟩ y)

    s-cong : ∀ {y y′} → y C.≈ y′ → s₀ y ≡ s₀ y′
    s-cong e = lower (Func.cong sm.f e)

    -- s₀ y is a path to y
    s-path : ∀ y → W (s₀ y) ≈⊥C just y
    s-path y = subst (_≈⊥C just y) (sym (proj₂ (proj₂ (sm.f ⟨$⟩ y)))) (proj₂ sec {y})

    -- every path to y is s₀ y
    unique : ∀ ns {y} → W ns ≈⊥C just y → s₀ y ≡ ns
    unique [] e = trans (s-cong (C.sym e)) (lower sm.preserves-point)
    unique (n ∷ ms) {y} e with step-inv T.A (u ⟨$⟩_) n (W ms) e
    ... | x , ex , ey with lookup-just T.A (proj₂ (c₀ x)) n ey
    ...   | i , i≡n , xi≈y with Setoid.sym (F.₀ PNodes) (sm.commutes {x})
    ...     | _ ▸ pw = trans (s-cong (C.sym xi≈y))
                         (trans (lower (pw i))
                           (cong₂ _∷_ (trans (toℕ-cast _ i) i≡n) (unique ms ex)))

  ----------------------------------------------------------------------
  -- Split-epi trees are order trees

  splitEpi⇒ordered : SE.IsTree T → OT.IsTree U
  splitEpi⇒ordered tree = paths⇒reachable U (λ y → s₀ y , s-path y) , minimal
    where
      open Section (tree end)

      up : ∀ w w′ {y} → w ≈⊥C just y → _⊑⊥_ T.A w w′ → w′ ≈⊥C just y
      up (just a) (just b) e a≈b = C.trans (C.sym a≈b) e
      up nothing  _        e _   = ⊥-elim e
      up (just _) nothing  _ a⊑ = ⊥-elim a⊑

      upgrade : ∀ w {b} → _⊑⊥_ T.A w (just b) → (w ≡ nothing → ⊥₀) → w ≈⊥C just b
      upgrade nothing  _ h = ⊥₀-elim (h refl)
      upgrade (just _) e _ = e

      minimal : ∀ t′ → PH.IsReachable (U OT.[α≔ t′ ]) →
                (∀ x → _⊑H_ {c} {ℓ} T.A (t′ ⟨$⟩ x) (u ⟨$⟩ x)) →
                (∀ x → _⊑H_ {c} {ℓ} T.A (u ⟨$⟩ x) (t′ ⟨$⟩ x))
      minimal t′ reach le x with le x
      ... | q ▸ pw = ⊑H.reflexive (HC.sym (q ▸ λ i → upgrade (proj₂ (t′ ⟨$⟩ x) i) (pw i) (no⊥ x i)))
        where
          U′ = U OT.[α≔ t′ ]
          W′ = walkT U′
          path′ = reachable⇒paths U′ reach

          W′⊑W : ∀ ns → _⊑⊥_ T.A (W′ ns) (W ns)
          W′⊑W = walk-sim (_⊑⊥_ T.A) C.refl stp
            where
              stp : ∀ n {w w′} → _⊑⊥_ T.A w w′ → _⊑⊥_ T.A (step (t′ ⟨$⟩_) n w) (step (u ⟨$⟩_) n w′)
              stp n {nothing} {_}       _ = tt
              stp n {just _}  {nothing} e = ⊥-elim e
              stp n {just x}  {just x′} e =
                child-Lift (_⊑⊥_ T.A) tt (⊑H.trans (le x) (⊑H.reflexive (Func.cong u e))) n

          -- t′-paths are paths
          to-path : ∀ ns {y} → W′ ns ≈⊥C just y → W ns ≈⊥C just y
          to-path ns e = up (W′ ns) (W ns) e (W′⊑W ns)

          -- t′ x has no ⊥ argument
          no⊥ : ∀ x (i : Fin (ar (proj₁ (t′ ⟨$⟩ x)))) → proj₂ (t′ ⟨$⟩ x) i ≡ nothing → ⊥₀
          no⊥ x i eq with le x
          ... | q ▸ _ = ⊥-elim contra
            where
              n   = toℕ i
              j   = cast (cong ar q) i
              y   = proj₂ (c₀ x) j
              nsx = proj₁ (path′ x)
              nsy = proj₁ (path′ y)

              -- n ∷ nsx is a path to y
              n∷nsx : W (n ∷ nsx) ≈⊥C just y
              n∷nsx = subst (λ k → W (k ∷ nsx) ≈⊥C just y) (toℕ-cast _ i)
                        (path-child nsx (to-path nsx (proj₂ (path′ x))) j)

              nsy≡ : nsy ≡ n ∷ nsx
              nsy≡ = trans (sym (unique nsy (to-path nsy (proj₂ (path′ y))))) (unique (n ∷ nsx) n∷nsx)

              contra = ≈⊥-trans T.A {just y} {W′ (n ∷ nsx)} {nothing}
                         (≈⊥-sym T.A {W′ (n ∷ nsx)} {just y} (subst (λ ns → W′ ns ≈⊥C just y) nsy≡ (proj₂ (path′ y))))
                         (≈⊥-trans T.A {W′ (n ∷ nsx)} {child (t′ ⟨$⟩ x) n} {nothing}
                           (step-cong T.A t′ n {W′ nsx} {just x} (proj₂ (path′ x)))
                           (≡⇒≈⊥ (trans (lookup-toℕ (proj₂ (t′ ⟨$⟩ x)) i) eq)))

  ----------------------------------------------------------------------
  -- Order trees with decidable equality are split-epi trees

  module Ordered (dec : Decidable C._≈_) (tree : OT.IsTree U) where
    private
      path = reachable⇒paths U (proj₁ tree)
      minimal = proj₂ tree

    -- deleting the edge (x′ , n′) from γ ∘ c
    module Cut (x′ : C.Carrier) (n′ : ℕ) where

      -- the step m after the path r uses the edge
      Hit : List ℕ → ℕ → Set (s ⊔ ℓ)
      Hit r m = W r ≈⊥C just x′ × m ≡ n′

      hit? : ∀ r m → Dec (Hit r m)
      hit? r m = at-x′? (W r) ×-dec (m ≟ n′)
        where
          at-x′? : (w : Maybe C.Carrier) → Dec (w ≈⊥C just x′)
          at-x′? nothing  = no ⊥-elim
          at-x′? (just z) = dec z x′

      Avoids : List ℕ → Set (s ⊔ ℓ)
      Avoids []      = ⊤
      Avoids (m ∷ r) = ¬ Hit r m × Avoids r

      LastOK : List ℕ → Set (s ⊔ ℓ)
      LastOK []      = ⊤
      LastOK (m ∷ r) = ¬ Hit r m

      -- either r avoids the edge, or it uses it after a shorter path r₀
      findHit : ∀ r → Avoids r ⊎ Σ[ r₀ ∈ List ℕ ] (length r₀ < length r × W r₀ ≈⊥C just x′)
      findHit []      = inj₁ tt
      findHit (m ∷ r) with hit? r m
      ... | yes (h , _) = inj₂ (r , ≤-refl , h)
      ... | no ¬h with findHit r
      ...   | inj₁ av             = inj₁ (¬h , av)
      ...   | inj₂ (r₀ , lt , h) = inj₂ (r₀ , m≤n⇒m≤1+n lt , h)

      private
        cut : ∀ {p} {P : Set p} → Dec P → C.Carrier → Maybe C.Carrier
        cut (yes _) _ = nothing
        cut (no _)  a = just a

        cut-cong : ∀ {p q} {P : Set p} {Q : Set q} (d : Dec P) (d′ : Dec Q) →
                   (P → Q) → (Q → P) → ∀ {a b} → a C.≈ b → cut d a ≈⊥C cut d′ b
        cut-cong (yes _)  (yes _)  _ _ _ = tt
        cut-cong (no _)   (no _)   _ _ e = e
        cut-cong (yes p)  (no ¬q)  f _ _ = ⊥₀-elim (¬q (f p))
        cut-cong (no ¬p)  (yes q)  _ g _ = ⊥₀-elim (¬p (g q))

        cut-⊑ : ∀ {p} {P : Set p} (d : Dec P) a → _⊑⊥_ T.A (cut d a) (just a)
        cut-⊑ (yes _) a = tt
        cut-⊑ (no _)  a = C.refl

        cut-miss : ∀ {p} {P : Set p} (d : Dec P) {a} → ¬ P → cut d a ≡ just a
        cut-miss (yes p) ¬p = ⊥₀-elim (¬p p)
        cut-miss (no _)  _  = refl

        cut-hit : ∀ {p} {P : Set p} (d : Dec P) {a} → P → cut d a ≡ nothing
        cut-hit (yes _) _ = refl
        cut-hit (no ¬p) p = ⊥₀-elim (¬p p)

        hitN? : ∀ z m → Dec (z C.≈ x′ × m ≡ n′)
        hitN? z m = dec z x′ ×-dec (m ≟ n′)

        t₀ : C.Carrier → Term (Maybe C.Carrier)
        t₀ z = proj₁ (c₀ z) , λ j → cut (hitN? z (toℕ j)) (proj₂ (c₀ z) j)

        t-cong : ∀ {z z′} → z C.≈ z′ → t₀ z HC.≈ t₀ z′
        t-cong {z} {z′} e with Func.cong T.α e
        ... | q ▸ pw = q ▸ λ j →
          cut-cong (hitN? z (toℕ j)) (hitN? z′ (toℕ (cast (cong ar q) j)))
            (λ (a , b) → C.trans (C.sym e) a , trans (toℕ-cast _ j) b)
            (λ (a , b) → C.trans e a , trans (sym (toℕ-cast _ j)) b)
            (pw j)

      t′ : Func T.A (H.₀ T.A)
      t′ = record { to = t₀ ; cong = t-cong }

      private
        t′⊑u : ∀ z → _⊑H_ {c} {ℓ} T.A (t′ ⟨$⟩ z) (u ⟨$⟩ z)
        t′⊑u z = refl ▸ Pointwise-loop⁺ (_⊑⊥_ T.A) refl
                          {λ j → cut (hitN? z (toℕ j)) (proj₂ (c₀ z) j)}
                          {λ j → just (proj₂ (c₀ z) j)}
                          (λ j → cut-⊑ (hitN? z (toℕ j)) _)

        child-miss : ∀ z m → ¬ (z C.≈ x′ × m ≡ n′) → child (t₀ z) m ≡ child (u ⟨$⟩ z) m
        child-miss z m ¬h =
          lookup-ext {xs = proj₂ (t₀ z)} {ys = proj₂ (u ⟨$⟩ z)} m
            (λ j e → cut-miss (hitN? z (toℕ j)) {proj₂ (c₀ z) j} (λ (a , b) → ¬h (a , trans (sym e) b)))

        child-hit : child (t₀ x′) n′ ≡ nothing
        child-hit = trans (lookup-ext {xs = proj₂ (t₀ x′)} {ys = λ _ → nothing} n′
                             (λ j e → cut-hit (hitN? x′ (toℕ j)) {proj₂ (c₀ x′) j} (C.refl , e)))
                          (lookup-nothing {k = ar (proj₁ (c₀ x′))} n′)

        U′ = U OT.[α≔ t′ ]
        W′ = walkT U′

        step-miss : ∀ m w → ¬ (w ≈⊥C just x′ × m ≡ n′) → step t₀ m w ≈⊥C step (u ⟨$⟩_) m w
        step-miss m nothing  _  = tt
        step-miss m (just z) ¬h = ≡⇒≈⊥ (child-miss z m ¬h)

        avoids-ok : ∀ r → Avoids r → W′ r ≈⊥C W r
        avoids-ok []      _          = C.refl
        avoids-ok (m ∷ r) (¬h , av) =
          ≈⊥-trans T.A {W′ (m ∷ r)} {step t₀ m (W r)} {W (m ∷ r)}
            (step-cong T.A t′ m {W′ r} {W r} (avoids-ok r av)) (step-miss m (W r) ¬h)

      -- a path p into the target y of the edge that avoids the edge is
      -- impossible: rerouting through p makes t′ reachable
      contradiction : ∀ {y} → child (u ⟨$⟩ x′) n′ ≈⊥C just y →
                      ∀ p → W p ≈⊥C just y → Avoids p → ⊥₀
      contradiction {y} edge p pp av = ⊥-elim (absurd (child (u ⟨$⟩ x′) n′) edge
                                         (subst (_⊑⊥_ T.A (child (u ⟨$⟩ x′) n′)) child-hit
                                           (child-Lift (_⊑⊥_ T.A) tt (minimal t′ reach′ t′⊑u x′) n′)))
        where
          absurd : ∀ w → w ≈⊥C just y → _⊑⊥_ T.A w nothing → Empty {s ⊔ ℓ}
          absurd nothing  e _ = e
          absurd (just _) _ e = e

          W′p : W′ p ≈⊥C just y
          W′p = ≈⊥-trans T.A {W′ p} {W p} {just y} (avoids-ok p av) pp

          -- reroute every use of the edge through p
          avoid : List ℕ → List ℕ
          avoid []      = []
          avoid (m ∷ r) with hit? r m
          ... | yes _ = p
          ... | no _  = m ∷ avoid r

          avoid-ok : ∀ r → W′ (avoid r) ≈⊥C W r
          avoid-ok []      = C.refl
          avoid-ok (m ∷ r) with hit? r m
          ... | yes (h , m≡n′) =
            ≈⊥-trans T.A {W′ p} {just y} {W (m ∷ r)} W′p
              (≈⊥-sym T.A {W (m ∷ r)} {just y}
                (≈⊥-trans T.A {W (m ∷ r)} {child (u ⟨$⟩ x′) m} {just y}
                  (step-cong T.A u m {W r} {just x′} h)
                  (subst (λ k → child (u ⟨$⟩ x′) k ≈⊥C just y) (sym m≡n′) edge)))
          ... | no ¬h =
            ≈⊥-trans T.A {W′ (m ∷ avoid r)} {step t₀ m (W r)} {W (m ∷ r)}
              (step-cong T.A t′ m {W′ (avoid r)} {W r} (avoid-ok r)) (step-miss m (W r) ¬h)

          reach′ : PH.IsReachable U′
          reach′ = paths⇒reachable U′ λ z →
            avoid (proj₁ (path z)) ,
            ≈⊥-trans T.A {W′ (avoid (proj₁ (path z)))} {W (proj₁ (path z))} {just z}
              (avoid-ok (proj₁ (path z))) (proj₂ (path z))

    private
      -- a path p into y whose last edge is not the edge (x′ , n′) into y
      -- is impossible (by well-founded recursion on the length of p)
      solve : ∀ k p x′ n′ {y} → length p < k →
              child (u ⟨$⟩ x′) n′ ≈⊥C just y → W p ≈⊥C just y → Cut.LastOK x′ n′ p → ⊥₀
      solve (suc k) [] x′ n′ _ edge pp _ = Cut.contradiction x′ n′ edge [] pp tt
      solve (suc k) (m ∷ q) x′ n′ {y} (s≤s lt) edge pp last with Cut.findHit x′ n′ q
      ... | inj₁ av = Cut.contradiction x′ n′ edge (m ∷ q) pp (last , av)
      ... | inj₂ (r₀ , lt₀ , h) with step-inv T.A (u ⟨$⟩_) m (W q) pp
      ...   | x , qx , edge-x = solve k (n′ ∷ r₀) x m (≤-<-trans lt₀ lt) edge-x p₀ last₀
        where
          -- p used the edge (x′ , n′) after r₀; the last edge of p is (x , m)
          p₀ : W (n′ ∷ r₀) ≈⊥C just y
          p₀ = ≈⊥-trans T.A {W (n′ ∷ r₀)} {child (u ⟨$⟩ x′) n′} {just y}
                 (step-cong T.A u n′ {W r₀} {just x′} h) edge

          last₀ : ¬ (W r₀ ≈⊥C just x × n′ ≡ m)
          last₀ (a , b) = last (≈⊥-trans T.A {W q} {just x} {just x′} qx
                                  (≈⊥-trans T.A {just x} {W r₀} {just x′} (≈⊥-sym T.A {W r₀} {just x} a) h) ,
                                sym b)

      -- two different paths into the same node are impossible
      reduce : ∀ p p′ {y} → W p ≈⊥C just y → W p′ ≈⊥C just y → ¬ p ≡ p′ → ⊥₀
      reduce [] [] _ _ ne = ne refl
      reduce [] (n′ ∷ q′) pp pp′ _ with step-inv T.A (u ⟨$⟩_) n′ (W q′) pp′
      ... | x′ , _ , edge = solve 1 [] x′ n′ (s≤s z≤n) edge pp tt
      reduce (n ∷ q) [] pp pp′ _ with step-inv T.A (u ⟨$⟩_) n (W q) pp
      ... | x , _ , edge = solve 1 [] x n (s≤s z≤n) edge pp′ tt
      reduce (n ∷ q) (n′ ∷ q′) pp pp′ ne
        with step-inv T.A (u ⟨$⟩_) n (W q) pp | step-inv T.A (u ⟨$⟩_) n′ (W q′) pp′
      ... | x , qx , ex | x′ , qx′ , ex′ with dec x x′ ×-dec (n ≟ n′)
      ...   | yes (x≈x′ , n≡n′) =
                reduce q q′ {x} qx (≈⊥-trans T.A {W q′} {just x′} {just x} qx′ (C.sym x≈x′))
                  (λ q≡q′ → ne (cong₂ _∷_ n≡n′ q≡q′))
      ...   | no ¬h = solve (suc (length (n ∷ q))) (n ∷ q) x′ n′ ≤-refl ex′ pp lastok
        where
          lastok : ¬ (W q ≈⊥C just x′ × n ≡ n′)
          lastok (a , b) = ¬h (≈⊥-trans T.A {just x} {W q} {just x′} (≈⊥-sym T.A {W q} {just x} qx) a , b)

    -- paths are unique up to ≈
    unique : ∀ p p′ {y y′} → W p ≈⊥C just y → W p′ ≈⊥C just y′ → y C.≈ y′ → p ≡ p′
    unique p p′ {y} {y′} pp pp′ e with ≡-dec _≟_ p p′
    ... | yes p≡p′ = p≡p′
    ... | no ne = ⊥₀-elim (reduce p p′ pp (≈⊥-trans T.A {W p′} {just y′} {just y} pp′ (C.sym e)) ne)

    splitEpi : SE.IsTree T
    splitEpi {D} h = gM , λ {y} → hg y
      where
        module D  = PF.PointedCoalgebra D
        module DA = Setoid D.A
        module h  = PF.PointedCoalgebra-Morphism h

        WD = walkT γ⟨ D ⟩

        -- h is also a morphism of the induced H-coalgebras
        hH : PH.PointedCoalgebra-Morphism γ⟨ D ⟩ U
        hH = record
          { morphism        = record { f = h.f ; commutes = λ {z} → Func.cong γ[ T.A ] (h.commutes {z}) }
          ; preserves-point = h.preserves-point
          }

        fj : (w : Maybe DA.Carrier) {y : C.Carrier} → map⊥ h.f ⟨$⟩ w ≈⊥C just y → DA.Carrier
        fj nothing  e = ⊥-elim e
        fj (just z) _ = z

        fj-sec : (w : Maybe DA.Carrier) {y : C.Carrier} (e : map⊥ h.f ⟨$⟩ w ≈⊥C just y) → h.f ⟨$⟩ fj w e C.≈ y
        fj-sec nothing  e = ⊥-elim e
        fj-sec (just z) e = e

        fj-eq : (w : Maybe DA.Carrier) {y : C.Carrier} (e : map⊥ h.f ⟨$⟩ w ≈⊥C just y) → w ≡ just (fj w e)
        fj-eq nothing  e = ⊥-elim e
        fj-eq (just z) e = refl

        π : C.Carrier → List ℕ
        π y = proj₁ (path y)

        pathD : ∀ y → map⊥ h.f ⟨$⟩ WD (π y) ≈⊥C just y
        pathD y = ≈⊥-trans T.A {map⊥ h.f ⟨$⟩ WD (π y)} {W (π y)} {just y}
                    (walk-hom hH (π y)) (proj₂ (path y))

        -- walk the path to y in D
        g₀ : C.Carrier → DA.Carrier
        g₀ y = fj (WD (π y)) (pathD y)

        hg : ∀ y → h.f ⟨$⟩ g₀ y C.≈ y
        hg y = fj-sec (WD (π y)) (pathD y)

        WD-π : ∀ y → WD (π y) ≡ just (g₀ y)
        WD-π y = fj-eq (WD (π y)) (pathD y)

        -- walking any path to y in D ends in g₀ y
        g-path : ∀ ns {y z} → W ns ≈⊥C just y → WD ns ≡ just z → g₀ y ≡ z
        g-path ns {y} e e′ =
          just-injective (trans (sym (WD-π y)) (trans (cong WD (unique (π y) ns (proj₂ (path y)) e C.refl)) e′))

        g : Func T.A D.A
        g = record
          { to   = g₀
          ; cong = λ {y} {y′} e → DA.reflexive
              (g-path (π y′) (≈⊥-trans T.A {W (π y′)} {just y′} {just y} (proj₂ (path y′)) (C.sym e)) (WD-π y′))
          }

        g-commutes : ∀ {y} → Setoid._≈_ (F.₀ D.A) (D.α ⟨$⟩ g₀ y) (F.₁ g ⟨$⟩ (T.α ⟨$⟩ y))
        g-commutes {y} with FC.trans (Func.cong T.α (C.sym (hg y))) h.commutes
        ... | q ▸ _ = sym q ▸ λ j → DA.sym (DA.reflexive
                        (g-path (toℕ (j′ j) ∷ π y) (path-child (π y) (proj₂ (path y)) (j′ j)) (WD-step j)))
          where
            xs = proj₂ (D.α ⟨$⟩ g₀ y)

            j′ : Fin (ar (proj₁ (D.α ⟨$⟩ g₀ y))) → Fin (ar (proj₁ (c₀ y)))
            j′ j = cast (cong ar (sym q)) j

            WD-step : ∀ j → WD (toℕ (j′ j) ∷ π y) ≡ just (xs j)
            WD-step j = trans (cong (step (PH.PointedCoalgebra.α γ⟨ D ⟩ ⟨$⟩_) (toℕ (j′ j))) (WD-π y))
                          (trans (cong (lookup (λ i → just (xs i))) (toℕ-cast _ j))
                                 (lookup-toℕ (λ i → just (xs i)) j))

        gM : PF.PointedCoalgebra-Morphism T D
        gM = record
          { morphism        = record { f = g ; commutes = g-commutes }
          ; preserves-point = DA.reflexive (g-path [] {r} {D.point ⟨$⟩ tt} C.refl refl)
          }

  ordered⇒splitEpi : Decidable C._≈_ → OT.IsTree U → SE.IsTree T
  ordered⇒splitEpi dec tree = Ordered.splitEpi dec tree

  -- the theorem
  splitEpi⇔ordered : Decidable C._≈_ → SE.IsTree T ⇔ OT.IsTree U
  splitEpi⇔ordered dec = mk⇔ splitEpi⇒ordered (ordered⇒splitEpi dec)
