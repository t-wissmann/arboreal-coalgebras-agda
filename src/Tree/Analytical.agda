{-# OPTIONS --without-K --safe #-}

-- For analytic functors, the two notions of tree agree
-- (Remark rem:old-def-of-tree of the paper).
--
-- This generalizes Tree.Polynomial from polynomial to analytic
-- functors.  Let A = A_Σ be an analytic functor, H = A ∘ (-)⊥ the
-- order-enriched functor from Functor.OrderedAnalytic and γ : A → H
-- the natural transformation from Functor.Maybe (γ_X = A η⊥_X).  A
-- pointed A-coalgebra (C , c , *) induces the pointed H-coalgebra
-- γ⟨ C , c , * ⟩ = (C , γ_C ∘ c , *).  Then:
--
--   splitEpi⇒ordered: if (C , c , *) is a tree in the sense of
--     Tree.SplitEpi (every ingoing morphism is split epi), then
--     γ⟨ C , c , * ⟩ is a tree in the sense of Tree.OrderEnriched.
--
--   ordered⇒splitEpi: conversely, provided that the equality on C is
--     decidable.
--
-- Paths are lists of positions (Tree.AnalyticalPaths), walked along
-- the representatives c x of the elements of A C.  Unlike for
-- polynomial functors, the positions of equal elements of A C only
-- agree up to a permutation; so paths along related structures are
-- related by an (injective) translation of positions instead of being
-- equal.
--
-- ⇒: As in Tree.Polynomial, the paths in (C , c , *) form a pointed
--    coalgebra, and a section of the end-of-path morphism picks a path
--    to every node.  Every path is the picked one (Section.unique):
--    the picked paths of the children of x are the extensions of the
--    picked path of x along a bijection k of positions, and k is the
--    identity, because the picked path of a child of x leads to that
--    child.  If t′ ⊑ γ ∘ c is reachable, and t′ x has a ⊥ argument,
--    then the corresponding child y of x would have two t′-paths,
--    whose translations to paths along γ ∘ c are both the unique path
--    to y; since translation is injective, they agree, which is
--    impossible since one of them falls off at the ⊥.
--
-- ⇐: We reduce to the polynomial case.  The order-tree is reachable,
--    so every node has a path.  With decidable equality, we can pick
--    a canonical path κ x to every node x (the least one in an
--    enumeration of all paths, Tree.PathSearch), which only depends
--    on the equivalence class of x.  The representative of the end
--    of κ x defines a structure ĉ : C → F_Σ C (rigidification) with
--    ĉ x = c x in A C, i.e. a pointed F_Σ-coalgebra (C , ĉ , *).  It
--    is an order-tree for F_Σ ∘ (-)⊥, so by Tree.Polynomial its paths
--    are unique.  Then, as in Tree.Polynomial, a section of a morphism
--    h : (D , d , *) → (C , ĉ , *) maps a node y to the end of the
--    path to y, walked in D (FromUnique; here: walking the translated
--    path).  Since (C , ĉ , *) and (C , c , *) have equal structures,
--    the latter is a split-epi tree as well.
open import Level using (Level; _⊔_)
open import AnalyticSignature using (AnalyticSignature)

module Tree.Analytical
  {s : Level} (ASig : AnalyticSignature s) {c ℓ : Level}
  where

open import Level using (lift; lower) renaming (Lift to ↑)
open import Data.Empty using () renaming (⊥ to ⊥₀; ⊥-elim to ⊥₀-elim)
open import Data.Empty.Polymorphic using (⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-cast; toℕ-injective)
open import Data.Fin.Permutation using (_⟨$⟩ʳ_)
open import Data.List using (List; []; _∷_)
open import Data.List.Properties using (∷-injective)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Unit.Polymorphic using (tt)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_; mk⇔)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)
open import Categories.NaturalTransformation using (NaturalTransformation)
open import Categories.Category.Instance.Setoids using (Setoids)

open import Functor.Analytic ASig
  using ( A; signature; ar; Term; Lift; _▸_; Perm; _∶_▸_; Lift⇒Perm
        ; Perm-to; Perm-to-rel; Perm-to-injective; Perm-to-onto; Perm-reindex; quotient )
open import Functor.Maybe using (_≈⊥_; ≈⊥-refl; ≈⊥-sym; ≈⊥-trans; _⊑⊥_; map⊥; γ)
open import Functor.OrderedAnalytic ASig using (H; _⊑H_; ⊑H-isPartialOrder; ordered)
open import Tree.AnalyticalPaths ASig {c} {ℓ}
open import Tree.PathSearch using (enum; index; enum-index; Least; least; least-unique)
import Functor.Polynomial signature as FP
import Functor.OrderedPolynomial signature as OP
import Tree.Paths signature {c} {ℓ} as PP
import Tree.Polynomial signature {c} {ℓ} as TP
import PointedCoalgebra
import Tree.SplitEpi
import Tree.OrderEnriched

private
  𝒮 : Category _ _ _
  𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)
  module 𝒮 = Category 𝒮
  module A = Functor (A {c} {ℓ})
  module H = Functor (H {c} {ℓ})
  module HF = Functor (OP.H {c} {ℓ})

  Obj : Set _
  Obj = Setoid (s ⊔ c) (s ⊔ ℓ)

  γ[_] : (X : Obj) → Func (A.₀ X) (H.₀ X)
  γ[_] = NaturalTransformation.η (γ (A {c} {ℓ}))

-- pointed A- and H-coalgebras, and the two notions of tree
module PA = PointedCoalgebra (A {c} {ℓ}) 𝟙
module PH = PointedCoalgebra (H {c} {ℓ}) 𝟙
module SE = Tree.SplitEpi PA.PCoalgebras
module OT = Tree.OrderEnriched (ordered {c} {ℓ}) 𝟙

-- (C , c , *) ↦ (C , γ_C ∘ c , *)
γ⟨_⟩ : PA.PointedCoalgebra → PH.PointedCoalgebra
γ⟨ T ⟩ = PH.pointed T.A (γ[ T.A ] 𝒮.∘ T.α) T.point
  where module T = PA.PointedCoalgebra T

------------------------------------------------------------------------
-- Basic facts about a pointed A-coalgebra

private
  module Basics (T : PA.PointedCoalgebra) where
    module T  = PA.PointedCoalgebra T
    module C  = Setoid T.A
    module AC = Setoid (A.₀ T.A)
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

    -- the node at the end of a path
    just-inv : ∀ w {y} → w ≈⊥C just y → Σ[ y′ ∈ C.Carrier ] w ≡ just y′ × y′ C.≈ y
    just-inv (just y′) e = y′ , refl , e
    just-inv nothing   e = ⊥-elim e

    -- the node before the last step of a path into y
    step-inv≡ : ∀ n w {y} → step (u ⟨$⟩_) n w ≈⊥C just y →
                Σ[ x ∈ C.Carrier ] w ≡ just x × child (u ⟨$⟩ x) n ≈⊥C just y
    step-inv≡ n nothing  e = ⊥-elim e
    step-inv≡ n (just x) e = x , refl , e

    -- the children of a node at the end of a path
    child-path : ∀ ns {y} → W ns ≡ just y → ∀ i → W (toℕ i ∷ ns) ≡ just (proj₂ (c₀ y) i)
    child-path ns {y} p i =
      trans (cong (step (u ⟨$⟩_) (toℕ i)) p) (lookup-toℕ (λ j → just (proj₂ (c₀ y) j)) i)

    -- a ⊥ is only ≈ to ⊥
    nothing-≈⊥ : ∀ {w} → nothing ≈⊥C w → w ≡ nothing
    nothing-≈⊥ {nothing} _ = refl
    nothing-≈⊥ {just _}  e = ⊥-elim e

    upgrade : ∀ w {b} → _⊑⊥_ T.A w (just b) → (w ≡ nothing → ⊥₀) → w ≈⊥C just b
    upgrade nothing  _ h = ⊥₀-elim (h refl)
    upgrade (just _) e _ = e

------------------------------------------------------------------------
-- Split-epi trees are order trees

module _ (T : PA.PointedCoalgebra) where
  open Basics T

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

    δ₀ : PNode → Term PNode
    δ₀ (ns , y , p) = proj₁ (c₀ y) , λ i → toℕ i ∷ ns , proj₂ (c₀ y) i , child-path ns p i

    -- the same path leads to the same node, so δ₀ does not depend on
    -- a choice of representatives
    δ-cong : ∀ {a b : PNode} → ↑ (s ⊔ ℓ) (proj₁ a ≡ proj₁ b) → Setoid._≈_ (A.₀ PNodes) (δ₀ a) (δ₀ b)
    δ-cong {ns , y , p} {ns′ , y′ , p′} (lift refl) with just-injective (trans (sym p) p′)
    ... | refl = Lift⇒Perm (refl ▸ λ i → lift (cong (_∷ ns) (sym (toℕ-cast _ i))))

    Path-coalgebra : PA.PointedCoalgebra
    Path-coalgebra = PA.pointed PNodes (record { to = δ₀ ; cong = δ-cong })
                                       (record { to = λ _ → [] , r , refl ; cong = λ _ → lift refl })

    end : PA.PointedCoalgebra-Morphism Path-coalgebra T
    end = record
      { morphism        = record { f = endF ; commutes = λ {a} → AC.refl {c₀ (proj₁ (proj₂ a))} }
      ; preserves-point = C.refl
      }

  -- a section of end picks the unique path to each node
  module Section (sec : SE.SplitEpi end) where
    private
      sm = proj₁ sec
      module sm = PA.PointedCoalgebra-Morphism sm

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
    unique (n ∷ ms) {y} e with step-inv≡ n (W ms) e
    ... | x , px , ey with lookup-just T.A (proj₂ (c₀ x)) n ey
    ...   | i , i≡n , xi≈y = trans (s-cong (C.sym xi≈y)) (trans (key i) (cong (_∷ ms) i≡n))
      where
        xs = proj₂ (c₀ x)

        IH : s₀ x ≡ ms
        IH = unique ms (≡⇒≈⊥ px)

        -- the picked paths of the children of x extend that of x
        P : Perm (λ a b → ↑ (s ⊔ ℓ) (proj₁ a ≡ proj₁ b)) (A.₁ sm.f ⟨$⟩ c₀ x) (δ₀ (sm.f ⟨$⟩ x))
        P = Setoid.sym (A.₀ PNodes) (sm.commutes {x})

        k : Fin (ar (proj₁ (c₀ x))) → ℕ
        k j = toℕ (Perm-to P j)

        k-inj : ∀ {j j′} → k j ≡ k j′ → j ≡ j′
        k-inj e = Perm-to-injective P (toℕ-injective e)

        kj : ∀ j → s₀ (xs j) ≡ k j ∷ ms
        kj j = trans (lower (Perm-to-rel P j)) (cong (k j ∷_) IH)

        child-k : ∀ i → child (u ⟨$⟩ x) (k i) ≈⊥C just (xs i)
        child-k i = subst (λ w → step (u ⟨$⟩_) (k i) w ≈⊥C just (xs i)) px
                      (subst (λ ns → W ns ≈⊥C just (xs i)) (kj i) (s-path (xs i)))

        -- k is the identity: the picked path of xs i leads to xs i
        key : ∀ i → s₀ (xs i) ≡ toℕ i ∷ ms
        key i with lookup-just T.A xs (k i) (child-k i)
        ... | i′ , i′≡ki , xi′≈xi = trans (kj i) (cong (_∷ ms) (trans (sym i′≡ki) (cong toℕ i′≡i)))
          where
            i′≡i : i′ ≡ i
            i′≡i = k-inj (proj₁ (∷-injective (trans (sym (kj i′)) (trans (s-cong xi′≈xi) (kj i)))))

  splitEpi⇒ordered : SE.IsTree T → OT.IsTree U
  splitEpi⇒ordered tree = paths⇒reachable U (λ y → s₀ y , s-path y) , minimal
    where
      open Section (tree end)

      up : ∀ w w′ {y} → w ≈⊥C just y → _⊑⊥_ T.A w w′ → w′ ≈⊥C just y
      up (just a) (just b) e a≈b = C.trans (C.sym a≈b) e
      up nothing  _        e _   = ⊥-elim e
      up (just _) nothing  _ a⊑ = ⊥-elim a⊑

      minimal : ∀ t′ → PH.IsReachable (U OT.[α≔ t′ ]) →
                (∀ x → _⊑H_ {c} {ℓ} T.A (t′ ⟨$⟩ x) (u ⟨$⟩ x)) →
                (∀ x → _⊑H_ {c} {ℓ} T.A (u ⟨$⟩ x) (t′ ⟨$⟩ x))
      minimal t′ reach le x with le x
      ... | π ∶ π∈G ▸ (q ▸ pw) =
        ⊑H.reflexive (HC.sym (π ∶ π∈G ▸ (q ▸ λ i →
          upgrade (proj₂ (t′ ⟨$⟩ x) (π ⟨$⟩ʳ i)) (pw i) (no⊥ x (π ⟨$⟩ʳ i)))))
        where
          U′ = U OT.[α≔ t′ ]
          W′ = walkT U′
          path′ = reachable⇒paths U′ reach

          -- t′ at a is below u at b, for a ≈ b
          P : ∀ {a b} → a C.≈ b → Perm (_⊑⊥_ T.A) (t′ ⟨$⟩ a) (u ⟨$⟩ b)
          P {a} e = ⊑H.trans (le a) (⊑H.reflexive (Func.cong u e))

          stp : ∀ {w w′} → _⊑⊥_ T.A w w′ →
                Σ[ f ∈ (ℕ → ℕ) ] (∀ {n n′} → f n ≡ f n′ → n ≡ n′) ×
                                 (∀ n → _⊑⊥_ T.A (step (t′ ⟨$⟩_) n w) (step (u ⟨$⟩_) (f n) w′))
          stp {nothing}           _ = (λ n → n) , (λ e → e) , (λ _ → tt)
          stp {just _} {nothing}  e = ⊥-elim e
          stp {just _} {just _}   e = posℕ (P e) , posℕ-injective (P e) , child-Perm tt (P e)

          stp-at : ∀ {w w′} (ρ : _⊑⊥_ T.A w w′) {a} → w ≡ just a →
                   Σ[ b ∈ C.Carrier ] w′ ≡ just b × Σ[ e ∈ a C.≈ b ] (∀ n → proj₁ (stp {w} {w′} ρ) n ≡ posℕ (P e) n)
          stp-at {just a} {just b}  ρ refl = b , refl , ρ , λ _ → refl
          stp-at {just a} {nothing} ρ refl = ⊥-elim ρ

          -- t′-paths translate to paths
          open Translate {u = t′ ⟨$⟩_} {v = u ⟨$⟩_} (_⊑⊥_ T.A) (λ {w} {w′} → stp {w} {w′}) {r} {r} C.refl

          to-path : ∀ ns {y} → W′ ns ≈⊥C just y → W (tr ns) ≈⊥C just y
          to-path ns e = up (W′ ns) (W (tr ns)) e (tr-rel ns)

          -- t′ has no ⊥ argument at the end of a t′-path
          no⊥′ : ∀ ns {a} → W′ ns ≡ just a → ∀ i → proj₂ (t′ ⟨$⟩ a) i ≡ nothing → ⊥₀
          no⊥′ ns {a} pa i eq = ⊥-elim contra
            where
              at = stp-at (tr-rel ns) pa
              b  = proj₁ at
              pb = proj₁ (proj₂ at)
              e  = proj₁ (proj₂ (proj₂ at))
              f≡ = proj₂ (proj₂ (proj₂ at))

              j = Perm-to (P e) i
              y = proj₂ (c₀ b) j

              -- the translation of the t′-path toℕ i ∷ ns leads to y
              tr≡ : tr (toℕ i ∷ ns) ≡ toℕ j ∷ tr ns
              tr≡ = cong (_∷ tr ns) (trans (f≡ (toℕ i)) (posℕ-toℕ (P e) i))

              nsy = proj₁ (path′ y)

              -- the t′-path to y is toℕ i ∷ ns
              nsy≡ : nsy ≡ toℕ i ∷ ns
              nsy≡ = tr-injective (trans (sym (unique (tr nsy) (to-path nsy (proj₂ (path′ y)))))
                                    (trans (unique (toℕ j ∷ tr ns) (≡⇒≈⊥ (child-path (tr ns) pb j)))
                                           (sym tr≡)))

              -- but the t′-walk along toℕ i ∷ ns falls off
              falls : W′ (toℕ i ∷ ns) ≡ nothing
              falls = trans (cong (step (t′ ⟨$⟩_) (toℕ i)) pa)
                            (trans (lookup-toℕ (proj₂ (t′ ⟨$⟩ a)) i) eq)

              contra = subst (_≈⊥C just y) (trans (cong W′ nsy≡) falls) (proj₂ (path′ y))

          -- t′ x has no ⊥ argument
          no⊥ : ∀ x (i : Fin (ar (proj₁ (t′ ⟨$⟩ x)))) → proj₂ (t′ ⟨$⟩ x) i ≡ nothing → ⊥₀
          no⊥ x i eq with just-inv (W′ (proj₁ (path′ x))) (proj₂ (path′ x))
          ... | a , pa , a≈x = no⊥′ (proj₁ (path′ x)) pa (Perm-to Q i)
                                 (nothing-≈⊥ (subst (_≈⊥C proj₂ (t′ ⟨$⟩ a) (Perm-to Q i)) eq (Perm-to-rel Q i)))
            where
              Q : Perm (_≈⊥_ T.A) (t′ ⟨$⟩ x) (t′ ⟨$⟩ a)
              Q = Func.cong t′ (C.sym a≈x)

------------------------------------------------------------------------
-- Coalgebras with unique paths are split-epi trees

module FromUnique (T : PA.PointedCoalgebra) where
  open Basics T

  module _ (path : Paths U)
           (unique : ∀ p p′ {y y′} → W p ≈⊥C just y → W p′ ≈⊥C just y′ → y C.≈ y′ → p ≡ p′) where

    splitEpi : SE.IsTree T
    splitEpi {D} h = gM , λ {y} → hg y
      where
        module D  = PA.PointedCoalgebra D
        module DA = Setoid D.A
        module AD = Setoid (A.₀ D.A)
        module h  = PA.PointedCoalgebra-Morphism h

        WD = walkT γ⟨ D ⟩

        -- h is also a morphism of the induced H-coalgebras
        hH : PH.PointedCoalgebra-Morphism γ⟨ D ⟩ U
        hH = record
          { morphism        = record { f = h.f ; commutes = λ {z} → Func.cong γ[ T.A ] (h.commutes {z}) }
          ; preserves-point = h.preserves-point
          }

        -- paths in C translate to paths in D
        open WalkHom hH using (tr; tr-rel; stp-at; Perm-at)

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

        pathD : ∀ y → map⊥ h.f ⟨$⟩ WD (tr (π y)) ≈⊥C just y
        pathD y = ≈⊥-trans T.A {map⊥ h.f ⟨$⟩ WD (tr (π y))} {W (π y)} {just y}
                    (≈⊥-sym T.A {W (π y)} {map⊥ h.f ⟨$⟩ WD (tr (π y))} (tr-rel (π y)))
                    (proj₂ (path y))

        -- walk the (translated) path to y in D
        g₀ : C.Carrier → DA.Carrier
        g₀ y = fj (WD (tr (π y))) (pathD y)

        hg : ∀ y → h.f ⟨$⟩ g₀ y C.≈ y
        hg y = fj-sec (WD (tr (π y))) (pathD y)

        WD-π : ∀ y → WD (tr (π y)) ≡ just (g₀ y)
        WD-π y = fj-eq (WD (tr (π y))) (pathD y)

        -- walking the translation of any path to y in D ends in g₀ y
        g-path : ∀ ns {y z} → W ns ≈⊥C just y → WD (tr ns) ≡ just z → g₀ y ≡ z
        g-path ns {y} e e′ =
          just-injective (trans (sym (WD-π y))
                           (trans (cong (λ ns → WD (tr ns)) (unique (π y) ns (proj₂ (path y)) e C.refl)) e′))

        g : Func T.A D.A
        g = record
          { to   = g₀
          ; cong = λ {y} {y′} e → DA.reflexive
              (g-path (π y′) (≈⊥-trans T.A {W (π y′)} {just y′} {just y} (proj₂ (path y′)) (C.sym e)) (WD-π y′))
          }

        g-commutes : ∀ {y} → D.α ⟨$⟩ g₀ y AD.≈ A.₁ g ⟨$⟩ (c₀ y)
        g-commutes {y} =
          AD.trans (AD.sym (Perm-reindex {R′ = DA._≈_} (Perm-at e) {xs′ = λ i → g₀ (ys i)} {ys′ = ds} children))
                   (Func.cong (A.₁ g) (Func.cong T.α y′≈y))
          where
            -- the end of the path to y, and the translation of its children
            y′   = proj₁ (just-inv (W (π y)) (proj₂ (path y)))
            py′  = proj₁ (proj₂ (just-inv (W (π y)) (proj₂ (path y))))
            y′≈y = proj₂ (proj₂ (just-inv (W (π y)) (proj₂ (path y))))
            at   = stp-at (tr-rel (π y)) py′ (WD-π y)
            e    = proj₁ at
            f≡   = proj₂ at

            ys = proj₂ (c₀ y′)
            ds = proj₂ (D.α ⟨$⟩ g₀ y)

            -- the children of y′ correspond to those of g₀ y
            children : ∀ i → g₀ (ys i) DA.≈ ds (Perm-to (Perm-at e) i)
            children i = DA.reflexive (g-path (toℕ i ∷ π y) (≡⇒≈⊥ (child-path (π y) py′ i)) walked)
              where
                j = Perm-to (Perm-at e) i

                walked : WD (tr (toℕ i ∷ π y)) ≡ just (ds j)
                walked = trans (cong (λ n → step (PH.PointedCoalgebra.α γ⟨ D ⟩ ⟨$⟩_) n (WD (tr (π y))))
                                     (trans (f≡ (toℕ i)) (posℕ-toℕ (Perm-at e) i)))
                           (trans (cong (step (PH.PointedCoalgebra.α γ⟨ D ⟩ ⟨$⟩_) (toℕ j)) (WD-π y))
                                  (lookup-toℕ (λ k → just (ds k)) j))

        gM : PA.PointedCoalgebra-Morphism T D
        gM = record
          { morphism        = record { f = g ; commutes = λ {y} → g-commutes {y} }
          ; preserves-point = DA.reflexive (g-path [] {r} {D.point ⟨$⟩ tt} C.refl refl)
          }

------------------------------------------------------------------------
-- Split-epi trees only depend on the structure up to ≈

private
  SE-resp-≈ : ∀ {X : Obj} {α α′ : Func X (A.₀ X)} {* : Func 𝟙 X} →
              α 𝒮.≈ α′ → SE.IsTree (PA.pointed X α *) → SE.IsTree (PA.pointed X α′ *)
  SE-resp-≈ {X} {α} {α′} {*} α≈α′ tree {D} h = s′ , proj₂ (tree h′)
    where
      module D  = PA.PointedCoalgebra D
      module h  = PA.PointedCoalgebra-Morphism h
      module AX = Setoid (A.₀ X)
      module AD = Setoid (A.₀ D.A)

      h′ : PA.PointedCoalgebra-Morphism D (PA.pointed X α *)
      h′ = record
        { morphism        = record { f = h.f ; commutes = λ {z} → AX.trans (α≈α′ {h.f ⟨$⟩ z}) (h.commutes {z}) }
        ; preserves-point = h.preserves-point
        }

      module s = PA.PointedCoalgebra-Morphism (proj₁ (tree h′))

      s′ : PA.PointedCoalgebra-Morphism (PA.pointed X α′ *) D
      s′ = record
        { morphism        = record
          { f        = s.f
          ; commutes = λ {y} → AD.trans (s.commutes {y}) (Func.cong (A.₁ s.f) (α≈α′ {y}))
          }
        ; preserves-point = s.preserves-point
        }

------------------------------------------------------------------------
-- Order trees with decidable equality are split-epi trees

module _ (T : PA.PointedCoalgebra) where
  open Basics T

  module Ordered (dec : Decidable C._≈_) (tree : OT.IsTree U) where
    private
      path = reachable⇒paths U (proj₁ tree)
      minimal = proj₂ tree

      ------------------------------------------------------------------
      -- A canonical path to every node

      Leads : C.Carrier → ℕ → Set (s ⊔ ℓ)
      Leads x k = W (enum k) ≈⊥C just x

      leads? : ∀ x k → Dec (Leads x k)
      leads? x k = at (W (enum k))
        where
          at : (w : Maybe C.Carrier) → Dec (w ≈⊥C just x)
          at nothing  = no ⊥-elim
          at (just z) = dec z x

      canon : ∀ x → Least (Leads x) (leads? x)
      canon x = least (Leads x) (leads? x) {index (proj₁ (path x))}
                  (subst (λ ns → W ns ≈⊥C just x) (sym (enum-index (proj₁ (path x)))) (proj₂ (path x)))

      κ : C.Carrier → List ℕ
      κ x = enum (Least.min (canon x))

      κ-cong : ∀ {x x′} → x C.≈ x′ → κ x ≡ κ x′
      κ-cong {x} {x′} e = cong enum (least-unique (canon x) (canon x′)
        (λ {n} l → ≈⊥-trans T.A {W (enum n)} {just x} {just x′} l e)
        (λ {n} l → ≈⊥-trans T.A {W (enum n)} {just x′} {just x} l (C.sym e)))

      -- the end of κ x (abstract, to keep the search from unfolding)
      abstract
        ρ : C.Carrier → C.Carrier
        ρ x = proj₁ (just-inv (W (κ x)) (Least.holds (canon x)))

        ρ≈ : ∀ x → ρ x C.≈ x
        ρ≈ x = proj₂ (proj₂ (just-inv (W (κ x)) (Least.holds (canon x))))

        ρ-cong : ∀ {x x′} → x C.≈ x′ → ρ x ≡ ρ x′
        ρ-cong {x} {x′} e =
          just-injective (trans (sym (proj₁ (proj₂ (just-inv (W (κ x)) (Least.holds (canon x))))))
                           (trans (cong W (κ-cong e)) (proj₁ (proj₂ (just-inv (W (κ x′)) (Least.holds (canon x′)))))))

      ------------------------------------------------------------------
      -- The rigidification (C , ĉ , *), a pointed F_Σ-coalgebra

      module FC = Setoid (FP.F₀ {c} {ℓ} T.A)

      ĉ : Func T.A (FP.F₀ {c} {ℓ} T.A)
      ĉ = record { to = λ x → c₀ (ρ x) ; cong = λ e → FC.reflexive (cong c₀ (ρ-cong e)) }

      T̂ : TP.PF.PointedCoalgebra
      T̂ = TP.PF.pointed T.A ĉ T.point

      Û : TP.PH.PointedCoalgebra
      Û = TP.γ⟨ T̂ ⟩

      û : Func T.A (HF.₀ T.A)
      û = TP.PH.PointedCoalgebra.α Û

      Ŵ : List ℕ → Maybe C.Carrier
      Ŵ = PP.walkT Û

      -- ĉ and c agree in A
      ĉ≈c : ∀ {x} → NaturalTransformation.η (quotient {c} {ℓ}) T.A ⟨$⟩ (ĉ ⟨$⟩ x) AC.≈ c₀ x
      ĉ≈c {x} = Func.cong T.α (ρ≈ x)

      -- paths along c translate to paths along ĉ
      stp̂ : ∀ {w w′} → w ≈⊥C w′ →
            Σ[ f ∈ (ℕ → ℕ) ] (∀ {n n′} → f n ≡ f n′ → n ≡ n′) ×
                             (∀ n → step (u ⟨$⟩_) n w ≈⊥C step (û ⟨$⟩_) (f n) w′)
      stp̂ {nothing} {nothing} _ = (λ n → n) , (λ e → e) , (λ _ → tt)
      stp̂ {nothing} {just _}  e = ⊥-elim e
      stp̂ {just _}  {nothing} e = ⊥-elim e
      stp̂ {just a}  {just b}  e = posℕ Q , posℕ-injective Q , child-Perm tt Q
        where
          Q : Perm (_≈⊥_ T.A) (u ⟨$⟩ a) (û ⟨$⟩ b)
          Q = Func.cong γ[ T.A ] (Func.cong T.α (C.trans e (C.sym (ρ≈ b))))

      open Translate {u = u ⟨$⟩_} {v = û ⟨$⟩_} _≈⊥C_ (λ {w} {w′} → stp̂ {w} {w′}) {r} {r} C.refl
        using () renaming (tr to tr̂; tr-rel to tr̂-rel)

      pathŝ : ∀ y → Σ[ ns ∈ List ℕ ] Ŵ ns ≈⊥C just y
      pathŝ y = tr̂ ns , ≈⊥-trans T.A {Ŵ (tr̂ ns)} {W ns} {just y}
                          (≈⊥-sym T.A {W ns} {Ŵ (tr̂ ns)} (tr̂-rel ns)) (proj₂ (path y))
        where ns = proj₁ (path y)

      -- (C , γ ∘ ĉ , *) is an order tree for F_Σ ∘ (-)⊥
      treê : TP.OT.IsTree Û
      treê = PP.paths⇒reachable Û pathŝ , minimal̂
        where
          module ⊑F = IsPartialOrder (OP.⊑H-isPartialOrder {c} {ℓ} T.A)
          module HFC = Setoid (HF.₀ T.A)

          minimal̂ : ∀ t → TP.PH.IsReachable (Û TP.OT.[α≔ t ]) →
                    (∀ x → OP._⊑H_ {c} {ℓ} T.A (t ⟨$⟩ x) (û ⟨$⟩ x)) →
                    (∀ x → OP._⊑H_ {c} {ℓ} T.A (û ⟨$⟩ x) (t ⟨$⟩ x))
          minimal̂ t reach le x with le x
          ... | q ▸ pw = ⊑F.reflexive (HFC.sym (q ▸ λ i → upgrade (proj₂ (t ⟨$⟩ x) i) (pw i) (no⊥ i)))
            where
              -- t as an H-structure
              tA : Func T.A (H.₀ T.A)
              tA = record { to = t ⟨$⟩_ ; cong = λ e → Lift⇒Perm (Func.cong t e) }

              reachA : PH.IsReachable (U OT.[α≔ tA ])
              reachA = paths⇒reachable (U OT.[α≔ tA ]) (PP.reachable⇒paths (Û TP.OT.[α≔ t ]) reach)

              leA : ∀ x → _⊑H_ {c} {ℓ} T.A (tA ⟨$⟩ x) (u ⟨$⟩ x)
              leA x = ⊑H.trans (Lift⇒Perm (le x))
                               (⊑H.reflexive (Func.cong γ[ T.A ] (Func.cong T.α (ρ≈ x))))

              -- every argument of t x is defined
              P : _⊑H_ {c} {ℓ} T.A (u ⟨$⟩ x) (t ⟨$⟩ x)
              P = minimal tA reachA leA x

              no⊥ : ∀ i → proj₂ (t ⟨$⟩ x) i ≡ nothing → ⊥₀
              no⊥ i eq = ⊥-elim (subst (_⊑⊥_ T.A (just _))
                                   (trans (cong (proj₂ (t ⟨$⟩ x)) (proj₂ (Perm-to-onto P i))) eq)
                                   (Perm-to-rel P (proj₁ (Perm-to-onto P i))))

    -- paths along ĉ are unique
    uniquê : ∀ p p′ {y y′} → Ŵ p ≈⊥C just y → Ŵ p′ ≈⊥C just y′ → y C.≈ y′ → p ≡ p′
    uniquê = TP.Ordered.unique T̂ dec treê

    splitEpi : SE.IsTree T
    splitEpi = SE-resp-≈ {α = NaturalTransformation.η (quotient {c} {ℓ}) T.A 𝒮.∘ ĉ} {α′ = T.α}
                 (λ {x} → ĉ≈c {x})
                 (FromUnique.splitEpi (PA.pointed T.A ĉQ T.point) pathŝ uniquê)
      where
        ĉQ = NaturalTransformation.η (quotient {c} {ℓ}) T.A 𝒮.∘ ĉ

  ordered⇒splitEpi : Decidable C._≈_ → OT.IsTree U → SE.IsTree T
  ordered⇒splitEpi dec tree = Ordered.splitEpi dec tree

  -- the theorem
  splitEpi⇔ordered : Decidable C._≈_ → SE.IsTree T ⇔ OT.IsTree U
  splitEpi⇔ordered dec = mk⇔ (splitEpi⇒ordered T) (ordered⇒splitEpi dec)
