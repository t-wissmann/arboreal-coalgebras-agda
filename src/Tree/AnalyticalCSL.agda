{-# OPTIONS --without-K --safe #-}

-- Trees for H⊤ reduce to trees for H, for analytic functors.
--
-- This generalizes Tree.PolynomialCSL from polynomial to analytic
-- functors; the proof is the same.
--
-- Let H = A_Σ ∘ (-)⊥ be the order-enriched functor from
-- Functor.OrderedAnalytic, H⊤ its variant from
-- Functor.OrderedAnalyticCSL (all-bottom terms identified, top
-- added) and ι : H → H⊤ the inclusion.  A pointed H-coalgebra
-- (C , u , *) induces the pointed H⊤-coalgebra
-- ι⟨ C , u , * ⟩ = (C , ι_C ∘ u , *).  Then (tree⇔):
--
--   (C , u , *) is a tree  iff  ι⟨ C , u , * ⟩ is a tree
--
-- in the sense of Tree.OrderEnriched.
--
-- The main tool is a normalization: an H⊤-structure s on X can be
-- turned into an H-structure s̃ with ι ∘ s̃ ≈ s, provided s never
-- takes the value top.  Since ι forgets the symbol of all-bottom
-- terms, the symbol is supplied by a reference structure g, i.e.
-- s̃ x = (symbol of g x , ⊥ , … , ⊥) if s x is all-bottom, and
-- s̃ x = s x otherwise.
--
--   reach⇐: if ι⟨ U ⟩ is reachable, then so is U: a subcoalgebra
--     m : S ↣ U gives a subcoalgebra ι⟨ S ⟩ ↣ ι⟨ U ⟩, whose inverse is
--     also an H-coalgebra morphism, because ι is injective on terms
--     with the same symbol (ι-reflect).
--   reach⇒: if U is reachable, then so is ι⟨ U ⟩: a subcoalgebra
--     m : (S , s) ↣ ι⟨ U ⟩ is never top, and normalizing s along u ∘ m
--     gives a subcoalgebra (S , s̃) ↣ U.
--   tree⇒: an H⊤-structure t′ ⊑ ι ∘ u is never top; its normalization
--     t̃ along u satisfies t̃ ⊑ u and ι ∘ t̃ ≈ t′, so it is reachable
--     iff t′ is.
--   tree⇐: for an H-structure t ⊑ u, ι ∘ t ⊑ ι ∘ u.  Minimality in H⊤
--     gives ι ∘ u ⊑ ι ∘ t, i.e. u x ⊑ t x or u x is all-bottom; in the
--     latter case u x ⊑ t x since t x and u x have the same symbol.
--
-- The point object I is arbitrary.
open import Level using (Level; _⊔_)
open import Relation.Binary.Bundles using (Setoid)
open import AnalyticSignature using (AnalyticSignature)

module Tree.AnalyticalCSL
  {s : Level} (ASig : AnalyticSignature s) {c ℓ : Level}
  (I : Setoid (s ⊔ c) (s ⊔ ℓ))
  where

open import Data.Empty using () renaming (⊥ to ⊥₀; ⊥-elim to ⊥₀-elim)
open import Data.Empty.Polymorphic using (⊥-elim)
open import Data.Maybe using (Maybe)
open import Data.Product using (_,_; proj₁; proj₂; _×_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using () renaming (⊤ to ⊤₀; tt to tt₀)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_; mk⇔)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (Dec; yes; no)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)
open import Categories.Morphism using (IsIso)
open import Categories.NaturalTransformation using (NaturalTransformation)
open import Categories.Category.Instance.Setoids using (Setoids)

open import Functor.Analytic ASig using (Term; Perm-symbol) renaming (Σ to Sym)
open import Functor.OrderedAnalytic ASig using (H; _⊑H_; ordered)
open import Functor.OrderedAnalyticCSL ASig
  using ( H⊤; H⊤₁; ordered⊤; ι; ι-reflect; Top⁺; top; ⌜_⌝; _≈⊤_; _⊑⊤_; ⊑⊤-isPartialOrder
        ; AllBot; AllBot?; ⊥-term; ⊥-term-AllBot; AllBot-≈; AllBot-unique; AllBot-least
        ; H₁-AllBot; H₁-AllBot⁻ )
import PointedCoalgebra
import Tree.OrderEnriched

private
  𝒮 : Category _ _ _
  𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)
  module 𝒮 = Category 𝒮
  module H  = Functor (H {c} {ℓ})
  module H⊤ = Functor (H⊤ {c} {ℓ})

  Obj : Set _
  Obj = Setoid (s ⊔ c) (s ⊔ ℓ)

  ι[_] : (X : Obj) → Func (H.₀ X) (H⊤.₀ X)
  ι[_] = NaturalTransformation.η (ι {c} {ℓ})

-- pointed H- and H⊤-coalgebras, and the respective trees
module PH  = PointedCoalgebra (H  {c} {ℓ}) I
module PH⊤ = PointedCoalgebra (H⊤ {c} {ℓ}) I
module OT  = Tree.OrderEnriched (ordered  {c} {ℓ}) I
module OT⊤ = Tree.OrderEnriched (ordered⊤ {c} {ℓ}) I

-- (C , u , *) ↦ (C , ι_C ∘ u , *)
ι⟨_⟩ : PH.PointedCoalgebra → PH⊤.PointedCoalgebra
ι⟨ U ⟩ = PH⊤.pointed U.A (ι[ U.A ] 𝒮.∘ U.α) U.point
  where module U = PH.PointedCoalgebra U

------------------------------------------------------------------------
-- Normalization

-- the elements of H⊤ Y other than top
Defined : ∀ {a} {A : Set a} → Top⁺ A → Set
Defined top   = ⊥₀
Defined ⌜ _ ⌝ = ⊤₀

module _ {Y : Obj} where
  private
    module HY  = Setoid (H.₀ Y)
    module H⊤Y = Setoid (H⊤.₀ Y)

  -- replace an all-bottom term by the all-bottom term with symbol σ
  ⊥-AllBot : ∀ σ → AllBot {A = Setoid.Carrier Y} (⊥-term σ)
  ⊥-AllBot = ⊥-term-AllBot {A = Setoid.Carrier Y}

  nf′ : Sym → (t : HY.Carrier) → Dec (AllBot t) → HY.Carrier
  nf′ σ t (yes _) = ⊥-term σ
  nf′ σ t (no _)  = t

  nf : Sym → H⊤Y.Carrier → HY.Carrier
  nf σ top   = ⊥-term σ
  nf σ ⌜ t ⌝ = nf′ σ t (AllBot? t)

  nf-cong : ∀ {σ σ′} → σ ≡ σ′ → ∀ {a b} → a H⊤Y.≈ b → nf σ a HY.≈ nf σ′ b
  nf-cong {σ} {σ′} p {top} {top} _ = AllBot-unique {c} {ℓ} Y p (⊥-AllBot σ) (⊥-AllBot σ′)
  nf-cong p {top}   {⌜ _ ⌝} a≈b = ⊥-elim a≈b
  nf-cong p {⌜ _ ⌝} {top}   a≈b = ⊥-elim a≈b
  nf-cong {σ} {σ′} p {⌜ t ⌝} {⌜ u ⌝} a≈b = go (AllBot? t) (AllBot? u) a≈b
    where
      go : (d : Dec (AllBot t)) (d′ : Dec (AllBot u)) →
           t HY.≈ u ⊎ (AllBot t × AllBot u) → nf′ σ t d HY.≈ nf′ σ′ u d′
      go (yes _)  (yes _)  _                = AllBot-unique {c} {ℓ} Y p (⊥-AllBot σ) (⊥-AllBot σ′)
      go (no _)   (no _)   (inj₁ t≈u)       = t≈u
      go (no ¬bt) (no _)   (inj₂ (bt , _))  = ⊥₀-elim (¬bt bt)
      go (yes bt) (no ¬bu) (inj₁ t≈u)       = ⊥₀-elim (¬bu (AllBot-≈ {c} {ℓ} Y t≈u bt))
      go (yes _)  (no ¬bu) (inj₂ (_ , bu))  = ⊥₀-elim (¬bu bu)
      go (no ¬bt) (yes bu) (inj₁ t≈u)       = ⊥₀-elim (¬bt (AllBot-≈ {c} {ℓ} Y (HY.sym t≈u) bu))
      go (no ¬bt) (yes _)  (inj₂ (bt , _))  = ⊥₀-elim (¬bt bt)

  -- on defined elements, nf is a section of ι
  nf-ι : ∀ {σ a} → Defined a → ⌜ nf σ a ⌝ H⊤Y.≈ a
  nf-ι {σ} {⌜ t ⌝} _ = go (AllBot? t)
    where
      go : (d : Dec (AllBot t)) → ⌜ nf′ σ t d ⌝ H⊤Y.≈ ⌜ t ⌝
      go (yes bt) = inj₂ (⊥-AllBot σ , bt)
      go (no _)   = inj₁ HY.refl

  -- below a term with symbol σ, nf σ is below it in H Y
  nf-⊑ : ∀ {σ v} → σ ≡ proj₁ v → ∀ {a} → _⊑⊤_ {c} {ℓ} Y a ⌜ v ⌝ → _⊑H_ {c} {ℓ} Y (nf σ a) v
  nf-⊑ p {top}   a⊑v = ⊥-elim a⊑v
  nf-⊑ {σ} {v} p {⌜ t ⌝} a⊑v = go (AllBot? t) a⊑v
    where
      go : (d : Dec (AllBot t)) → _⊑H_ {c} {ℓ} Y t v ⊎ AllBot t → _⊑H_ {c} {ℓ} Y (nf′ σ t d) v
      go (yes _)  _          = AllBot-least {c} {ℓ} Y p (⊥-AllBot σ)
      go (no _)   (inj₁ t⊑v) = t⊑v
      go (no ¬bt) (inj₂ bt)  = ⊥₀-elim (¬bt bt)

  ⊑-Defined : ∀ {a v} → _⊑⊤_ {c} {ℓ} Y a ⌜ v ⌝ → Defined a
  ⊑-Defined {top}   a⊑v = ⊥-elim a⊑v
  ⊑-Defined {⌜ _ ⌝} _   = tt₀

-- if H⊤ k maps a to ⌜ v ⌝ and σ is the symbol of v, then H k maps
-- nf σ a to v
module _ {X Y : Obj} (k : Func X Y) where
  private
    module HY  = Setoid (H.₀ Y)

  nf-H₁ : ∀ {σ v} → σ ≡ proj₁ v → ∀ {a} → _≈⊤_ {c} {ℓ} Y (H⊤₁ {c} {ℓ} k ⟨$⟩ a) ⌜ v ⌝ →
          H.₁ k ⟨$⟩ nf {X} σ a HY.≈ v
  nf-H₁     p {top}   ka≈v = ⊥-elim ka≈v
  nf-H₁ {σ} {v} p {⌜ t ⌝} ka≈v = go (AllBot? t) ka≈v
    where
      go : (d : Dec (AllBot t)) → H.₁ k ⟨$⟩ t HY.≈ v ⊎ (AllBot (H.₁ k ⟨$⟩ t) × AllBot v) →
           H.₁ k ⟨$⟩ nf′ {X} σ t d HY.≈ v
      go (yes bt) e = AllBot-unique {c} {ℓ} Y p (H₁-AllBot {c} {ℓ} k {⊥-term σ} (⊥-AllBot {X} σ)) (bv e)
        where
          bv : H.₁ k ⟨$⟩ t HY.≈ v ⊎ (AllBot (H.₁ k ⟨$⟩ t) × AllBot v) → AllBot v
          bv (inj₁ kt≈v)     = AllBot-≈ {c} {ℓ} Y kt≈v (H₁-AllBot {c} {ℓ} k bt)
          bv (inj₂ (_ , bv)) = bv
      go (no _)   (inj₁ kt≈v)      = kt≈v
      go (no ¬bt) (inj₂ (bkt , _)) = ⊥₀-elim (¬bt (H₁-AllBot⁻ {c} {ℓ} k bkt))

  H₁-Defined : ∀ {a v} → _≈⊤_ {c} {ℓ} Y (H⊤₁ {c} {ℓ} k ⟨$⟩ a) ⌜ v ⌝ → Defined a
  H₁-Defined {top}   ka≈v = ⊥-elim ka≈v
  H₁-Defined {⌜ _ ⌝} _    = tt₀

-- normalize s along a reference g, which supplies the symbols
normalize : ∀ {X Y Z : Obj} → Func X (H⊤.₀ Y) → Func X (H.₀ Z) → Func X (H.₀ Y)
normalize s′ g = record
  { to   = λ x → nf (proj₁ (g ⟨$⟩ x)) (s′ ⟨$⟩ x)
  ; cong = λ x≈y → nf-cong (Perm-symbol (Func.cong g x≈y)) (Func.cong s′ x≈y)
  }

------------------------------------------------------------------------
-- Reachability

module _ (U : PH.PointedCoalgebra) where
  private
    module U = PH.PointedCoalgebra U

  reach⇐ : PH⊤.IsReachable ι⟨ U ⟩ → PH.IsReachable U
  reach⇐ reach {S} m m-mono = record
    { inv = record
      { morphism        = record { f = n′.f ; commutes = λ {y} → n-commutes {y} }
      ; preserves-point = n′.preserves-point
      }
    ; iso = record { isoˡ = isoˡ ; isoʳ = isoʳ }
    }
    where
      module S = PH.PointedCoalgebra S
      module m = PH.PointedCoalgebra-Morphism m

      m′ : PH⊤.PointedCoalgebra-Morphism ι⟨ S ⟩ ι⟨ U ⟩
      m′ = record
        { morphism        = record { f = m.f ; commutes = λ {x} → inj₁ (m.commutes {x}) }
        ; preserves-point = m.preserves-point
        }

      open IsIso (reach m′ m-mono)
      module n′ = PH⊤.PointedCoalgebra-Morphism inv

      n-commutes : ∀ {y} → Setoid._≈_ (H.₀ S.A) (S.α ⟨$⟩ (n′.f ⟨$⟩ y))
                                                 (H.₁ n′.f ⟨$⟩ (U.α ⟨$⟩ y))
      n-commutes {y} = ι-reflect {c} {ℓ} {S.A} symbols (n′.commutes {y})
        where
          symbols : proj₁ (S.α ⟨$⟩ (n′.f ⟨$⟩ y)) ≡ proj₁ (U.α ⟨$⟩ y)
          symbols = trans (sym (Perm-symbol (m.commutes {n′.f ⟨$⟩ y})))
                          (Perm-symbol (Func.cong U.α (isoʳ {y})))

  reach⇒ : PH.IsReachable U → PH⊤.IsReachable ι⟨ U ⟩
  reach⇒ reach {S} m m-mono = record
    { inv = record
      { morphism        = record { f = n.f ; commutes = λ {y} → n′-commutes {y} }
      ; preserves-point = n.preserves-point
      }
    ; iso = record { isoˡ = isoˡ ; isoʳ = isoʳ }
    }
    where
      module S = PH⊤.PointedCoalgebra S
      module m = PH⊤.PointedCoalgebra-Morphism m
      module H⊤S = Setoid (H⊤.₀ S.A)

      -- the normalization of S.α along U.α ∘ m.f
      s̃ : Func S.A (H.₀ S.A)
      s̃ = normalize S.α (U.α 𝒮.∘ m.f)

      m̃ : PH.PointedCoalgebra-Morphism (PH.pointed S.A s̃ S.point) U
      m̃ = record
        { morphism        = record
          { f        = m.f
          ; commutes = λ {x} → Setoid.sym (H.₀ U.A)
              (nf-H₁ m.f refl {S.α ⟨$⟩ x} (Setoid.sym (H⊤.₀ U.A) (m.commutes {x})))
          }
        ; preserves-point = m.preserves-point
        }

      open IsIso (reach m̃ m-mono)
      module n = PH.PointedCoalgebra-Morphism inv

      n′-commutes : ∀ {y} → S.α ⟨$⟩ (n.f ⟨$⟩ y) H⊤S.≈ ⌜ H.₁ n.f ⟨$⟩ (U.α ⟨$⟩ y) ⌝
      n′-commutes {y} = H⊤S.trans (H⊤S.sym (nf-ι defined)) (inj₁ (n.commutes {y}))
        where
          defined : Defined (S.α ⟨$⟩ (n.f ⟨$⟩ y))
          defined = H₁-Defined m.f (Setoid.sym (H⊤.₀ U.A) (m.commutes {n.f ⟨$⟩ y}))

------------------------------------------------------------------------
-- Trees

module _ (U : PH.PointedCoalgebra) where
  private
    module U = PH.PointedCoalgebra U
    module ⊑⊤ = IsPartialOrder (⊑⊤-isPartialOrder {c} {ℓ} U.A)

  tree⇒ : OT.IsTree U → OT⊤.IsTree ι⟨ U ⟩
  tree⇒ (reach , minimal) = reach⇒ U reach , minimal⊤
    where
      minimal⊤ : ∀ t′ → PH⊤.IsReachable (ι⟨ U ⟩ OT⊤.[α≔ t′ ]) →
                 (∀ x → _⊑⊤_ {c} {ℓ} U.A (t′ ⟨$⟩ x) ⌜ U.α ⟨$⟩ x ⌝) →
                 (∀ x → _⊑⊤_ {c} {ℓ} U.A ⌜ U.α ⟨$⟩ x ⌝ (t′ ⟨$⟩ x))
      minimal⊤ t′ reach′ t′⊑u x =
        ⊑⊤.trans (inj₁ (minimal t̃ reach̃ t̃⊑u x)) (⊑⊤.reflexive (ιt̃≈t′ {x}))
        where
          t̃ : Func U.A (H.₀ U.A)
          t̃ = normalize t′ U.α

          t̃⊑u : ∀ x → _⊑H_ {c} {ℓ} U.A (t̃ ⟨$⟩ x) (U.α ⟨$⟩ x)
          t̃⊑u x = nf-⊑ refl (t′⊑u x)

          ιt̃≈t′ : ι[ U.A ] 𝒮.∘ t̃ 𝒮.≈ t′
          ιt̃≈t′ {x} = nf-ι (⊑-Defined (t′⊑u x))

          reach̃ : PH.IsReachable (U OT.[α≔ t̃ ])
          reach̃ = reach⇐ (U OT.[α≔ t̃ ])
                    (PH⊤.IsReachable-resp-≈ {α = t′} {α′ = ι[ U.A ] 𝒮.∘ t̃}
                      (λ {x} → Setoid.sym (H⊤.₀ U.A) (ιt̃≈t′ {x})) reach′)

  tree⇐ : OT⊤.IsTree ι⟨ U ⟩ → OT.IsTree U
  tree⇐ (reach′ , minimal′) = reach⇐ U reach′ , minimal
    where
      minimal : ∀ t → PH.IsReachable (U OT.[α≔ t ]) →
                (∀ x → _⊑H_ {c} {ℓ} U.A (t ⟨$⟩ x) (U.α ⟨$⟩ x)) →
                (∀ x → _⊑H_ {c} {ℓ} U.A (U.α ⟨$⟩ x) (t ⟨$⟩ x))
      minimal t reach t⊑u x = go (minimal′ (ι[ U.A ] 𝒮.∘ t) (reach⇒ (U OT.[α≔ t ]) reach)
                                            (λ x → inj₁ (t⊑u x)) x)
        where
          go : _⊑⊤_ {c} {ℓ} U.A ⌜ U.α ⟨$⟩ x ⌝ ⌜ t ⟨$⟩ x ⌝ → _⊑H_ {c} {ℓ} U.A (U.α ⟨$⟩ x) (t ⟨$⟩ x)
          go (inj₁ u⊑t) = u⊑t
          go (inj₂ bu)  = AllBot-least {c} {ℓ} U.A (sym (Perm-symbol (t⊑u x))) bu

  tree⇔ : OT.IsTree U ⇔ OT⊤.IsTree ι⟨ U ⟩
  tree⇔ = mk⇔ tree⇒ tree⇐
