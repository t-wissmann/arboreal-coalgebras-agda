{-# OPTIONS --without-K --safe #-}

-- Order-enriched functors.
--
-- An endofunctor F on a category 𝒞 is order-enriched if the functor
--
--   𝒞 [ - , F - ] : 𝒞.op × 𝒞 → Setoids
--
-- factors through the category of posets, i.e. every hom-set
-- 𝒞 [ X , F Y ] carries a partial order (compatible with _≈_) such
-- that precomposition with any h : X′ ⇒ X and postcomposition with
-- F k for any k : Y ⇒ Y′ are monotone.
--
-- The factorization is a functor Hom-⊑ : 𝒞.op × 𝒞 → Posets whose
-- composite with the underlying-setoid functor Core : Posets → Setoids
-- is (on the nose, _≡F_) the functor (X , Y) ↦ 𝒞 [ X , F Y ].
-- This is the instance ℒ := Posets, U := id of the module LCoalgebra
-- of the arboreal-coalgebras paper repository.
--
-- Typical examples: a Set(oid)-functor F that factors through posets
-- (e.g. through complete semilattices), with 𝒞 [ X , F Y ] ordered
-- pointwise; or any endofunctor on a Pos-enriched category.
--
-- The module OrderEnriched below provides, for such a functor, the
-- order _⊑_ on 𝒞 [ X , F Y ] with its basic properties, and the
-- category LCoalgebras of F-coalgebras and lax coalgebra morphisms.
module OrderEnrichedFunctor where

open import Level using (Level; _⊔_; suc)
open import Data.Product using (_,_)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.Morphism.Bundles using (PosetHomomorphism)

open import Categories.Category using (Category; _[_≈_])
open import Categories.Category.Product using (_⁂_)
open import Categories.Functor using (Functor; Endofunctor; _∘F_)
  renaming (id to idF)
open import Categories.Functor.Bifunctor using (Bifunctor)
open import Categories.Functor.Hom using (Hom[_][-,-])
open import Categories.Category.Instance.Posets using (Posets)
open import Categories.Adjoint.Instance.PosetCore using (Core)
open import Categories.Functor.Equivalence using (_≡F_)
open import Categories.NaturalTransformation.NaturalIsomorphism
  using (NaturalIsomorphism)
open import Categories.Functor.Coalgebra using (F-Coalgebra; to-Coalgebra)

------------------------------------------------------------------------
-- The bundle

record OrderEnrichedFunctor {o ℓ e : Level} (𝒞 : Category o ℓ e) (ℓ⊑ : Level) :
                            Set (o ⊔ suc (ℓ ⊔ e ⊔ ℓ⊑)) where
  field
    F              : Endofunctor 𝒞
    Hom-⊑          : Bifunctor (Category.op 𝒞) 𝒞 (Posets ℓ e ℓ⊑)
    Hom-⊑-over-Hom : (Core ∘F Hom-⊑) ≡F (Hom[ 𝒞 ][-,-] ∘F (idF ⁂ F))

------------------------------------------------------------------------
-- The order on 𝒞 [ X , F Y ] and lax coalgebra morphisms

module OrderEnriched {o ℓ e ℓ⊑ : Level} {𝒞 : Category o ℓ e}
                     (H : OrderEnrichedFunctor 𝒞 ℓ⊑) where

  open OrderEnrichedFunctor H public

  private
    module 𝒞  = Category 𝒞
    module F  = Functor F
    module ⊑F = Functor Hom-⊑
    -- the strict equality induces a natural isomorphism whose
    -- components are heterogeneous identities; all properties below
    -- factor through it
    module over = NaturalIsomorphism (_≡F_.natIso Hom-⊑-over-Hom)

  open 𝒞 using (_⇒_; _∘_; _≈_)

  private
    -- the hom-poset on 𝒞 [ X , F Y ] and the translation of a morphism
    -- into an element of its carrier
    module P {X Y : 𝒞.Obj} = Poset (⊑F.₀ (X , Y))

    ⌞_⌟ : ∀ {X Y} → X ⇒ F.₀ Y → P.Carrier {X} {Y}
    ⌞_⌟ {X} {Y} f = over.⇐.η (X , Y) ⟨$⟩ f

  infix 4 _⊑_
  _⊑_ : ∀ {X Y} (f g : X ⇒ F.₀ Y) → Set ℓ⊑
  _⊑_ {X} {Y} f g = P._≤_ {X} {Y} ⌞ f ⌟ ⌞ g ⌟

  -- basic properties

  ⊑-reflexive : ∀ {X Y} {f g : X ⇒ F.₀ Y} → f ≈ g → f ⊑ g
  ⊑-reflexive {X} {Y} f≈g = P.reflexive (Func.cong (over.⇐.η (X , Y)) f≈g)

  ⊑-refl : ∀ {X Y} {f : X ⇒ F.₀ Y} → f ⊑ f
  ⊑-refl = ⊑-reflexive 𝒞.Equiv.refl

  ⊑-trans : ∀ {X Y} {f g h : X ⇒ F.₀ Y} → f ⊑ g → g ⊑ h → f ⊑ h
  ⊑-trans = P.trans

  ⊑-antisym : ∀ {X Y} {f g : X ⇒ F.₀ Y} → f ⊑ g → g ⊑ f → f ≈ g
  ⊑-antisym {X} {Y} {f} {g} f⊑g g⊑f = begin
    f                           ≈˘⟨ over.iso.isoʳ (X , Y) ⟩
    over.⇒.η (X , Y) ⟨$⟩ ⌞ f ⌟  ≈⟨ Func.cong (over.⇒.η (X , Y)) (P.antisym f⊑g g⊑f) ⟩
    over.⇒.η (X , Y) ⟨$⟩ ⌞ g ⌟  ≈⟨ over.iso.isoʳ (X , Y) ⟩
    g                           ∎
    where open 𝒞.HomReasoning

  -- the order is compatible with _≈_ on both sides

  ⊑-respˡ-≈ : ∀ {X Y} {f f′ g : X ⇒ F.₀ Y} → f ≈ f′ → f ⊑ g → f′ ⊑ g
  ⊑-respˡ-≈ f≈f′ f⊑g = ⊑-trans (⊑-reflexive (𝒞.Equiv.sym f≈f′)) f⊑g

  ⊑-respʳ-≈ : ∀ {X Y} {f g g′ : X ⇒ F.₀ Y} → g ≈ g′ → f ⊑ g → f ⊑ g′
  ⊑-respʳ-≈ g≈g′ f⊑g = ⊑-trans f⊑g (⊑-reflexive g≈g′)

  -- composition is monotone: simultaneously precomposition with h and
  -- postcomposition with F k (naturality of Hom-⊑-over-Hom transports
  -- monotonicity of ⊑F.₁)…

  ∘-resp-⊑ : ∀ {X X′ Y Y′} (k : Y ⇒ Y′) (h : X′ ⇒ X) {f g : X ⇒ F.₀ Y} →
             f ⊑ g → (F.₁ k ∘ (f ∘ h)) ⊑ (F.₁ k ∘ (g ∘ h))
  ∘-resp-⊑ {X} {X′} {Y} {Y′} k h {f} {g} f⊑g =
    P.trans (P.reflexive (over.⇐.commute (h , k) {f}))
      (P.trans (PosetHomomorphism.mono (⊑F.₁ (h , k)) f⊑g)
        (P.reflexive (P.Eq.sym (over.⇐.commute (h , k) {g}))))

  -- …and hence in each argument separately

  ∘-resp-⊑ˡ : ∀ {X Y Z} {g h : Y ⇒ F.₀ Z} → g ⊑ h → (f : X ⇒ Y) → (g ∘ f) ⊑ (h ∘ f)
  ∘-resp-⊑ˡ g⊑h f =
    ⊑-trans (⊑-reflexive (𝒞.Equiv.sym F-id∘))
      (⊑-trans (∘-resp-⊑ 𝒞.id f g⊑h)
        (⊑-reflexive F-id∘))
    where
      F-id∘ : ∀ {X Z} {k : X ⇒ F.₀ Z} → F.₁ 𝒞.id ∘ k ≈ k
      F-id∘ = 𝒞.Equiv.trans (𝒞.∘-resp-≈ˡ F.identity) 𝒞.identityˡ

  ∘-resp-⊑ʳ : ∀ {X Y Z} (k : Y ⇒ Z) {f g : X ⇒ F.₀ Y} → f ⊑ g → (F.₁ k ∘ f) ⊑ (F.₁ k ∘ g)
  ∘-resp-⊑ʳ k f⊑g =
    ⊑-trans (⊑-reflexive (𝒞.∘-resp-≈ʳ (𝒞.Equiv.sym 𝒞.identityʳ)))
      (⊑-trans (∘-resp-⊑ k 𝒞.id f⊑g)
        (⊑-reflexive (𝒞.∘-resp-≈ʳ 𝒞.identityʳ)))

  -- the lax morphism condition for a 𝒞-morphism between the carriers
  IsLax : (X Y : F-Coalgebra F) → F-Coalgebra.A X ⇒ F-Coalgebra.A Y → Set ℓ⊑
  IsLax X Y f = (F.₁ f ∘ X.α) ⊑ (Y.α ∘ f)
    where
      module X = F-Coalgebra X
      module Y = F-Coalgebra Y

  IsLax-resp-≈ : ∀ {X Y} {f g : F-Coalgebra.A X ⇒ F-Coalgebra.A Y} →
                 f ≈ g → IsLax X Y f → IsLax X Y g
  IsLax-resp-≈ f≈g =
    ⊑-respʳ-≈ (𝒞.∘-resp-≈ʳ f≈g) ⟨∘⟩ ⊑-respˡ-≈ (𝒞.∘-resp-≈ˡ (F.F-resp-≈ f≈g))
    where
      _⟨∘⟩_ : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (B → C) → (A → B) → A → C
      (g ⟨∘⟩ f) x = g (f x)

  record LaxCoalgebraMorphism (X Y : F-Coalgebra F) : Set (ℓ ⊔ ℓ⊑) where
    private
      module X = F-Coalgebra X
      module Y = F-Coalgebra Y
    field
      f   : X.A ⇒ Y.A
      lax : IsLax X Y f

  -- order-flavoured reasoning combinators, mixing ⊑-steps and ≈-steps
  module ⊑-Reasoning {X Y : 𝒞.Obj} where
    infix  1 begin_
    infixr 2 _⊑⟨_⟩_ _≈⟨_⟩_ _≈˘⟨_⟩_
    infix  3 _∎

    begin_ : {f g : X ⇒ F.₀ Y} → f ⊑ g → f ⊑ g
    begin p = p

    _⊑⟨_⟩_ : (f {g h} : X ⇒ F.₀ Y) → f ⊑ g → g ⊑ h → f ⊑ h
    _ ⊑⟨ p ⟩ q = ⊑-trans p q

    _≈⟨_⟩_ : (f {g h} : X ⇒ F.₀ Y) → f ≈ g → g ⊑ h → f ⊑ h
    _ ≈⟨ p ⟩ q = ⊑-trans (⊑-reflexive p) q

    _≈˘⟨_⟩_ : (f {g h} : X ⇒ F.₀ Y) → g ≈ f → g ⊑ h → f ⊑ h
    _ ≈˘⟨ p ⟩ q = ⊑-trans (⊑-reflexive (𝒞.Equiv.sym p)) q

    _∎ : (f : X ⇒ F.₀ Y) → f ⊑ f
    _ ∎ = ⊑-refl

  idᴸ : {X : F-Coalgebra F} → LaxCoalgebraMorphism X X
  idᴸ {X} = record
    { f   = 𝒞.id
    ; lax = ⊑-reflexive id-lax
    }
    where
      module X = F-Coalgebra X
      open 𝒞.HomReasoning
      id-lax : F.₁ 𝒞.id ∘ X.α ≈ X.α ∘ 𝒞.id
      id-lax = begin
        F.₁ 𝒞.id ∘ X.α ≈⟨ 𝒞.∘-resp-≈ˡ F.identity ⟩
        𝒞.id ∘ X.α    ≈⟨ 𝒞.identityˡ ⟩
        X.α           ≈˘⟨ 𝒞.identityʳ ⟩
        X.α ∘ 𝒞.id    ∎

  infixr 9 _∘ᴸ_
  _∘ᴸ_ : {X Y Z : F-Coalgebra F} →
         LaxCoalgebraMorphism Y Z → LaxCoalgebraMorphism X Y →
         LaxCoalgebraMorphism X Z
  _∘ᴸ_ {X} {Y} {Z} g f = record
    { f   = g.f ∘ f.f
    ; lax = begin
        F.₁ (g.f ∘ f.f) ∘ X.α      ≈⟨ 𝒞.∘-resp-≈ˡ F.homomorphism ⟩
        (F.₁ g.f ∘ F.₁ f.f) ∘ X.α  ≈⟨ 𝒞.assoc ⟩
        F.₁ g.f ∘ (F.₁ f.f ∘ X.α)  ⊑⟨ ∘-resp-⊑ʳ g.f f.lax ⟩
        F.₁ g.f ∘ (Y.α ∘ f.f)      ≈⟨ 𝒞.sym-assoc ⟩
        (F.₁ g.f ∘ Y.α) ∘ f.f      ⊑⟨ ∘-resp-⊑ˡ g.lax f.f ⟩
        (Z.α ∘ g.f) ∘ f.f          ≈⟨ 𝒞.assoc ⟩
        Z.α ∘ (g.f ∘ f.f)          ∎
    }
    where
      module X = F-Coalgebra X
      module Y = F-Coalgebra Y
      module Z = F-Coalgebra Z
      module f = LaxCoalgebraMorphism f
      module g = LaxCoalgebraMorphism g
      open ⊑-Reasoning

  -- the category of F-coalgebras and lax coalgebra morphisms;
  -- two lax morphisms are identified iff their underlying 𝒞-morphisms are
  LCoalgebras : Category (o ⊔ ℓ) (ℓ ⊔ ℓ⊑) e
  LCoalgebras = record
    { Obj       = F-Coalgebra F
    ; _⇒_       = LaxCoalgebraMorphism
    ; _≈_       = λ f g → LaxCoalgebraMorphism.f f ≈ LaxCoalgebraMorphism.f g
    ; id        = idᴸ
    ; _∘_       = _∘ᴸ_
    ; assoc     = 𝒞.assoc
    ; sym-assoc = 𝒞.sym-assoc
    ; identityˡ = 𝒞.identityˡ
    ; identityʳ = 𝒞.identityʳ
    ; identity² = 𝒞.identity²
    ; equiv     = record
      { refl  = 𝒞.Equiv.refl
      ; sym   = 𝒞.Equiv.sym
      ; trans = 𝒞.Equiv.trans
      }
    ; ∘-resp-≈  = 𝒞.∘-resp-≈
    }

  ------------------------------------------------------------------------
  -- Initial lax morphisms

  -- A lax morphism h : (A , α) → (B , β) is initial if α is the greatest
  -- coalgebra structure on A for which h is still lax: every α′ with
  -- F.₁ h ∘ α′ ⊑ β ∘ h satisfies α′ ⊑ α.  (For topological forgetful
  -- functors this is the usual notion of initial morphism, cf. the
  -- characterisation of initial sources in Coalg_lax.)
  Initial : {X Y : F-Coalgebra F} → LaxCoalgebraMorphism X Y → Set (ℓ ⊔ ℓ⊑)
  Initial {X} {Y} h =
    ∀ (α′ : X.A ⇒ F.₀ X.A) → IsLax (to-Coalgebra α′) Y h.f → α′ ⊑ X.α
    where
      module X = F-Coalgebra X
      module h = LaxCoalgebraMorphism h

  -- More generally, a source of lax morphisms (h j : X → cod j) is
  -- initial if X.α is the greatest coalgebra structure on X.A for which
  -- all h j are lax.  For CSL-ordered Set-functors this characterizes
  -- the initial sources with respect to the forgetful functor to Set,
  -- cf. the paper (lax coalgebras are topological); Initial is the case of a
  -- one-element source.
  IsInitialSource : ∀ {i} {I : Set i} {cod : I → F-Coalgebra F} {X : F-Coalgebra F} →
                    (∀ j → LaxCoalgebraMorphism X (cod j)) → Set (i ⊔ ℓ ⊔ ℓ⊑)
  IsInitialSource {cod = cod} {X} h =
    ∀ (α′ : X.A ⇒ F.₀ X.A) →
    (∀ j → IsLax (to-Coalgebra α′) (cod j) (LaxCoalgebraMorphism.f (h j))) → α′ ⊑ X.α
    where
      module X = F-Coalgebra X

  Initial-resp-≈ : {X Y : F-Coalgebra F} {h h′ : LaxCoalgebraMorphism X Y} →
                   LCoalgebras [ h ≈ h′ ] → Initial h → Initial h′
  Initial-resp-≈ h≈h′ h-init α′ h′-lax =
    h-init α′ (IsLax-resp-≈ (𝒞.Equiv.sym h≈h′) h′-lax)

  -- an isomorphism of lax coalgebra morphisms is an isomorphism of the
  -- underlying 𝒞-morphisms
  module _ where
    open import Categories.Morphism using (IsIso)

    IsIso-underlying : {X Y : F-Coalgebra F} {h : LaxCoalgebraMorphism X Y} →
                       IsIso LCoalgebras h → IsIso 𝒞 (LaxCoalgebraMorphism.f h)
    IsIso-underlying h-iso = record
      { inv = LaxCoalgebraMorphism.f inv
      ; iso = record { isoˡ = isoˡ ; isoʳ = isoʳ }
      }
      where open IsIso h-iso

    -- initial morphisms are closed under precomposition with isomorphisms
    Initial-∘Iso : {X Y Z : F-Coalgebra F} (m : LaxCoalgebraMorphism Y Z)
                   {h : LaxCoalgebraMorphism X Y} → IsIso LCoalgebras h →
                   Initial m → Initial (m ∘ᴸ h)
    Initial-∘Iso {X} {Y} {Z} m {h} h-iso m-init α′ mh-lax = begin
      α′                                        ≈˘⟨ F-id∘ ⟩
      F.₁ 𝒞.id ∘ α′                             ≈˘⟨ 𝒞.identityʳ ⟩
      (F.₁ 𝒞.id ∘ α′) ∘ 𝒞.id                    ≈˘⟨ 𝒞.∘-resp-≈ˡ (F.F-resp-≈ isoˡ) ⟩∘⟨refl ⟩
      (F.₁ (h⁻¹.f ∘ h.f) ∘ α′) ∘ 𝒞.id           ≈˘⟨ 𝒞.∘-resp-≈ʳ isoˡ ⟩
      (F.₁ (h⁻¹.f ∘ h.f) ∘ α′) ∘ (h⁻¹.f ∘ h.f)  ≈⟨ (𝒞.∘-resp-≈ˡ F.homomorphism ○ 𝒞.assoc) ⟩∘⟨refl ⟩
      (F.₁ h⁻¹.f ∘ (F.₁ h.f ∘ α′)) ∘ (h⁻¹.f ∘ h.f) ≈⟨ 𝒞.sym-assoc ⟩
      ((F.₁ h⁻¹.f ∘ (F.₁ h.f ∘ α′)) ∘ h⁻¹.f) ∘ h.f ≈⟨ 𝒞.assoc ⟩∘⟨refl ⟩
      (F.₁ h⁻¹.f ∘ ((F.₁ h.f ∘ α′) ∘ h⁻¹.f)) ∘ h.f ⊑⟨ ∘-resp-⊑ˡ (∘-resp-⊑ʳ h⁻¹.f β′⊑β) h.f ⟩
      (F.₁ h⁻¹.f ∘ Y.α) ∘ h.f                   ⊑⟨ ∘-resp-⊑ˡ h⁻¹.lax h.f ⟩
      (X.α ∘ h⁻¹.f) ∘ h.f                       ≈⟨ 𝒞.assoc ⟩
      X.α ∘ (h⁻¹.f ∘ h.f)                       ≈⟨ 𝒞.∘-resp-≈ʳ isoˡ ⟩
      X.α ∘ 𝒞.id                                ≈⟨ 𝒞.identityʳ ⟩
      X.α                                       ∎
      where
        module X = F-Coalgebra X
        module Y = F-Coalgebra Y
        module Z = F-Coalgebra Z
        module m = LaxCoalgebraMorphism m
        module h = LaxCoalgebraMorphism h
        open IsIso h-iso renaming (inv to h⁻¹)
        module h⁻¹ = LaxCoalgebraMorphism h⁻¹
        open ⊑-Reasoning
        open 𝒞.HomReasoning using (_⟩∘⟨_; _⟩∘⟨refl; _○_)

        F-id∘ : ∀ {X Z} {k : X ⇒ F.₀ Z} → F.₁ 𝒞.id ∘ k ≈ k
        F-id∘ = 𝒞.Equiv.trans (𝒞.∘-resp-≈ˡ F.identity) 𝒞.identityˡ

        -- transport α′ along h to a structure on Y.A for which m is lax
        β′ : Y.A ⇒ F.₀ Y.A
        β′ = (F.₁ h.f ∘ α′) ∘ h⁻¹.f

        m-lax-β′ : IsLax (to-Coalgebra β′) Z m.f
        m-lax-β′ = begin
          F.₁ m.f ∘ ((F.₁ h.f ∘ α′) ∘ h⁻¹.f)       ≈⟨ 𝒞.sym-assoc ○ (𝒞.sym-assoc ⟩∘⟨refl) ⟩
          ((F.₁ m.f ∘ F.₁ h.f) ∘ α′) ∘ h⁻¹.f       ≈˘⟨ (F.homomorphism ⟩∘⟨refl) ⟩∘⟨refl ⟩
          (F.₁ (m.f ∘ h.f) ∘ α′) ∘ h⁻¹.f           ⊑⟨ ∘-resp-⊑ˡ mh-lax h⁻¹.f ⟩
          (Z.α ∘ (m.f ∘ h.f)) ∘ h⁻¹.f              ≈⟨ 𝒞.assoc ○ 𝒞.∘-resp-≈ʳ 𝒞.assoc ⟩
          Z.α ∘ (m.f ∘ (h.f ∘ h⁻¹.f))              ≈⟨ 𝒞.∘-resp-≈ʳ (𝒞.∘-resp-≈ʳ isoʳ) ⟩
          Z.α ∘ (m.f ∘ 𝒞.id)                       ≈⟨ 𝒞.∘-resp-≈ʳ 𝒞.identityʳ ⟩
          Z.α ∘ m.f                                ∎

        β′⊑β : β′ ⊑ Y.α
        β′⊑β = m-init β′ m-lax-β′
