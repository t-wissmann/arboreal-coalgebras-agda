{-# OPTIONS --without-K --safe #-}

-- Paths in pointed coalgebras for H = F_Σ ∘ (-)⊥.
--
-- An element of H X is a term (σ , xs) whose arguments xs i are
-- either ⊥ (nothing) or an element of X.  We address the arguments by
-- natural numbers: child t n is the n-th argument of t, and ⊥ if n is
-- out of range.  For a pointed H-coalgebra (C , u , *), a path is a
-- list of positions; walking it from * (walk) either ends in some
-- node or falls off at a ⊥.  Paths are stored in reverse: the head of
-- the list is the last step.
--
-- Using positions in ℕ (rather than in Fin (ar σ), which depends on
-- the node reached) makes paths a plain type with decidable equality.
--
-- Main result: a pointed H-coalgebra is reachable (in the sense of
-- PointedCoalgebra.IsReachable) iff every node is the end of a path
-- (reachable⇒paths, paths⇒reachable).
open import Level using (Level; _⊔_)
open import Signature using (Signature)

module Tree.Paths
  {s : Level} (Sig : Signature s) {c ℓ : Level}
  where

open import Data.Empty.Polymorphic using (⊥-elim) renaming (⊥ to Empty)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin; zero; suc; toℕ; cast)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans; subst)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)
open import Categories.Category.Instance.Setoids using (Setoids)
import Categories.Morphism as Morphism

open import Functor.Polynomial Sig using (Term; map; Lift; _▸_; Pointwise-loop⁻; Pointwise-loop⁺)
open import Functor.Maybe using (_≈⊥_; ≈⊥-refl; ≈⊥-sym; ≈⊥-trans; map⊥)
open import Functor.OrderedPolynomial Sig using (H)

------------------------------------------------------------------------
-- The n-th argument of a term

module _ {a} {A : Set a} where

  lookup : ∀ {k} → (Fin k → Maybe A) → ℕ → Maybe A
  lookup {zero}  xs n       = nothing
  lookup {suc k} xs zero    = xs zero
  lookup {suc k} xs (suc n) = lookup (λ i → xs (suc i)) n

  lookup-toℕ : ∀ {k} (xs : Fin k → Maybe A) (i : Fin k) → lookup xs (toℕ i) ≡ xs i
  lookup-toℕ {suc k} xs zero    = refl
  lookup-toℕ {suc k} xs (suc i) = lookup-toℕ (λ j → xs (suc j)) i

  -- lookup xs n only depends on the argument at position n
  lookup-ext : ∀ {k} {xs ys : Fin k → Maybe A} n →
               (∀ i → toℕ i ≡ n → xs i ≡ ys i) → lookup xs n ≡ lookup ys n
  lookup-ext {zero}  n       h = refl
  lookup-ext {suc k} zero    h = h zero refl
  lookup-ext {suc k} (suc n) h = lookup-ext n (λ i p → h (suc i) (cong suc p))

  lookup-nothing : ∀ {k} n → lookup {k} (λ _ → nothing) n ≡ nothing
  lookup-nothing {zero}  n       = refl
  lookup-nothing {suc k} zero    = refl
  lookup-nothing {suc k} (suc n) = lookup-nothing {k} n

  -- the n-th argument of a term (⊥ if out of range)
  child : Term (Maybe A) → ℕ → Maybe A
  child (σ , xs) n = lookup xs n

  module _ {r} (R : Maybe A → Maybe A → Set r) (R⊥ : R nothing nothing) where

    lookup-rel : ∀ {k} {xs ys : Fin k → Maybe A} →
                 (∀ i → R (xs i) (ys i)) → ∀ n → R (lookup xs n) (lookup ys n)
    lookup-rel {zero}  h n       = R⊥
    lookup-rel {suc k} h zero    = h zero
    lookup-rel {suc k} h (suc n) = lookup-rel (λ i → h (suc i)) n

    -- lifted relations are preserved by child
    child-Lift : ∀ {t u} → Lift R t u → ∀ n → R (child t n) (child u n)
    child-Lift {_ , xs} {_ , ys} (refl ▸ pw) = lookup-rel (Pointwise-loop⁻ R refl {xs} {ys} pw)

lookup-map : ∀ {a b} {A : Set a} {B : Set b} (g : Maybe A → Maybe B) → g nothing ≡ nothing →
             ∀ {k} (xs : Fin k → Maybe A) n → lookup (λ i → g (xs i)) n ≡ g (lookup xs n)
lookup-map g g⊥ {zero}  xs n       = sym g⊥
lookup-map g g⊥ {suc k} xs zero    = refl
lookup-map g g⊥ {suc k} xs (suc n) = lookup-map g g⊥ (λ i → xs (suc i)) n

------------------------------------------------------------------------
-- Walking along a path

module _ {a} {A : Set a} (u : A → Term (Maybe A)) where

  step : ℕ → Maybe A → Maybe A
  step n nothing  = nothing
  step n (just x) = child (u x) n

  walk : A → List ℕ → Maybe A
  walk r []       = just r
  walk r (n ∷ ns) = step n (walk r ns)

-- simulation: a relation preserved by every step is preserved by walking
walk-sim : ∀ {a b r} {A : Set a} {B : Set b} {u : A → Term (Maybe A)} {v : B → Term (Maybe B)}
           {x : A} {y : B} (R : Maybe A → Maybe B → Set r) →
           R (just x) (just y) → (∀ n {m m′} → R m m′ → R (step u n m) (step v n m′)) →
           ∀ ns → R (walk u x ns) (walk v y ns)
walk-sim R base stp []       = base
walk-sim R base stp (n ∷ ns) = stp n (walk-sim R base stp ns)

------------------------------------------------------------------------
-- Facts about a fixed setoid

private
  𝒮 : Category _ _ _
  𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)
  module 𝒮 = Category 𝒮
  module H = Functor (H {c} {ℓ})

module _ (X : Setoid (s ⊔ c) (s ⊔ ℓ)) where
  private
    module X = Setoid X

  lookup-just : ∀ {k} (xs : Fin k → X.Carrier) n {y} →
                _≈⊥_ X (lookup (λ i → just (xs i)) n) (just y) →
                Σ[ i ∈ Fin k ] (toℕ i ≡ n × xs i X.≈ y)
  lookup-just {zero}  xs n       e = ⊥-elim e
  lookup-just {suc k} xs zero    e = zero , refl , e
  lookup-just {suc k} xs (suc n) e with lookup-just (λ i → xs (suc i)) n e
  ... | i , p , q = suc i , cong suc p , q

  -- a step along a coalgebra structure respects ≈
  step-cong : (v : Func X (H.₀ X)) (n : ℕ) {w w′ : Maybe X.Carrier} →
              _≈⊥_ X w w′ → _≈⊥_ X (step (v ⟨$⟩_) n w) (step (v ⟨$⟩_) n w′)
  step-cong v n {nothing} {nothing} _ = tt
  step-cong v n {just x}  {just x′} e = child-Lift (_≈⊥_ X) tt (Func.cong v e) n
  step-cong v n {nothing} {just _}  e = ⊥-elim e
  step-cong v n {just _}  {nothing} e = ⊥-elim e

  -- the node before the last step of a path into y
  step-inv : (v : X.Carrier → Term (Maybe X.Carrier)) (n : ℕ) (w : Maybe X.Carrier) {y : X.Carrier} →
             _≈⊥_ X (step v n w) (just y) →
             Σ[ x ∈ X.Carrier ] (_≈⊥_ X w (just x) × _≈⊥_ X (child (v x) n) (just y))
  step-inv v n nothing  e = ⊥-elim e
  step-inv v n (just x) e = x , X.refl , e

------------------------------------------------------------------------
-- Pointed H-coalgebras

-- the one-element setoid; points are morphisms 𝟙 ⇒ C
𝟙 : Setoid (s ⊔ c) (s ⊔ ℓ)
𝟙 = record
  { Carrier       = ⊤
  ; _≈_           = λ _ _ → ⊤
  ; isEquivalence = record { refl = tt ; sym = λ _ → tt ; trans = λ _ _ → tt }
  }

open import PointedCoalgebra (H {c} {ℓ}) 𝟙

module _ (T : PointedCoalgebra) where
  private
    module T = PointedCoalgebra T

  -- walking from the point
  walkT : List ℕ → Maybe (Setoid.Carrier T.A)
  walkT = walk (T.α ⟨$⟩_) (T.point ⟨$⟩ tt)

  -- y is the end of a path
  HasPath : Setoid.Carrier T.A → Set (s ⊔ ℓ)
  HasPath y = Σ[ ns ∈ List ℕ ] _≈⊥_ T.A (walkT ns) (just y)

  Paths : Set (s ⊔ c ⊔ ℓ)
  Paths = ∀ y → HasPath y

-- morphisms of pointed coalgebras preserve walks
module _ {S T : PointedCoalgebra} (m : PointedCoalgebra-Morphism S T) where
  private
    module S = PointedCoalgebra S
    module T = PointedCoalgebra T
    module m = PointedCoalgebra-Morphism m

  walk-hom : ∀ ns → _≈⊥_ T.A (map⊥ m.f ⟨$⟩ walkT S ns) (walkT T ns)
  walk-hom = walk-sim (λ w w′ → _≈⊥_ T.A (map⊥ m.f ⟨$⟩ w) w′) m.preserves-point stp
    where
      stp : ∀ n {w w′} → _≈⊥_ T.A (map⊥ m.f ⟨$⟩ w) w′ →
            _≈⊥_ T.A (map⊥ m.f ⟨$⟩ step (S.α ⟨$⟩_) n w) (step (T.α ⟨$⟩_) n w′)
      stp n {nothing} {nothing} _ = tt
      stp n {nothing} {just _}  e = ⊥-elim e
      stp n {just _}  {nothing} e = ⊥-elim e
      stp n {just x}  {just y}  e =
        subst (λ z → _≈⊥_ T.A z (child (T.α ⟨$⟩ y) n))
          (lookup-map (map⊥ m.f ⟨$⟩_) refl (proj₂ (S.α ⟨$⟩ x)) n)
          (child-Lift (_≈⊥_ T.A) tt
            (Setoid.trans (H.₀ T.A) (Setoid.sym (H.₀ T.A) m.commutes) (Func.cong T.α e)) n)

------------------------------------------------------------------------
-- Reachable coalgebras have paths to every node

module _ (T : PointedCoalgebra) where
  private
    module T = PointedCoalgebra T
    module C = Setoid T.A
    W = walkT T

    -- the pointed subcoalgebra of the ends of paths
    Node : Set (s ⊔ c)
    Node = Σ[ y ∈ C.Carrier ] Σ[ ns ∈ List ℕ ] W ns ≡ just y

    Nodes : Setoid (s ⊔ c) (s ⊔ ℓ)
    Nodes = record
      { Carrier       = Node
      ; _≈_           = λ a b → proj₁ a C.≈ proj₁ b
      ; isEquivalence = record { refl = C.refl ; sym = C.sym ; trans = C.trans }
      }

    π : Func Nodes T.A
    π = record { to = proj₁ ; cong = λ e → e }

    attach : ∀ ns (w : Maybe C.Carrier) → W ns ≡ w → Maybe Node
    attach ns nothing  _ = nothing
    attach ns (just z) p = just (z , ns , p)

    attach-cong : ∀ ns ns′ w w′ (p : W ns ≡ w) (p′ : W ns′ ≡ w′) →
                  _≈⊥_ T.A w w′ → _≈⊥_ Nodes (attach ns w p) (attach ns′ w′ p′)
    attach-cong _ _ nothing  nothing  _ _ _ = tt
    attach-cong _ _ (just _) (just _) _ _ e = e
    attach-cong _ _ nothing  (just _) _ _ e = ⊥-elim e
    attach-cong _ _ (just _) nothing  _ _ e = ⊥-elim e

    attach-π : ∀ ns (w : Maybe C.Carrier) (p : W ns ≡ w) → _≈⊥_ T.A w (map⊥ π ⟨$⟩ attach ns w p)
    attach-π _ nothing  _ = tt
    attach-π _ (just _) _ = C.refl

    child-path : ∀ ns {y} → W ns ≡ just y → ∀ i → W (toℕ i ∷ ns) ≡ proj₂ (T.α ⟨$⟩ y) i
    child-path ns {y} p i =
      trans (cong (step (T.α ⟨$⟩_) (toℕ i)) p) (lookup-toℕ (proj₂ (T.α ⟨$⟩ y)) i)

    β : Node → Setoid.Carrier (H.₀ Nodes)
    β (y , ns , p) = proj₁ (T.α ⟨$⟩ y) ,
                     λ i → attach (toℕ i ∷ ns) (proj₂ (T.α ⟨$⟩ y) i) (child-path ns p i)

    β-cong : ∀ {a b} → proj₁ a C.≈ proj₁ b → Setoid._≈_ (H.₀ Nodes) (β a) (β b)
    β-cong {y , ns , p} {y′ , ns′ , p′} e with Func.cong T.α e
    ... | q ▸ pw = q ▸ λ i → attach-cong _ _ _ _ (child-path ns p i) (child-path ns′ p′ _) (pw i)

    Sub : PointedCoalgebra
    Sub = pointed Nodes (record { to = β ; cong = β-cong })
                        (record { to = λ _ → (T.point ⟨$⟩ tt) , [] , refl ; cong = λ _ → C.refl })

    ι : PointedCoalgebra-Morphism Sub T
    ι = record
      { morphism        = record
        { f        = π
        ; commutes = λ { {y , ns , p} →
            refl ▸ Pointwise-loop⁺ (_≈⊥_ T.A) refl
                     {proj₂ (T.α ⟨$⟩ y)}
                     {λ i → map⊥ π ⟨$⟩ attach (toℕ i ∷ ns) (proj₂ (T.α ⟨$⟩ y) i) (child-path ns p i)}
                     (λ i → attach-π (toℕ i ∷ ns) (proj₂ (T.α ⟨$⟩ y) i) (child-path ns p i)) }
        }
      ; preserves-point = C.refl
      }

  reachable⇒paths : IsReachable T → Paths T
  reachable⇒paths reach y =
    proj₁ (proj₂ node) , subst (λ w → _≈⊥_ T.A w (just y)) (sym (proj₂ (proj₂ node))) (isoʳ {y})
    where
      open Morphism.IsIso (reach ι (λ g₁ g₂ e → e))
      node = PointedCoalgebra-Morphism.f inv ⟨$⟩ y

------------------------------------------------------------------------
-- Coalgebras with paths to every node are reachable

module FromPaths {T : PointedCoalgebra} (path : Paths T)
                 {S : PointedCoalgebra} (m : PointedCoalgebra-Morphism S T)
                 (mono : Morphism.Mono 𝒮 (PointedCoalgebra-Morphism.f m)) where
  private
    module T = PointedCoalgebra T
    module S = PointedCoalgebra S
    module C = Setoid T.A
    module D = Setoid S.A
    module m = PointedCoalgebra-Morphism m
    module HC = Setoid (H.₀ T.A)
    f = m.f

    const : D.Carrier → Func 𝟙 S.A
    const a = record { to = λ _ → a ; cong = λ _ → D.refl }

    inj : ∀ {a b} → f ⟨$⟩ a C.≈ f ⟨$⟩ b → a D.≈ b
    inj {a} {b} e = mono (const a) (const b) (λ {_} → e) {tt}

    ⊥inj : ∀ w w′ → _≈⊥_ T.A (map⊥ f ⟨$⟩ w) (map⊥ f ⟨$⟩ w′) → _≈⊥_ S.A w w′
    ⊥inj nothing  nothing  _ = tt
    ⊥inj (just _) (just _) e = inj e
    ⊥inj nothing  (just _) e = ⊥-elim e
    ⊥inj (just _) nothing  e = ⊥-elim e

    Hinj : ∀ {t t′} → H.₁ f ⟨$⟩ t HC.≈ H.₁ f ⟨$⟩ t′ → Setoid._≈_ (H.₀ S.A) t t′
    Hinj {_ , xs} {_ , ys} (q ▸ pw) = q ▸ λ i → ⊥inj (xs i) (ys _) (pw i)

    from-just : (w : Maybe D.Carrier) {y : C.Carrier} → _≈⊥_ T.A (map⊥ f ⟨$⟩ w) (just y) → D.Carrier
    from-just nothing  e = ⊥-elim e
    from-just (just z) _ = z

    from-just-sec : (w : Maybe D.Carrier) {y : C.Carrier} (e : _≈⊥_ T.A (map⊥ f ⟨$⟩ w) (just y)) →
                    f ⟨$⟩ from-just w e C.≈ y
    from-just-sec nothing  e = ⊥-elim e
    from-just-sec (just z) e = e

    g₀ : C.Carrier → D.Carrier
    g₀ y = from-just (walkT S ns) (≈⊥-trans T.A {map⊥ f ⟨$⟩ walkT S ns} {walkT T ns} {just y}
                                     (walk-hom m ns) (proj₂ (path y)))
      where ns = proj₁ (path y)

    fg : ∀ y → f ⟨$⟩ g₀ y C.≈ y
    fg y = from-just-sec (walkT S ns) (≈⊥-trans T.A {map⊥ f ⟨$⟩ walkT S ns} {walkT T ns} {just y}
                                         (walk-hom m ns) (proj₂ (path y)))
      where ns = proj₁ (path y)

    g : Func T.A S.A
    g = record { to = g₀ ; cong = λ {y} {y′} e → inj (C.trans (fg y) (C.trans e (C.sym (fg y′)))) }

    back : ∀ w → _≈⊥_ T.A w (map⊥ f ⟨$⟩ (map⊥ g ⟨$⟩ w))
    back nothing  = tt
    back (just y) = C.sym (fg y)

    g-commutes : ∀ {y} → Setoid._≈_ (H.₀ S.A) (S.α ⟨$⟩ g₀ y) (H.₁ g ⟨$⟩ (T.α ⟨$⟩ y))
    g-commutes {y} = Hinj (HC.trans (HC.sym m.commutes)
                          (HC.trans (Func.cong T.α (fg y))
                            (refl ▸ Pointwise-loop⁺ (_≈⊥_ T.A) refl
                                       {proj₂ (T.α ⟨$⟩ y)}
                                       {λ i → map⊥ f ⟨$⟩ (map⊥ g ⟨$⟩ proj₂ (T.α ⟨$⟩ y) i)}
                                       (λ i → back (proj₂ (T.α ⟨$⟩ y) i)))))

  inverse : PointedCoalgebra-Morphism T S
  inverse = record
    { morphism        = record { f = g ; commutes = g-commutes }
    ; preserves-point = inj (C.trans (fg _) (C.sym m.preserves-point))
    }

  isIso : Morphism.IsIso PCoalgebras m
  isIso = record
    { inv = inverse
    ; iso = record { isoˡ = λ {z} → inj (fg (f ⟨$⟩ z)) ; isoʳ = λ {y} → fg y }
    }

paths⇒reachable : (T : PointedCoalgebra) → Paths T → IsReachable T
paths⇒reachable T path m mono = FromPaths.isIso path m mono
