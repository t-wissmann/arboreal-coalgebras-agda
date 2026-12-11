{-# OPTIONS --without-K --safe #-}

-- Paths in pointed coalgebras for H = A_Σ ∘ (-)⊥, for an analytic
-- functor A_Σ (Functor.OrderedAnalytic).
--
-- This generalizes Tree.Paths from polynomial to analytic functors,
-- and reuses its generic part: child t n is the n-th argument of a
-- term t (⊥ if out of range), and walking a path (a list of
-- positions, stored in reverse) along u : X → Term (Maybe X) either
-- ends in some node or falls off at a ⊥.
--
-- The difference to the polynomial case: equal elements of H X need
-- not have equal arguments at the same positions, only up to a
-- permutation.  So walking the same path along related structures need
-- not lead to related nodes; instead, every path can be translated
-- (Translate) to one that leads to a related node.  The translation is
-- injective.  The positions of related terms correspond via posℕ,
-- which extends Functor.Analytic.Perm-to to positions in ℕ.
--
-- Main result: a pointed H-coalgebra is reachable (in the sense of
-- PointedCoalgebra.IsReachable) iff every node is the end of a path
-- (reachable⇒paths, paths⇒reachable).
open import Level using (Level; _⊔_)
open import AnalyticSignature using (AnalyticSignature)

module Tree.AnalyticalPaths
  {s : Level} (ASig : AnalyticSignature s) {c ℓ : Level}
  where

open import Data.Empty using () renaming (⊥-elim to ⊥₀-elim)
open import Data.Empty.Polymorphic using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _<?_; s≤s)
open import Data.Nat.Properties using (≮⇒≥)
open import Data.Fin using (Fin; zero; suc; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; fromℕ<-toℕ; toℕ<n; toℕ-injective)
open import Data.Fin.Permutation using (_⟨$⟩ʳ_)
open import Data.List using (List; []; _∷_)
open import Data.List.Properties using (∷-injective)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)
open import Categories.Category.Instance.Setoids using (Setoids)
import Categories.Morphism as Morphism

open import Functor.Analytic ASig
  using (signature; ar; Term; _▸_; Perm; _∶_▸_; Lift⇒Perm; Pointwise-loop⁺;
         Perm-symbol; Perm-to; Perm-to-rel; Perm-to-injective)
open import Functor.Maybe using (_≈⊥_; ≈⊥-sym; ≈⊥-trans; map⊥)
open import Functor.OrderedAnalytic ASig using (H)

-- the generic part of Tree.Paths
open import Tree.Paths signature {c} {ℓ} public
  using ( lookup; lookup-toℕ; lookup-ext; lookup-nothing; child; lookup-rel; child-Lift
        ; lookup-map; step; walk; walk-sim; lookup-just; step-inv; 𝟙 )

------------------------------------------------------------------------
-- Maps of positions, extended to ℕ

module _ {k k′ : ℕ} (g : Fin k → Fin k′) where

  -- g acting on positions in ℕ (the identity out of range)
  finℕ : ℕ → ℕ
  finℕ n with n <? k
  ... | yes n<k = toℕ (g (fromℕ< n<k))
  ... | no _    = n

  finℕ-toℕ : ∀ i → finℕ (toℕ i) ≡ toℕ (g i)
  finℕ-toℕ i with toℕ i <? k
  ... | yes i<k = cong (λ j → toℕ (g j)) (fromℕ<-toℕ i i<k)
  ... | no ¬i<k = ⊥₀-elim (¬i<k (toℕ<n i))

  finℕ-injective : k ≡ k′ → (∀ {i j} → g i ≡ g j → i ≡ j) → ∀ {m n} → finℕ m ≡ finℕ n → m ≡ n
  finℕ-injective k≡k′ inj {m} {n} e with m <? k | n <? k
  ... | yes m<k | yes n<k =
    trans (sym (toℕ-fromℕ< m<k)) (trans (cong toℕ (inj (toℕ-injective e))) (toℕ-fromℕ< n<k))
  ... | no _    | no _    = e
  ... | yes m<k | no ¬n<k =
    ⊥₀-elim (¬n<k (subst (_< k) e (subst (toℕ (g (fromℕ< m<k)) <_) (sym k≡k′) (toℕ<n _))))
  ... | no ¬m<k | yes n<k =
    ⊥₀-elim (¬m<k (subst (_< k) (sym e) (subst (toℕ (g (fromℕ< n<k)) <_) (sym k≡k′) (toℕ<n _))))

lookup-out : ∀ {a} {X : Set a} {k} (xs : Fin k → Maybe X) n → k ≤ n → lookup xs n ≡ nothing
lookup-out {k = zero}  xs n       _       = refl
lookup-out {k = suc k} xs (suc n) (s≤s le) = lookup-out (λ i → xs (suc i)) n le

-- relating arguments along g relates the arguments along finℕ g
lookup-finℕ : ∀ {a b r} {X : Set a} {Y : Set b} (R : Maybe X → Maybe Y → Set r) → R nothing nothing →
              ∀ {k k′} (g : Fin k → Fin k′) → k ≡ k′ → (xs : Fin k → Maybe X) (ys : Fin k′ → Maybe Y) →
              (∀ i → R (xs i) (ys (g i))) → ∀ n → R (lookup xs n) (lookup ys (finℕ g n))
lookup-finℕ R R⊥ {k} {k′} g k≡k′ xs ys h n with n <? k
... | yes n<k = subst₂ R
                  (trans (sym (lookup-toℕ xs (fromℕ< n<k))) (cong (lookup xs) (toℕ-fromℕ< n<k)))
                  (sym (lookup-toℕ ys (g (fromℕ< n<k))))
                  (h (fromℕ< n<k))
... | no ¬n<k = subst₂ R (sym (lookup-out xs n (≮⇒≥ ¬n<k)))
                         (sym (lookup-out ys n (subst (_≤ n) k≡k′ (≮⇒≥ ¬n<k))))
                         R⊥

------------------------------------------------------------------------
-- Corresponding positions of related terms

module _ {a r} {X : Set a} {R : Maybe X → Maybe X → Set r} where

  -- the position of u that corresponds to position n of t
  posℕ : ∀ {t u} → Perm R t u → ℕ → ℕ
  posℕ P = finℕ (Perm-to {R = R} P)

  posℕ-toℕ : ∀ {t u} (P : Perm R t u) i → posℕ P (toℕ i) ≡ toℕ (Perm-to {R = R} P i)
  posℕ-toℕ P = finℕ-toℕ (Perm-to {R = R} P)

  posℕ-injective : ∀ {t u} (P : Perm R t u) {m n} → posℕ P m ≡ posℕ P n → m ≡ n
  posℕ-injective P = finℕ-injective (Perm-to {R = R} P) (cong ar (Perm-symbol P)) (Perm-to-injective {R = R} P)

  child-Perm : R nothing nothing → ∀ {t u} (P : Perm R t u) n → R (child t n) (child u (posℕ P n))
  child-Perm R⊥ {_ , xs} {_ , ys} P =
    lookup-finℕ R R⊥ (Perm-to {R = R} P) (cong ar (Perm-symbol P)) xs ys (Perm-to-rel {R = R} P)

------------------------------------------------------------------------
-- Translating paths
--
-- If R is a simulation up to translation of positions, i.e. every step
-- along u can be matched by a step along v (at an injectively
-- translated position), then every path along u can be translated to
-- a path along v, injectively.

module Translate {a b r} {X : Set a} {Y : Set b}
  {u : X → Term (Maybe X)} {v : Y → Term (Maybe Y)}
  (R : Maybe X → Maybe Y → Set r)
  (stp : ∀ {m m′} → R m m′ →
         Σ[ f ∈ (ℕ → ℕ) ] (∀ {n n′} → f n ≡ f n′ → n ≡ n′) × (∀ n → R (step u n m) (step v (f n) m′)))
  {x : X} {y : Y} (base : R (just x) (just y))
  where

  translate : ∀ ns → Σ[ ms ∈ List ℕ ] R (walk u x ns) (walk v y ms)
  translate []       = [] , base
  translate (n ∷ ns) = proj₁ (stp ρ) n ∷ proj₁ (translate ns) , proj₂ (proj₂ (stp ρ)) n
    where ρ = proj₂ (translate ns)

  tr : List ℕ → List ℕ
  tr ns = proj₁ (translate ns)

  tr-rel : ∀ ns → R (walk u x ns) (walk v y (tr ns))
  tr-rel ns = proj₂ (translate ns)

  -- the translation of n ∷ ns
  tr-step : List ℕ → ℕ → ℕ
  tr-step ns = proj₁ (stp (tr-rel ns))

  tr-injective : ∀ {ns ns′} → tr ns ≡ tr ns′ → ns ≡ ns′
  tr-injective {[]}     {[]}       _ = refl
  tr-injective {[]}     {_ ∷ _}    ()
  tr-injective {_ ∷ _}  {[]}       ()
  tr-injective {n ∷ ns} {n′ ∷ ns′} e with tr-injective {ns} {ns′} (proj₂ (∷-injective e))
  ... | refl = cong (_∷ ns) (proj₁ (proj₂ (stp (tr-rel ns))) (proj₁ (∷-injective e)))

------------------------------------------------------------------------
-- Pointed H-coalgebras

private
  𝒮 : Category _ _ _
  𝒮 = Setoids (s ⊔ c) (s ⊔ ℓ)
  module 𝒮 = Category 𝒮
  module H = Functor (H {c} {ℓ})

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

-- a morphism of pointed coalgebras m : S → T translates paths in T to
-- paths in S, such that walking the translated path in S and applying
-- m is walking the original path in T
module WalkHom {S T : PointedCoalgebra} (m : PointedCoalgebra-Morphism S T) where
  private
    module S = PointedCoalgebra S
    module T = PointedCoalgebra T
    module m = PointedCoalgebra-Morphism m
    module HT = Setoid (H.₀ T.A)

  Rel⊥ : Maybe (Setoid.Carrier T.A) → Maybe (Setoid.Carrier S.A) → Set (s ⊔ ℓ)
  Rel⊥ w w′ = _≈⊥_ T.A w (map⊥ m.f ⟨$⟩ w′)

  -- the structures at related nodes are related
  Perm-at : ∀ {y x} → Setoid._≈_ T.A y (m.f ⟨$⟩ x) →
            Perm (_≈⊥_ T.A) (T.α ⟨$⟩ y) (H.₁ m.f ⟨$⟩ (S.α ⟨$⟩ x))
  Perm-at e = HT.trans (Func.cong T.α e) m.commutes

  stp : ∀ {w w′} → Rel⊥ w w′ →
        Σ[ f ∈ (ℕ → ℕ) ] (∀ {n n′} → f n ≡ f n′ → n ≡ n′) ×
                         (∀ n → Rel⊥ (step (T.α ⟨$⟩_) n w) (step (S.α ⟨$⟩_) (f n) w′))
  stp {nothing} {nothing} _ = (λ n → n) , (λ e → e) , (λ _ → tt)
  stp {nothing} {just _}  e = ⊥-elim e
  stp {just _}  {nothing} e = ⊥-elim e
  stp {just y}  {just x}  e =
    posℕ (Perm-at e) , posℕ-injective (Perm-at e) ,
    λ n → subst (_≈⊥_ T.A (child (T.α ⟨$⟩ y) n))
                (lookup-map (map⊥ m.f ⟨$⟩_) refl (proj₂ (S.α ⟨$⟩ x)) (posℕ (Perm-at e) n))
                (child-Perm {R = _≈⊥_ T.A} tt (Perm-at e) n)

  -- at the nodes y and x, positions are translated along Perm-at
  stp-at : ∀ {w w′} (ρ : Rel⊥ w w′) {y x} → w ≡ just y → w′ ≡ just x →
           Σ[ e ∈ Setoid._≈_ T.A y (m.f ⟨$⟩ x) ] (∀ n → proj₁ (stp {w} {w′} ρ) n ≡ posℕ (Perm-at e) n)
  stp-at ρ refl refl = ρ , λ _ → refl

  open Translate {u = T.α ⟨$⟩_} {v = S.α ⟨$⟩_} Rel⊥ (λ {w} {w′} → stp {w} {w′})
                 {T.point ⟨$⟩ tt} {S.point ⟨$⟩ tt} (Setoid.sym T.A m.preserves-point) public

  walk-hom : ∀ ns → Σ[ ms ∈ List ℕ ] _≈⊥_ T.A (walkT T ns) (map⊥ m.f ⟨$⟩ walkT S ms)
  walk-hom = translate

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
    ... | π ∶ π∈G ▸ (q ▸ pw) =
      π ∶ π∈G ▸ (q ▸ λ i → attach-cong _ _ _ _ (child-path ns p (π ⟨$⟩ʳ i)) (child-path ns′ p′ _) (pw i))

    Sub : PointedCoalgebra
    Sub = pointed Nodes (record { to = β ; cong = β-cong })
                        (record { to = λ _ → (T.point ⟨$⟩ tt) , [] , refl ; cong = λ _ → C.refl })

    ι : PointedCoalgebra-Morphism Sub T
    ι = record
      { morphism        = record
        { f        = π
        ; commutes = λ { {y , ns , p} → Lift⇒Perm
            (refl ▸ Pointwise-loop⁺ (_≈⊥_ T.A) refl
                     {proj₂ (T.α ⟨$⟩ y)}
                     {λ i → map⊥ π ⟨$⟩ attach (toℕ i ∷ ns) (proj₂ (T.α ⟨$⟩ y) i) (child-path ns p i)}
                     (λ i → attach-π (toℕ i ∷ ns) (proj₂ (T.α ⟨$⟩ y) i) (child-path ns p i))) }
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
    Hinj {_ , xs} {_ , ys} (π ∶ π∈G ▸ (q ▸ pw)) = π ∶ π∈G ▸ (q ▸ λ i → ⊥inj (xs (π ⟨$⟩ʳ i)) (ys _) (pw i))

    from-just : (w : Maybe D.Carrier) {y : C.Carrier} → _≈⊥_ T.A (map⊥ f ⟨$⟩ w) (just y) → D.Carrier
    from-just nothing  e = ⊥-elim e
    from-just (just z) _ = z

    from-just-sec : (w : Maybe D.Carrier) {y : C.Carrier} (e : _≈⊥_ T.A (map⊥ f ⟨$⟩ w) (just y)) →
                    f ⟨$⟩ from-just w e C.≈ y
    from-just-sec nothing  e = ⊥-elim e
    from-just-sec (just z) e = e

    open WalkHom m using (walk-hom)

    -- the path to y, translated to S
    walkS : ∀ y → Σ[ w ∈ Maybe D.Carrier ] _≈⊥_ T.A (map⊥ f ⟨$⟩ w) (just y)
    walkS y = walkT S ms ,
              ≈⊥-trans T.A {map⊥ f ⟨$⟩ walkT S ms} {walkT T ns} {just y}
                (≈⊥-sym T.A {walkT T ns} {map⊥ f ⟨$⟩ walkT S ms} (proj₂ (walk-hom ns)))
                (proj₂ (path y))
      where
        ns = proj₁ (path y)
        ms = proj₁ (walk-hom ns)

    g₀ : C.Carrier → D.Carrier
    g₀ y = from-just (proj₁ (walkS y)) (proj₂ (walkS y))

    fg : ∀ y → f ⟨$⟩ g₀ y C.≈ y
    fg y = from-just-sec (proj₁ (walkS y)) (proj₂ (walkS y))

    g : Func T.A S.A
    g = record { to = g₀ ; cong = λ {y} {y′} e → inj (C.trans (fg y) (C.trans e (C.sym (fg y′)))) }

    back : ∀ w → _≈⊥_ T.A w (map⊥ f ⟨$⟩ (map⊥ g ⟨$⟩ w))
    back nothing  = tt
    back (just y) = C.sym (fg y)

    g-commutes : ∀ {y} → Setoid._≈_ (H.₀ S.A) (S.α ⟨$⟩ g₀ y) (H.₁ g ⟨$⟩ (T.α ⟨$⟩ y))
    g-commutes {y} = Hinj (HC.trans (HC.sym m.commutes)
                          (HC.trans (Func.cong T.α (fg y))
                            (Lift⇒Perm (refl ▸ Pointwise-loop⁺ (_≈⊥_ T.A) refl
                                       {proj₂ (T.α ⟨$⟩ y)}
                                       {λ i → map⊥ f ⟨$⟩ (map⊥ g ⟨$⟩ proj₂ (T.α ⟨$⟩ y) i)}
                                       (λ i → back (proj₂ (T.α ⟨$⟩ y) i))))))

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
