{-# OPTIONS --without-K --safe #-}

-- Pointed coalgebras.
--
-- For an endofunctor F on 𝒞 and an object I of 𝒞, a pointed
-- F-coalgebra is an F-coalgebra (C , c) (in the sense of
-- agda-categories) together with a point * : I ⇒ C.  For 𝒞 = Set and
-- I = 1 this is a triple (C , c , *) with * ∈ C, as in the paper.
-- Morphisms are F-coalgebra morphisms preserving the point, giving the
-- category PCoalgebras (written Coalg_*(F) in the paper).
open import Level using (Level; _⊔_)
open import Categories.Category using (Category)
open import Categories.Functor using (Endofunctor)

module PointedCoalgebra
  {o ℓ e : Level} {𝒞 : Category o ℓ e}
  (F : Endofunctor 𝒞)
  (I : Category.Obj 𝒞)
  where

open import Categories.Functor using (Functor)
open import Categories.Functor.Coalgebra
  using (F-Coalgebra; F-Coalgebra-Morphism; F-Coalgebra-on)
open import Categories.Category.Construction.F-Coalgebras using (F-Coalgebras)
import Categories.Morphism as Morphism

private
  module 𝒞 = Category 𝒞
  module F = Functor F
  module FC = Category (F-Coalgebras F)

open 𝒞 using (_⇒_; _∘_; _≈_)

------------------------------------------------------------------------
-- Objects and morphisms

record PointedCoalgebra : Set (o ⊔ ℓ) where
  field
    coalgebra : F-Coalgebra F

  open F-Coalgebra coalgebra public

  field
    point : I ⇒ A

-- a pointed coalgebra from its components
pointed : (A : 𝒞.Obj) → F-Coalgebra-on F A → I ⇒ A → PointedCoalgebra
pointed A α * = record { coalgebra = record { A = A ; α = α } ; point = * }

record PointedCoalgebra-Morphism (X Y : PointedCoalgebra) : Set (ℓ ⊔ e) where
  private
    module X = PointedCoalgebra X
    module Y = PointedCoalgebra Y
  field
    morphism : F-Coalgebra-Morphism X.coalgebra Y.coalgebra

  open F-Coalgebra-Morphism morphism public

  field
    preserves-point : f ∘ X.point ≈ Y.point

------------------------------------------------------------------------
-- The category of pointed coalgebras

PCoalgebras : Category (o ⊔ ℓ) (ℓ ⊔ e) e
PCoalgebras = record
  { Obj       = PointedCoalgebra
  ; _⇒_       = PointedCoalgebra-Morphism
  ; _≈_       = λ g h → PointedCoalgebra-Morphism.f g ≈ PointedCoalgebra-Morphism.f h
  ; id        = λ {X} → record
    { morphism        = FC.id
    ; preserves-point = 𝒞.identityˡ
    }
  ; _∘_       = λ {X} {Y} {Z} g h → record
    { morphism        = PointedCoalgebra-Morphism.morphism g FC.∘ PointedCoalgebra-Morphism.morphism h
    ; preserves-point =
      let module X = PointedCoalgebra X
          module g = PointedCoalgebra-Morphism g
          module h = PointedCoalgebra-Morphism h
          open 𝒞.HomReasoning
      in begin
        (g.f ∘ h.f) ∘ X.point ≈⟨ 𝒞.assoc ⟩
        g.f ∘ (h.f ∘ X.point) ≈⟨ refl⟩∘⟨ h.preserves-point ⟩
        g.f ∘ _               ≈⟨ g.preserves-point ⟩
        _                     ∎
    }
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

-- forgetting the point
Forget-point : Functor PCoalgebras (F-Coalgebras F)
Forget-point = record
  { F₀           = PointedCoalgebra.coalgebra
  ; F₁           = PointedCoalgebra-Morphism.morphism
  ; identity     = 𝒞.Equiv.refl
  ; homomorphism = 𝒞.Equiv.refl
  ; F-resp-≈     = λ e → e
  }

------------------------------------------------------------------------
-- Reachability

-- no proper pointed subcoalgebras: every morphism into C whose
-- underlying morphism is monic (in Set: injective) is an isomorphism
IsReachable : PointedCoalgebra → Set (o ⊔ ℓ ⊔ e)
IsReachable C =
  ∀ {S : PointedCoalgebra} (m : PointedCoalgebra-Morphism S C) →
  Morphism.Mono 𝒞 (PointedCoalgebra-Morphism.f m) → Morphism.IsIso PCoalgebras m

-- reachability only depends on the structure up to ≈
IsReachable-resp-≈ : ∀ {A} {α α′ : F-Coalgebra-on F A} {* : I ⇒ A} → α ≈ α′ →
                     IsReachable (pointed A α *) → IsReachable (pointed A α′ *)
IsReachable-resp-≈ {A} {α} {α′} {*} α≈α′ reach {S} m m-mono = record
  { inv = record
    { morphism        = record
      { f        = n.f
      ; commutes = begin
          S.α ∘ n.f       ≈⟨ n.commutes ⟩
          F.₁ n.f ∘ α     ≈⟨ refl⟩∘⟨ α≈α′ ⟩
          F.₁ n.f ∘ α′    ∎
      }
    ; preserves-point = n.preserves-point
    }
  ; iso = record { isoˡ = isoˡ ; isoʳ = isoʳ }
  }
  where
    module S = PointedCoalgebra S
    module m = PointedCoalgebra-Morphism m
    open 𝒞.HomReasoning

    -- m is also a morphism into (A , α , *)
    m′ : PointedCoalgebra-Morphism S (pointed A α *)
    m′ = record
      { morphism        = record
        { f        = m.f
        ; commutes = begin
            α ∘ m.f         ≈⟨ α≈α′ ⟩∘⟨refl ⟩
            α′ ∘ m.f        ≈⟨ m.commutes ⟩
            F.₁ m.f ∘ S.α   ∎
        }
      ; preserves-point = m.preserves-point
      }

    open Morphism.IsIso (reach m′ m-mono)
    module n = PointedCoalgebra-Morphism inv
