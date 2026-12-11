{-# OPTIONS --without-K --safe #-}

-- Searching for paths.
--
-- Paths (lists of natural numbers) can be enumerated: enum : ℕ → List ℕ
-- is surjective, with a section index (enum-index).  Combined with a
-- search for the least natural number satisfying a decidable predicate
-- (least), this picks a canonical path among all paths with a decidable
-- property.  The canonical choice only depends on the property, not on
-- the path that witnessed its existence (least-unique).
--
-- The enumeration goes through the binary natural numbers ℕᵇ, which
-- are in bijection with lists of bits; a list of natural numbers
-- n₁ ∷ n₂ ∷ … is encoded as the bits 1^n₁ 0 1^n₂ 0 ….
module Tree.PathSearch where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _<_; _+_; s≤s; <-cmp)
open import Data.Nat.Properties using (+-suc; +-identityʳ; m≤n⇒m<n∨m≡n)
open import Data.Nat.Binary using (ℕᵇ; zero; 2[1+_]; 1+[2_]) renaming (toℕ to toℕᵇ; fromℕ to fromℕᵇ)
open import Data.Nat.Binary.Properties using () renaming (fromℕ-toℕ to fromℕᵇ-toℕᵇ)
open import Data.Sum using (inj₁; inj₂)
open import Level using (Level)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

------------------------------------------------------------------------
-- Enumerating lists of natural numbers

private
  bits : ℕᵇ → List Bool
  bits zero      = []
  bits 2[1+ x ]  = true ∷ bits x
  bits 1+[2 x ]  = false ∷ bits x

  unbits : List Bool → ℕᵇ
  unbits []           = zero
  unbits (true ∷ bs)  = 2[1+ unbits bs ]
  unbits (false ∷ bs) = 1+[2 unbits bs ]

  bits-unbits : ∀ bs → bits (unbits bs) ≡ bs
  bits-unbits []           = refl
  bits-unbits (true ∷ bs)  = cong (true ∷_) (bits-unbits bs)
  bits-unbits (false ∷ bs) = cong (false ∷_) (bits-unbits bs)

  ones : ℕ → List Bool → List Bool
  ones zero    bs = bs
  ones (suc n) bs = true ∷ ones n bs

  encode : List ℕ → List Bool
  encode []       = []
  encode (n ∷ ns) = ones n (false ∷ encode ns)

  inc : List ℕ → List ℕ
  inc []       = []
  inc (n ∷ ns) = suc n ∷ ns

  decode : List Bool → List ℕ
  decode []           = []
  decode (false ∷ bs) = 0 ∷ decode bs
  decode (true ∷ bs)  = inc (decode bs)

  decode-ones : ∀ n bs → decode (ones n (false ∷ bs)) ≡ n ∷ decode bs
  decode-ones zero    bs = refl
  decode-ones (suc n) bs = cong inc (decode-ones n bs)

  decode-encode : ∀ ns → decode (encode ns) ≡ ns
  decode-encode []       = refl
  decode-encode (n ∷ ns) = trans (decode-ones n (encode ns)) (cong (n ∷_) (decode-encode ns))

enum : ℕ → List ℕ
enum k = decode (bits (fromℕᵇ k))

index : List ℕ → ℕ
index ns = toℕᵇ (unbits (encode ns))

enum-index : ∀ ns → enum (index ns) ≡ ns
enum-index ns =
  trans (cong (λ x → decode (bits x)) (fromℕᵇ-toℕᵇ (unbits (encode ns))))
        (trans (cong decode (bits-unbits (encode ns))) (decode-encode ns))

------------------------------------------------------------------------
-- The least natural number with a decidable property

module _ {p : Level} (P : ℕ → Set p) (P? : ∀ n → Dec (P n)) where

  record Least : Set p where
    field
      min   : ℕ
      holds : P min
      below : ∀ {j} → j < min → ¬ P j

  private
    go : ∀ fuel n → (∀ {j} → j < n → ¬ P j) → P (fuel + n) → Least
    go zero       n below pn = record { min = n ; holds = pn ; below = below }
    go (suc fuel) n below pf with P? n
    ... | yes pn = record { min = n ; holds = pn ; below = below }
    ... | no ¬pn = go fuel (suc n) below′ (subst P (sym (+-suc fuel n)) pf)
      where
        below′ : ∀ {j} → j < suc n → ¬ P j
        below′ (s≤s j≤n) with m≤n⇒m<n∨m≡n j≤n
        ... | inj₁ j<n  = below j<n
        ... | inj₂ refl = ¬pn

  least : ∀ {b} → P b → Least
  least {b} pb = go b 0 (λ ()) (subst P (sym (+-identityʳ b)) pb)

-- the least number only depends on the property
least-unique : ∀ {p q} {P : ℕ → Set p} {Q : ℕ → Set q} {P? : ∀ n → Dec (P n)} {Q? : ∀ n → Dec (Q n)} →
               (L : Least P P?) (L′ : Least Q Q?) → (∀ {n} → P n → Q n) → (∀ {n} → Q n → P n) →
               Least.min L ≡ Least.min L′
least-unique L L′ P⇒Q Q⇒P with <-cmp (Least.min L) (Least.min L′)
... | tri< m<m′ _ _ = ⊥-elim (Least.below L′ m<m′ (P⇒Q (Least.holds L)))
... | tri≈ _ m≡m′ _ = m≡m′
... | tri> _ _ m′<m = ⊥-elim (Least.below L m′<m (Q⇒P (Least.holds L′)))
