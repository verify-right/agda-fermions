{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionAsymptoticUpper where

-- Upper bound for the number of fermionic states of doubled energy ≤ B.
--
-- The states of `State n` of doubled energy at most B (`Arithmetic.FermionEnergy.enumerate`)
-- are counted by `Arithmetic.EnergyCounting.count` on the odd weights
-- 2p+1, 2(p+1)+1, … (the doubled mode energies, Lean `Fermion.weight`).
-- Consequently, for rational t = p/r ≤ 1,
--     D(B) · t^B ≤ ∏ (1 + t^(2i+1)),
-- the finite Chernoff bound behind Lean `fermionCount_le_exp`
-- (openai/math, SpectralBooks/EnergyStates.lean), with t = e^{-a/2} rational.
-- This is the upper-bound half of the square-root shape; the matching
-- lower bound is not formalized.

open import Arithmetic.EnergyCounting using (count; gate; denom; numer; count-bound)
open import Arithmetic.FilteredLength public using (length-filter-++; length-filter-map; length-filter-cong; length-filter-none)
open import Arithmetic.FermionEnergy using (weightFrom; enumerate; allStates)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_)
open import Data.Nat.Properties using (_≤?_; +-comm)
open import Data.Nat.Properties using (m+n≤o⇒m≤o∸n; m≤o∸n⇒m+n≤o; m+n≤o⇒m≤o)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; map; filter; length)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; trans; sym; subst)

-- Odd weights 2p+1, 2(p+1)+1, … for n modes starting at mode p.
oddWeights : ℕ → ℕ → List ℕ
oddWeights p zero    = []
oddWeights p (suc n) = (2 * p + 1) ∷ oddWeights (suc p) n

------------------------------------------------------------------------
-- The occupied mode shifts the budget by its weight

-- States of State n, counted from mode p, with energy at most B.
states : ℕ → ℕ → ℕ → ℕ
states p n B = length (filter (λ x → weightFrom p x ≤? B) (allStates n))

-- The count of an occupied head, with the gate on w ≤ B decided by d.
occupied : ∀ n p B (d : Dec (2 * p + 1 ≤ B))
  → states (suc p) n (B ∸ (2 * p + 1)) ≡ count (oddWeights (suc p) n) (B ∸ (2 * p + 1))
  → length (filter (λ x → weightFrom p (true ∷ x) ≤? B) (allStates n))
  ≡ gate d (count (oddWeights (suc p) n) (B ∸ (2 * p + 1)))
occupied n p B (yes w≤B) ih =
  trans (length-filter-cong (λ x → weightFrom p (true ∷ x) ≤? B)
          (λ x → weightFrom (suc p) x ≤? (B ∸ (2 * p + 1)))
          (λ x h → m+n≤o⇒m≤o∸n (weightFrom (suc p) x) (subst (_≤ B) (+-comm (2 * p + 1) _) h))
          (λ x h → subst (_≤ B) (+-comm _ (2 * p + 1)) (m≤o∸n⇒m+n≤o (weightFrom (suc p) x) w≤B h)) (allStates n))
        ih
occupied n p B (no w≰B) _ =
  length-filter-none (λ x → weightFrom p (true ∷ x) ≤? B)
    (λ x h → w≰B (m+n≤o⇒m≤o (2 * p + 1) h)) (allStates n)

states-count : ∀ n p B → states p n B ≡ count (oddWeights p n) B
states-count zero p B = refl
states-count (suc n) p B =
  trans (length-++-filter n p B)
    (cong₂ _+_ (states-count n (suc p) B)
       (occupied n p B (2 * p + 1 ≤? B) (states-count n (suc p) (B ∸ (2 * p + 1)))))
  where
  length-++-filter : ∀ n p B →
    length (filter (λ x → weightFrom p x ≤? B) (allStates (suc n)))
    ≡ states (suc p) n B
      + length (filter (λ x → weightFrom p (true ∷ x) ≤? B) (allStates n))
  length-++-filter n p B =
    trans (length-filter-++ (λ x → weightFrom p x ≤? B)
            (map (false ∷_) (allStates n)) (map (true ∷_) (allStates n)))
      (cong₂ _+_
        (length-filter-map (λ x → weightFrom p x ≤? B) (false ∷_) (allStates n))
        (length-filter-map (λ x → weightFrom p x ≤? B) (true ∷_) (allStates n)))

-- Chernoff bound for the state count: D(B) · t^B ≤ ∏ (1 + t^(2i+1)),
-- cleared for t = p/r ≤ 1.
state-count-bound : ∀ n (p r B : ℕ) → p ≤ r
  → length (enumerate {n} B) * p ^ B * denom p r (oddWeights 0 n)
  ≤ r ^ B * numer p r (oddWeights 0 n)
state-count-bound n p r B p≤r =
  subst (λ c → c * p ^ B * denom p r (oddWeights 0 n) ≤ r ^ B * numer p r (oddWeights 0 n))
    (sym (states-count n 0 B)) (count-bound p r p≤r (oddWeights 0 n) B)
