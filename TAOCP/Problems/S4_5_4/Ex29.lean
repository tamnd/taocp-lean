/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-29 [M25]

Let `p_1 < ... < p_m` be primes and `r = ⌊log n / log p_m⌋`. Prove that at
least `m^r / r!` of the numbers `1, ..., n` have all their prime factors among
`p_1, ..., p_m`. The primes form a nonempty finite set `S` with largest
element `p_m`, `r` is `Nat.log p_m n` (equal to the floor of the quotient of
logarithms for `n ≥ 1`), and the bound is written `m^r ≤ r! · count`.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex29

def statement : Prop :=
  ∀ (S : Finset ℕ) (hS : S.Nonempty), (∀ p ∈ S, p.Prime) → ∀ n : ℕ, 1 ≤ n →
    S.card ^ Nat.log (S.max' hS) n ≤ (Nat.log (S.max' hS) n).factorial *
      ((Finset.Icc 1 n).filter (fun k => ∀ p ∈ k.primeFactors, p ∈ S)).card

end TAOCP.S4_5_4.Ex29
