/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.1.4-8 [M18]

Any sequence of more than `n ^ 2` distinct numbers has a strictly increasing or strictly decreasing subsequence of more than `n` terms, and there is a sequence of `n ^ 2` distinct numbers with none. A subsequence is a set of places, and it is increasing when the sequence is strictly increasing on it.

Kind: K1.
-/

namespace TAOCP.S5_1_4.Ex8

def statement : Prop :=
  (∀ (n m : ℕ) (a : Fin m → ℕ), Function.Injective a → n ^ 2 < m →
    ∃ s : Finset (Fin m), n < s.card ∧ (StrictMonoOn a s ∨ StrictAntiOn a s)) ∧
  (∀ n : ℕ, ∃ a : Fin (n ^ 2) → ℕ, Function.Injective a ∧
    ∀ s : Finset (Fin (n ^ 2)), (StrictMonoOn a s ∨ StrictAntiOn a s) → s.card ≤ n)

end TAOCP.S5_1_4.Ex8
