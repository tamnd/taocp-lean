/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Harmonic numbers

The book writes `H_n` for `1 + 1/2 + ... + 1/n` and `H_n^(r)` for `1 + 1/2^r + ... + 1/n^r` (Section 1.2.7). `H_n` is `harmonic n` of Mathlib, a rational number. This file defines `TAOCP.harmonicPow r n` for a natural exponent `r`. The book also uses other exponents. They get their own definition when an item needs them.
-/

namespace TAOCP

/-- Knuth's `H_n^(r)` of Section 1.2.7, Eq. (4), for a natural exponent `r`. -/
def harmonicPow (r n : ℕ) : ℚ := ∑ i ∈ Finset.range n, ((i + 1 : ℚ) ^ r)⁻¹

@[simp]
theorem harmonicPow_zero_right (r : ℕ) : harmonicPow r 0 = 0 := by
  simp [harmonicPow]

theorem harmonicPow_succ (r n : ℕ) :
    harmonicPow r (n + 1) = harmonicPow r n + ((n + 1 : ℚ) ^ r)⁻¹ := by
  simp [harmonicPow, Finset.sum_range_succ]

/-- The bridge to Mathlib: `H_n^(1) = H_n`. -/
theorem harmonicPow_one (n : ℕ) : harmonicPow 1 n = harmonic n := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih => rw [harmonicPow_succ, ih, harmonic_succ]; push_cast; rw [pow_one]

end TAOCP
