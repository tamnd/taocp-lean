/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Log

/-!
# Logarithms

The book writes `ln x` for the natural logarithm and `lg x` for the logarithm to base 2 (Section 1.2.2). In Lean, `ln x` is `Real.log x` and `log_b x` is `Real.logb b x`. This file defines `TAOCP.lg`. For a natural number `n ≥ 1`, `⌊lg n⌋` is `Nat.log 2 n`, and a statement about bit lengths uses `Nat.log 2` directly.
-/

namespace TAOCP

/-- The binary logarithm `lg x` of the book. -/
noncomputable def lg (x : ℝ) : ℝ := Real.logb 2 x

theorem lg_two_pow (k : ℕ) : lg (2 ^ k) = k := by
  rw [lg, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- The bridge to `Nat.log`: `⌊lg n⌋ = Nat.log 2 n`. -/
theorem floor_lg_natCast (n : ℕ) : ⌊lg n⌋ = Nat.log 2 n := by
  have h := Real.floor_logb_natCast (b := 2) (Nat.cast_nonneg (α := ℝ) n)
  rw [Int.log_natCast] at h
  simpa [lg] using h

end TAOCP
