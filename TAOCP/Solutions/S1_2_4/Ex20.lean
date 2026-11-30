/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex20

/-! # Exercise 1.2.4-20: a solution -/

namespace TAOCP.S1_2_4.Ex20

/-- The solution of exercise 1.2.4-20. -/
theorem solved : statement := by
  intro m a b x y hg h1 h2
  have hc : IsCoprime m a := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hg
  have h3 : a * x ≡ a * y [ZMOD m] := h1.trans (h2.symm.mul_right y)
  have : m ∣ a * (y - x) := by
    have := (Int.modEq_iff_dvd.1 h3); rw [mul_sub]; exact this
  exact Int.modEq_iff_dvd.2 (hc.dvd_of_dvd_mul_left this)

end TAOCP.S1_2_4.Ex20
