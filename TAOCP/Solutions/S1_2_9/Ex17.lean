/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex17

/-! # Exercise 1.2.9-17: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex17

/-- The solution of exercise 1.2.9-17. -/
theorem solved : statement := by
  intro n r
  have h := eq27 (R := ℚ) n (r : ℚ)
  have h2 : (Nat.multichoose r n : ℚ) * n.factorial = ∏ i ∈ Finset.range n, ((r : ℚ) + i) := by
    have e1 := Nat.ascFactorial_eq_factorial_mul_choose' r n
    have e2 := Nat.ascFactorial_eq_prod_range r n
    rw [← Nat.multichoose_eq r n] at e1
    have e3 : ((r.ascFactorial n : ℕ) : ℚ) = ∏ i ∈ Finset.range n, ((r : ℚ) + i) := by
      rw [e2]; push_cast; rfl
    rw [← e3, e1]
    push_cast
    ring
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  simp only [answer, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hn, h2, h]

end TAOCP.S1_2_9.Ex17
