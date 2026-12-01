/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex17

/-! # Exercise 1.2.9-17: a solution -/

open PowerSeries Finset

namespace TAOCP.S1_2_9.Ex17

/-- The rising product `w (w + 1) ... (w + n - 1)` as the value of the Pochhammer polynomial. -/
theorem ascPochhammer_eval_eq_prod {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x = ∏ i ∈ range n, (x + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, prod_range_succ]
    simp

/-- The coefficient of `z^n` is the series `C(w + n - 1, n)` in `w`. -/
theorem coeff_series (n : ℕ) : coeff n series = Ring.multichoose (X : ℚ⟦X⟧) n := by
  rw [series, coeff_rescale, binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_neg',
    Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]

/-- The solution of exercise 1.2.9-17. -/
theorem solved : statement := by
  intro n m
  have h1 : (n.factorial : ℚ⟦X⟧) * coeff n series =
      ∑ k ∈ range (n + 1), (stirling1 n k : ℚ⟦X⟧) * X ^ k := by
    rw [coeff_series, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_eval_eq_prod, eq27]
  have h2 := congrArg (coeff m) h1
  rw [← map_natCast (C (R := ℚ)), coeff_C_mul, map_sum] at h2
  simp only [← map_natCast (C (R := ℚ)), coeff_C_mul_X_pow] at h2
  rw [sum_ite_eq (range (n + 1)) m] at h2
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [answer, eq_div_iff hn, mul_comm, h2]
  split_ifs with hm
  · rfl
  · have : stirling1 n m = 0 := Nat.stirlingFirst_eq_zero_of_lt (by simp at hm; omega)
    simp [this]

end TAOCP.S1_2_9.Ex17
