/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_4.Ex13

namespace TAOCP.S3_3_4.Ex13

/-- The rows `(1, 0)` and `(√2, 0)` give `f(x₁, x₂) = (x₁ + √2 x₂)²`. -/
theorem form_eq (x : Fin 2 → ℤ) :
    form !![1, 0; Real.sqrt 2, 0] x = ((x 0 : ℝ) + x 1 * Real.sqrt 2) ^ 2 := by
  simp [form, Fin.sum_univ_two]

theorem solved : statement := by
  refine ⟨2, !![1, 0; Real.sqrt 2, 0], by simp [Matrix.det_fin_two], ?_, ?_⟩
  · intro x hx
    rw [form_eq]
    have hne : (x 0 : ℝ) + x 1 * Real.sqrt 2 ≠ 0 := by
      intro h
      by_cases h1 : x 1 = 0
      · apply hx
        have h0 : x 0 = 0 := by
          rw [h1] at h
          exact_mod_cast (by simpa using h : (x 0 : ℝ) = 0)
        funext i
        fin_cases i
        · exact h0
        · exact h1
      · have h1' : (x 1 : ℝ) ≠ 0 := by exact_mod_cast h1
        apply irrational_sqrt_two.ne_rational (-x 0) (x 1)
        push_cast
        field_simp
        linarith
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, k, hk, -, hjk⟩ :=
      Real.exists_int_int_abs_mul_sub_le (Real.sqrt 2) (n := n + 1) (Nat.succ_pos n)
    refine ⟨![-j, k], fun h => ?_, ?_⟩
    · have := congrFun h 1
      simp at this
      omega
    · rw [form_eq]
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hb : |(k : ℝ) * Real.sqrt 2 - j| ≤ 1 / (n + 1) := by
        refine le_trans hjk (one_div_le_one_div_of_le hn1 ?_)
        push_cast
        linarith
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hn1]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have he : ((((![-j, k] : Fin 2 → ℤ) 0 : ℤ) : ℝ) + (((![-j, k] : Fin 2 → ℤ) 1 : ℤ) : ℝ)
          * Real.sqrt 2) ^ 2 = |(k : ℝ) * Real.sqrt 2 - j| ^ 2 := by
        rw [sq_abs]
        simp
        ring
      rw [he]
      have h0 := abs_nonneg ((k : ℝ) * Real.sqrt 2 - j)
      nlinarith

end TAOCP.S3_3_4.Ex13
