/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex5

/-! # Exercise 1.2.7-5: a solution

Each term `1/k` of `H_n` is rounded down and up to a multiple of `1/D`, with `D = 10^20`. The two sums of integers are computed by the kernel, and they pin `H_10000` down to within `10^(-16)`.
-/

namespace TAOCP.S1_2_7.Ex5

/-- A lower bound for `H_n`: each term `1/k` is rounded down to a multiple of `1/D`. -/
theorem harmonic_ge (D n : ℕ) (hD : 0 < D) :
    ((∑ k ∈ Finset.range n, D / (k + 1) : ℕ) : ℚ) / D ≤ harmonic n := by
  rw [harmonic, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  rw [div_le_iff₀ hD']
  calc ((D / (k + 1) : ℕ) : ℚ) ≤ (D : ℚ) / ((k + 1 : ℕ) : ℚ) := Nat.cast_div_le
    _ = ((↑(k + 1) : ℚ))⁻¹ * D := by rw [div_eq_inv_mul]

/-- An upper bound for `H_n`: each term `1/k` is rounded up to a multiple of `1/D`. -/
theorem harmonic_le (D n : ℕ) (hD : 0 < D) :
    harmonic n ≤ ((∑ k ∈ Finset.range n, (D + k) / (k + 1) : ℕ) : ℚ) / D := by
  rw [harmonic, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hk : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  rw [le_div_iff₀ hD', inv_mul_le_iff₀ hk]
  have h1 := Nat.div_add_mod (D + k) (k + 1)
  have h2 := Nat.mod_lt (D + k) (Nat.succ_pos k)
  have h3 : D ≤ (k + 1) * ((D + k) / (k + 1)) := by
    generalize (D + k) / (k + 1) = q at h1 ⊢
    generalize (D + k) % (k + 1) = r at h1 h2
    nlinarith
  exact_mod_cast h3

/-- The rounded down sum for `n = 10000` and `D = 10^20`. -/
theorem sum_lower : ∑ k ∈ Finset.range 10000, 10 ^ 20 / (k + 1) = 978760603604438221576 := by
  decide +kernel

/-- The rounded up sum for `n = 10000` and `D = 10^20`. -/
theorem sum_upper :
    ∑ k ∈ Finset.range 10000, (10 ^ 20 + k) / (k + 1) = 978760603604438231528 := by
  decide +kernel

/-- The solution of exercise 1.2.7-5. -/
theorem solved : statement := by
  have hL := harmonic_ge (10 ^ 20) 10000 (by positivity)
  have hU := harmonic_le (10 ^ 20) 10000 (by positivity)
  rw [sum_lower] at hL
  rw [sum_upper] at hU
  unfold statement answer
  rw [round_eq, Int.floor_eq_iff]
  generalize harmonic 10000 = H at hL hU ⊢
  norm_num at hL hU ⊢
  constructor <;> linarith

end TAOCP.S1_2_7.Ex5
