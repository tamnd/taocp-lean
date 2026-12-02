/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_4.Ex7

/-! # Exercise 4.4-7: a solution -/

namespace TAOCP.S4_4.Ex7

/-- The solution of exercise 4.4-7. -/
theorem solved : statement := by
  intro w α x u hw hα hαx hxα huw
  have hwq : (0 : ℚ) < w := by exact_mod_cast hw
  have huq : (0 : ℚ) ≤ u := Nat.cast_nonneg u
  have huw' : (u : ℚ) ≤ w := by exact_mod_cast huw
  have hlow : α * u ≤ u * x := by nlinarith
  have hup : (u : ℚ) * x ≤ α * u + 1 := by
    have : (u : ℚ) * (1 / w) ≤ 1 := by
      rw [mul_one_div, div_le_one hwq]; exact huw'
    nlinarith
  have f1 : ⌊α * u⌋ ≤ ⌊(u : ℚ) * x⌋ := Int.floor_mono hlow
  have f2 : ⌊(u : ℚ) * x⌋ ≤ ⌊α * u⌋ + 1 := by
    calc ⌊(u : ℚ) * x⌋ ≤ ⌊α * u + 1⌋ := Int.floor_mono hup
      _ = ⌊α * u⌋ + 1 := Int.floor_add_one _
  refine ⟨by omega, ?_⟩
  rintro ⟨k, hk⟩ hu
  have hk0 : (0 : ℚ) < k := by rw [← hk]; positivity
  have hkz : 0 < k := by exact_mod_cast hk0
  have hαk : α * k = 1 := by rw [← hk]; field_simp
  have hux : (u : ℚ) * x < α * u + α := by
    have : (u : ℚ) * (1 / w) < α := by
      rw [mul_one_div, div_lt_iff₀ hwq]; linarith
    nlinarith
  -- write u = q k + j with 0 ≤ j < k
  set q := (u : ℤ) / k with hq
  set j := (u : ℤ) % k with hj
  have hjk : 0 ≤ j ∧ j < k := ⟨Int.emod_nonneg _ hkz.ne', Int.emod_lt_of_pos _ hkz⟩
  have hu' : (u : ℤ) = k * q + j := (Int.mul_ediv_add_emod _ _).symm
  have huq' : (u : ℚ) = k * q + j := by exact_mod_cast hu'
  have hαu : α * u = q + α * j := by rw [huq']; linear_combination (q : ℚ) * hαk
  have hj1 : α * j + α ≤ 1 := by
    have : (j : ℚ) + 1 ≤ k := by exact_mod_cast hjk.2
    nlinarith
  have hj0 : 0 ≤ α * j := by
    have : (0 : ℚ) ≤ j := by exact_mod_cast hjk.1
    positivity
  have e1 : ⌊α * u⌋ = q := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have e2 : ⌊(u : ℚ) * x⌋ = q := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [e1, e2]

end TAOCP.S4_4.Ex7
