/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex10

/-! # Exercise 1.2.2-10: a solution -/

namespace TAOCP.S1_2_2.Ex10

/-- The solution of exercise 1.2.2-10. -/
theorem solved : statement := by
  rintro ⟨q, hq⟩
  have hpos : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)
  have hq0 : 0 < q := by exact_mod_cast (hq ▸ hpos : (0 : ℝ) < q)
  have hden : (q.den : ℝ) * Real.logb 10 2 = q.num := by
    rw [← hq, mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
  have hnum : 0 < q.num := Rat.num_pos.mpr hq0
  have h2 : (2 : ℝ) ^ q.den = 10 ^ q.num.toNat := by
    have e : (10 : ℝ) ^ (Real.logb 10 2) = 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
    have : (10 : ℝ) ^ ((q.den : ℝ) * Real.logb 10 2) = (10 : ℝ) ^ ((q.num : ℤ) : ℝ) := by
      rw [hden]
    rw [mul_comm, Real.rpow_mul (by norm_num), e, Real.rpow_natCast] at this
    rw [this, show ((q.num : ℤ) : ℝ) = ((q.num.toNat : ℕ) : ℝ) by
      exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm, Real.rpow_natCast]
  have h3 : (2 : ℕ) ^ q.den = 10 ^ q.num.toNat := by exact_mod_cast h2
  have h5 : 5 ∣ 2 ^ q.den := by
    rw [h3]
    exact dvd_pow (by norm_num : 5 ∣ 10) (by omega)
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5)
  omega

end TAOCP.S1_2_2.Ex10
