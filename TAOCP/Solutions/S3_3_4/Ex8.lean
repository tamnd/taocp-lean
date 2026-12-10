/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_4.Ex8

namespace TAOCP.S3_3_4.Ex8

open TAOCP.S3_3_4

theorem solved : statement := by
  intro a h
  have hc : ((10 ^ 10 : ℤ) : ℝ) = 10 ^ 10 := by norm_num
  have hle : nu (10 ^ 10) a 3 ≤ nu (10 ^ 10) a 2 := nu_succ_le (by norm_num) two_pos
  have h2 : 0 ≤ nu (10 ^ 10) a 2 := Real.sqrt_nonneg _
  have h3 : 0 ≤ nu (10 ^ 10) a 3 := Real.sqrt_nonneg _
  rw [mu_two, hc] at h
  rw [mu_three, hc]
  generalize nu (10 ^ 10) a 2 = n2 at h hle h2
  generalize nu (10 ^ 10) a 3 = n3 at hle h3 ⊢
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  generalize Real.sqrt Real.pi = s at hs hpi ⊢
  have hcube : n3 ^ 3 ≤ n2 ^ 3 := pow_le_pow_left₀ h3 hle 3
  rw [div_eq_iff (by norm_num)] at h
  have hsq : (s * n2) ^ 2 = 100 ^ 2 := by
    rw [mul_pow, ← hpi, h]
    norm_num
  have hprod : s * n2 = 100 := by
    have hnn : 0 ≤ s * n2 := mul_nonneg hs.le h2
    nlinarith [sq_nonneg (s * n2 - 100), sq_nonneg (s * n2 + 100)]
  have hn : n2 = 100 / s := by
    rw [eq_div_iff hs.ne']
    linarith
  rw [div_le_iff₀ (by norm_num)]
  have key : 4 / 3 * Real.pi * n3 ^ 3 ≤ 4 / 3 * Real.pi * n2 ^ 3 :=
    mul_le_mul_of_nonneg_left hcube (by positivity)
  have hval : 4 / 3 * Real.pi * n2 ^ 3 = 4 / (3 * s) / 10 ^ 4 * 10 ^ 10 := by
    rw [hn, hpi]
    field_simp
    ring
  linarith

end TAOCP.S3_3_4.Ex8
