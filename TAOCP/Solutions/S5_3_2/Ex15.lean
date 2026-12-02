/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_2.Ex15

namespace TAOCP.S5_3_2.Ex15

theorem solved : statement := by
  intro m n hm hmn
  have hq : n / m ≠ 0 := by
    have : 1 ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  constructor
  · show n < m * 2 ^ (Nat.log 2 (n / m) + 1)
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n / m)
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp h
    rw [mul_comm]
    exact this
  · intro k hk
    have hk' : n / m < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
      simpa [mul_comm] using hk
    have := (Nat.log_lt_iff_lt_pow (by norm_num) hq).mpr hk'
    omega

end TAOCP.S5_3_2.Ex15
