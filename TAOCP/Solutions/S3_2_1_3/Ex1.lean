/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3
import TAOCP.Problems.S3_2_1_3.Ex1

/-! # Exercise 3.2.1.3-1: a solution -/

namespace TAOCP.S3_2_1_3.Ex1

/-- The solution of exercise 3.2.1.3-1. -/
theorem solved : statement := by
  intro B x₀ hB hx
  refine TAOCP.S3_2_1_2.lcgPeriod_eq_of_conditions _ _ _ _ (by positivity) hx
    ⟨Nat.coprime_one_left _, ?_, ?_⟩
  · intro p hp hpm
    have hpB : p ∣ B := hp.dvd_of_dvd_pow hpm
    have h0 : B ^ 2 ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 (dvd_pow hpB two_ne_zero)
    simpa using h0.add_right 1
  · intro h4
    have h2B : 2 ∣ B := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num) h4)
    have h4B : 4 ∣ B ^ 2 := by
      have := pow_dvd_pow_of_dvd h2B 2
      simpa using this
    have h0 : B ^ 2 ≡ 0 [MOD 4] := (Nat.modEq_zero_iff_dvd).2 h4B
    simpa using h0.add_right 1

end TAOCP.S3_2_1_3.Ex1
