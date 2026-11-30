/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex25

/-! # Exercise 1.2.4-25: a solution -/

namespace TAOCP.S1_2_4.Ex25

/-- The solution of exercise 1.2.4-25. -/
theorem solved : statement := by
  intro p hp a
  haveI := Fact.mk hp
  unfold iverson
  by_cases h : (p : ℤ) ∣ a
  · rw [if_neg (not_not.2 h)]
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have : (p : ℤ) ∣ a ^ (p - 1) := dvd_pow h (by omega)
    exact Int.emod_eq_zero_of_dvd this
  · rw [if_pos h]
    have hc : IsCoprime a p := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : IsCoprime (p : ℤ) a := (Nat.prime_iff_prime_int.1 hp |>.coprime_iff_not_dvd).2 h
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm] at this
      exact this
    have := Int.ModEq.pow_card_sub_one_eq_one hp hc
    have h1 : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)
    unfold Int.ModEq at this
    rw [this, h1]

end TAOCP.S1_2_4.Ex25
