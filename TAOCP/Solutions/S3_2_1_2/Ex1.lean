/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_2_1_2.Ex1

/-! # Exercise 3.2.1.2-1: a solution -/

namespace TAOCP.S3_2_1_2.Ex1

/-- The solution of exercise 3.2.1.2-1. -/
theorem solved : statement := by
  refine TAOCP.S3_2_1_2.lcgPeriod_eq_of_conditions _ _ _ _ (by norm_num) (by norm_num) ?_
  refine ⟨by norm_num [Nat.Coprime], ?_, ?_⟩
  · intro p hp hpd
    have h10 : p ∣ 2 ^ 10 * 5 ^ 10 := by
      have : (10000000000 : ℕ) = 2 ^ 10 * 5 ^ 10 := by norm_num
      rwa [this] at hpd
    rcases (Nat.Prime.dvd_mul hp).1 h10 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
      subst this
      unfold Nat.ModEq
      norm_num
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (hp.dvd_of_dvd_pow h)
      subst this
      unfold Nat.ModEq
      norm_num
  · intro _
    unfold Nat.ModEq
    norm_num

end TAOCP.S3_2_1_2.Ex1
