/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3
import TAOCP.Problems.S3_2_1_3.Ex4

/-! # Exercise 3.2.1.3-4: a solution -/

namespace TAOCP.S3_2_1_3.Ex4

/-- The solution of exercise 3.2.1.3-4. -/
theorem solved : statement := by
  intro e a a' _ ha ha'
  obtain ⟨u, hu⟩ : ∃ u, a - 1 = 4 * u ∧ u % 2 = 1 := ⟨(a - 1) / 4, by omega, by omega⟩
  obtain ⟨hb, hodd⟩ := hu
  have hdvd0 : 2 ^ e ∣ (a - 1) ^ e := by
    rw [hb, mul_pow]
    refine Dvd.dvd.mul_right ?_ _
    have : (2 : ℕ) ^ e ∣ 4 ^ e := pow_dvd_pow_of_dvd (by norm_num) e
    exact this
  have hs : 2 ^ e ∣ (a - 1) ^ potency (2 ^ e) a :=
    Nat.sInf_mem (s := {s : ℕ | 2 ^ e ∣ (a - 1) ^ s}) ⟨e, hdvd0⟩
  set s := potency (2 ^ e) a
  have hes : e ≤ 2 * s := by
    have h1 : (a - 1) ^ s = 2 ^ (2 * s) * u ^ s := by
      rw [hb, mul_pow, pow_mul]
      norm_num
    rw [h1] at hs
    have hcop : Nat.Coprime (2 ^ e) (u ^ s) := by
      apply Nat.Coprime.pow
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have := hcop.dvd_of_dvd_mul_right hs
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
  have h4 : 4 ∣ a' - 1 := by omega
  have hd : 2 ^ e ∣ (a' - 1) ^ s := by
    have h5 : (2 : ℕ) ^ (2 * s) ∣ (a' - 1) ^ s := by
      have := pow_dvd_pow_of_dvd h4 s
      rwa [show (4 : ℕ) ^ s = 2 ^ (2 * s) by rw [pow_mul]; norm_num] at this
    exact (pow_dvd_pow 2 hes).trans h5
  exact Nat.sInf_le hd

end TAOCP.S3_2_1_3.Ex4
