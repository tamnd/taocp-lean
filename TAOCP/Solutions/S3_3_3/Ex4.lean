/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_3.Ex4

namespace TAOCP.S3_3_3.Ex4

open TAOCP.S3_2_1_3

/-- If `20 ∣ b` and the least `s` with `10^10 ∣ b^s` is `10`, then `25 ∤ b` (else `100 ∣ b` and
`s = 5` works), so `gcd(b, 10^10)` divides `2^10 · 5`. -/
theorem gcd_le_of_potency (b : ℕ) (h20 : 20 ∣ b) (hpot : sInf {s : ℕ | 10 ^ 10 ∣ b ^ s} = 10) :
    Nat.gcd b (10 ^ 10) ≤ 5120 := by
  have h25 : ¬ 25 ∣ b := by
    intro h
    have h100 : 100 ∣ b := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 25)
      (dvd_trans (by norm_num) h20) h
    obtain ⟨t, rfl⟩ := h100
    have hmem : (10 : ℕ) ^ 10 ∣ (100 * t) ^ 5 := ⟨t ^ 5, by ring⟩
    have := Nat.sInf_le (show 5 ∈ {s : ℕ | 10 ^ 10 ∣ (100 * t) ^ s} from hmem)
    rw [hpot] at this
    omega
  rw [show (10 : ℕ) ^ 10 = 2 ^ 10 * 5 ^ 10 by norm_num,
    Nat.Coprime.gcd_mul b (by norm_num : Nat.Coprime (2 ^ 10) (5 ^ 10))]
  have h2 : Nat.gcd b (2 ^ 10) ≤ 1024 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _)
  obtain ⟨j, -, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 (Nat.gcd_dvd_right b (5 ^ 10))
  have hj1 : j ≤ 1 := by
    by_contra hc
    apply h25
    have h1 : 5 ^ 2 ∣ 5 ^ j := pow_dvd_pow 5 (by omega)
    rw [← hj'] at h1
    exact dvd_trans (by norm_num : 25 ∣ 5 ^ 2) (dvd_trans h1 (Nat.gcd_dvd_left _ _))
  have h5 : Nat.gcd b (5 ^ 10) ≤ 5 := by
    rw [hj']
    calc 5 ^ j ≤ 5 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
      _ = 5 := by norm_num
  calc Nat.gcd b (2 ^ 10) * Nat.gcd b (5 ^ 10) ≤ 1024 * 5 := Nat.mul_le_mul h2 h5
    _ = 5120 := by norm_num

theorem solved : statement := by
  refine ⟨Set.mem_ofPred.2 ⟨5121, by norm_num, by norm_num, ?_, by decide +kernel⟩, ?_⟩
  · apply potency_eq_iff
    · decide +kernel
    · decide +kernel
  · rintro d ⟨a, ha, h20, hpot, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h20 ⊢
    rw [potency_succ] at hpot
    exact gcd_le_of_potency b h20 hpot

end TAOCP.S3_3_3.Ex4
