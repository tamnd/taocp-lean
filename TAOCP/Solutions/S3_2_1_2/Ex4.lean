/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_2_1_2.Ex4

/-! # Exercise 3.2.1.2-4: a solution -/

namespace TAOCP.S3_2_1_2.Ex4

open TAOCP.S3_2_1_2

/-- The solution of exercise 3.2.1.2-4. -/
theorem solved : statement := by
  intro e a c he hcond
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨h1, h2, h3⟩ := hcond
  have h4 : 2 ≤ k + 1 → a ≡ 1 [MOD 4] := fun hk => by
    apply h3
    have := pow_dvd_pow 2 hk
    simpa using this
  have hiff : ∀ j, j ≤ k + 1 → (2 ^ j ∣ geomS a (2 ^ k) ↔ 2 ^ j ∣ 2 ^ k) := fun j hj =>
    geomS_pow_dvd_iff 2 j a (2 ^ k) Nat.prime_two
      (h2 2 Nat.prime_two (dvd_pow_self 2 (Nat.succ_ne_zero k)))
      (fun _ hj2 => h4 (by omega))
  have hnot : ¬ 2 ^ (k + 1) ∣ 2 ^ k := fun h => by
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 h
    omega
  obtain ⟨q, hq⟩ := (hiff k (by omega)).2 dvd_rfl
  have hqodd : q % 2 = 1 := by
    by_contra hne
    obtain ⟨r, hr⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
    apply hnot
    apply (hiff (k + 1) le_rfl).1
    exact ⟨r, by rw [hq, hr, pow_succ]; ring⟩
  have hc : c % 2 = 1 := by
    by_contra hne
    have h2c : 2 ∣ c := by omega
    have h22 := Nat.dvd_gcd h2c (dvd_pow_self 2 (Nat.succ_ne_zero k))
    rw [h1.gcd_eq_one] at h22
    omega
  have hcq : (c * q) % 2 = 1 := by
    rw [Nat.mul_mod, hc, hqodd]
  obtain ⟨s, hs⟩ : ∃ s, c * q = 2 * s + 1 := ⟨(c * q) / 2, by omega⟩
  have hX : lcg (2 ^ (k + 1)) a c 0 (2 ^ k) ≡ c * geomS a (2 ^ k) [MOD 2 ^ (k + 1)] := by
    have h := lcg_modEq (2 ^ (k + 1)) a c 0 (2 ^ k)
    rw [Nat.cast_zero, mul_zero, zero_add] at h
    have h' : ((lcg (2 ^ (k + 1)) a c 0 (2 ^ k) : ℕ) : ℤ) ≡ ((c * geomS a (2 ^ k) : ℕ) : ℤ)
        [ZMOD ((2 ^ (k + 1) : ℕ) : ℤ)] := by
      push_cast
      exact h
    exact Int.natCast_modEq_iff.1 h'
  have hlt := lcg_lt (2 ^ (k + 1)) a c 0 (by positivity) (by positivity) (2 ^ k)
  have hval : c * geomS a (2 ^ k) = 2 ^ k + 2 ^ (k + 1) * s := by
    rw [hq, show c * (2 ^ k * q) = 2 ^ k * (c * q) by ring, hs, pow_succ]
    ring
  have hlt2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold Nat.ModEq at hX
  rw [Nat.mod_eq_of_lt hlt, hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2] at hX
  exact hX

end TAOCP.S3_2_1_2.Ex4
