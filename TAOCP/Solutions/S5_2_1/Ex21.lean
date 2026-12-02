/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_1.Ex21

namespace TAOCP.S5_2_1.Ex21

theorem solved : statement := by
  intro h k hh hk hcop n
  constructor
  · rintro ⟨x, y, hn⟩ ⟨x', y', hn'⟩
    have key : (x + x' + 1) * h + (y + y' + 1) * k = h * k := by
      have : (((x + x' + 1) * h + (y + y' + 1) * k : ℕ) : ℤ) = ((h * k : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast this
    have h1 : h ∣ (y + y' + 1) * k := by
      have : h ∣ (x + x' + 1) * h + (y + y' + 1) * k := by rw [key]; exact dvd_mul_right h k
      exact (Nat.dvd_add_right (dvd_mul_left h _)).1 this
    have h2 : k ∣ (x + x' + 1) * h := by
      have : k ∣ (x + x' + 1) * h + (y + y' + 1) * k := by rw [key]; exact dvd_mul_left k h
      exact (Nat.dvd_add_left (dvd_mul_left k _)).1 this
    have h3 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right h1)
    have h4 := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right h2)
    have h5 := Nat.mul_le_mul_right h h4
    have h6 := Nat.mul_le_mul_right k h3
    have h7 := Nat.mul_pos hh hk
    nlinarith
  · intro H
    by_contra hn
    apply H
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have hh' : (0 : ℤ) < h := by exact_mod_cast hh
    have hy0 : 0 ≤ n * b % h := Int.emod_nonneg _ hh'.ne'
    have hy1 : n * b % h < h := Int.emod_lt_of_pos _ hh'
    have hdiv := Int.mul_ediv_add_emod (n * b) h
    generalize n * b / h = t at hdiv
    generalize n * b % h = y at hdiv hy0 hy1
    have hq : n = y * k + h * (n * a + t * k) := by
      linear_combination (-n) * hab - (k : ℤ) * hdiv
    generalize n * a + t * k = q at hq
    have hq0 : q < 0 := by
      by_contra hq0
      push_neg at hq0
      refine hn ⟨q.toNat, y.toNat, ?_⟩
      rw [Int.toNat_of_nonneg hq0, Int.toNat_of_nonneg hy0]
      linarith
    have hq' : 0 ≤ -1 - q := by omega
    have hy' : 0 ≤ (h : ℤ) - 1 - y := by omega
    refine ⟨(-1 - q).toNat, ((h : ℤ) - 1 - y).toNat, ?_⟩
    rw [Int.toNat_of_nonneg hq', Int.toNat_of_nonneg hy']
    linarith

end TAOCP.S5_2_1.Ex21
