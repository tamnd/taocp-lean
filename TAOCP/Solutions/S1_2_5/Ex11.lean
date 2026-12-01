/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex11

/-! # Exercise 1.2.5-11: a solution -/

namespace TAOCP.S1_2_5.Ex11

theorem digits_sum_eq_length (n : ℕ) : (Nat.digits 2 n).sum = n.bitIndices.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.digits_def' (by norm_num) hn]
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · have hm : 0 < m := by omega
        have := ih m (by omega)
        have e1 : 2 * m % 2 = 0 := by omega
        have e2 : 2 * m / 2 = m := by omega
        rw [e1, e2, Nat.bitIndices_two_mul]
        simp [this]
      · have := ih m (by omega)
        have e1 : (2 * m + 1) % 2 = 1 := by omega
        have e2 : (2 * m + 1) / 2 = m := by omega
        rw [e1, e2, Nat.bitIndices_two_mul_add_one]
        simp [this]
        omega

/-- The solution of exercise 1.2.5-11. -/
theorem solved : statement := by
  intro n s hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  rw [← Nat.padicValNat_def] at h1
  rw [digits_sum_eq_length] at h1
  have hcard : s.card = n.bitIndices.length := by
    have : n.bitIndices.toFinset = s := by rw [hn]; exact Finset.toFinset_bitIndices_sum_two_pow s
    rw [← this]
    exact List.toFinset_card_of_nodup Nat.bitIndices_nodup
  have hv : padicValNat 2 n.factorial = n - s.card := by
    rw [hcard]; simpa using h1
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  rw [← hv]
  rw [Nat.padicValNat_def]
  exact ⟨pow_multiplicity_dvd _ _, pow_succ_multiplicity_not_dvd hne⟩

end TAOCP.S1_2_5.Ex11
