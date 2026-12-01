/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex12

/-! # Exercise 1.2.6-12: a solution -/

namespace TAOCP.S1_2_6.Ex12

theorem odd_iff_half (n' k : ℕ) : Odd (Nat.choose (2 * n' + 1) k) ↔ Odd (Nat.choose n' (k / 2)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n' + 1) (k := k) (p := 2)
  have e1 : (2 * n' + 1) % 2 = 1 := by omega
  have e2 : (2 * n' + 1) / 2 = n' := by omega
  have e3 : Nat.choose 1 (k % 2) = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  rw [e1, e2, e3, one_mul] at h
  unfold Nat.ModEq at h
  rw [Nat.odd_iff, Nat.odd_iff, h]

theorem odd_row (n : ℕ) : (∀ k, k ≤ n → Odd (Nat.choose n k)) ↔ ∃ m : ℕ, n + 1 = 2 ^ m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.even_or_odd' n with ⟨n', rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos n' with rfl | hn'
    · simp only [mul_zero, Nat.choose_zero_right, nonpos_iff_eq_zero, forall_eq]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => odd_one⟩
    · constructor
      · intro h
        exfalso
        have := h 1 (by omega)
        rw [Nat.choose_one_right] at this
        exact (Nat.not_odd_iff_even.2 ⟨n', by ring⟩) this
      · rintro ⟨m, hm⟩
        exfalso
        cases m with
        | zero => omega
        | succ m => rw [pow_succ] at hm; omega
  · have hlt : n' < 2 * n' + 1 := by omega
    constructor
    · intro h
      have h' : ∀ k', k' ≤ n' → Odd (Nat.choose n' k') := fun k' hk' => by
        have := h (2 * k') (by omega)
        rw [odd_iff_half] at this
        simpa using this
      obtain ⟨m, hm⟩ := (ih n' hlt).1 h'
      exact ⟨m + 1, by rw [pow_succ]; omega⟩
    · rintro ⟨m, hm⟩
      cases m with
      | zero => omega
      | succ m =>
        rw [pow_succ] at hm
        have h' := (ih n' hlt).2 ⟨m, by omega⟩
        intro k hk
        rw [odd_iff_half]
        exact h' _ (by omega)

/-- The solution of exercise 1.2.6-12. -/
theorem solved : statement := by
  intro n _
  exact odd_row n

end TAOCP.S1_2_6.Ex12
