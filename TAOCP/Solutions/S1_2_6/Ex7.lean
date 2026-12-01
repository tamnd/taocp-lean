/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex7

/-! # Exercise 1.2.6-7: a solution -/

namespace TAOCP.S1_2_6.Ex7

theorem step_lt (n a : ℕ) (h : a < n / 2) : Nat.choose n a < Nat.choose n (a + 1) := by
  have h1 := Nat.choose_succ_right_eq n a
  have hpos : 0 < Nat.choose n a := Nat.choose_pos (by omega)
  have h2 : a + 1 < n - a := by omega
  have h3 : Nat.choose n a * (a + 1) < Nat.choose n (a + 1) * (a + 1) := by
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_left h2 hpos
  exact Nat.lt_of_mul_lt_mul_right h3

theorem lt_mid (n : ℕ) : ∀ d a : ℕ, a + d < n / 2 → Nat.choose n a < Nat.choose n (a + d + 1)
  | 0, a, h => step_lt n a (by omega)
  | d + 1, a, h => by
    have h1 := lt_mid n d a (by omega)
    have h2 := step_lt n (a + d + 1) (by omega)
    have e : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
    rw [e]
    exact h1.trans h2

theorem lt_mid' (n a : ℕ) (h : a < n / 2) : Nat.choose n a < Nat.choose n (n / 2) := by
  have := lt_mid n (n / 2 - a - 1) a (by omega)
  have e : a + (n / 2 - a - 1) + 1 = n / 2 := by omega
  rwa [e] at this

/-- The solution of exercise 1.2.6-7. -/
theorem solved : statement := by
  intro n hn k
  have hmid : ∀ j, Nat.choose n j ≤ Nat.choose n (n / 2) := fun j => Nat.choose_le_middle j n
  have hsymm : Nat.choose n ((n + 1) / 2) = Nat.choose n (n / 2) := by
    rw [← Nat.choose_symm (show (n + 1) / 2 ≤ n by omega)]
    congr 1; omega
  have hpos : 0 < Nat.choose n (n / 2) := Nat.choose_pos (by omega)
  simp only [answer, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have := h (n / 2)
    rcases lt_or_gt_of_ne hk.1 with h1 | h1
    · have := lt_mid' n k h1
      omega
    · by_cases hkn : n < k
      · rw [Nat.choose_eq_zero_of_lt hkn] at this
        omega
      · push Not at hkn
        have h2 : n - k < n / 2 := by omega
        have := lt_mid' n (n - k) h2
        rw [Nat.choose_symm hkn] at this
        omega
  · rintro (rfl | rfl) j
    · exact hmid j
    · rw [hsymm]; exact hmid j

end TAOCP.S1_2_6.Ex7
