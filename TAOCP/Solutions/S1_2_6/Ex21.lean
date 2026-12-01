/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex21
import TAOCP.Solutions.S1_2_6.Ex20

/-! # Exercise 1.2.6-21: a solution

The first part is Eq. (25), proved in exercise 20. For the second part: if `r < m`, the left side is zero for every `s`, while the right side is positive at `s = m + n`. If `m ≤ r`, the right side is zero at `s = -r - 1`, while every term of the left side has the sign `(-1) ^ n` and the term with `k = 0` is not zero.
-/

namespace TAOCP.S1_2_6.Ex21

/-- The solution of exercise 1.2.6-21. -/
theorem solved : statement := by
  intro r m n
  refine ⟨fun s hs => Ex20.b'.solved r m n s hs, ?_⟩
  intro h
  have e2 : (m : ℤ) + n + 1 = ((m + n + 1 : ℕ) : ℤ) := by push_cast; ring
  rcases lt_or_ge r m with hrm | hrm
  · have h' := h ((m + n : ℕ) : ℝ)
    have lhs : ∀ s : ℝ, ∑ k ∈ Finset.range (r + 1),
        binom ((r : ℝ) - k) (m : ℤ) * binom (s + k) (n : ℤ) = 0 := by
      intro s
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have e : (r : ℝ) - k = ((r - k : ℕ) : ℝ) := by rw [Nat.cast_sub hk']
      rw [e, binom_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [lhs] at h'
    have e : (r : ℝ) + ((m + n : ℕ) : ℝ) + 1 = ((r + m + n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, e2, binom_natCast] at h'
    have hp : 0 < Nat.choose (r + m + n + 1) (m + n + 1) := Nat.choose_pos (by omega)
    have hp' : (0 : ℝ) < Nat.choose (r + m + n + 1) (m + n + 1) := by exact_mod_cast hp
    linarith
  · have h' := h (-(r : ℝ) - 1)
    have e : (r : ℝ) + (-(r : ℝ) - 1) + 1 = ((0 : ℕ) : ℝ) := by push_cast; ring
    rw [e, e2, binom_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at h'
    have hterm : ∀ k ∈ Finset.range (r + 1),
        binom ((r : ℝ) - k) (m : ℤ) * binom (-(r : ℝ) - 1 + k) (n : ℤ) =
          (-1 : ℝ) ^ n * ((Nat.choose (r - k) m * Nat.choose (n + (r - k)) n : ℕ) : ℝ) := by
      intro k hk
      have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have e : (r : ℝ) - k = ((r - k : ℕ) : ℝ) := by rw [Nat.cast_sub hk']
      rw [e, binom_natCast, eq17 (-(r : ℝ) - 1 + k) (n : ℤ)]
      have e3 : ((n : ℤ) : ℝ) - (-(r : ℝ) - 1 + k) - 1 = ((n + (r - k) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hk']
        ring
      rw [e3, binom_natCast, zpow_natCast]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h'
    have hpos : (0 : ℝ) < ∑ k ∈ Finset.range (r + 1),
        ((Nat.choose (r - k) m * Nat.choose (n + (r - k)) n : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      have : 0 < ∑ k ∈ Finset.range (r + 1), Nat.choose (r - k) m * Nat.choose (n + (r - k)) n := by
        refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
        simp only [Nat.sub_zero]
        exact Nat.mul_pos (Nat.choose_pos hrm) (Nat.choose_pos (by omega))
      exact_mod_cast this
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0) h0
    · linarith

end TAOCP.S1_2_6.Ex21
