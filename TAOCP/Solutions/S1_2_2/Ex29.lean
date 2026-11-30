/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex29

/-! # Exercise 1.2.2-29: a solution -/

namespace TAOCP.S1_2_2.Ex29

theorem nat3 : ∀ b : ℕ, 2 ≤ b → b ≠ 3 → b ^ 3 < 3 ^ b := by
  intro b hb h3
  rcases Nat.lt_or_ge b 4 with h | h
  · interval_cases b <;> simp_all
  · induction b, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have := ih (by omega) (by omega)
      rw [pow_succ 3 k]
      nlinarith [Nat.pow_le_pow_left hk 2, pow_pos (show 0 < k by omega) 2]

theorem nat5 : ∀ b : ℕ, 2 ≤ b → b ≠ 4 → b ^ 5 < 4 ^ (b + 1) := by
  intro b hb h4
  rcases Nat.lt_or_ge b 5 with h | h
  · interval_cases b <;> simp_all
  · induction b, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have ih := ih (by omega) (by omega)
      have h := Nat.pow_le_pow_left (show 5 * (k + 1) ≤ 6 * k by omega) 5
      rw [mul_pow, mul_pow] at h
      norm_num at h
      rw [pow_succ 4 (k + 1)]
      generalize (k + 1) ^ 5 = A at h ⊢
      generalize k ^ 5 = B at h ih
      generalize 4 ^ (k + 1) = C at ih ⊢
      omega

/-- The solution of exercise 1.2.2-29. -/
theorem solved : statement := by
  intro x hx
  have hlx : 0 < Real.log x := Real.log_pos hx
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hbe
    have hlb : 0 < Real.log b := Real.log_pos hb
    simp only [answer]
    rw [Real.logb, Real.logb, Real.log_exp, div_one, mul_div_assoc', lt_div_iff₀ hlb]
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hne : b / Real.exp 1 ≠ 1 := by
      intro h; apply hbe; field_simp at h; exact h
    have := Real.log_lt_sub_one_of_pos (by positivity : 0 < b / Real.exp 1) hne
    rw [Real.log_div (by linarith) he.ne', Real.log_exp] at this
    have h2 : Real.log b < b / Real.exp 1 := by linarith
    rw [lt_div_iff₀ he] at h2
    nlinarith [mul_lt_mul_of_pos_left h2 hlx]
  · intro b hb hb3
    have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
    have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hn := nat3 b hb hb3
    have : (3 : ℝ) * Real.log b < b * Real.log 3 := by
      have := Real.log_lt_log (by positivity) (show ((b ^ 3 : ℕ) : ℝ) < ((3 ^ b : ℕ) : ℝ) by exact_mod_cast hn)
      simpa [Real.log_pow] using this
    simp only [answer, Nat.cast_ofNat, Real.logb]
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ h3 hlb]
    nlinarith
  · intro b hb hb4
    have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
    have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have hn := nat5 b hb hb4
    have : (5 : ℝ) * Real.log b < (b + 1) * Real.log 4 := by
      have := Real.log_lt_log (by positivity) (show ((b ^ 5 : ℕ) : ℝ) < ((4 ^ (b + 1) : ℕ) : ℝ) by exact_mod_cast hn)
      simpa [Real.log_pow, mul_comm] using this
    simp only [answer, Nat.cast_ofNat, Real.logb]
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ h4 hlb]
    nlinarith

end TAOCP.S1_2_2.Ex29
