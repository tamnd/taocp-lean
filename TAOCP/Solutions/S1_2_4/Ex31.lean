/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex31

/-! # Exercise 1.2.4-31: a solution -/

namespace TAOCP.S1_2_4.Ex31

/-- The solution of exercise 1.2.4-31. -/
theorem solved : statement := by
  intro f hf r s hr hs hc
  by_cases h1 : f 1 = 1
  · let f' : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩
    have hm : f'.IsMultiplicative := by
      refine ⟨by simp [f', h1], ?_⟩
      intro m n hmn
      by_cases hm0 : m = 0
      · simp [f', hm0]
      by_cases hn0 : n = 0
      · simp [f', hn0]
      have : m * n ≠ 0 := mul_ne_zero hm0 hn0
      simp only [f', ArithmeticFunction.coe_mk, hm0, hn0, this, ite_false]
      exact hf m n (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hn0) hmn
    have hz := hm.mul ArithmeticFunction.isMultiplicative_zeta.natCast
    have key : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, f d = (f' * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
      intro n hn
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      apply Finset.sum_congr rfl
      intro d hd
      have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      simp [f', this]
    beta_reduce
    rw [key _ (Nat.mul_pos hr hs), key r hr, key s hs]
    exact hz.map_mul_of_coprime hc
  · have h11 := hf 1 1 one_pos one_pos (Nat.coprime_one_right 1)
    simp only [mul_one] at h11
    have h0 : f 1 = 0 := by
      have : f 1 * (f 1 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (by linarith) h1
    have hz : ∀ n, 0 < n → f n = 0 := by
      intro n hn
      have := hf n 1 hn one_pos (Nat.coprime_one_right n)
      simp only [mul_one, h0] at this
      simpa using this
    have hs0 : ∀ n, 0 < n → ∑ d ∈ n.divisors, f d = 0 := by
      intro n hn
      apply Finset.sum_eq_zero
      intro d hd
      exact hz d (Nat.pos_of_mem_divisors hd)
    beta_reduce
    rw [hs0 _ (Nat.mul_pos hr hs), hs0 r hr, hs0 s hs]
    simp

end TAOCP.S1_2_4.Ex31
