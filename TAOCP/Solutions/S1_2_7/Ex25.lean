/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex25

/-! # Exercise 1.2.7-25: a solution -/

namespace TAOCP.S1_2_7.Ex25

theorem hp_succ (r : ℤ) (n : ℕ) : hp r (n + 1) = hp r n + (((n + 1 : ℕ) : ℚ) ^ r)⁻¹ := by
  unfold hp
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem hpp_succ (u v : ℤ) (n : ℕ) :
    hpp u v (n + 1) = hpp u v n + hp u (n + 1) * (((n + 1 : ℕ) : ℚ) ^ v)⁻¹ := by
  unfold hpp
  rw [Finset.sum_Icc_succ_top (by omega)]
  unfold hp
  rw [Finset.sum_mul]

namespace a

/-- The solution of exercise 1.2.7-25 (a). -/
theorem solved : statement := by
  intro v n
  simp only [answer, hpp, hp]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : (k : ℚ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    exact_mod_cast (by omega : k ≠ 0)
  simp only [zpow_zero, inv_one, one_mul, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, Nat.cast_id]
  rw [zpow_sub₀ hk0, zpow_one, ← div_eq_mul_inv, inv_div]

end a

namespace b

/-- The solution of exercise 1.2.7-25 (b). -/
theorem solved : statement := by
  intro u n
  induction n with
  | zero => simp [answer, hpp, hp]
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have e4 : (((n + 1 : ℕ) : ℚ) ^ (u - 1))⁻¹ = ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) ^ u)⁻¹ := by
      rw [zpow_sub₀ hn, zpow_one, inv_div, div_eq_mul_inv]
    rw [hpp_succ, ih]
    simp only [answer]
    rw [hp_succ u n, hp_succ (u - 1) n, e4]
    simp only [zpow_zero, inv_one, mul_one]
    push_cast
    ring

end b

namespace c

/-- The solution of exercise 1.2.7-25 (c). -/
theorem solved : statement := by
  intro u v n
  induction n with
  | zero => simp [hpp, hp]
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have e3 : (((n + 1 : ℕ) : ℚ) ^ (u + v))⁻¹ = (((n + 1 : ℕ) : ℚ) ^ u)⁻¹ * (((n + 1 : ℕ) : ℚ) ^ v)⁻¹ := by
      rw [zpow_add₀ hn, mul_inv]
    rw [hpp_succ u v, hpp_succ v u, hp_succ u n, hp_succ v n, hp_succ (u + v) n, e3]
    linear_combination ih

end c

end TAOCP.S1_2_7.Ex25
