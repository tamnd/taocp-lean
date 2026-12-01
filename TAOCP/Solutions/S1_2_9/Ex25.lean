/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_9.Ex25

/-! # Exercise 1.2.9-25: a solution -/

open Polynomial Finset

namespace TAOCP.S1_2_9.Ex25

/-- The sum is the coefficient of `z^n` in `((1 + z)^2 - 2 z)^n = (1 + z^2)^n`. -/
theorem sum_eq_coeff (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℤ) * ((2 * n - 2 * k).choose (n - k) : ℤ) * (-2) ^ k =
      ((1 + X ^ 2 : ℤ[X]) ^ n).coeff n := by
  have h : (1 + X ^ 2 : ℤ[X]) = C (-2) * X + (1 + X) ^ 2 := by
    simp only [map_neg, C_ofNat]; ring
  rw [h, add_pow, finsetSum_coeff]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have e : (C (-2) * X) ^ k * ((1 + X) ^ 2) ^ (n - k) * (n.choose k : ℤ[X]) =
      C ((-2) ^ k * (n.choose k : ℤ)) * (X ^ k * (1 + X) ^ (2 * n - 2 * k)) := by
    rw [← pow_mul, show 2 * (n - k) = 2 * n - 2 * k by omega, map_mul, map_pow, ← C_eq_natCast]
    ring
  rw [e, coeff_C_mul, coeff_X_pow_mul', if_pos hk', coeff_one_add_X_pow]
  ring

/-- The coefficient of `z^n` in `(1 + z^2)^n`. -/
theorem coeff_one_add_X_sq_pow (n : ℕ) : ((1 + X ^ 2 : ℤ[X]) ^ n).coeff n = answer n := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have e : ∀ j ∈ range (n + 1), ((X ^ 2 : ℤ[X]) ^ j * 1 ^ (n - j) * (n.choose j : ℤ[X])).coeff n =
      if n = 2 * j then (n.choose j : ℤ) else 0 := by
    intro j _
    rw [one_pow, mul_one, ← pow_mul, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
    split_ifs <;> simp
  rw [sum_congr rfl e, answer]
  split_ifs with he
  · obtain ⟨t, ht⟩ := he
    rw [sum_eq_single t]
    · rw [if_pos (by omega), show n / 2 = t by omega]
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro ht'
      exact absurd (mem_range.mpr (by omega)) ht'
  · refine sum_eq_zero fun j _ => if_neg fun h => he ⟨j, by omega⟩

/-- The solution of exercise 1.2.9-25. -/
theorem solved : statement := by
  intro n
  have h1 := (sum_eq_coeff n).trans (coeff_one_add_X_sq_pow n)
  refine ⟨h1, ?_⟩
  rw [← h1]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have e : (1 - 2 * X : ℤ[X]) = C (-2) * X + 1 := by
    simp only [map_neg, C_ofNat]; ring
  have hterm : ∀ j : ℕ, ((C (-2) * X) ^ j * 1 ^ (n - j) * (n.choose j : ℤ[X])).coeff k =
      if k = j then (-2) ^ j * (n.choose j : ℤ) else 0 := by
    intro j
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, mul_right_comm, ← map_mul,
      coeff_C_mul_X_pow]
  rw [coeff_one_add_X_pow, e, add_pow, finsetSum_coeff, sum_congr rfl fun j _ => hterm j,
    sum_ite_eq, if_pos hk]
  ring

end TAOCP.S1_2_9.Ex25
