/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex6

/-! # Exercise 1.2.5-6: a solution -/

namespace TAOCP.S1_2_5.Ex6

/-- The solution of exercise 1.2.5-6. -/
theorem solved : statement := by
  have h : Nat.factorial 20 = 2 ^ 18 * 3 ^ 8 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 17 * 19 := by
    decide +kernel
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  rw [statement, h, answer]
  rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp only [Nat.factorization_pow, p2.factorization, p3.factorization, p5.factorization,
    p7.factorization, p11.factorization, p13.factorization, p17.factorization, p19.factorization,
    Finsupp.smul_single, smul_eq_mul]

end TAOCP.S1_2_5.Ex6
