/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_9.Ex15

/-! # Exercise 1.2.9-15: a solution -/

open Finset

namespace TAOCP.S1_2_9.Ex15

/-- The sum `∑ C(i, j) z^j` over `i + j = n`. -/
noncomputable def A (z : ℂ) (n : ℕ) : ℂ := ∑ p ∈ antidiagonal n, (p.1.choose p.2 : ℂ) * z ^ p.2

theorem G_eq_A (n : ℕ) (z : ℂ) : G n z = A z n := by
  have h := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j i => ((i.choose j : ℕ) : ℂ) * z ^ j) n
  rw [G, A, ← h, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]

theorem A_zero (z : ℂ) : A z 0 = 1 := by simp [A]

theorem A_one (z : ℂ) : A z 1 = 1 := by
  rw [A, Finset.Nat.antidiagonal_succ']
  simp

/-- The recurrence `G_(n+2) = G_(n+1) + z G_n`. -/
theorem A_rec (z : ℂ) (n : ℕ) : A z (n + 2) = A z (n + 1) + z * A z n := by
  rw [A, A, A, Finset.Nat.antidiagonal_succ_succ', Finset.Nat.antidiagonal_succ']
  simp only [sum_cons, sum_map, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
    Prod.map_fst, Prod.map_snd, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, mul_sum]
  push_cast
  rw [← add_assoc, zero_mul, zero_add, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  ring

/-- The closed form, proved for `n` and `n + 1` together. -/
theorem A_closed (z w : ℂ) (hw : w ^ 2 = 1 + 4 * z) (n : ℕ) :
    2 ^ (n + 1) * w * A z n = (1 + w) ^ (n + 1) - (1 - w) ^ (n + 1) ∧
      2 ^ (n + 2) * w * A z (n + 1) = (1 + w) ^ (n + 2) - (1 - w) ^ (n + 2) := by
  induction n with
  | zero =>
    rw [A_zero, A_one]
    constructor <;> ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, A_rec]
    linear_combination 2 * ih.2 + 4 * z * ih.1 -
      ((1 + w) ^ (n + 1) - (1 - w) ^ (n + 1)) * hw

/-- The value at `z = -1/4`, proved for `n` and `n + 1` together. -/
theorem A_quarter (n : ℕ) :
    2 ^ n * A (-1 / 4) n = n + 1 ∧ 2 ^ (n + 1) * A (-1 / 4) (n + 1) = n + 2 := by
  induction n with
  | zero =>
    rw [A_zero, A_one]
    norm_num
  | succ n ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, A_rec]
    push_cast
    linear_combination 2 * ih.2 - ih.1

/-- The solution of exercise 1.2.9-15. -/
theorem solved : statement := by
  intro n z
  refine ⟨fun w hw hw0 => ?_, fun hz => ?_, ?_⟩
  · rw [answer, eq_div_iff (mul_ne_zero (pow_ne_zero _ two_ne_zero) hw0), G_eq_A, mul_comm]
    exact (A_closed z w hw n).1
  · have hz' : z = -1 / 4 := by linear_combination hz / 4
    rw [answerZero, eq_div_iff (pow_ne_zero _ two_ne_zero), G_eq_A, mul_comm, hz']
    exact (A_quarter n).1
  · rw [G]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1 : (2 * ((k : ℤ) : ℂ) - n - 1) = -((n : ℂ) + 1 - 2 * k) := by push_cast; ring
    have h2 : (n : ℂ) + 1 - 2 * k + k - 1 = ((n - k : ℕ) : ℂ) := by
      push_cast [Nat.cast_sub hk']
      ring
    rw [h1, Ring.choose_neg, h2, Ring.choose_natCast, Units.smul_def, zsmul_eq_mul,
      Int.cast_negOnePow_natCast]
    have h3 : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [neg_pow z]
    linear_combination (-(((n - k).choose k : ℂ) * z ^ k)) * h3

end TAOCP.S1_2_9.Ex15
