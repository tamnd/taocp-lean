/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_2.Ex1
import TAOCP.Problems.S1_2_2.Ex2
import TAOCP.Problems.S1_2_2.Ex3
import TAOCP.Problems.S1_2_2.Ex4
import TAOCP.Problems.S1_2_2.Ex7
import TAOCP.Problems.S1_2_2.Ex8
import TAOCP.Problems.S1_2_2.Ex9
import TAOCP.Problems.S1_2_2.Ex10
import TAOCP.Problems.S1_2_2.Ex11
import TAOCP.Problems.S1_2_2.Ex12
import TAOCP.Problems.S1_2_2.Ex13
import TAOCP.Problems.S1_2_2.Ex14
import TAOCP.Problems.S1_2_2.Ex15
import TAOCP.Problems.S1_2_2.Ex16
import TAOCP.Problems.S1_2_2.Ex17
import TAOCP.Problems.S1_2_2.Ex18
import TAOCP.Problems.S1_2_2.Ex19
import TAOCP.Problems.S1_2_2.Ex20
import TAOCP.Problems.S1_2_2.Ex21
import TAOCP.Problems.S1_2_2.Ex22
import TAOCP.Problems.S1_2_2.Ex23
import TAOCP.Problems.S1_2_2.Ex29
import TAOCP.Problems.S1_2_2.Ex30

/-!
# Fidelity checks F1, F2 and F7 for Section 1.2.2

See `TAOCP/Fidelity/S1_2_1.lean` for the purpose of these checks. The results of all checks are in `fidelity/S1_2.yaml`.
-/

namespace TAOCP.Fidelity.S1_2_2

open TAOCP.S1_2_2

/-! ### Exercise 1 -/

/-- F2: for each positive rational in a small list, half of it is a smaller positive rational. -/
theorem ex1_f2 : ∀ q ∈ ({1, 1 / 2, 1 / 1000, 3 / 7} : Finset ℚ), 0 < q / 2 ∧ q / 2 < q := by
  decide +kernel

/-! ### Exercise 2 -/

/-- F2: the digits are less than 10, and they are 9 from the third place on, checked up to place 50. -/
theorem ex2_f2 : (∀ i ∈ Finset.range 50, Ex2.digits i < 10) ∧
    (∀ i ∈ Finset.Ico 2 50, Ex2.digits i = 9) := by
  decide +kernel

/-- F1: the predicate `IsDecimalExpansion` is not empty: the digits of `1.24000...` meet it. -/
theorem ex2_f1 : Ex2.IsDecimalExpansion 1 (fun i => if i = 0 then 2 else if i = 1 then 4 else 0) := by
  refine ⟨fun i => by dsimp only; split_ifs <;> omega, ?_⟩
  rintro ⟨k, hk⟩
  have := hk (k + 2) (by omega)
  dsimp only at this
  split_ifs at this <;> omega

/-! ### Exercise 3 -/

/-- F2: the answer agrees with the brute force `1 / ((-3)(-3)(-3))`. -/
theorem ex3_f2 : Ex3.answer = 1 / ((-3 : ℚ) * (-3) * (-3)) := by
  decide +kernel

/-! ### Exercise 4 -/

/-- F2: the answer cubed is `(1/0.125)^2`, which is the cube of the intended value. -/
theorem ex4_f2 : (4 : ℚ) ^ 3 = (1 / (125 / 1000)) ^ 2 := by
  decide +kernel

/-! ### Exercise 7 -/

/-- F7: the power `ipow` of Eq. (4) is the integer power of Mathlib, for every nonzero base. -/
theorem ex7_ipow_eq_zpow (b : ℝ) (n : ℤ) : Ex7.ipow b n = b ^ n := by
  have hpos : ∀ k : ℕ, Ex7.posPow b k = b ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [Ex7.posPow, ih, pow_succ]
  have hneg : ∀ k : ℕ, Ex7.negPow b k = (b ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => simp [Ex7.negPow]
    | succ k ih => rw [Ex7.negPow, ih, pow_succ, mul_inv, div_eq_mul_inv]
  cases n with
  | ofNat k =>
    show Ex7.posPow b k = b ^ (k : ℤ)
    rw [hpos, zpow_natCast]
  | negSucc k =>
    show Ex7.negPow b (k + 1) = b ^ Int.negSucc k
    rw [hneg, zpow_negSucc]

/-- F1: `b = 2` meets the hypothesis `0 < b`. -/
theorem ex7_f1 : (0 : ℝ) < 2 := two_pos

/-! ### Exercise 8 -/

/-- F1: `m = 2` and `u = 4` meet the hypotheses, and `r = 2` is a positive square root of 4. -/
theorem ex8_f1 : 0 < 2 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) ^ 2 = 4 := by norm_num

/-! ### Exercise 9 -/

/-- F1: `2` is `4^(1/2)` by the predicate `IsRatPow`, so the predicate has a witness. -/
theorem ex9_f1 : Ex9.IsRatPow 4 (1 / 2) 2 := by
  have hd : (1 / 2 : ℚ).den = 2 := by decide +kernel
  have hn : (1 / 2 : ℚ).num = 1 := by decide +kernel
  refine ⟨two_pos, ?_⟩
  rw [hd, hn]
  norm_num

/-! ### Exercise 10 -/

/-- F2: `2^q` is not `10^p` for `p` and `q` from 1 to 12, which is the equation that a rational logarithm `p/q` gives. -/
theorem ex10_f2 : ∀ p ∈ Finset.Icc 1 12, ∀ q ∈ Finset.Icc 1 12, 2 ^ q ≠ 10 ^ p := by
  decide +kernel

/-! ### Exercise 13 -/

/-- F1: `x = 1` and `n = 1` meet the hypotheses, and the inequality is an equality there. -/
theorem ex13_f1 : (1 + (1 : ℝ)) ^ ((1 : ℝ) / (1 : ℕ)) - 1 = (1 : ℝ) / (1 : ℕ) := by
  norm_num

/-! ### Exercise 19 -/

/-- F2: the bound of the statement: `10^14` is less than `2^47`. -/
theorem ex19_f2 : (10 : ℤ) ^ 14 < 2 ^ 47 := by
  decide +kernel

/-! ### Exercise 21 -/

/-- F1: `b = 2` and `x = 4` meet the hypotheses, and the inner logarithm `lg 4 = 2` is positive. -/
theorem ex21_f1 : (1 : ℝ) < 2 ∧ (1 : ℝ) < 4 ∧ 0 < Real.logb 2 4 := by
  refine ⟨by norm_num, by norm_num, Real.logb_pos (by norm_num) (by norm_num)⟩

/-! ### Exercise 23 -/

/-- F7: the area under `1/t` of the statement is the natural logarithm of Mathlib for a positive `x`. -/
theorem ex23_area_eq_log (x : ℝ) (hx : 0 < x) : Ex23.area x = Real.log x := by
  rw [Ex23.area, integral_one_div_of_pos one_pos hx, div_one]

/-! ### Exercise 30 -/

/-- F1: `x = 2` meets the hypotheses `x > 1` and `x ≠ e`. -/
theorem ex30_f1 : (1 : ℝ) < 2 ∧ (2 : ℝ) ≠ Real.exp 1 := by
  refine ⟨by norm_num, ne_of_lt ?_⟩
  have := Real.exp_one_gt_d9
  linarith

end TAOCP.Fidelity.S1_2_2
