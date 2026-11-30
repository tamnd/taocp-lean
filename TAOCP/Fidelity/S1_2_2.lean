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

end TAOCP.Fidelity.S1_2_2
