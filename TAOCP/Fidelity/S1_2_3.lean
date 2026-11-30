/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_3.Ex1
import TAOCP.Problems.S1_2_3.Ex2
import TAOCP.Problems.S1_2_3.Ex4
import TAOCP.Problems.S1_2_3.Ex5
import TAOCP.Problems.S1_2_3.Ex6
import TAOCP.Problems.S1_2_3.Ex7
import TAOCP.Problems.S1_2_3.Ex8
import TAOCP.Problems.S1_2_3.Ex11
import TAOCP.Problems.S1_2_3.Ex12
import TAOCP.Problems.S1_2_3.Ex13
import TAOCP.Problems.S1_2_3.Ex14
import TAOCP.Problems.S1_2_3.Ex15
import TAOCP.Problems.S1_2_3.Ex16
import TAOCP.Problems.S1_2_3.Ex17
import TAOCP.Problems.S1_2_3.Ex19
import TAOCP.Problems.S1_2_3.Ex20
import TAOCP.Problems.S1_2_3.Ex24
import TAOCP.Problems.S1_2_3.Ex25
import TAOCP.Problems.S1_2_3.Ex27
import TAOCP.Problems.S1_2_3.Ex28
import TAOCP.Problems.S1_2_3.Ex30
/-!
# Fidelity checks F1, F2 and F7 for Section 1.2.3

See `TAOCP/Fidelity/S1_2_1.lean` for the purpose of these checks. The results of all checks are in `fidelity/S1_2.yaml`.
-/

namespace TAOCP.Fidelity.S1_2_3

open TAOCP.S1_2_3

/-! ### Exercise 1 -/

/-- F1: for `a_j = 1` the function `F p q = q + 1 - p` meets the two hypotheses, so they have a model. -/
theorem ex1_f1 : (∀ p : ℤ, ((p + 1 - p : ℤ) : ℚ) = 1) ∧
    ∀ p q r : ℤ, ((q + 1 - p : ℤ) : ℚ) + ((r + 1 - (q + 1) : ℤ) : ℚ) = ((r + 1 - p : ℤ) : ℚ) := by
  refine ⟨fun p => ?_, fun p q r => ?_⟩
  · push_cast
    ring
  · push_cast
    ring

/-! ### Exercise 11 -/

/-- F2: the statement agrees with the answer for `a` from 0 to 3 and `n ≤ 8`. -/
theorem ex11_f2 : ∀ a ∈ Finset.range 4, ∀ n ∈ Finset.range 9,
    ∑ j ∈ Finset.range (n + 1), (a : ℚ) * 1 ^ j = Ex11.answer a n := by
  decide +kernel

/-! ### Exercise 12 -/

/-- F2: the statement agrees with the answer for `n ≤ 8`. -/
theorem ex12_f2 : ∀ n ∈ Finset.range 9, ∑ j ∈ Finset.range (n + 1), (1 / 7 : ℚ) ^ j = Ex12.answer n := by
  decide +kernel

/-! ### Exercise 13 -/

/-- F2: the statement agrees with the answer for `-4 ≤ m ≤ n ≤ 4`. -/
theorem ex13_f2 : ∀ m ∈ Finset.Icc (-4 : ℤ) 4, ∀ n ∈ Finset.Icc m 4,
    ∑ j ∈ Finset.Icc m n, (j : ℚ) = Ex13.answer m n := by
  decide +kernel

/-! ### Exercise 14 -/

/-- F2: the statement agrees with the answer for bounds from -2 to 2. -/
theorem ex14_f2 : ∀ m ∈ Finset.Icc (-2 : ℤ) 2, ∀ n ∈ Finset.Icc m 2, ∀ r ∈ Finset.Icc (-2 : ℤ) 2,
    ∀ s ∈ Finset.Icc r 2, ∑ j ∈ Finset.Icc m n, ∑ k ∈ Finset.Icc r s, ((j : ℚ) * k) = Ex14.answer m n r s := by
  decide +kernel

/-! ### Exercise 15 -/

/-- F2: the statement agrees with the answer for `n ≤ 8`. -/
theorem ex15_f2 : ∀ n ∈ Finset.range 9, ∑ j ∈ Finset.Icc 1 n, (j : ℤ) * 2 ^ j = Ex15.answer n := by
  decide +kernel

/-! ### Exercise 16 -/

/-- F2: the identity holds for rational `x` in `{-2, -1, 0, 1/2, 2, 3}` and `n ≤ 6`. -/
theorem ex16_f2 : ∀ x ∈ ({-2, -1, 0, 1 / 2, 2, 3} : Finset ℚ), ∀ n ∈ Finset.range 7,
    ∑ j ∈ Finset.range (n + 1), (j : ℚ) * x ^ j = (n * x ^ (n + 2) - (n + 1) * x ^ (n + 1) + x) / (x - 1) ^ 2 := by
  decide +kernel

/-! ### Exercise 19 -/

/-- F2: the statement agrees with the answer for `a_j = j^2 + 1/(j+10)` and bounds from -3 to 3, also when `m > n`. -/
theorem ex19_f2 : ∀ m ∈ Finset.Icc (-3 : ℤ) 3, ∀ n ∈ Finset.Icc (-3 : ℤ) 3,
    ∑ j ∈ Finset.Icc m n, (((j : ℚ) ^ 2 + 1 / (j + 10)) - (((j - 1 : ℤ) : ℚ) ^ 2 + 1 / ((j - 1 : ℤ) + 10))) =
      Ex19.answer (fun j => (j : ℚ) ^ 2 + 1 / (j + 10)) m n := by
  decide +kernel

/-! ### Exercise 20 -/

/-- F2: the identity holds for `b` from 2 to 10 and `n ≤ 8`, and for `b = 10` and `n = 4` it is `9 × 1234 + 5 = 11111`. -/
theorem ex20_f2 : (∀ b ∈ Finset.Icc (2 : ℤ) 10, ∀ n ∈ Finset.range 9,
    (b - 1) * ∑ k ∈ Finset.range n, ((n : ℤ) - k) * b ^ k + n + 1 = ∑ k ∈ Finset.range (n + 1), b ^ k) ∧
    ∑ k ∈ Finset.range 4, ((4 : ℤ) - k) * 10 ^ k = 1234 := by
  decide +kernel

/-! ### Exercise 25 -/

/-- F2: for `n = 2`, `a₁ = 1` and `a₂ = 2` the product is `9/2`, not 2. -/
theorem ex25_f2 : (∑ i ∈ Finset.Icc (1 : ℕ) 2, (i : ℚ)) * (∑ j ∈ Finset.Icc (1 : ℕ) 2, 1 / (j : ℚ)) = 9 / 2 := by
  decide +kernel

/-! ### Exercise 27 -/

/-- F1: `n = 2` with `a₁ = a₂ = 1/2` meets the hypotheses. -/
theorem ex27_f1 : ∀ j ∈ Finset.Icc 1 2, (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  intro _ _
  norm_num

/-! ### Exercise 28 -/

/-- F2: the statement agrees with the answer for `1 ≤ n ≤ 8`. -/
theorem ex28_f2 : ∀ n ∈ Finset.Icc (1 : ℕ) 8, ∏ j ∈ Finset.Icc (2 : ℕ) n, (1 - 1 / (j : ℚ) ^ 2) = Ex28.answer n := by
  decide +kernel

/-! ### Exercise 30 -/

/-- F2: the identity holds over `ℤ` for `n = 3` and four fixed vectors. -/
theorem ex30_f2 :
    let a : ℕ → ℤ := fun j => j ^ 2 - 3
    let b : ℕ → ℤ := fun j => 2 * j + 1
    let x : ℕ → ℤ := fun j => 5 - j
    let y : ℕ → ℤ := fun j => j ^ 3
    (∑ j ∈ Finset.Icc 1 3, a j * x j) * (∑ j ∈ Finset.Icc 1 3, b j * y j) =
      (∑ j ∈ Finset.Icc 1 3, a j * y j) * (∑ j ∈ Finset.Icc 1 3, b j * x j) +
        ∑ j ∈ Finset.Icc 1 3, ∑ k ∈ Finset.Ioc j 3, (a j * b k - a k * b j) * (x j * y k - x k * y j) := by
  decide +kernel

end TAOCP.Fidelity.S1_2_3
