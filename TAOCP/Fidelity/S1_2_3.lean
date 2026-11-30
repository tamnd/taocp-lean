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
import TAOCP.Problems.S1_2_3.Ex31
import TAOCP.Problems.S1_2_3.Ex32
import TAOCP.Problems.S1_2_3.Ex33
import TAOCP.Problems.S1_2_3.Ex34
import TAOCP.Problems.S1_2_3.Ex36
import TAOCP.Problems.S1_2_3.Ex37
import TAOCP.Problems.S1_2_3.Ex38
import TAOCP.Problems.S1_2_3.Ex39
import TAOCP.Problems.S1_2_3.Ex42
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

/-! ### Exercise 31 -/

/-- F2: the statement agrees with the answer for `u j = j`, `v j = j²` and `n ≤ 6`. -/
theorem ex31_f2 : ∀ n ∈ Finset.range 7,
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ioc j n, ((j : ℚ) - k) * ((j : ℚ) ^ 2 - (k : ℚ) ^ 2) =
      Ex31.answer n (∑ j ∈ Finset.Icc 1 n, (j : ℚ) * (j : ℚ) ^ 2) (∑ j ∈ Finset.Icc 1 n, (j : ℚ))
        (∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ 2) := by
  decide +kernel

/-! ### Exercise 32 -/

/-- F2: the statement holds for `m = n = 2` and `a i j = 10 i + j` in `ℤ`. -/
theorem ex32_f2 :
    ∏ j ∈ Finset.Icc (1 : ℕ) 2, ∑ i ∈ Finset.Icc (1 : ℕ) 2, ((10 * i + j : ℕ) : ℤ) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (1 : ℕ) 2),
        ∏ j : Fin 2, ((10 * f j + (j.val + 1) : ℕ) : ℤ) := by
  decide +kernel

/-! ### Exercise 33 -/

/-- F2: the law holds for `n = 3` and the numbers 1, 2 and 4, with `r` from 0 to 3. -/
theorem ex33_f2 :
    let x : Fin 3 → ℚ := ![1, 2, 4]
    let s := fun r : ℕ => ∑ j, x j ^ r / ∏ k ∈ Finset.univ.erase j, (x j - x k)
    s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 1 ∧ s 3 = 7 := by
  decide +kernel

/-! ### Exercise 34 -/

/-- F2: the same sum in `ℚ` is 1 for `1 ≤ m ≤ n ≤ 4` and three values of `x`. -/
theorem ex34_f2 : ∀ n ∈ Finset.range 5, ∀ m ∈ Finset.Icc 1 n, ∀ x ∈ ({0, 1 / 2, 5} : Finset ℚ),
    ∑ k ∈ Finset.Icc 1 n,
      (∏ r ∈ (Finset.Icc 1 n).erase m, (x + k - r)) / (∏ r ∈ (Finset.Icc 1 n).erase k, ((k : ℚ) - r)) = 1 := by
  decide +kernel

/-! ### Exercise 36 -/

/-- F2: the statement holds for `n = 2`, `x = 3` and `y = 5`. -/
theorem ex36_f2 : (Ex36.comb ℚ 2 3 5).det = 3 ^ (2 - 1) * (3 + (2 : ℕ) * 5) := by
  rw [Matrix.det_fin_two]
  decide +kernel

/-! ### Exercise 37 -/

/-- F2: the statement holds for `n = 2` and the numbers 2 and 3. -/
theorem ex37_f2 :
    (Matrix.of fun i j : Fin 2 => (![2, 3] : Fin 2 → ℚ) j ^ (i.val + 1)).det =
      (∏ j, (![2, 3] : Fin 2 → ℚ) j) *
        ∏ j, ∏ i ∈ Finset.univ.filter (· < j), ((![2, 3] : Fin 2 → ℚ) j - (![2, 3] : Fin 2 → ℚ) i) := by
  rw [Matrix.det_fin_two]
  decide +kernel

/-! ### Exercise 38 -/

/-- F2: the statement holds for `n = 2`, `x = (1, 2)` and `y = (3, 5)`. -/
theorem ex38_f2 :
    (Matrix.of fun i j : Fin 2 => 1 / ((![1, 2] : Fin 2 → ℚ) i + (![3, 5] : Fin 2 → ℚ) j)).det =
      (∏ j, ∏ i ∈ Finset.univ.filter (· < j),
          ((![1, 2] : Fin 2 → ℚ) j - (![1, 2] : Fin 2 → ℚ) i) * ((![3, 5] : Fin 2 → ℚ) j - (![3, 5] : Fin 2 → ℚ) i)) /
        ∏ i, ∏ j, ((![1, 2] : Fin 2 → ℚ) i + (![3, 5] : Fin 2 → ℚ) j) := by
  rw [Matrix.det_fin_two]
  decide +kernel

/-! ### Exercise 39 -/

/-- F2: for `n = 3`, `x = 2` and `y = 1`, the matrix of the answer is a right inverse of the combinatorial matrix. -/
theorem ex39_f2 :
    Ex39.comb ℚ 3 2 1 *
      (Matrix.of fun i j : Fin 3 => ((-1 + if i = j then 2 + (3 : ℕ) * 1 else 0) / (2 * (2 + (3 : ℕ) * 1)) : ℚ)) = 1 := by
  decide +kernel

/-! ### Exercise 42 -/

/-- F2: for `n = 3`, `x = 2` and `y = 1`, the entries of the inverse of exercise 39 add up to the answer. -/
theorem ex42_f2 :
    ∑ i : Fin 3, ∑ j : Fin 3, ((-1 + if i = j then 2 + (3 : ℕ) * 1 else 0) / (2 * (2 + (3 : ℕ) * 1)) : ℚ) =
      Ex42.answer ℚ 3 2 1 := by
  decide +kernel

end TAOCP.Fidelity.S1_2_3
