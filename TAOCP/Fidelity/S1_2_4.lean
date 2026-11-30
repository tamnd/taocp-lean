/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.Problems.S1_2_4.Ex1
import TAOCP.Problems.S1_2_4.Ex2
import TAOCP.Problems.S1_2_4.Ex3
import TAOCP.Problems.S1_2_4.Ex4
import TAOCP.Problems.S1_2_4.Ex5
import TAOCP.Problems.S1_2_4.Ex6
import TAOCP.Problems.S1_2_4.Ex7
import TAOCP.Problems.S1_2_4.Ex8
import TAOCP.Problems.S1_2_4.Ex9
import TAOCP.Problems.S1_2_4.Ex10
import TAOCP.Problems.S1_2_4.Ex11
/-!
# Fidelity checks F1, F2 and F7 for Section 1.2.4

See `TAOCP/Fidelity/S1_2_1.lean` for the purpose of these checks. The results of all checks are in `fidelity/S1_2.yaml`.
-/

namespace TAOCP.Fidelity.S1_2_4

open TAOCP.S1_2_4

/-! ### Exercise 1 -/

/-- F2: the first four values of the answer are correct. -/
theorem ex1_f2 : ⌊(1.1 : ℝ)⌋ = Ex1.answer.1 ∧ ⌈(-1.1 : ℝ)⌉ = Ex1.answer.2.1 ∧ ⌊(-1.1 : ℝ)⌋ = Ex1.answer.2.2.1 ∧
    ⌊(0.99999 : ℝ)⌋ = Ex1.answer.2.2.2.1 := by
  norm_num [Ex1.answer, Int.floor_eq_iff, Int.ceil_eq_iff]

/-! ### Exercise 2 -/

/-- F2: the same law holds in `ℚ`. -/
theorem ex2_f2 : ∀ x : ℚ, ⌈((⌊x⌋ : ℤ) : ℚ)⌉ = ⌊x⌋ := by
  intro x
  simp

/-! ### Exercise 3 -/

/-- F2: the six rules hold in `ℚ` for `-2 ≤ n ≤ 2` and seven values of `x`. -/
theorem ex3_f2 : ∀ n ∈ Finset.Icc (-2 : ℤ) 2, ∀ x ∈ ({-3 / 2, -1, -1 / 2, 0, 1 / 2, 1, 3 / 2} : Finset ℚ),
    (⌊x⌋ < n ↔ x < n) ∧
    (n ≤ ⌊x⌋ ↔ (n : ℚ) ≤ x) ∧
    (⌊x⌋ ≤ n ↔ x < n + 1) ∧
    (n < ⌈x⌉ ↔ (n : ℚ) < x) ∧
    ((⌊x⌋ = n ↔ (n : ℚ) ≤ x ∧ x < n + 1) ∧ (⌊x⌋ = n ↔ x - 1 < n ∧ (n : ℚ) ≤ x)) ∧
    ((⌈x⌉ = n ↔ (n : ℚ) - 1 < x ∧ x ≤ n) ∧ (⌈x⌉ = n ↔ x ≤ n ∧ (n : ℚ) < x + 1)) := by
  decide +kernel

/-! ### Exercise 4 -/

/-- F2: the law holds in `ℚ` for seven values of `x`. -/
theorem ex4_f2 : ∀ x ∈ ({-3 / 2, -1, -1 / 2, 0, 1 / 2, 1, 3 / 2} : Finset ℚ), ⌊-x⌋ = -⌈x⌉ := by
  decide +kernel

/-! ### Exercise 5 -/

/-- F2: the formula of the answer, in `ℚ`, gives the rounding rule for eight positive values of `x`. -/
theorem ex5_f2 : ∀ x ∈ ({1 / 4, 1 / 2, 3 / 4, 1, 5 / 4, 3 / 2, 7 / 4, 7 / 2} : Finset ℚ),
    ⌊x + 1 / 2⌋ = if kmod x 1 < 1 / 2 then ⌊x⌋ else ⌈x⌉ := by
  decide +kernel

/-! ### Exercise 6 -/

/-- F2: `x = 3/2` is a case where equation (b) fails. -/
theorem ex6_f2b : ⌈Real.sqrt ⌊(3 / 2 : ℝ)⌋⌉ ≠ ⌈Real.sqrt (3 / 2 : ℝ)⌉ := by
  have h1 : ⌊(3 / 2 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
  have h2 : ⌈Real.sqrt (3 / 2 : ℝ)⌉ = 2 := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [show ((2 : ℤ) : ℝ) - 1 = 1 by norm_num, Real.lt_sqrt (by norm_num)]
      norm_num
    · exact le_of_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  rw [h1, h2]
  norm_num

/-- F2: `x = 2` is a case where equation (c) fails. -/
theorem ex6_f2c : ⌈Real.sqrt ⌊(2 : ℝ)⌋⌉ ≠ ⌊Real.sqrt (2 : ℝ)⌋ := by
  have h1 : ⌊(2 : ℝ)⌋ = 2 := by norm_num
  have h2 : ⌈Real.sqrt (2 : ℝ)⌉ = 2 := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [show ((2 : ℤ) : ℝ) - 1 = 1 by norm_num, Real.lt_sqrt (by norm_num)]
      norm_num
    · exact le_of_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  have h3 : ⌊Real.sqrt (2 : ℝ)⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [show ((1 : ℤ) : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [h1, h3]
  push_cast
  rw [h2]
  norm_num

/-! ### Exercise 7 -/

/-- F2: the two rules hold in `ℚ` for `x` and `y` in a set of nine values. -/
theorem ex7_f2 : ∀ x ∈ ({-3 / 2, -1, -1 / 2, -1 / 3, 0, 1 / 3, 1 / 2, 2 / 3, 3 / 2} : Finset ℚ),
    ∀ y ∈ ({-3 / 2, -1, -1 / 2, -1 / 3, 0, 1 / 3, 1 / 2, 2 / 3, 3 / 2} : Finset ℚ),
    (⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ ∧ (⌊x⌋ + ⌊y⌋ = ⌊x + y⌋ ↔ kmod x 1 + kmod y 1 < 1)) ∧
    (⌈x + y⌉ ≤ ⌈x⌉ + ⌈y⌉ ∧ (⌈x + y⌉ = ⌈x⌉ + ⌈y⌉ ↔ kmod (-x) 1 + kmod (-y) 1 < 1)) := by
  decide +kernel

/-! ### Exercise 8 -/

/-- F2: the statement holds. The values are in `ℚ`, so the kernel computes them. -/
theorem ex8_f2 : Ex8.statement := by
  unfold Ex8.statement
  decide +kernel

/-! ### Exercise 9 -/

/-- F2: the statement holds. -/
theorem ex9_f2 : Ex9.statement := by
  unfold Ex9.statement
  decide +kernel

/-! ### Exercise 10 -/

/-- F2: the statement holds. -/
theorem ex10_f2 : Ex10.statement := by
  unfold Ex10.statement
  decide +kernel

/-! ### Exercise 11 -/

/-- F2: the statement holds, by `kmod_zero`. -/
theorem ex11_f2 : Ex11.statement := by
  intro x y
  simp [Ex11.answer]

end TAOCP.Fidelity.S1_2_4
