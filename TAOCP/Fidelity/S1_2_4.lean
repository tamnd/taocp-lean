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
import TAOCP.Problems.S1_2_4.Ex12
import TAOCP.Problems.S1_2_4.Ex13
import TAOCP.Problems.S1_2_4.Ex14
import TAOCP.Problems.S1_2_4.Ex15
import TAOCP.Problems.S1_2_4.Ex16
import TAOCP.Problems.S1_2_4.Ex17
import TAOCP.Problems.S1_2_4.Ex18
import TAOCP.Problems.S1_2_4.Ex19
import TAOCP.Problems.S1_2_4.Ex20
import TAOCP.Problems.S1_2_4.Ex21
import TAOCP.Problems.S1_2_4.Ex22
import TAOCP.Problems.S1_2_4.Ex23
import TAOCP.Problems.S1_2_4.Ex25
import TAOCP.Problems.S1_2_4.Ex26
import TAOCP.Problems.S1_2_4.Ex27
import TAOCP.Problems.S1_2_4.Ex28
import TAOCP.Problems.S1_2_4.Ex29
import TAOCP.Problems.S1_2_4.Ex30
import TAOCP.Problems.S1_2_4.Ex31
import TAOCP.Problems.S1_2_4.Ex32
import TAOCP.Problems.S1_2_4.Ex33
import TAOCP.Problems.S1_2_4.Ex34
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

/-! ### Exercise 12 -/

/-- F2: the statement holds for `n` from -10 to 10. -/
theorem ex12_f2 : ∀ n ∈ Finset.Icc (-10 : ℤ) 10, Int.gcd n 1 = 1 := by
  decide +kernel

/-! ### Exercise 13 -/

/-- F2: for `n` from -10 to 10, `n` is relatively prime to 0 if and only if `n` is 1 or -1. -/
theorem ex13_f2 : ∀ n ∈ Finset.Icc (-10 : ℤ) 10, Int.gcd n 0 = 1 ↔ n = 1 ∨ n = -1 := by
  decide +kernel

/-! ### Exercise 14 -/

/-- F2: the statement holds for `x` from -60 to 60. -/
theorem ex14_f2 : ∀ x ∈ Finset.Icc (-60 : ℤ) 60, x % 3 = 2 → x % 5 = 3 → x % 15 = Ex14.answer := by
  decide +kernel

/-! ### Exercise 15 -/

/-- F2: the law holds in `ℚ` for `x`, `y` and `z` in a set of six values, also when `y = 0` or `z = 0`. -/
theorem ex15_f2 : ∀ x ∈ ({-3 / 2, -1, 0, 1 / 2, 2, 7 / 3} : Finset ℚ),
    ∀ y ∈ ({-3 / 2, -1, 0, 1 / 2, 2, 7 / 3} : Finset ℚ), ∀ z ∈ ({-3 / 2, -1, 0, 1 / 2, 2, 7 / 3} : Finset ℚ),
    z * kmod x y = kmod (z * x) (z * y) := by
  decide +kernel

/-! ### Exercise 19 -/

/-- F2: for `n` and `m` from 1 to 12, an inverse exists in `0..12`. -/
theorem ex19_f2 : ∀ n ∈ Finset.Icc (1 : ℤ) 12, ∀ m ∈ Finset.Icc (1 : ℤ) 12, Int.gcd n m = 1 →
    ∃ n' ∈ Finset.Icc (0 : ℤ) 12, n * n' ≡ 1 [ZMOD m] := by
  decide +kernel

/-! ### Exercise 21 -/

/-- F1: for `n = 12` the list `[2, 2, 3]` has the three properties. -/
theorem ex21_f1 : (∀ p ∈ [2, 2, 3], Nat.Prime p) ∧ [2, 2, 3].Pairwise (· ≤ ·) ∧ [2, 2, 3].prod = 12 := by
  refine ⟨?_, by decide, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-! ### Exercise 22 -/

/-- F2: a proof of the statement with `m = a = b = 2`, `x = 0` and `y = 1`. -/
theorem ex22_f2 : Ex22.statement :=
  ⟨2, 2, 2, 0, 1, by decide⟩

/-! ### Exercise 23 -/

/-- F2: a proof of the statement with `r = s = 2`, `a = 0` and `b = 2`. -/
theorem ex23_f2 : Ex23.statement :=
  ⟨2, 2, 0, 2, by decide⟩

/-! ### Exercise 25 -/

/-- F2: the statement holds for the primes 2, 3, 5 and 7 and for `a` from -10 to 10. -/
theorem ex25_f2 : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), ∀ a ∈ Finset.Icc (-10 : ℤ) 10,
    a ^ (p - 1) % p = iverson (¬ (p : ℤ) ∣ a) := by
  decide +kernel

/-! ### Exercise 26 -/

/-- F2: the statement holds for the odd primes up to 13 and for `a` from -15 to 15. -/
theorem ex26_f2 : ∀ p ∈ ({3, 5, 7, 11, 13} : Finset ℕ), ∀ a ∈ Finset.Icc (-15 : ℤ) 15,
    a ^ ((p - 1) / 2) % p = 0 ∨ a ^ ((p - 1) / 2) % p = 1 ∨ a ^ ((p - 1) / 2) % p = p - 1 := by
  decide +kernel

/-! ### Exercise 27 -/

/-- F2: the statement holds for the primes 2, 3, 5 and 7 and for `e` from 1 to 3. -/
theorem ex27_f2 : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ),
    Ex27.phi p = p - 1 ∧ ∀ e ∈ Finset.Icc (1 : ℕ) 3, Ex27.phi (p ^ e) = Ex27.answer p e := by
  decide +kernel

/-! ### Exercise 28 -/

/-- F2: the statement holds for `m` from 1 to 12 and for `a` from -12 to 12. -/
theorem ex28_f2 : ∀ m ∈ Finset.Icc (1 : ℕ) 12, ∀ a ∈ Finset.Icc (-12 : ℤ) 12, Int.gcd a m = 1 →
    a ^ Ex28.phi m ≡ 1 [ZMOD m] := by
  decide +kernel

/-! ### Exercise 30 -/

/-- F2: `phi` is multiplicative on the pairs from 1 to 20. -/
theorem ex30_f2 : ∀ r ∈ Finset.Icc (1 : ℕ) 20, ∀ s ∈ Finset.Icc (1 : ℕ) 20, Nat.Coprime r s →
    Ex30.phi (r * s) = Ex30.phi r * Ex30.phi s := by
  decide +kernel

/-! ### Exercise 32 -/

/-- F2: the identity holds in `ℕ` for `f c d = c + 10 d` and `n` from 1 to 30. -/
theorem ex32_f2 : ∀ n ∈ Finset.Icc (1 : ℕ) 30,
    ∑ d ∈ n.divisors, ∑ c ∈ d.divisors, (c + 10 * d) = ∑ c ∈ n.divisors, ∑ d ∈ (n / c).divisors, (c + 10 * (c * d)) := by
  decide +kernel

/-! ### Exercise 33 -/

/-- F2: the statement agrees with the answer for `m` and `n` from -6 to 6. -/
theorem ex33_f2 : ∀ m ∈ Finset.Icc (-6 : ℤ) 6, ∀ n ∈ Finset.Icc (-6 : ℤ) 6,
    ⌊((n + m : ℤ) : ℚ) / 2⌋ + ⌊((n - m + 1 : ℤ) : ℚ) / 2⌋ = (Ex33.answer m n).1 ∧
      ⌈((n + m : ℤ) : ℚ) / 2⌉ + ⌈((n - m + 1 : ℤ) : ℚ) / 2⌉ = (Ex33.answer m n).2 := by
  decide +kernel

/-! ### Exercise 34 -/

/-- F2: `b = 3/2` is not in the answer, and `x = 3/2` is a case where the equation fails for it. -/
theorem ex34_f2 : ⌊Real.logb (3 / 2) (3 / 2)⌋ ≠ ⌊Real.logb (3 / 2) ⌊(3 / 2 : ℝ)⌋⌋ := by
  have h1 : ⌊(3 / 2 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3 / 2), h1]
  norm_num

end TAOCP.Fidelity.S1_2_4
