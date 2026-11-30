/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.Problems.S1_2_7.Ex1
import TAOCP.Problems.S1_2_7.Ex2
import TAOCP.Problems.S1_2_7.Ex3
import TAOCP.Problems.S1_2_7.Ex4
import TAOCP.Problems.S1_2_7.Ex5
import TAOCP.Problems.S1_2_7.Ex6
import TAOCP.Problems.S1_2_7.Ex7
import TAOCP.Problems.S1_2_7.Ex8
import TAOCP.Problems.S1_2_7.Ex9
import TAOCP.Problems.S1_2_7.Ex10
import TAOCP.Problems.S1_2_7.Ex11
import TAOCP.Problems.S1_2_7.Ex12
import TAOCP.Problems.S1_2_7.Ex13
import TAOCP.Problems.S1_2_7.Ex14
import TAOCP.Problems.S1_2_7.Ex15
import TAOCP.Problems.S1_2_7.Ex16
import TAOCP.Problems.S1_2_7.Ex17
import TAOCP.Problems.S1_2_7.Ex18
import TAOCP.Problems.S1_2_7.Ex19
import TAOCP.Problems.S1_2_7.Ex20
import TAOCP.Problems.S1_2_7.Ex21
import TAOCP.Problems.S1_2_7.Ex22
import TAOCP.Problems.S1_2_7.Ex23
import TAOCP.Problems.S1_2_7.Ex24
import TAOCP.Problems.S1_2_7.Ex25
/-!
# Fidelity checks F1, F2 and F7 for Section 1.2.7

See `TAOCP/Fidelity/S1_2_1.lean` for the purpose of these checks. The results of all checks are in `fidelity/S1_2.yaml`.
-/

namespace TAOCP.Fidelity.S1_2_7

open TAOCP.S1_2_7

/-! ### Exercise 1 -/

/-- F2: a proof of the statement. -/
theorem ex1_f2 : Ex1.statement := by
  unfold Ex1.statement Ex1.answer
  simp [harmonic_succ]
  norm_num

/-! ### Exercise 2 -/

/-- F2: the bound holds for `m` from 0 to 6. -/
theorem ex2_f2 : ∀ m ∈ Finset.range 7, harmonic (2 ^ m) ≤ 1 + m := by
  decide +kernel

/-! ### Exercise 5 -/

/-- F2: the answer is an integer with 16 digits, as `H_10000` is about 9.79. -/
theorem ex5_f2 : 9 * 10 ^ 15 < Ex5.answer ∧ Ex5.answer < 10 ^ 16 := by
  unfold Ex5.answer
  norm_num

/-! ### Exercise 6 -/

/-- F2: the identity holds for `n` from 0 to 8. -/
theorem ex6_f2 : ∀ n ∈ Finset.range 9, harmonic n = (stirling1 (n + 1) 2 : ℚ) / (n.factorial : ℚ) := by
  decide +kernel

/-! ### Exercise 9 -/

/-- F2: the answer is correct for `n` from 1 to 8. -/
theorem ex9_f2 : ∀ n ∈ Finset.Icc 1 8, ∑ k ∈ Finset.Icc 1 n, (-1) ^ k * (n.choose k : ℚ) * harmonic k = Ex9.answer n := by
  decide +kernel

/-! ### Exercise 11 -/

/-- F2: the answer is correct for `n` from 1 to 8. -/
theorem ex11_f2 : ∀ n ∈ Finset.Icc 1 8,
    ∑ k ∈ Finset.Ioc 1 n, harmonic k / ((k : ℚ) * ((k : ℚ) - 1)) = Ex11.answer n := by
  decide +kernel

/-! ### Exercise 14 -/

/-- F2: both parts for `n` from 0 to 8. -/
theorem ex14_f2 : ∀ n ∈ Finset.range 9,
    ∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ) = (harmonic n ^ 2 + harmonicPow 2 n) / 2 ∧
      ∑ k ∈ Finset.Icc 1 n, harmonic k / ((k : ℚ) + 1) = Ex14.b.answer n := by
  decide +kernel

/-! ### Exercise 15 -/

/-- F2: the answer is correct for `n` from 0 to 8. -/
theorem ex15_f2 : ∀ n ∈ Finset.range 9, ∑ k ∈ Finset.Icc 1 n, harmonic k ^ 2 = Ex15.answer n (harmonic n) := by
  decide +kernel

/-! ### Exercise 16 -/

/-- F2: the answer is correct for `n` from 0 to 8. -/
theorem ex16_f2 : ∀ n ∈ Finset.range 9, ∑ k ∈ Finset.range n, 1 / (2 * (k : ℚ) + 1) = Ex16.answer n := by
  decide +kernel

/-! ### Exercise 17 -/

/-- F2: the numerator of `H_(p-1)` is divisible by `p` for the odd primes up to 13. -/
theorem ex17_f2 : ∀ p ∈ ({3, 5, 7, 11, 13} : Finset ℕ), (p : ℤ) ∣ (harmonic (p - 1)).num := by
  decide +kernel

/-! ### Exercise 18 -/

/-- F2: the answer is correct for `n` from 1 to 20. -/
theorem ex18_f2 : ∀ n ∈ Finset.Icc 1 20,
    ((Ex18.answer n : ℕ) : ℤ) ∣ (∑ k ∈ Finset.range n, 1 / (2 * (k : ℚ) + 1)).num ∧
      ¬ (2 * (Ex18.answer n : ℤ)) ∣ (∑ k ∈ Finset.range n, 1 / (2 * (k : ℚ) + 1)).num := by
  decide +kernel

/-! ### Exercise 19 -/

/-- F2: for `n` from 0 to 30, the denominator of `H_n` is 1 exactly when `n` is 0 or 1. -/
theorem ex19_f2 : ∀ n ∈ Finset.range 31, ((harmonic n).den = 1 ↔ n ∈ Ex19.answer) := by
  have h : ∀ n ∈ Finset.range 31, ((harmonic n).den = 1 ↔ (n = 0 ∨ n = 1)) := by
    decide +kernel
  intro n hn
  simpa [Ex19.answer] using h n hn

/-! ### Exercise 21 -/

/-- F2: the answer is correct for `n` from 1 to 8. -/
theorem ex21_f2 : ∀ n ∈ Finset.Icc 1 8, ∑ k ∈ Finset.Icc 1 n, harmonic k / ((n : ℚ) + 1 - k) = Ex21.answer n := by
  decide +kernel

/-! ### Exercise 22 -/

/-- F2: the answer is correct for `n` from 0 to 8. -/
theorem ex22_f2 : ∀ n ∈ Finset.range 9,
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, harmonic p.1 * harmonic p.2 = Ex22.answer n := by
  decide +kernel

/-! ### Exercise 25 -/

/-- F2: the three parts for `u` and `v` in `{-1, 0, 1, 2}` and `n` from 0 to 5. -/
theorem ex25_f2 : ∀ u ∈ Finset.Icc (-1 : ℤ) 2, ∀ v ∈ Finset.Icc (-1 : ℤ) 2, ∀ n ∈ Finset.range 6,
    Ex25.hpp 0 v n = Ex25.a.answer v n ∧ Ex25.hpp u 0 n = Ex25.b.answer u n ∧
      Ex25.hpp u v n + Ex25.hpp v u n = Ex25.hp u n * Ex25.hp v n + Ex25.hp (u + v) n := by
  decide +kernel

end TAOCP.Fidelity.S1_2_7
