/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_1.Ex1
import TAOCP.Problems.S1_2_1.Ex2
import TAOCP.Problems.S1_2_1.Ex3
import TAOCP.Problems.S1_2_1.Ex4
import TAOCP.Problems.S1_2_1.Ex5
import TAOCP.Problems.S1_2_1.Ex6
import TAOCP.Problems.S1_2_1.Ex7
import TAOCP.Problems.S1_2_1.Ex8
import TAOCP.Problems.S1_2_1.Ex9
import TAOCP.Problems.S1_2_1.Ex10
import TAOCP.Problems.S1_2_1.Ex11
import TAOCP.Problems.S1_2_1.Ex12
import TAOCP.Problems.S1_2_1.Ex13
import TAOCP.Problems.S1_2_1.Ex15

/-!
# Fidelity checks F1 and F2 for Section 1.2.1

F1 needs a witness for the hypotheses of each statement, so that no statement is true only because its hypotheses are false. F2 evaluates each statement for small parameters and compares the result with a brute force computation that is written in another form. The kernel checks every computation here with `decide +kernel`. The checks F3 and F4 and the results of all checks are in `fidelity/S1_2.yaml`.

A check here is not a proof of the statement. It does not import any file of `TAOCP/Solutions`.
-/

namespace TAOCP.Fidelity.S1_2_1

open TAOCP.S1_2_1

/-! ### Exercise 2 -/

/-- F1: the value `a = 1` meets the hypotheses. -/
theorem ex2_f1 : (1 : ℝ) ∈ {a : ℝ | 0 < a ∧ ∀ n : ℕ, 1 ≤ n → a ^ (n - 1) = 1} :=
  show 0 < (1 : ℝ) ∧ ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ^ (n - 1) = 1 from ⟨one_pos, fun _ _ => one_pow _⟩

/-- F2: with `a = 2` the claim fails at `n = 2`, so the set is not all positive reals. On the rationals, `a = 1` passes and `a = 2`, `a = 1/2` fail for `n ≤ 8`. -/
theorem ex2_f2 : (∀ n ∈ Finset.Icc 1 8, (1 : ℚ) ^ (n - 1) = 1) ∧
    (∃ n ∈ Finset.Icc 1 8, (2 : ℚ) ^ (n - 1) ≠ 1) ∧
    (∃ n ∈ Finset.Icc 1 8, (1 / 2 : ℚ) ^ (n - 1) ≠ 1) := by
  decide +kernel

/-! ### Exercise 3 -/

/-- The brute force value of the sum, written as a fold over a list. -/
def ex3_brute (n : ℕ) : ℚ :=
  ((List.range n).drop 1).foldl (fun acc k => acc + 1 / ((k : ℚ) * (k + 1))) 0

/-- F1: the hypothesis `1 ≤ n` holds for `n = 1`. -/
theorem ex3_f1 : ∃ n : ℕ, 1 ≤ n := ⟨1, le_rfl⟩

/-- F2: the statement and the brute force agree with the answer for `1 ≤ n ≤ 8`. -/
theorem ex3_f2 : ∀ n ∈ Finset.Icc (1 : ℕ) 8,
    ∑ k ∈ Finset.Ico (1 : ℕ) n, (1 : ℚ) / ((k : ℚ) * (k + 1)) = Ex3.answer n ∧
      ex3_brute n = Ex3.answer n := by
  decide +kernel

/-! ### Exercise 5 -/

/-- F7: the exercise's definition of a prime is `Nat.Prime`. -/
theorem ex5_isPrime_iff (p : ℕ) : Ex5.IsPrime p ↔ p.Prime := by
  unfold Ex5.IsPrime
  rw [Nat.prime_def]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun d hd => h d (Nat.pos_of_dvd_of_pos hd (by omega)) hd⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun d _ hd => h d hd⟩

/-! ### Exercise 6 -/

instance : DecidablePred Eq6 := fun _ => instDecidableAnd

/-- F1: the store before E4 in the run for `m = 1769` and `n = 551` meets the hypotheses. The steps E1, E2 and E3 come first, so the label is E4 after three steps. -/
theorem ex6_f1 : (step^[3] (start 1769 551)).1 = .E4 ∧ Eq6 (step^[3] (start 1769 551)).2 ∧
    ((step^[3] (start 1769 551)).2.c : ℤ) =
      (step^[3] (start 1769 551)).2.q * (step^[3] (start 1769 551)).2.d +
        (step^[3] (start 1769 551)).2.r := by
  decide +kernel

/-- F2: for `1 ≤ m, n ≤ 6`, Eqs. (6) hold at every state after E1 in the first 40 steps. -/
theorem ex6_f2 : ∀ m ∈ Finset.Icc 1 6, ∀ n ∈ Finset.Icc 1 6, ∀ k ∈ Finset.Icc 1 40,
    Eq6 (step^[k] (start m n)).2 := by
  decide +kernel

/-! ### Exercise 7 -/

/-- The brute force value: the sum `n² - (n-1)² + ...`, computed by a recursion that adds the next square and negates. -/
def ex7_brute : ℕ → ℚ
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℚ) ^ 2 - ex7_brute n

/-- F2: the statement and the brute force agree with the answer for `n ≤ 8`. -/
theorem ex7_f2 : ∀ n ∈ Finset.range 9,
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n + k) * (k : ℚ) ^ 2 = Ex7.answer n ∧
      ex7_brute n = Ex7.answer n := by
  decide +kernel

/-! ### Exercise 8 -/

/-- F2 for (a): the `n` odd numbers from `n² - n + 1` sum to `n³` for `1 ≤ n ≤ 8`, checked on the list of the odd numbers. -/
theorem ex8a_f2 : ∀ n ∈ Finset.Icc 1 8,
    ∑ k ∈ Finset.range n, ((n : ℤ) ^ 2 - n + 1 + 2 * k) = (n : ℤ) ^ 3 ∧
      ((List.range (n ^ 3 + 1)).filter (fun j => n ^ 2 - n + 1 ≤ j ∧ j ≤ n ^ 2 + n - 1 ∧
        j % 2 = 1)).sum = n ^ 3 := by
  decide +kernel

/-- F2 for (b): the identity holds for `n ≤ 8`. -/
theorem ex8b_f2 : ∀ n ∈ Finset.range 9,
    ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (∑ k ∈ Finset.Icc 1 n, k) ^ 2 := by
  decide +kernel

/-! ### Exercise 9 -/

/-- F1: `a = 1/2` meets the hypotheses. -/
theorem ex9_f1 : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num

/-- F2: on the rationals the inequality holds for `a = 1/4, 1/2, 3/4` and `n ≤ 8`. -/
theorem ex9_f2 : ∀ a ∈ ({1 / 4, 1 / 2, 3 / 4} : Finset ℚ), ∀ n ∈ Finset.range 9,
    1 - n * a ≤ (1 - a) ^ n := by
  decide +kernel

/-! ### Exercise 10 -/

/-- F2: the inequality holds for `10 ≤ n ≤ 40`, and it fails for `n = 9`, so the bound 10 is needed. -/
theorem ex10_f2 : (∀ n ∈ Finset.Icc 10 40, n ^ 3 < 2 ^ n) ∧ ¬(9 ^ 3 < 2 ^ 9) := by
  decide +kernel

/-! ### Exercise 11 -/

/-- The brute force value of the sum, as a fold over a list. -/
def ex11_brute (n : ℕ) : ℚ :=
  (List.range (n + 1)).foldl
    (fun acc k => acc + (-1 : ℚ) ^ k * ((2 * k + 1 : ℕ) : ℚ) ^ 3 / (((2 * k + 1 : ℕ) : ℚ) ^ 4 + 4)) 0

/-- F2: the statement and the brute force agree with the answer for `n ≤ 8`. -/
theorem ex11_f2 : ∀ n ∈ Finset.range 9,
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (2 * k + 1) ^ 3 / ((2 * k + 1) ^ 4 + 4) =
      Ex11.answer n ∧ ex11_brute n = Ex11.answer n := by
  decide +kernel

/-! ### Exercise 13 -/

/-- F1: `m = n = 1` meets the hypotheses. -/
theorem ex13_f1 : ∃ m n : ℕ, 0 < m ∧ 0 < n := ⟨1, 1, one_pos, one_pos⟩

/-- F2: for `1 ≤ m, n ≤ 8`, the clock stays at most `3n` in the first 40 steps, and the computation is at `done` after `3n` steps. -/
theorem ex13_f2 : ∀ m ∈ Finset.Icc 1 8, ∀ n ∈ Finset.Icc 1 8,
    (∀ k ∈ Finset.range 41, (Ex13.stepT^[k] (start m n, 0)).2 ≤ 3 * n) ∧
      (Ex13.stepT^[3 * n] (start m n, 0)).1.1 = .done := by
  decide +kernel

/-- F2: the bound `3n` is reached, for example at `m = 1` and `n = 1`, so a smaller bound of the form `cn` with `c < 3` is false. -/
theorem ex13_sharp : (Ex13.stepT^[3] (start 1 1, 0)).2 = 3 := by
  decide +kernel

/-! ### Exercise 15 -/

/-- F1: the natural numbers with `<` meet the hypothesis `IsWellOrdering` of parts (d) to (g). -/
theorem ex15_f1 : Ex15.IsWellOrdering (fun x y : ℕ => x < y) := by
  classical
  unfold Ex15.IsWellOrdering Ex15.Transitive' Ex15.Trichotomous' Ex15.HasLeast
  refine ⟨fun _ _ _ => lt_trans, fun x y => ?_, fun A ⟨a, ha⟩ => ?_⟩
  · rcases lt_trichotomy x y with h | h | h
    · exact Or.inl ⟨h, ne_of_lt h, lt_asymm h⟩
    · subst h
      exact Or.inr (Or.inl ⟨lt_irrefl x, rfl, lt_irrefl x⟩)
    · exact Or.inr (Or.inr ⟨lt_asymm h, ne_of_gt h, h⟩)
  · exact ⟨Nat.find ⟨a, ha⟩, Nat.find_spec ⟨a, ha⟩,
      fun y hy => (Nat.find_min' ⟨a, ha⟩ hy).lt_or_eq⟩

/-- F2 for (b): the answer puts `0, -1, 1, -2, 2, -3, 3` in this order. -/
theorem ex15b_f2 : Ex15.b.answer 0 (-1) ∧ Ex15.b.answer (-1) 1 ∧ Ex15.b.answer 1 (-2) ∧
    Ex15.b.answer (-2) 2 ∧ Ex15.b.answer 2 (-3) ∧ Ex15.b.answer (-3) 3 := by
  simp only [Ex15.b.answer]
  decide +kernel

end TAOCP.Fidelity.S1_2_1
