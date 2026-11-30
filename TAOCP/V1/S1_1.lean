/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.Algorithm.Syntax
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Section 1.1: Algorithm E

Algorithm 1.1E is Euclid's algorithm. Its input is two positive integers `m` and `n`. Its output is their greatest common divisor. The book gives it in three steps:

* E1: set `r` to the remainder of `m` divided by `n`;
* E2: if `r = 0`, stop with the answer `n`;
* E3: set `m ← n` and `n ← r`, and go back to E1.

This file writes the algorithm with the command `knuth_algorithm`. One step of the book is one transition of `E.method`. The file proves that the method is an algorithm, that its output is `Nat.gcd m n`, and that the computation from `m` and `n` takes `3 T - 1` steps, where `T = euclidSteps m n` is the number of times step E1 runs.
-/

namespace TAOCP.S1_1

knuth_algorithm E (m n : ℕ) : ℕ requires 0 < m ∧ 0 < n where
  var r : ℕ := 0
  E1 "Divide." r := m % n
  E2 "Test the remainder." if r = 0 then halt n
  E3 "Shift." m := n; n := r; goto E1

namespace E

/-- The book's example: from `m = 119` and `n = 544` the algorithm stops with `n = 17`. -/
example : run (start 119 544) 16 = (Label.done, ⟨51, 17, 0, 17⟩) := by decide

/-- The number of times step E1 runs from the values `m` and `n`. -/
def euclidSteps (m n : ℕ) : ℕ :=
  if h : n = 0 then 0 else if m % n = 0 then 1 else euclidSteps n (m % n) + 1
termination_by n
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem euclidSteps_of_mod_eq_zero {m n : ℕ} (hn : 0 < n) (h : m % n = 0) :
    euclidSteps m n = 1 := by
  rw [euclidSteps, dite_eq_right hn.ne', ite_eq_left h]

theorem euclidSteps_of_mod_ne_zero {m n : ℕ} (hn : 0 < n) (h : m % n ≠ 0) :
    euclidSteps m n = euclidSteps n (m % n) + 1 := by
  rw [euclidSteps, dite_eq_right hn.ne', ite_eq_right h]

theorem euclidSteps_pos {m n : ℕ} (hn : 0 < n) : 0 < euclidSteps m n := by
  by_cases h : m % n = 0
  · rw [euclidSteps_of_mod_eq_zero hn h]
    exact Nat.one_pos
  · rw [euclidSteps_of_mod_ne_zero hn h]
    exact Nat.succ_pos _

/-- Step E1 runs at most `n` times. -/
theorem euclidSteps_le (n : ℕ) : ∀ m : ℕ, euclidSteps m n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · unfold euclidSteps
      simp
    by_cases h : m % n = 0
    · rw [euclidSteps_of_mod_eq_zero hn h]
      exact hn
    · rw [euclidSteps_of_mod_ne_zero hn h]
      have := ih (m % n) (Nat.mod_lt m hn) n
      have := Nat.mod_lt m hn
      omega

theorem step_E1 (m n r res : ℕ) :
    step (Label.E1, ⟨m, n, r, res⟩) = (Label.E2, ⟨m, n, m % n, res⟩) := rfl

theorem step_E2_zero (m n res : ℕ) :
    step (Label.E2, ⟨m, n, 0, res⟩) = (Label.done, ⟨m, n, 0, n⟩) := rfl

theorem step_E2_ne_zero (m n r res : ℕ) (hr : r ≠ 0) :
    step (Label.E2, ⟨m, n, r, res⟩) = (Label.E3, ⟨m, n, r, res⟩) := by
  simp [step, hr]

theorem step_E3 (m n r res : ℕ) :
    step (Label.E3, ⟨m, n, r, res⟩) = (Label.E1, ⟨n, r, r, res⟩) := rfl

theorem gcd_mod_eq (m n : ℕ) : Nat.gcd n (m % n) = Nat.gcd m n := by
  rw [Nat.gcd_comm n, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The computation from step E1 with the values `m` and `n > 0`. After `3 T - 1` steps it is at `done` with the output `gcd m n`, it is not at `done` before, and step E1 runs `T` times, where `T = euclidSteps m n`. The proof is by induction on `n`, and each turn of the loop E1, E2, E3 is one case of the induction. -/
theorem run_from_E1 (n : ℕ) : ∀ m r res : ℕ, 0 < n →
    (method.run (Label.E1, ⟨m, n, r, res⟩) (3 * euclidSteps m n - 1)).1 = Label.done ∧
    (method.run (Label.E1, ⟨m, n, r, res⟩) (3 * euclidSteps m n - 1)).2.result = Nat.gcd m n ∧
    (∀ j < 3 * euclidSteps m n - 1, (method.run (Label.E1, ⟨m, n, r, res⟩) j).1 ≠ Label.done) ∧
    method.visits (atLabel Label.E1) (Label.E1, ⟨m, n, r, res⟩) (3 * euclidSteps m n - 1) =
      euclidSteps m n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m r res hn
    have hx1 : method.run (Label.E1, ⟨m, n, r, res⟩) 1 = (Label.E2, ⟨m, n, m % n, res⟩) := rfl
    by_cases h : m % n = 0
    · have hx2 : method.run (Label.E1, ⟨m, n, r, res⟩) 2 = (Label.done, ⟨m, n, 0, n⟩) := by
        show step (step (Label.E1, ⟨m, n, r, res⟩)) = _
        rw [step_E1, h, step_E2_zero]
      rw [euclidSteps_of_mod_eq_zero hn h, show 3 * 1 - 1 = 2 from rfl, hx2]
      refine ⟨rfl, (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)).symm, ?_, ?_⟩
      · intro j hj
        interval_cases j
        · simp [CompMethod.run]
        · rw [hx1]
          simp
      · simp [CompMethod.visits, hx1, atLabel]
    · have hx2 : method.run (Label.E1, ⟨m, n, r, res⟩) 2 = (Label.E3, ⟨m, n, m % n, res⟩) := by
        show step (step (Label.E1, ⟨m, n, r, res⟩)) = _
        rw [step_E1, step_E2_ne_zero _ _ _ _ h]
      have hx3 : method.run (Label.E1, ⟨m, n, r, res⟩) 3 =
          (Label.E1, ⟨n, m % n, m % n, res⟩) := by
        show step (step (step (Label.E1, ⟨m, n, r, res⟩))) = _
        rw [step_E1, step_E2_ne_zero _ _ _ _ h, step_E3]
      have hpos : 0 < m % n := Nat.pos_of_ne_zero h
      obtain ⟨i1, i2, i3, i4⟩ := ih (m % n) (Nat.mod_lt m hn) n (m % n) res hpos
      have hT := euclidSteps_pos (m := n) hpos
      have hsplit : 3 * euclidSteps m n - 1 = 3 + (3 * euclidSteps n (m % n) - 1) := by
        rw [euclidSteps_of_mod_ne_zero hn h]
        omega
      rw [hsplit, CompMethod.run_add, hx3, CompMethod.visits_add, hx3,
        euclidSteps_of_mod_ne_zero hn h, ← gcd_mod_eq m n]
      refine ⟨i1, i2, ?_, ?_⟩
      · intro j hj
        by_cases hj3 : j < 3
        · interval_cases j
          · simp [CompMethod.run]
          · rw [hx1]
            simp
          · rw [hx2]
            simp
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj3)
          rw [CompMethod.run_add, hx3]
          exact i3 k (by omega)
      · have h3 : method.visits (atLabel Label.E1) (Label.E1, ⟨m, n, r, res⟩) 3 = 1 := by
          simp [CompMethod.visits, hx1, hx2, atLabel]
        rw [h3, i4]
        omega

theorem terminates_start (m n : ℕ) (hn : 0 < n) : method.Terminates (start m n) :=
  ⟨_, (run_from_E1 n m 0 default hn).1⟩

/-- Termination: Algorithm 1.1E is an algorithm. -/
theorem terminates : method.IsAlgorithm := by
  rintro x ⟨m, n, ⟨_, hn⟩, rfl⟩
  exact terminates_start m n hn

/-- The number of steps from `m` and `n` is `3 T - 1`, with `T = euclidSteps m n`. -/
theorem steps_start (m n : ℕ) (hn : 0 < n) (h : method.Terminates (start m n)) :
    method.steps (start m n) h = 3 * euclidSteps m n - 1 :=
  method.steps_eq h (run_from_E1 n m 0 default hn).1 (run_from_E1 n m 0 default hn).2.2.1

/-- Correctness: the output from `m` and `n` is `gcd m n`. -/
theorem correct (m n : ℕ) (hn : 0 < n) (h : method.Terminates (start m n)) :
    output (start m n) h = Nat.gcd m n := by
  unfold output CompMethod.output
  rw [steps_start m n hn h]
  exact (run_from_E1 n m 0 default hn).2.1

/-- The step count of E1: step E1 runs `euclidSteps m n` times, and this is at most `n`. -/
theorem count_E1 (m n : ℕ) (hn : 0 < n) (h : method.Terminates (start m n)) :
    count Label.E1 (start m n) h = euclidSteps m n := by
  unfold count
  rw [CompMethod.count_eq_visits, steps_start m n hn h]
  exact (run_from_E1 n m 0 default hn).2.2.2

end E

end TAOCP.S1_1
