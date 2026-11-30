/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.Algorithm.Syntax
import Cslib.Algorithms.Lean.TimeM

/-!
# Pilot: Program 1.3.2M with and without CSLib

Program 1.3.2M is the MIX form of Algorithm 1.2.10M, which finds the maximum `m = X[j]` of `X[1], ..., X[n]`. It scans `k = n - 1, ..., 1` and changes `m` and `j` when `X[k] > m`. Its running time in MIX units is a sum over the ten lines of the program. Each term is the time of the instruction on the line times the number of runs of the line. With `A` the number of changes of `m`, the sum is `5 n + 3 A + 5`.

Without CSLib, `M` below has one step for each line of the program, made by `knuth_algorithm`. The count of a step is the count of the line, and `time` adds the counts with the MIX time of each instruction. The file checks the counts and the time on one input with `decide`.

With CSLib, `programT` is a function into `TimeM`. Each line adds its MIX time with `TimeM.tick`. The file proves the time `5 n + 3 A + 5` and that the result is the maximum, for every input. As for every use of `TimeM`, the ticks are part of the definition, and a reader must check them against the program.
-/

namespace TAOCP.Pilot

/-! ## Without CSLib -/

/- Program 1.3.2M on the list `X`, with `X[k] = X.getD (k - 1) 0`. Each step is one line of the program, and `ge` is the comparison indicator of MIX. -/
knuth_algorithm M (X : List ℤ) (n : ℕ) : ℕ × ℤ requires 1 ≤ n ∧ n ≤ X.length where
  var j : ℕ := 0
  var k : ℕ := 0
  var m : ℤ := 0
  var ge : Bool := false
  L03 "Keep the return address." goto L04
  L04 "Set k to n." k := n
  L05 "Jump to the change of m." goto L08
  L06 "Compare m with X[k]." ge := decide (X.getD (k - 1) 0 ≤ m)
  L07 "Jump to line 10 if m is at least X[k]." if ge then goto L10
  L08 "Set j to k." j := k
  L09 "Set m to X[k]." m := X.getD (k - 1) 0
  L10 "Decrease k." k := k - 1
  L11 "Jump to line 06 if k is positive." if 0 < k then goto L06
  L12 "Return." halt (j, m)

namespace M

/-- The MIX time of the instruction on each line, in units `u`. -/
def mixTime : Label → ℕ
  | .L03 => 2
  | .L04 => 1
  | .L05 => 1
  | .L06 => 2
  | .L07 => 1
  | .L08 => 1
  | .L09 => 2
  | .L10 => 1
  | .L11 => 1
  | .L12 => 1
  | .done => 0

/-- The lines of the program. -/
def lines : List Label := [.L03, .L04, .L05, .L06, .L07, .L08, .L09, .L10, .L11, .L12]

/-- The MIX time of the first `k` steps from `x`. -/
def time (x : State) (k : ℕ) : ℕ := (lines.map fun l => mixTime l * ticks l x k).sum

/-- On `X = [3, 1, 4, 1, 5, 9, 2, 6]` with `n = 8` there is one change of `m`. The program stops after 38 steps with `j = 6` and `m = 9`. -/
example : (run (start [3, 1, 4, 1, 5, 9, 2, 6] 8) 38).1 = Label.done ∧
    (run (start [3, 1, 4, 1, 5, 9, 2, 6] 8) 38).2.result = (6, 9) := by
  decide

/-- The counts of the lines on the same input: `n - 1` for lines 06 and 07, `A + 1` for lines 08 and 09, and `n` for lines 10 and 11. -/
example : (lines.map fun l => ticks l (start [3, 1, 4, 1, 5, 9, 2, 6] 8) 38) =
    [1, 1, 1, 7, 7, 2, 2, 8, 8, 1] := by
  decide

/-- The time on the same input is `5 n + 3 A + 5 = 48`. -/
example : time (start [3, 1, 4, 1, 5, 9, 2, 6] 8) 38 = 48 := by decide

end M

/-! ## With CSLib -/

open Cslib.Algorithms.Lean

/-- The number of changes of `m` in the scan of `X[k], ..., X[1]` from the value `m`. -/
def changes (X : ℕ → ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, m => if X (k + 1) ≤ m then changes X k m else changes X k (X (k + 1)) + 1

/-- The loop of Program 1.3.2M from line 11 with the value `k`: lines 06 and 07 cost 3, lines 08 and 09 cost 3, lines 10 and 11 cost 2, and line 12 costs 1. -/
def loopT (X : ℕ → ℤ) : ℕ → ℕ → ℤ → TimeM ℕ (ℕ × ℤ)
  | 0, j, m => do
    TimeM.tick 1
    pure (j, m)
  | k + 1, j, m => do
    TimeM.tick 3
    if X (k + 1) ≤ m then
      TimeM.tick 2
      loopT X k j m
    else
      TimeM.tick 5
      loopT X k (k + 1) (X (k + 1))

/-- Program 1.3.2M in the monad `TimeM`: lines 03 to 05 cost 4, lines 08 and 09 cost 3 and lines 10 and 11 cost 2 before the loop. -/
def programT (X : ℕ → ℤ) (n : ℕ) : TimeM ℕ (ℕ × ℤ) := do
  TimeM.tick 4
  TimeM.tick 3
  TimeM.tick 2
  loopT X (n - 1) n (X n)

theorem time_loopT (X : ℕ → ℤ) :
    ∀ (k j : ℕ) (m : ℤ), (loopT X k j m).time = 5 * k + 3 * changes X k m + 1
  | 0, j, m => by simp [loopT, changes]
  | k + 1, j, m => by
    by_cases h : X (k + 1) ≤ m
    · simp [loopT, changes, h, time_loopT X k j m]
      omega
    · simp [loopT, changes, h, time_loopT X k (k + 1) (X (k + 1))]
      omega

/-- The running time with CSLib: `5 n + 3 A + 5`. -/
theorem time_programT (X : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    (programT X n).time = 5 * n + 3 * changes X (n - 1) (X n) + 5 := by
  simp [programT, time_loopT]
  omega

theorem ret_loopT_of_le (X : ℕ → ℤ) (k j : ℕ) (m : ℤ) (h : X (k + 1) ≤ m) :
    (loopT X (k + 1) j m).ret = (loopT X k j m).ret := by
  simp [loopT, h]

theorem ret_loopT_of_lt (X : ℕ → ℤ) (k j : ℕ) (m : ℤ) (h : ¬ X (k + 1) ≤ m) :
    (loopT X (k + 1) j m).ret = (loopT X k (k + 1) (X (k + 1))).ret := by
  simp [loopT, h]

/-- The loop returns a value `m'` at least `m` and at least each `X[i]` with `1 ≤ i ≤ k`. Either it returns `(j, m)`, or `m' = X[j']` for an index `j'` with `1 ≤ j' ≤ k`. -/
theorem ret_loopT (X : ℕ → ℤ) : ∀ (k j : ℕ) (m : ℤ),
    m ≤ (loopT X k j m).ret.2 ∧
    (∀ i, 1 ≤ i → i ≤ k → X i ≤ (loopT X k j m).ret.2) ∧
    ((loopT X k j m).ret = (j, m) ∨
      (1 ≤ (loopT X k j m).ret.1 ∧ (loopT X k j m).ret.1 ≤ k ∧
        X (loopT X k j m).ret.1 = (loopT X k j m).ret.2))
  | 0, j, m => by
    refine ⟨by simp [loopT], fun i h1 h2 => by omega, Or.inl (by simp [loopT])⟩
  | k + 1, j, m => by
    by_cases h : X (k + 1) ≤ m
    · obtain ⟨h1, h2, h3⟩ := ret_loopT X k j m
      rw [ret_loopT_of_le X k j m h]
      refine ⟨h1, fun i hi hik => ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le hik with hlt | rfl
        · exact h2 i hi (by omega)
        · exact le_trans h h1
      · rcases h3 with h3 | ⟨a, b, c⟩
        · exact Or.inl h3
        · exact Or.inr ⟨a, by omega, c⟩
    · obtain ⟨h1, h2, h3⟩ := ret_loopT X k (k + 1) (X (k + 1))
      rw [ret_loopT_of_lt X k j m h]
      refine ⟨le_trans (le_of_lt (not_le.mp h)) h1, fun i hi hik => ?_, Or.inr ?_⟩
      · rcases Nat.lt_or_eq_of_le hik with hlt | rfl
        · exact h2 i hi (by omega)
        · exact h1
      · rcases h3 with h3 | ⟨a, b, c⟩
        · simp [h3]
        · exact ⟨a, by omega, c⟩

/-- Correctness with CSLib: for `n ≥ 1` the program returns `(j, m)` with `1 ≤ j ≤ n`, `m = X[j]`, and `X[i] ≤ m` for each `i` with `1 ≤ i ≤ n`. -/
theorem programT_correct (X : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ (programT X n).ret.1 ∧ (programT X n).ret.1 ≤ n ∧
      X (programT X n).ret.1 = (programT X n).ret.2 ∧
      ∀ i, 1 ≤ i → i ≤ n → X i ≤ (programT X n).ret.2 := by
  have e : (programT X n).ret = (loopT X (n - 1) n (X n)).ret := by simp [programT]
  rw [e]
  obtain ⟨h1, h2, h3⟩ := ret_loopT X (n - 1) n (X n)
  refine ⟨?_, ?_, ?_, fun i hi hin => ?_⟩
  · rcases h3 with h3 | ⟨a, _, _⟩
    · simpa [h3] using hn
    · exact a
  · rcases h3 with h3 | ⟨_, b, _⟩
    · simp [h3]
    · omega
  · rcases h3 with h3 | ⟨_, _, c⟩
    · simp [h3]
    · exact c
  · rcases Nat.lt_or_eq_of_le hin with hlt | rfl
    · exact h2 i hi (by omega)
    · exact h1

/-- The same input as for `M`: one change of `m`, the result `(6, 9)` and the time 48. -/
example : (programT (fun i => [3, 1, 4, 1, 5, 9, 2, 6].getD (i - 1) 0) 8).ret = (6, 9) := by
  decide

example : (programT (fun i => [3, 1, 4, 1, 5, 9, 2, 6].getD (i - 1) 0) 8).time = 48 := by
  decide

end TAOCP.Pilot
