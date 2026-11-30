/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.V1.S1_1
import Cslib.Algorithms.Lean.TimeM

/-!
# Pilot: Algorithm 1.1E with and without CSLib

The version without CSLib is `TAOCP.S1_1.E` in the main tree. It is a `CompMethod` made by the command `knuth_algorithm`, and its step count is a count of transitions. The main tree proves termination, correctness and the count of step E1.

The version with CSLib is `euclidT` below. It is a function into the monad `TimeM` of CSLib. The cost model is one tick for each run of step E1, so the time of a run is the count of step E1. CSLib does not check a tick against the program: the ticks are part of the definition, and a reader must check them against the book.

The last theorem joins the two versions: the time of `euclidT` is the count of step E1 in the main tree.
-/

namespace TAOCP.Pilot

open Cslib.Algorithms.Lean

/-- Algorithm 1.1E in the monad `TimeM`, with one tick for each run of step E1. -/
def euclidT (m n : ℕ) : TimeM ℕ ℕ :=
  if h : n = 0 then pure m
  else do
    TimeM.tick 1
    if m % n = 0 then pure n else euclidT n (m % n)
termination_by n
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- Correctness with CSLib: the value of `euclidT m n` is `gcd m n`. -/
theorem ret_euclidT (n : ℕ) : ∀ m : ℕ, (euclidT m n).ret = Nat.gcd m n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m
    rw [euclidT]
    by_cases h0 : n = 0
    · subst h0
      simp
    · rw [dite_eq_right h0]
      by_cases h1 : m % n = 0
      · simp [h1, Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h1)]
      · simp only [TimeM.ret_bind, h1, ↓reduceIte]
        rw [ih (m % n) (Nat.mod_lt m (Nat.pos_of_ne_zero h0)) n]
        exact TAOCP.S1_1.E.gcd_mod_eq m n

/-- The step count with CSLib: the time of `euclidT m n` is `euclidSteps m n`. -/
theorem time_euclidT (n : ℕ) : ∀ m : ℕ, 0 < n → (euclidT m n).time = S1_1.E.euclidSteps m n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hn
    rw [euclidT, dite_eq_right hn.ne']
    by_cases h1 : m % n = 0
    · simp [h1, S1_1.E.euclidSteps_of_mod_eq_zero hn h1]
    · have hlt := Nat.mod_lt m hn
      have hpos : 0 < m % n := Nat.pos_of_ne_zero h1
      simp only [TimeM.time_bind, TimeM.time_tick, h1, ↓reduceIte]
      rw [ih (m % n) hlt n hpos, S1_1.E.euclidSteps_of_mod_ne_zero hn h1, Nat.add_comm]

/-- The two versions agree: the time of `euclidT m n` is the number of times step E1 runs in the method `TAOCP.S1_1.E.method`. -/
theorem time_euclidT_eq_count (m n : ℕ) (hn : 0 < n)
    (h : S1_1.E.method.Terminates (S1_1.E.start m n)) :
    (euclidT m n).time = S1_1.E.count S1_1.E.Label.E1 (S1_1.E.start m n) h := by
  rw [time_euclidT n m hn, S1_1.E.count_E1 m n hn h]

example : (euclidT 544 119).ret = 17 := by
  rw [ret_euclidT]
  decide

example : (euclidT 544 119).time = 4 := by
  rw [time_euclidT 119 544 (by decide)]
  simp [S1_1.E.euclidSteps_of_mod_ne_zero, S1_1.E.euclidSteps_of_mod_eq_zero]

end TAOCP.Pilot
