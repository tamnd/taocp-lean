/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.Algorithm.CompMethod
import Mathlib.Data.Nat.GCD.Basic

/-!
# Section 1.1: Algorithm E

Algorithm 1.1E is Euclid's algorithm. Its input is two positive integers `m` and `n`. Its output is their greatest common divisor. The book gives it in three steps:

* E1: set `r` to the remainder of `m` divided by `n`;
* E2: if `r = 0`, stop with the answer `n`;
* E3: set `m ← n` and `n ← r`, and go back to E1.

This file writes the algorithm as a `CompMethod` in step format. A state is a step label and a store with the variables `m`, `n` and `r`. The label `done` marks the output states. The step counts of the book are `CompMethod.count` on the states at one label.

The file states the termination and the correctness of the algorithm as the propositions `terminates` and `correct`. The proofs are later work.
-/

namespace TAOCP.S1_1

/-- The step labels of Algorithm 1.1E, and `done` for the output states. -/
inductive LabelE
  | E1
  | E2
  | E3
  | done
  deriving DecidableEq, Repr

/-- The variables of Algorithm 1.1E. -/
structure StoreE where
  m : ℕ
  n : ℕ
  r : ℕ
  deriving DecidableEq, Repr

/-- One step of Algorithm 1.1E. -/
def stepE : LabelE × StoreE → LabelE × StoreE
  | (.E1, s) => (.E2, { s with r := s.m % s.n })
  | (.E2, s) => if s.r = 0 then (.done, s) else (.E3, s)
  | (.E3, s) => (.E1, { s with m := s.n, n := s.r })
  | (.done, s) => (.done, s)

/-- Algorithm 1.1E as a computational method. The inputs are the states at E1 with `m > 0` and `n > 0`. -/
def algorithmE : CompMethod where
  Q := LabelE × StoreE
  I := {q | q.1 = .E1 ∧ 0 < q.2.m ∧ 0 < q.2.n}
  Ω := {q | q.1 = .done}
  f := stepE
  fixes := by
    rintro ⟨l, s⟩ (h : l = .done)
    subst h
    rfl

/-- The input state for `m` and `n`. -/
def startE (m n : ℕ) : LabelE × StoreE := (.E1, ⟨m, n, 0⟩)

theorem algorithmE_f : algorithmE.f = stepE := rfl

/-- The book's example: from `m = 119` and `n = 544` the algorithm stops with `n = 17`. -/
example : stepE^[16] (startE 119 544) = (.done, ⟨51, 17, 0⟩) := by decide

/-- Termination: Algorithm 1.1E is an algorithm. -/
def terminates : Prop := algorithmE.IsAlgorithm

/-- Correctness: when the computation from `startE m n` reaches `done`, the variable `n` holds `gcd m n`. -/
def correct : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ k : ℕ,
    (stepE^[k] (startE m n)).1 = .done → (stepE^[k] (startE m n)).2.n = Nat.gcd m n

end TAOCP.S1_1
