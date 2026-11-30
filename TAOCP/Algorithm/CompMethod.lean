/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Computational methods

Section 1.1 defines a computational method as a quadruple `(Q, I, Ω, f)`: a set of states `Q`, a set of inputs `I ⊆ Q`, a set of outputs `Ω ⊆ Q`, and a function `f : Q → Q` that leaves each element of `Ω` fixed. The computation from an input `x` is the sequence `x, f x, f (f x), ...`. It terminates when it reaches `Ω`. An algorithm is a computational method that terminates for every input.

This file is the base of the algorithm model of spec 06.2. The structure `CompMethod` and the predicate `CompMethod.IsAlgorithm` are the book's definitions. The other definitions give the runs, the number of steps, the output and the number of times a set of states is visited. The last one is the frequency count of the book, for example the number of times a step label runs.
-/

namespace TAOCP

/-- A computational method in the sense of TAOCP 1.1. -/
structure CompMethod where
  Q : Type
  I : Set Q
  Ω : Set Q
  f : Q → Q
  fixes : ∀ q ∈ Ω, f q = q

namespace CompMethod

variable (M : CompMethod)

/-- An algorithm: every computation sequence from an input reaches an output. -/
def IsAlgorithm (M : CompMethod) : Prop :=
  ∀ x ∈ M.I, ∃ k, M.f^[k] x ∈ M.Ω

/-- The state after `k` steps of the computation from `x`. -/
def run (x : M.Q) (k : ℕ) : M.Q := M.f^[k] x

/-- The computation from `x` reaches the state `y`. -/
def Reaches (x y : M.Q) : Prop := ∃ k, M.run x k = y

/-- The computation from `x` reaches an output state. -/
def Terminates (x : M.Q) : Prop := ∃ k, M.run x k ∈ M.Ω

theorem isAlgorithm_iff : M.IsAlgorithm ↔ ∀ x ∈ M.I, M.Terminates x := Iff.rfl

@[simp]
theorem run_zero (x : M.Q) : M.run x 0 = x := rfl

theorem run_succ (x : M.Q) (k : ℕ) : M.run x (k + 1) = M.run (M.f x) k := rfl

theorem run_add (x : M.Q) (j k : ℕ) : M.run x (j + k) = M.run (M.run x j) k := by
  simp only [run]
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- An output state does not change. -/
theorem run_of_mem_Ω {q : M.Q} (hq : q ∈ M.Ω) (k : ℕ) : M.run q k = q :=
  Function.iterate_fixed (M.fixes q hq) k

/-- After the computation reaches an output, it stays at that output. -/
theorem run_eq_of_le {x : M.Q} {j k : ℕ} (hj : M.run x j ∈ M.Ω) (hjk : j ≤ k) :
    M.run x k = M.run x j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [run_add, run_of_mem_Ω M hj]

/-- The number of the first `k` states of the computation from `x` that are in `L`. -/
def visits (L : Set M.Q) [DecidablePred (· ∈ L)] (x : M.Q) : ℕ → ℕ
  | 0 => 0
  | k + 1 => visits L x k + if M.run x k ∈ L then 1 else 0

theorem visits_add (L : Set M.Q) [DecidablePred (· ∈ L)] (x : M.Q) (j k : ℕ) :
    M.visits L x (j + k) = M.visits L x j + M.visits L (M.run x j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [visits]
    rw [ih, run_add, Nat.add_assoc]

theorem card_filter_range_eq_visits (L : Set M.Q) [DecidablePred (· ∈ L)] (x : M.Q) (k : ℕ) :
    ((Finset.range k).filter (fun i => M.run x i ∈ L)).card = M.visits L x k := by
  induction k with
  | zero => simp [visits]
  | succ k ih =>
    rw [Finset.card_filter, Finset.sum_range_succ, ← Finset.card_filter, ih, visits]

section Counts

variable [DecidablePred (· ∈ M.Ω)]

/-- The number of steps before the computation from `x` reaches an output. This is the least `k` with `M.run x k ∈ M.Ω`. -/
def steps (x : M.Q) (h : M.Terminates x) : ℕ := Nat.find h

/-- The output of the computation from `x`. -/
def output (x : M.Q) (h : M.Terminates x) : M.Q := M.run x (M.steps x h)

theorem output_mem (x : M.Q) (h : M.Terminates x) : M.output x h ∈ M.Ω :=
  Nat.find_spec h

theorem output_eq_run {x : M.Q} (h : M.Terminates x) {k : ℕ} (hk : M.run x k ∈ M.Ω) :
    M.output x h = M.run x k :=
  (M.run_eq_of_le (M.output_mem x h) (Nat.find_min' h hk)).symm

/-- The number of the steps before the output at which the state is in `L`. With `L` the set of states at one step label, this is the number of times that step runs. -/
def count (L : Set M.Q) [DecidablePred (· ∈ L)] (x : M.Q) (h : M.Terminates x) : ℕ :=
  ((Finset.range (M.steps x h)).filter (fun i => M.run x i ∈ L)).card

theorem count_eq_visits (L : Set M.Q) [DecidablePred (· ∈ L)] (x : M.Q) (h : M.Terminates x) :
    M.count L x h = M.visits L x (M.steps x h) :=
  M.card_filter_range_eq_visits L x _

/-- The number of steps is `k` when the state at `k` is an output and no earlier state is. -/
theorem steps_eq {x : M.Q} (h : M.Terminates x) {k : ℕ} (hk : M.run x k ∈ M.Ω)
    (hmin : ∀ j < k, M.run x j ∉ M.Ω) : M.steps x h = k := by
  unfold steps
  apply le_antisymm (Nat.find_min' h hk)
  by_contra hlt
  exact hmin _ (Nat.lt_of_not_le hlt) (Nat.find_spec h)

theorem count_le_steps (L : Set M.Q) [DecidablePred (· ∈ L)] (x : M.Q) (h : M.Terminates x) :
    M.count L x h ≤ M.steps x h := by
  unfold count
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

end Counts

end CompMethod

end TAOCP
