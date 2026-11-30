/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import TAOCP.Algorithm.CompMethod
import TAOCP.MIX.Logic.Hoare

/-!
# The MIX program logic: simulation of an algorithm

A MIX program is often written from an algorithm in step format. This file links the two.

Each state `q` of the computational method `M` has a place `pcOf q` in the code and a relation `R q` with the machine states. Each step of `M` has a time `τ q` in units of `u`, zero at the outputs. A block of code starts at `pcOf q` and does `d q ≥ 1` steps of `M`: from a machine state in relation with `q` it reaches one in relation with `M.run q (d q)`, and its time is the sum of `τ` over these steps. Then the whole program goes from `q` to the output of `M`, and its time is the sum of `τ` over all the steps of the computation (`simulation`).

When `τ` depends only on the step label, the sum is a sum over the labels of the time of a label times the number of times that the step runs (`CompMethod.cost_eq_sum_visits`). These are the step counts of the algorithm model.
-/

namespace TAOCP

open Finset

namespace CompMethod

variable (M : CompMethod)

/-- The cost of the first `k` steps of the computation from `q`, when step `q` costs `τ q`. -/
def cost (τ : M.Q → ℕ) (q : M.Q) (k : ℕ) : ℕ := ∑ i ∈ range k, τ (M.run q i)

variable {M}

theorem cost_zero (τ : M.Q → ℕ) (q : M.Q) : M.cost τ q 0 = 0 := rfl

theorem cost_add (τ : M.Q → ℕ) (q : M.Q) (j k : ℕ) :
    M.cost τ q (j + k) = M.cost τ q j + M.cost τ (M.run q j) k := by
  unfold cost
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [run_add]

/-- From an output the cost is zero, when outputs cost nothing. -/
theorem cost_of_mem_Ω {τ : M.Q → ℕ} (hτ : ∀ q ∈ M.Ω, τ q = 0) {q : M.Q} (hq : q ∈ M.Ω)
    (k : ℕ) : M.cost τ q k = 0 :=
  sum_eq_zero fun i _ => by rw [run_of_mem_Ω M hq]; exact hτ q hq

/-- The cost of the indicator of `L` counts the visits to `L`. -/
theorem cost_indicator (L : Set M.Q) [DecidablePred (· ∈ L)] (q : M.Q) (k : ℕ) :
    M.cost (fun p => if p ∈ L then 1 else 0) q k = M.visits L q k := by
  rw [← card_filter_range_eq_visits, card_filter]
  rfl

/-- The frequency form of the cost. When the cost of a state is a sum over the labels `l` in `S` of `w l` times the indicator of `L l`, the cost of a run is the sum of `w l` times the number of visits to `L l`. -/
theorem cost_eq_sum_visits {ι : Type*} (S : Finset ι) (w : ι → ℕ) (L : ι → Set M.Q)
    [∀ l, DecidablePred (· ∈ L l)] {τ : M.Q → ℕ}
    (hτ : ∀ q, τ q = ∑ l ∈ S, w l * if q ∈ L l then 1 else 0) (q : M.Q) (k : ℕ) :
    M.cost τ q k = ∑ l ∈ S, w l * M.visits (L l) q k := by
  unfold cost
  simp_rw [hτ]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sum, ← cost_indicator]
  rfl

/-- The cost up to the output, as a sum over the labels of the step counts. -/
theorem cost_steps_eq_sum_count [DecidablePred (· ∈ M.Ω)] {ι : Type*} (S : Finset ι)
    (w : ι → ℕ) (L : ι → Set M.Q) [∀ l, DecidablePred (· ∈ L l)] {τ : M.Q → ℕ}
    (hτ : ∀ q, τ q = ∑ l ∈ S, w l * if q ∈ L l then 1 else 0) (q : M.Q) (h : M.Terminates q) :
    M.cost τ q (M.steps q h) = ∑ l ∈ S, w l * M.count (L l) q h := by
  rw [cost_eq_sum_visits S w L hτ]
  refine sum_congr rfl fun l _ => ?_
  rw [count_eq_visits]

end CompMethod

namespace MIX

variable {b : ℕ} [NeZero b] {M : CompMethod} {c : Code} {W : Set ℕ}
  {R : M.Q → State b → Prop} {pcOf : M.Q → ℕ} {τ : M.Q → ℕ}

/-- The simulation lemma for a run of fixed length. If each block of code does `d q ≥ 1` steps of `M` with the time of these steps, then from `q` the code reaches the state of `M` after `N` steps, with the time of these `N` steps, as soon as that state is an output. -/
theorem simulation_run (d : M.Q → ℕ) (hd : ∀ q ∉ M.Ω, 1 ≤ d q) (hτ : ∀ q ∈ M.Ω, τ q = 0)
    (block : ∀ q ∉ M.Ω, Triple c W (R q) (pcOf q) (M.cost τ q (d q)) (pcOf (M.run q (d q)))
      (R (M.run q (d q)))) :
    ∀ N q, M.run q N ∈ M.Ω →
      Triple c W (R q) (pcOf q) (M.cost τ q N) (pcOf (M.run q N)) (R (M.run q N)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro q hN
  by_cases hq : q ∈ M.Ω
  · rw [CompMethod.cost_of_mem_Ω hτ hq, CompMethod.run_of_mem_Ω M hq]
    exact Triple.refl c W (R q) (pcOf q)
  · by_cases hdN : d q ≤ N
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdN
      have h' : M.run (M.run q (d q)) r ∈ M.Ω := by rwa [← CompMethod.run_add]
      have hr := ih r (by have := hd q hq; omega) _ h'
      rw [CompMethod.cost_add, CompMethod.run_add]
      exact (block q hq).seq hr
    · have hle : N ≤ d q := by omega
      have e1 : M.run q (d q) = M.run q N := M.run_eq_of_le hN hle
      have e2 : M.cost τ q (d q) = M.cost τ q N := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
        rw [hr, CompMethod.cost_add, CompMethod.cost_of_mem_Ω hτ hN, Nat.add_zero]
      rw [← e1, ← e2]
      exact block q hq

/-- The simulation lemma. If each block of code does `d q ≥ 1` steps of `M` with the time of these steps, then the code goes from `q` to the output of `M`, and its time is the cost of the whole computation. -/
theorem simulation [DecidablePred (· ∈ M.Ω)] (d : M.Q → ℕ) (hd : ∀ q ∉ M.Ω, 1 ≤ d q)
    (hτ : ∀ q ∈ M.Ω, τ q = 0)
    (block : ∀ q ∉ M.Ω, Triple c W (R q) (pcOf q) (M.cost τ q (d q)) (pcOf (M.run q (d q)))
      (R (M.run q (d q))))
    (q : M.Q) (h : M.Terminates q) :
    Triple c W (R q) (pcOf q) (M.cost τ q (M.steps q h)) (pcOf (M.output q h))
      (R (M.output q h)) :=
  simulation_run d hd hτ block _ q (M.output_mem q h)

/-- The simulation lemma with one block for each step of `M`. -/
theorem simulation_one [DecidablePred (· ∈ M.Ω)] (hτ : ∀ q ∈ M.Ω, τ q = 0)
    (block : ∀ q ∉ M.Ω, Triple c W (R q) (pcOf q) (τ q) (pcOf (M.f q)) (R (M.f q)))
    (q : M.Q) (h : M.Terminates q) :
    Triple c W (R q) (pcOf q) (M.cost τ q (M.steps q h)) (pcOf (M.output q h))
      (R (M.output q h)) :=
  simulation (fun _ => 1) (fun _ _ => le_rfl) hτ (fun q hq => by
    have e : M.cost τ q 1 = τ q := by simp [CompMethod.cost, CompMethod.run_zero]
    rw [e]
    exact block q hq) q h

end MIX

end TAOCP
