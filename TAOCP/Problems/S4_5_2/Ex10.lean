/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-10 [HM24]

Let `q_n` be the number of ordered pairs `(u, v)` with `1 ≤ u, v ≤ n` and `u` prime to `v`. The statement has parts (b) to (d) of the exercise and its aim.

* (b) `q_n = ∑ μ(k) ⌊n / k⌋ ^ 2`, the sum over `1 ≤ k ≤ n`, with the Möbius function `μ`.
* (c) `q_n / n ^ 2` tends to `∑ μ(k) / k ^ 2`, the sum over all `k ≥ 1`.
* (d) `(∑ μ(k) / k ^ 2) (∑ 1 / m ^ 2) = 1`.
* Aim: `q_n / n ^ 2` tends to `6 / π ^ 2`.

Part (a), the inclusion and exclusion over sets of primes, is not stated: it is the same count as (b). The sums over `k` are indexed from `0` with `k + 1`.

Kind: K1.
-/

open Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TAOCP.S4_5_2.Ex10

/-- The number of ordered pairs of integers in `[1, n]` that are relatively prime. -/
def q (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)).card

/-- Part (b). -/
def statementB : Prop :=
  ∀ n : ℕ, (q n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (μ k : ℤ) * ((n / k : ℕ) : ℤ) ^ 2

/-- Part (c). -/
def statementC : Prop :=
  Tendsto (fun n : ℕ => (q n : ℝ) / (n : ℝ) ^ 2) atTop
    (𝓝 (∑' k : ℕ, (μ (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2))

/-- Part (d). -/
def statementD : Prop :=
  (∑' k : ℕ, (μ (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2) = 1

/-- The aim of the exercise. -/
def statementAim : Prop :=
  Tendsto (fun n : ℕ => (q n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (6 / Real.pi ^ 2))

def statement : Prop := statementB ∧ statementC ∧ statementD ∧ statementAim

end TAOCP.S4_5_2.Ex10
