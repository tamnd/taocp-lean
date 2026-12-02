/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-11 [M22]

For random integers `u` and `v`, what is the probability that `gcd(u, v) ≤ 3`, and what is the average value of `gcd(u, v)`? A random pair is a pair uniform on `[1, n] ^ 2`, with `n` going to infinity. The statement says that the fraction of pairs with `gcd(u, v) ≤ 3` tends to `(6 / π ^ 2) (1 + 1 / 4 + 1 / 9) = 49 / (6 π ^ 2)`, and that the average of `gcd(u, v)` is not bounded, since it tends to infinity.

Kind: K3.
-/

open Filter Topology

namespace TAOCP.S4_5_2.Ex11

/-- The pairs of `[1, n] ^ 2`. -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n

def statementProb : Prop :=
  Tendsto (fun n : ℕ => (((pairs n).filter (fun p : ℕ × ℕ => Nat.gcd p.1 p.2 ≤ 3)).card : ℝ) /
      (n : ℝ) ^ 2) atTop (𝓝 (49 / (6 * Real.pi ^ 2)))

def statementMean : Prop :=
  Tendsto (fun n : ℕ => (∑ p ∈ pairs n, (Nat.gcd p.1 p.2 : ℝ)) / (n : ℝ) ^ 2) atTop atTop

def statement : Prop := statementProb ∧ statementMean

end TAOCP.S4_5_2.Ex11
