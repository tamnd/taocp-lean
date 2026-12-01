/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 1.2.10-21 [HM21]

Let `X` be the number of heads in `n` flips of a coin that shows heads with probability `p`, so that `X` has the generating function (18) of Section 1.2.10, and let `q = 1 - p`. Use the tail inequality (25) to prove `Pr(X ≥ n (p + ε)) ≤ e^(-ε^2 n / (2 q))` for `ε ≥ 0`, and get a similar bound for `Pr(X ≤ n (p - ε))`. The similar bound is `e^(-ε^2 n / (2 p))`, which is the first one with the roles of heads and tails exchanged. The statement has both, for `0 < p < 1`.

Kind: K1.
-/

namespace TAOCP.S1_2_10.Ex21

def statement : Prop :=
  ∀ (p : ℝ) (n : ℕ) (ε : ℝ), 0 < p → p < 1 → 0 ≤ ε →
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (n : ℝ) * (p + ε) ≤ k),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ Real.exp (-(ε ^ 2 * n) / (2 * (1 - p)))) ∧
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ n * (p - ε)),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ Real.exp (-(ε ^ 2 * n) / (2 * p)))

end TAOCP.S1_2_10.Ex21
