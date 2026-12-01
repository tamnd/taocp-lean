/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-10 [M20]

Each `X[k]` is chosen at random from `M` objects, all `M^n` choices equally likely. Find the probability that Algorithm M has `A = k`. Combine the three preceding exercises: with `m` distinct values the law of `A` is `p_(m k)`, and `m` distinct values occur with probability `M (M - 1) ... (M - m + 1) {n, m} / M^n`. The answer is the sum over `m` from `1` to `n` of the product of these two. The statement is for `n ≥ 1`.

Kind: K1. The answer is a sum and has no closed form, so it is written inside the statement.
-/

namespace TAOCP.S1_2_10.Ex10

open TAOCP.S1_2_10

/-- The probability that `A = k`. -/
def formula (M n k : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 n, ((M.descFactorial m : ℚ) * (stirling2 n m : ℚ) / (M : ℚ) ^ n) * prob m k

def statement : Prop :=
  ∀ M n k : ℕ, 1 ≤ n →
    ((Finset.univ.filter (fun f : Fin n → Fin M =>
        changes (List.ofFn (fun i => (f i : ℕ))) = k)).card : ℚ) / (M : ℚ) ^ n = formula M n k

end TAOCP.S1_2_10.Ex10
