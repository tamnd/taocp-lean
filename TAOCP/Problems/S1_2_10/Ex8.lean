/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 1.2.10-8 [M20]

Each `X[k]` is chosen from a set of `M` elements, and each of the `M^n` choices is equally likely. What is the probability that all the `X[k]` are distinct? The answer is `M (M - 1) ... (M - n + 1) / M^n`, written with the descending factorial `M.descFactorial n`, which is `0` for `n > M`. For `M = 0` and `n > 0` there is no choice at all and both sides are `0`.

Kind: K3.
-/

namespace TAOCP.S1_2_10.Ex8

/-- The probability that the entries are distinct. -/
def answer (M n : ℕ) : ℚ := (M.descFactorial n : ℚ) / (M : ℚ) ^ n

def statement : Prop :=
  ∀ M n : ℕ,
    ((Finset.univ.filter (fun f : Fin n → Fin M => Function.Injective f)).card : ℚ) / (M : ℚ) ^ n =
      answer M n

end TAOCP.S1_2_10.Ex8
