/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.10-9 [M25]

Each `X[k]` is chosen from `M` elements, with all `M^n` choices equally likely. Find the probability that exactly `m` distinct values occur, in terms of Stirling numbers. The answer is `M (M - 1) ... (M - m + 1) {n, m} / M^n`, with the Stirling number of the second kind `{n, m}`.

Kind: K3.
-/

namespace TAOCP.S1_2_10.Ex9

/-- The probability that exactly `m` distinct values occur. -/
def answer (M n m : ℕ) : ℚ := (M.descFactorial m : ℚ) * (stirling2 n m : ℚ) / (M : ℚ) ^ n

def statement : Prop :=
  ∀ M n m : ℕ,
    ((Finset.univ.filter (fun f : Fin n → Fin M => (Finset.univ.image f).card = m)).card : ℚ) /
      (M : ℚ) ^ n = answer M n m

end TAOCP.S1_2_10.Ex9
