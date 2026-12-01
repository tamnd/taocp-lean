/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-60 [M23]

How many `k`-combinations of `n` objects are there, if repetition is allowed? The answer is `C(n + k - 1, k)`. The statement counts the multisets of size `k` on `n` objects, and writes the answer with the binomial coefficient of the book, so `n + k - 1` is a real number and `n = 0` needs no special case.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex60

/-- The number of `k`-combinations with repetition. -/
noncomputable def answer (n k : ℕ) : ℝ := binom ((n : ℝ) + k - 1) k

def statement : Prop :=
  ∀ n k : ℕ, (Fintype.card (Sym (Fin n) k) : ℝ) = answer n k

end TAOCP.S1_2_6.Ex60
