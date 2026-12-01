/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-16 [M22]

Let `a_(nkr)` be the number of ways to choose `k` out of `n` objects when each object may be chosen at most `r` times. Give a simple formula for `G_n^(r)(z) = ∑_k a_(nkr) z^k`. A choice is a function from the `n` objects to `{0, ..., r}` with sum `k`. This is about formal power series. The generating function is `(1 + z + ... + z^r)^n = ((1 - z^(r+1)) / (1 - z))^n`, and the statement also gives it in the form without division.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex16

/-- The number of ways to choose `k` of `n` objects with each at most `r` times. -/
def count (n k r : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (r + 1)).filter fun f => ∑ i, f i = k).card

noncomputable def answer (n r : ℕ) : ℚ⟦X⟧ := (∑ j ∈ Finset.range (r + 1), (X : ℚ⟦X⟧) ^ j) ^ n

def statement : Prop :=
  ∀ n r : ℕ, ogf (fun k => (count n k r : ℚ)) = answer n r ∧
    answer n r * (1 - X) ^ n = (1 - X ^ (r + 1)) ^ n

end TAOCP.S1_2_9.Ex16
