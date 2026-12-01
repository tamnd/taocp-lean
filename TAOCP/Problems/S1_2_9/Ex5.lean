/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-5 [M20]

Prove Eq. (23) of the section by induction on `n`: `(e^z - 1)^n = n! ∑_k {k, n} z^k / k!`, with the Stirling numbers of the second kind. This is about formal power series.

Kind: K1.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex5

def statement : Prop :=
  ∀ n : ℕ, (PowerSeries.exp ℚ - 1) ^ n =
    ogf (fun k => (n.factorial : ℚ) * stirling2 k n / k.factorial)

end TAOCP.S1_2_9.Ex5
