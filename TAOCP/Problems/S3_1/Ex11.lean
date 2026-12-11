/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-11 [M26]

Choose a map `f` of `{0, ..., m - 1}` into itself and a start `X_0`, all `m ^ m` maps and all `m`
starts equally likely. Find the probability that the final cycle of the sequence has length 1.
The answer is `Q(m) / m`, with `Q` the function of Section 1.2.11.3 (`TAOCP.S3_1.Q`).

Kind: K3.
-/

namespace TAOCP.S3_1.Ex11

def statement : Prop :=
  ∀ m : ℕ, 0 < m →
    ((Finset.univ.filter fun p : (Fin m → Fin m) × Fin m => lam p.1 p.2 = 1).card : ℚ) /
      ((m : ℚ) ^ m * m) = Q m / m

end TAOCP.S3_1.Ex11
