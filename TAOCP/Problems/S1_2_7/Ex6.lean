/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-6 [M15]

Show that `H_n = [n+1, 2] / n!`, where `[n+1, 2]` is the Stirling number of the first kind (the count of permutations of `n + 1` objects with exactly 2 cycles).

Kind: K1.
-/

namespace TAOCP.S1_2_7.Ex6

def statement : Prop :=
  ∀ n : ℕ, harmonic n = (stirling1 (n + 1) 2 : ℚ) / (n.factorial : ℚ)

end TAOCP.S1_2_7.Ex6
