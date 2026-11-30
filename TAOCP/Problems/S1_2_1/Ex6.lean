/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_1

/-!
# Exercise 1.2.1-6 [20]

In the extended Algorithm E of Section 1.2.1, show that Eqs. (6) still hold after step E4 when they hold just before it. Before E4, step E2 has set `q` and `r` so that `c = qd + r`, and E3 does not change them. The statement keeps only this equation from E2 and E3. So it asks for a little more than the exercise.

Kind: K1.
-/

namespace TAOCP.S1_2_1.Ex6

def statement : Prop :=
  ∀ s : Store, Eq6 s → (s.c : ℤ) = s.q * s.d + s.r → Eq6 s.e4

end TAOCP.S1_2_1.Ex6
