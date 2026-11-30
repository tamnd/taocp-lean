/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-2 [15]

The exercise gives a false "theorem" with a proof by induction: for every positive real `a` and every positive integer `n`, `a^(n-1) = 1`. It asks for the error in the proof. The formal core is the set of the positive reals `a` for which the claim does hold for all `n`. The error is in the step from `n = 1` to `n = 2`, and the handbook explains it.

In the statement `n ≥ 1`, so the subtraction `n - 1` on `ℕ` does not truncate.

Kind: K3.
-/

namespace TAOCP.S1_2_1.Ex2

/-- The claim holds only for `a = 1`. -/
def answer : Set ℝ := {1}

def statement : Prop :=
  {a : ℝ | 0 < a ∧ ∀ n : ℕ, 1 ≤ n → a ^ (n - 1) = 1} = answer

end TAOCP.S1_2_1.Ex2
