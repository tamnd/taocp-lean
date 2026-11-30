/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-22 [20]

Show that `ln x + log₁₀ x` is an approximation of `lg x` with a relative error of less than 1 percent. The statement takes `x > 0` and `x ≠ 1`, because for `x = 1` both sides are 0.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex22

def statement : Prop :=
  ∀ x : ℝ, 0 < x → x ≠ 1 → |Real.log x + Real.logb 10 x - lg x| < |lg x| / 100

end TAOCP.S1_2_2.Ex22
