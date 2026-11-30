/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-30 [12]

Simplify `(ln x)^(ln x / ln ln x)` for `x > 1` and `x ≠ e`. The power is the real power `Real.rpow`.

Kind: K3.
-/

namespace TAOCP.S1_2_2.Ex30

def answer (x : ℝ) : ℝ := x

def statement : Prop :=
  ∀ x : ℝ, 1 < x → x ≠ Real.exp 1 → Real.log x ^ (Real.log x / Real.log (Real.log x)) = answer x

end TAOCP.S1_2_2.Ex30
