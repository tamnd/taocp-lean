/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-7 [M10]

The termial function of Eq. (10) is `x? = x (x + 1) / 2` for real `x`. Show that `x? = x + (x - 1)?` for all real `x`.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex7

/-- The generalized termial of Eq. (10). -/
noncomputable def termial (x : ℝ) : ℝ := x * (x + 1) / 2

def statement : Prop :=
  ∀ x : ℝ, termial x = x + termial (x - 1)

end TAOCP.S1_2_5.Ex7
