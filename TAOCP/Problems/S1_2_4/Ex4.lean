/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-4 [M10]

Prove that `⌊-x⌋ = -⌈x⌉` for every real `x`. The exercise asks for a proof with exercise 3.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex4

def statement : Prop :=
  ∀ x : ℝ, ⌊-x⌋ = -⌈x⌉

end TAOCP.S1_2_4.Ex4
