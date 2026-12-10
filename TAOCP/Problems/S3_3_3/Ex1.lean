/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_3

/-!
# Exercise 3.3.3-1 [M10]

Write `x mod y` with the sawtooth function `((x))` and the indicator `δ(x)` of the integers. The answer is `y ((x/y)) + y/2 - y δ(x/y)/2`. The statement takes `x mod y = x - y ⌊x/y⌋` for real `x` and `y ≠ 0`; when `y = 0` the value `x mod 0 = x` is fixed by definition and is not part of the question.

Kind: K3.
-/

namespace TAOCP.S3_3_3.Ex1

open TAOCP.S3_3_3

noncomputable def answer (x y : ℝ) : ℝ := y * saw (x / y) + y / 2 - y * delta (x / y) / 2

def statement : Prop :=
  ∀ x y : ℝ, y ≠ 0 → x - y * ⌊x / y⌋ = answer x y

end TAOCP.S3_3_3.Ex1
