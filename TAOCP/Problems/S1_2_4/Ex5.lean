/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-5 [16]

For a positive real `x`, give one formula for `x` rounded to the nearest integer: `⌊x⌋` when `x mod 1 < 1/2`, and `⌈x⌉` when `x mod 1 ≥ 1/2`. The `mod` is `kmod` of `TAOCP/Notation`. The discussion of negative `x` is in the handbook.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex5

noncomputable def answer (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

def statement : Prop :=
  ∀ x : ℝ, 0 < x → answer x = if kmod x 1 < 1 / 2 then ⌊x⌋ else ⌈x⌉

end TAOCP.S1_2_4.Ex5
