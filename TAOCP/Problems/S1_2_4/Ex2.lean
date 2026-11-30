/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-2 [01]

Find `⌈⌊x⌋⌉` for a real `x`.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex2

noncomputable def answer (x : ℝ) : ℤ := ⌊x⌋

def statement : Prop :=
  ∀ x : ℝ, ⌈(⌊x⌋ : ℝ)⌉ = answer x

end TAOCP.S1_2_4.Ex2
