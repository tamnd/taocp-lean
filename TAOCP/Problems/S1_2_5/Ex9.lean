/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-9 [M10]

Find `Γ(1/2)` and `Γ(-1/2)`, given that `(1/2)! = √π / 2`. The statement uses the gamma function of Mathlib and does not assume the given value.

(a) `Γ(1/2)`.
(b) `Γ(-1/2)`.

Kind: K3 for each part.
-/

namespace TAOCP.S1_2_5.Ex9

namespace a

noncomputable def answer : ℝ := Real.sqrt Real.pi

def statement : Prop :=
  Real.Gamma (1 / 2) = answer

end a

namespace b

noncomputable def answer : ℝ := -2 * Real.sqrt Real.pi

def statement : Prop :=
  Real.Gamma (-1 / 2) = answer

end b

end TAOCP.S1_2_5.Ex9
