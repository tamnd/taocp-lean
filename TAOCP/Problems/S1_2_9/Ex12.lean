/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-12 [M20]

A double sequence `a_(mn)` is represented by one generating function of two variables, `∑ a_(mn) w^m z^n`. Find the generating function of `C(n, m)`. This is about formal power series. A series in two variables is a series in `z` whose coefficients are series in `w`. The generating function of the binomial coefficients is `1 / (1 - (1 + w) z)`. The answer is its denominator, and the statement says that the series times the denominator is `1`.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex12

noncomputable def answer : ℚ⟦X⟧⟦X⟧ := 1 - C (1 + X : ℚ⟦X⟧) * X

def statement : Prop :=
  (PowerSeries.mk fun n : ℕ => PowerSeries.mk fun m : ℕ => (n.choose m : ℚ)) * answer = 1

end TAOCP.S1_2_9.Ex12
