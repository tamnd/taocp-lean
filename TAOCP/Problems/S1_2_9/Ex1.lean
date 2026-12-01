/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-1 [M12]

Find the generating function of the sequence `2, 5, 13, 35, ...` whose terms are `2^n + 3^n`. This is a question about formal power series. The answer is a pair, the numerator `2 - 5 z` and the denominator `(1 - 2 z) (1 - 3 z)`, and the statement says that the series times the denominator is the numerator.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex1

noncomputable def answer : ℚ⟦X⟧ × ℚ⟦X⟧ :=
  (C (2 : ℚ) - C (5 : ℚ) * X, (1 - C (2 : ℚ) * X) * (1 - C (3 : ℚ) * X))

def statement : Prop :=
  constantCoeff answer.2 = 1 ∧ ogf (fun n : ℕ => (2 : ℚ) ^ n + 3 ^ n) * answer.2 = answer.1

end TAOCP.S1_2_9.Ex1
