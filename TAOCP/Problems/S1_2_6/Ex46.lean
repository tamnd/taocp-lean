/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-46 [M21]

Use Stirling's approximation to find an approximate value of `C(x + y, y)` when both `x` and `y` are large, and in particular the size of `C(2n, n)`. The answer is `√((x + y) / (2 π x y)) (x + y) ^ (x + y) / (x ^ x y ^ y)`, and `4 ^ n / √(π n)`. Here `≈` means that the ratio tends to `1`. For the first formula `x` and `y` are natural numbers that both tend to infinity.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex46

/-- The approximation of `C(x + y, y)`. -/
noncomputable def answer (p : ℕ × ℕ) : ℝ :=
  Real.sqrt (((p.1 : ℝ) + p.2) / (2 * Real.pi * p.1 * p.2)) * ((p.1 : ℝ) + p.2) ^ (p.1 + p.2) /
    ((p.1 : ℝ) ^ p.1 * (p.2 : ℝ) ^ p.2)

/-- The approximation of `C(2n, n)`. -/
noncomputable def answerCentral (n : ℕ) : ℝ := 4 ^ n / Real.sqrt (Real.pi * n)

def statement : Prop :=
  Asymptotics.IsEquivalent (Filter.atTop : Filter (ℕ × ℕ))
      (fun p : ℕ × ℕ => ((p.1 + p.2).choose p.2 : ℝ)) answer ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((2 * n).choose n : ℝ)) answerCentral

end TAOCP.S1_2_6.Ex46
