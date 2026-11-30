/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-29 [HM20]

Let `x > 1` be real. (a) For which real `b > 1` is `b log_b x` least? (b) For which integer `b > 1` is it least? (c) For which integer `b > 1` is `(b + 1) log_b x` least? The answer is the three bases. The statement says that each base gives a value strictly less than every other base, for every `x > 1`.

Kind: K3.
-/

namespace TAOCP.S1_2_2.Ex29

noncomputable def answer : ℝ × ℕ × ℕ := (Real.exp 1, 3, 4)

def statement : Prop :=
  ∀ x : ℝ, 1 < x →
    (∀ b : ℝ, 1 < b → b ≠ answer.1 → answer.1 * Real.logb answer.1 x < b * Real.logb b x) ∧
    (∀ b : ℕ, 1 < b → b ≠ answer.2.1 →
      (answer.2.1 : ℝ) * Real.logb answer.2.1 x < b * Real.logb b x) ∧
    (∀ b : ℕ, 1 < b → b ≠ answer.2.2 →
      ((answer.2.2 : ℝ) + 1) * Real.logb answer.2.2 x < (b + 1) * Real.logb b x)

end TAOCP.S1_2_2.Ex29
