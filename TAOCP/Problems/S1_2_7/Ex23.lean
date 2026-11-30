/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-23 [HM20]

Generalize `H_n` to noninteger `n` by using `Γ'(x) / Γ(x)`. The generalization is `H_x = Γ'(x + 1) / Γ(x + 1) + γ`. The statement says that it agrees with `H_n` at the natural numbers. The given fact `Γ'(1) = -γ` is the case `n = 0`. The question asks to invent a generalization, and the statement checks the one that the book gives.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex23

noncomputable def answer (x : ℝ) : ℝ :=
  deriv Real.Gamma (x + 1) / Real.Gamma (x + 1) + Real.eulerMascheroniConstant

def statement : Prop :=
  ∀ n : ℕ, answer n = ((harmonic n : ℚ) : ℝ)

end TAOCP.S1_2_7.Ex23
