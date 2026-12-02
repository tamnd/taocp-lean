/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_4

/-!
# Exercise 5.1.4-34 [25]

If a shape has a cell with hook length `4 b`, then it has a cell with hook length `b`. The hook length is `hook`.

Kind: K1.
-/

namespace TAOCP.S5_1_4.Ex34

def statement : Prop :=
  ∀ (μ : YoungDiagram) (b : ℕ) (c : ℕ × ℕ), 0 < b → c ∈ μ → hook μ c = 4 * b →
    ∃ d ∈ μ, hook μ d = b

end TAOCP.S5_1_4.Ex34
