/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-1 [10]

The section takes `a₁ + ... + a₀` to be 0. What is `a₂ + ... + a₀`? A sum with three dots is not a sum over a set here. The statement takes any function `F p q` for the sum `a_p + ... + a_q` that has the one term `a_p` when `q = p` and that joins: `F p q + F (q+1) r = F p r` for all integers `p`, `q` and `r`. The answer is the value of `F 2 0`.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex1

def answer (a : ℤ → ℚ) : ℚ := -a 1

def statement : Prop :=
  ∀ (a : ℤ → ℚ) (F : ℤ → ℤ → ℚ), (∀ p, F p p = a p) → (∀ p q r, F p q + F (q + 1) r = F p r) →
    F 2 0 = answer a

end TAOCP.S1_2_3.Ex1
