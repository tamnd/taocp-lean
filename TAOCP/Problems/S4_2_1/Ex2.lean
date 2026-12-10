/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-2 [12]

Let the exponent `e` be restricted to `0 ≤ e ≤ E`. Find the largest and the smallest positive
values of base `b`, excess `q`, `p`-digit floating point numbers `(e, f)`, and the same for
normalized ones. The answers: the largest value is `b ^ (E - q) (1 - b ^ (-p))` in both cases;
the smallest is `b ^ (-q - p)` in general and `b ^ (-q - 1)` for normalized numbers. The
statement assumes `b ≥ 2`, `p ≥ 1` and `E ≥ 0`, so that both sets are nonempty.

Kind: K3.
-/

namespace TAOCP.S4_2_1.Ex2

def statement : Prop :=
  ∀ (b p : ℕ) (q E : ℤ), 1 < b → 1 ≤ p → 0 ≤ E →
    IsGreatest {x : ℝ | 0 < x ∧ ∃ (e : ℤ) (f : ℝ), 0 ≤ e ∧ e ≤ E ∧ IsFrac b p f ∧
        x = val b q (e, f)} ((b : ℝ) ^ (E - q) * (1 - (b : ℝ) ^ (-(p : ℤ)))) ∧
      IsLeast {x : ℝ | 0 < x ∧ ∃ (e : ℤ) (f : ℝ), 0 ≤ e ∧ e ≤ E ∧ IsFrac b p f ∧
        x = val b q (e, f)} ((b : ℝ) ^ (-q - p)) ∧
      IsGreatest {x : ℝ | 0 < x ∧ ∃ (e : ℤ) (f : ℝ), 0 ≤ e ∧ e ≤ E ∧ Normalized b p f ∧
        x = val b q (e, f)} ((b : ℝ) ^ (E - q) * (1 - (b : ℝ) ^ (-(p : ℤ)))) ∧
      IsLeast {x : ℝ | 0 < x ∧ ∃ (e : ℤ) (f : ℝ), 0 ≤ e ∧ e ≤ E ∧ Normalized b p f ∧
        x = val b q (e, f)} ((b : ℝ) ^ (-q - 1))

end TAOCP.S4_2_1.Ex2
