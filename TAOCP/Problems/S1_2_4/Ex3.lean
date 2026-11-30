/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-3 [M10]

For an integer `n` and a real `x`, prove the six rules of the exercise that turn a statement about `⌊x⌋` or `⌈x⌉` into a statement about `x`. The statement has one part for each rule, (a) to (f).

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex3

def statement : Prop :=
  ∀ (n : ℤ) (x : ℝ),
    (⌊x⌋ < n ↔ x < n) ∧
    (n ≤ ⌊x⌋ ↔ (n : ℝ) ≤ x) ∧
    (⌊x⌋ ≤ n ↔ x < n + 1) ∧
    (n < ⌈x⌉ ↔ (n : ℝ) < x) ∧
    ((⌊x⌋ = n ↔ (n : ℝ) ≤ x ∧ x < n + 1) ∧ (⌊x⌋ = n ↔ x - 1 < n ∧ (n : ℝ) ≤ x)) ∧
    ((⌈x⌉ = n ↔ (n : ℝ) - 1 < x ∧ x ≤ n) ∧ (⌈x⌉ = n ↔ x ≤ n ∧ (n : ℝ) < x + 1))

end TAOCP.S1_2_4.Ex3
