/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-11 [M20]

Prove Lemma T: if `t` is a tail of the floating point number `x` modulo `b ^ e`, that is,
`t ≡ x` modulo `b ^ e` and `|t| ≤ b ^ e / 2` as in (44), then `x ⊖ t = x - t`.

The congruence says that `x - t` is an integer multiple of `b ^ e`. The statement holds in any
base `b > 1` and precision `p ≥ 1`, for every integer `e`.

Kind: K3.
-/

namespace TAOCP.S4_2_2.Ex11

open TAOCP.S4_2_1

def statement : Prop :=
  ∀ b p : ℕ, 1 < b → 1 ≤ p → ∀ (e : ℤ) (x t : ℝ), IsFP b p x →
    (∃ M : ℤ, x - t = M * (b : ℝ) ^ e) → |t| ≤ (b : ℝ) ^ e / 2 → fsub b p x t = x - t

end TAOCP.S4_2_2.Ex11
