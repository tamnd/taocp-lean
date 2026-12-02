/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_3

/-!
# Exercise 5.3.3-16 [25]

Pohl: the maximum and the minimum of `n` records can be found together with at most `⌈3n/2⌉ - 2` comparisons, and this number cannot be lowered. For `n ≥ 2` let `H` be the number with `H + 2 = ⌈3n/2⌉`, written `(3 n + 1) / 2` (the division is the exact ceiling of `3n/2`, and `H` is determined without subtraction). The statement is that some tree of height at most `H` finds the maximum and the minimum on every input, and that every tree that does so has height at least `H`.

Kind: K1.
-/

namespace TAOCP.S5_3_3.Ex16

open TAOCP.S5_3_3 TAOCP.S5_3_1

def statement : Prop :=
  ∀ n H : ℕ, 2 ≤ n → H + 2 = (3 * n + 1) / 2 →
    (∃ t : CTree n (Fin n × Fin n), SelectsMaxMin t ∧ t.height ≤ H) ∧
    (∀ t : CTree n (Fin n × Fin n), SelectsMaxMin t → H ≤ t.height)

end TAOCP.S5_3_3.Ex16
