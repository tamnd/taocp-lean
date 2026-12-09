/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_5

/-!
# Exercise 5.4.5-5 [M25]

For which numbers `S` of initial runs does Algorithm B rewind no tape in step B2?

The answer is the `S` with `P ^ (2 k) - (P - 1) P ^ (2 k - 2) < S ≤ P ^ (2 k)` for some `k > 0`.
The statement writes `k + 1` for `k` and moves the subtracted term to the other side, so that no
subtraction is left (`TAOCP.S5_4_5.noRewCond`).

Kind: K3.
-/

namespace TAOCP.S5_4_5.Ex5

def statement : Prop :=
  ∀ P S : ℕ, 2 ≤ P → 1 ≤ S →
    ((∃ n b, algB P S n = some b ∧ b.rew = 0) ↔ ∃ k, noRewCond P S k)

end TAOCP.S5_4_5.Ex5
