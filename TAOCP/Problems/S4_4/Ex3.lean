/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_4

/-!
# Exercise 4.4-3 [M25]

Given a fraction `u` between `0` and `1` and a tolerance `ε > 0`, find the converted fraction with the fewest radix-`B` places that is within `ε` of `u`. The statement says that some `N / B ^ M` is within `ε` of `u`, that no fraction with fewer places is, and that when `M > 0` the numerator `N` is below `B ^ M`, so no carry leaves the first place. The procedure is `TAOCP.S4_4.taranto`. The special case `ε = b ^ (-m) / 2` is `TAOCP.S4_4.taranto_roundtrip`.

Kind: K5.
-/

namespace TAOCP.S4_4.Ex3

def statement : Prop :=
  ∀ (B : ℕ) (u ε : ℚ), 2 ≤ B → 0 < ε → 0 ≤ u → u ≤ 1 →
    ∃ M N : ℕ, |(N : ℚ) / (B : ℚ) ^ M - u| < ε ∧
      (∀ M' < M, ∀ k : ℤ, ¬ |(k : ℚ) / (B : ℚ) ^ M' - u| < ε) ∧ (0 < M → N < B ^ M)

end TAOCP.S4_4.Ex3
