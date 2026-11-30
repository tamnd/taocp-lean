/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-17 [M24]

Waring's theorem: for an odd prime `p`, the numerator of `H_(p-1)` is divisible by `p`. The numerator is that of the reduced fraction. The subtraction `p - 1` on `ℕ` does not truncate, because `p ≥ 3`.

Kind: K1.
-/

namespace TAOCP.S1_2_7.Ex17

def statement : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ (harmonic (p - 1)).num

end TAOCP.S1_2_7.Ex17
