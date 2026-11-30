/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-2 [13]

The text shows `H_(2^m) ≥ 1 + m/2` by comparing blocks of terms. Change the argument slightly to show `H_(2^m) ≤ 1 + m` for all `m ≥ 0`.

Kind: K1.
-/

namespace TAOCP.S1_2_7.Ex2

def statement : Prop :=
  ∀ m : ℕ, harmonic (2 ^ m) ≤ 1 + m

end TAOCP.S1_2_7.Ex2
