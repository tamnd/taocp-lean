/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-10 [M22]

Show by induction that `2^n > n³` for every `n ≥ 10`.

Kind: K1.
-/

namespace TAOCP.S1_2_1.Ex10

def statement : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ^ 3 < 2 ^ n

end TAOCP.S1_2_1.Ex10
