/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_2

/-!
# Exercise 3.2.1.2-3 [13]

Let the modulus be `10 ^ e` with `e ≥ 2`, and let `c` be odd and not a multiple of `5`. Show that the sequence has the maximum period if and only if `a mod 20 = 1`.

Kind: K1.
-/

namespace TAOCP.S3_2_1_2.Ex3

def statement : Prop :=
  ∀ e a c x₀ : ℕ, 2 ≤ e → x₀ < 10 ^ e → c % 2 = 1 → c % 5 ≠ 0 →
    (TAOCP.S3_2_1_2.lcgPeriod (10 ^ e) a c x₀ = 10 ^ e ↔ a % 20 = 1)

end TAOCP.S3_2_1_2.Ex3
