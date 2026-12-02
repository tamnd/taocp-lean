/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3

/-!
# Exercise 3.2.1.3-4 [15]

Show that for `m = 2 ^ e ≥ 8` the maximum potency is reached when `a mod 8 = 5`. The statement says that for `e ≥ 3`, if `a mod 8 = 5` then every multiplier `a'` with `a' mod 4 = 1` (the multipliers allowed by Theorem 3.2.1.2A for this modulus) has potency at most that of `a`.

Kind: K1.
-/

namespace TAOCP.S3_2_1_3.Ex4

def statement : Prop :=
  ∀ e a a' : ℕ, 3 ≤ e → a % 8 = 5 → a' % 4 = 1 → potency (2 ^ e) a' ≤ potency (2 ^ e) a

end TAOCP.S3_2_1_3.Ex4
