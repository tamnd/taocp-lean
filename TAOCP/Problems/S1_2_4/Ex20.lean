/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-20 [M15]

Prove Law B with the law of inverses and Law A: if `a x ≡ b y` and `a ≡ b` modulo `m`, and `a` and `m` are relatively prime, then `x ≡ y` modulo `m`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex20

def statement : Prop :=
  ∀ m a b x y : ℤ, Int.gcd a m = 1 → a * x ≡ b * y [ZMOD m] → a ≡ b [ZMOD m] → x ≡ y [ZMOD m]

end TAOCP.S1_2_4.Ex20
