/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-17 [M15]

Prove Law A from the definition of congruence: congruences modulo `m` can be added, subtracted and multiplied. Also prove one half of Law D: a congruence modulo `r s` gives the congruences modulo `r` and modulo `s`. The moduli are any integers. The congruence is `Int.ModEq`, which is the congruence of the section for integers.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex17

def statement : Prop :=
  (∀ m a b x y : ℤ, a ≡ b [ZMOD m] → x ≡ y [ZMOD m] →
    a + x ≡ b + y [ZMOD m] ∧ a - x ≡ b - y [ZMOD m] ∧ a * x ≡ b * y [ZMOD m]) ∧
  (∀ r s a b : ℤ, a ≡ b [ZMOD r * s] → a ≡ b [ZMOD r] ∧ a ≡ b [ZMOD s])

end TAOCP.S1_2_4.Ex17
