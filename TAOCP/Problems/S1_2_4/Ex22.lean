/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-22 [M10]

Give an example where Law B fails because `a` and `m` are not relatively prime. The statement asks for integers where the two hypotheses of Law B hold and its conclusion fails. Such integers have `gcd a m ≠ 1` by exercise 20.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex22

def statement : Prop :=
  ∃ m a b x y : ℤ, a * x ≡ b * y [ZMOD m] ∧ a ≡ b [ZMOD m] ∧ ¬ x ≡ y [ZMOD m]

end TAOCP.S1_2_4.Ex22
