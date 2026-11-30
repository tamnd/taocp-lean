/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-23 [M10]

Give an example where the second half of Law D fails because `r` and `s` are not relatively prime.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex23

def statement : Prop :=
  ∃ r s a b : ℤ, a ≡ b [ZMOD r] ∧ a ≡ b [ZMOD s] ∧ ¬ a ≡ b [ZMOD r * s]

end TAOCP.S1_2_4.Ex23
