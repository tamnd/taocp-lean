/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-18 [M15]

Prove the other half of Law D with Law B: if `a ≡ b` modulo `r` and modulo `s`, and `r` and `s` are relatively prime, then `a ≡ b` modulo `r s`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex18

def statement : Prop :=
  ∀ r s a b : ℤ, Int.gcd r s = 1 → a ≡ b [ZMOD r] → a ≡ b [ZMOD s] → a ≡ b [ZMOD r * s]

end TAOCP.S1_2_4.Ex18
