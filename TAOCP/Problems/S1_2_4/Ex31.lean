/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-31 [M22]

If `f` is multiplicative, then so is `g n = ∑_{d ∣ n} f d`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex31

/-- `f` is multiplicative: `f (r s) = f r f s` for relatively prime positive `r` and `s`. -/
def IsMultiplicative (f : ℕ → ℝ) : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r s → f (r * s) = f r * f s

def statement : Prop :=
  ∀ f : ℕ → ℝ, IsMultiplicative f → IsMultiplicative fun n => ∑ d ∈ n.divisors, f d

end TAOCP.S1_2_4.Ex31
