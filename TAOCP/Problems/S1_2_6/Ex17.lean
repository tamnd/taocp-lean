/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-17 [M18]

Prove the Chu-Vandermonde formula, Eq. (21): `∑ C(r, k) C(s, n - k) = C(r + s, n)` for real `r` and `s` and every integer `n`. The sum is over all integers `k`. Only finitely many terms are nonzero, so the sum is a finite sum (`finsum`).

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex17

def statement : Prop :=
  ∀ (r s : ℝ) (n : ℤ),
    ∑ᶠ k : ℤ, TAOCP.binom r k * TAOCP.binom s (n - k) = TAOCP.binom (r + s) n

end TAOCP.S1_2_6.Ex17
