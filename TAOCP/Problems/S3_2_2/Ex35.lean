/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-35 [HM35]

How many pairs `(a, c)` with `0 ≤ a, c < p` meet the conditions of exercise 34, that is, make
the inversive sequence modulo the prime `p` run through all `p + 1` values? The answer is
`(p - 1) φ(p + 1) / 2`. Here `p ≥ 2`, so `p - 1` does not truncate, and `(p - 1) φ(p + 1)` is
even (`p - 1` is even for odd `p`, and `φ(3) = 2`), so the division is exact.

Kind: K3.
-/

namespace TAOCP.S3_2_2.Ex35

def statement : Prop :=
  ∀ p : ℕ, p.Prime →
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun ac => FullCycle (invStep p ac.1 ac.2) (p + 1))).card =
      (p - 1) * Nat.totient (p + 1) / 2

end TAOCP.S3_2_2.Ex35
