/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.1-5 [00]

Show that, read as a nonnegative integer, the `p`-digit nines' complement form of a negative
integer is one less than its ten's complement form.

If `-x` is negative and `x` has the decimal digits `a k` for `k < p`, the nines' complement form
has the digits `9 - a k`, and the ten's complement form is the number `10 ^ p - x`. The digits
`9 - a k` are computed in `ℤ`; since `a k ≤ 9` they are the true digits, nothing is truncated.

Kind: K3.
-/

namespace TAOCP.S4_1.Ex5

open Finset

def statement : Prop :=
  ∀ (p : ℕ) (a : ℕ → ℕ), (∀ k < p, a k ≤ 9) →
    (∑ k ∈ range p, (9 - (a k : ℤ)) * 10 ^ k) + 1 = 10 ^ p - ∑ k ∈ range p, (a k : ℤ) * 10 ^ k

end TAOCP.S4_1.Ex5
