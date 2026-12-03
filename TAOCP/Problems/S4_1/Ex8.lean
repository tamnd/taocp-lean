/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.1-8 [M10]

Prove Eq. (5): a radix-`b` number with digits `a j` for all integers `j` (finitely many to the
left of the radix point or not, as long as the series converges) has the same value as the
radix-`b ^ k` number whose digit in position `J` is the block
`(a (k J + k - 1) ... a (k J + 1) a (k J))_b`.

The value of the radix-`b` number is the sum of `a j * b ^ j` over all integers `j`. The statement
says that if this series sums to `x`, then so does the series of blocks `A J * (b ^ k) ^ J` with
`A J = ∑ r < k, a (k J + r) * b ^ r`.

Kind: K3.
-/

namespace TAOCP.S4_1.Ex8

def statement : Prop :=
  ∀ (b : ℝ) (k : ℕ) (a : ℤ → ℝ) (x : ℝ), b ≠ 0 → 0 < k →
    HasSum (fun j : ℤ => a j * b ^ j) x →
      HasSum (fun J : ℤ => (∑ r : Fin k, a (k * J + r) * b ^ (r : ℕ)) * (b ^ k) ^ J) x

end TAOCP.S4_1.Ex8
