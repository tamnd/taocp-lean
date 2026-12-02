/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_1

/-!
# Exercise 3.2.1.1-9 [M25]

Compute `a * x mod m` for a constant multiplier `a` without numbers above `m`. Part (a): with `q = ⌊m / a⌋`, prove `a * (x - x mod q) = ⌊x / q⌋ * (m - m mod a)`. Part (b): use it to evaluate `a * x mod m` when `a ^ 2 ≤ m` and `0 ≤ x < m`, so that no intermediate number exceeds `m` in absolute value. The statement says that (a) holds, and that for `0 < a`, `a * a ≤ m` and `x < m` the two terms `a * (x mod q)` and `r * ⌊x / q⌋` with `r = m mod a` are below `m` and the method `TAOCP.S3_2_1_1.schrage` (the difference of the terms, plus `m` when negative) returns `a * x mod m`. The subtractions in (a) are of a number and its own remainder, so they do not truncate.

Kind: K1.
-/

namespace TAOCP.S3_2_1_1.Ex9

def statement : Prop :=
  (∀ m a x : ℕ, a * (x - x % (m / a)) = x / (m / a) * (m - m % a)) ∧
    ∀ m a x : ℕ, 0 < a → a * a ≤ m → x < m →
      a * (x % (m / a)) < m ∧ (m % a) * (x / (m / a)) < m ∧
        schrage m a x = ((a * x % m : ℕ) : ℤ)

end TAOCP.S3_2_1_1.Ex9
