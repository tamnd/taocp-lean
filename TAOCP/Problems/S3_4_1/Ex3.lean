/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-3 [14]

Is it a good idea to take the remainder of the integer `X` modulo `k` instead of multiplying by
`k`? The answer is no, chiefly because the low bits of a linear congruential sequence with an even
modulus are far from random. The statement has three parts. First, among `0, ..., m - 1` the
remainder `r` occurs `⌊m / k⌋` times, plus once more when `r < m mod k`, so the excess goes to the
small results. Second, rejecting the values at least `k ⌊m / k⌋` leaves every remainder equally
often, so this bias alone could be removed. Third, with an even modulus the low bit repeats with
period at most 2, so with `k = 2` the results at best alternate. The last part is stated for the
step `x ↦ (a x + c) mod m` of `TAOCP.S3_4_1.lcg`.

Kind: K2.
-/

namespace TAOCP.S3_4_1.Ex3

open Finset

def statement : Prop :=
  (∀ m k r : ℕ, 0 < k → r < k →
    -- `m / k` is meant as the floor of the quotient
    #{x ∈ range m | x % k = r} = m / k + if r < m % k then 1 else 0) ∧
  (∀ k q r : ℕ, 0 < k → r < k → #{x ∈ range (k * q) | x % k = r} = q) ∧
  (∀ m a c x : ℕ, 2 ∣ m → lcg m a c (lcg m a c (lcg m a c x)) % 2 = lcg m a c x % 2)

end TAOCP.S3_4_1.Ex3
