/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-10 [M16]

In the middle-square method on `2n`-digit numbers in base `b`, describe the sequence after a value
`X` whose `n` trailing digits are zero, and after one whose `n + 1` trailing digits are zero.

Such an `X` is `a b ^ n` with `a < b ^ n`. The statement says: the `k`-th value after it is
`(a ^ (2 ^ k) mod b ^ n) b ^ n`, so it keeps the form; the sequence reaches zero exactly when
every prime factor of `b` divides `a` (otherwise it ends in a cycle of values of the same form);
and when `n + 1` digits are zero, that is `b ∣ a`, the value is zero once `2 ^ k ≥ n`.

Kind: K1.
-/

namespace TAOCP.S3_1.Ex10

open Function

def statement : Prop :=
  ∀ b n a : ℕ, 0 < n → a < b ^ n →
    (∀ k, (msq b n)^[k] (a * b ^ n) = (a ^ 2 ^ k % b ^ n) * b ^ n) ∧
      ((∃ k, (msq b n)^[k] (a * b ^ n) = 0) ↔ ∀ p, p.Prime → p ∣ b → p ∣ a) ∧
      (b ∣ a → ∀ k, n ≤ 2 ^ k → (msq b n)^[k] (a * b ^ n) = 0)

end TAOCP.S3_1.Ex10
