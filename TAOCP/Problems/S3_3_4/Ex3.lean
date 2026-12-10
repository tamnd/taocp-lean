/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-3 [M24]

Find `ν_3` and `ν_4` for every linear congruential generator of potency 2 with period length
`m`. Potency 2 means that `b = a - 1` has `b ≢ 0` and `b² ≡ 0 (mod m)`. By Theorem 3.2.1.2A
the period length is `m` exactly when `c` is prime to `m`, every prime factor of `m` divides
`b`, and `4 ∣ b` when `4 ∣ m`; the values `ν_t` do not involve `c`.

The answer: `ν_3² = 2` when `m ∣ 2b`, `ν_3² = 5` when `m = 9`, and `ν_3² = 6` otherwise;
`ν_4² = 2` when `m ∣ 2b` or `m ∣ 3b`, and `ν_4² = 4` otherwise. The answer printed in the book
(third edition) gives `ν_3² = 6` and `ν_4² = 4` apart from the case `m = 9`, `a = 4` or `7`
(and `ν_4² = 2` for `m = 9q`, `a = 3q + 1` or `6q + 1`); it leaves out the family
`m = 8k`, `a = 4k + 1`, where `(1, 0, -1)` solves (15) and `ν_3² = ν_4² = 2`
(`potency_two_examples` checks `m = 8`, `a = 5`).

Kind: K3.
-/

namespace TAOCP.S3_3_4.Ex3

open TAOCP.S3_3_4

def statement : Prop :=
  ∀ m a : ℤ, 1 < m → ¬ m ∣ a - 1 → m ∣ (a - 1) ^ 2 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ∣ a - 1) → (4 ∣ m → 4 ∣ a - 1) →
    nuSq m a 3 = (if m ∣ 2 * (a - 1) then 2 else if m = 9 then 5 else 6) ∧
    nuSq m a 4 = (if m ∣ 2 * (a - 1) ∨ m ∣ 3 * (a - 1) then 2 else 4)

end TAOCP.S3_3_4.Ex3
