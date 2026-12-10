/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-36 [M25]

Let `e ≥ 3`, `a mod 4 = 1` and `c mod 4 = 2`. Prove that the inversive sequence
`X_{n+1} = (a X_n⁻¹ + c) mod 2^e` with `X_0 = 1` has period length `2^(e-1)`. The inverse is
taken modulo `2^e`: `X_n y ≡ 1`. Since `e ≥ 3`, `e - 1` does not truncate.

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex36

def statement : Prop :=
  ∀ e a c : ℕ, 3 ≤ e → a % 4 = 1 → c % 4 = 2 →
    ∀ X : ℕ → ℕ, X 0 = 1 → (∀ n, X n < 2 ^ e) →
      (∀ n, ∃ y, X n * y % 2 ^ e = 1 ∧ X (n + 1) = (a * y + c) % 2 ^ e) →
      period X = 2 ^ (e - 1)

end TAOCP.S3_2_2.Ex36
