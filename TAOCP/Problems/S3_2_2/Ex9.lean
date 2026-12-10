/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-9 [M24]

Coveyou's variant of the middle-square method is `X_{n+1} = X_n (X_n + 1) mod 2^e` with
`X_0 mod 4 = 2`. Using exercise 8, prove that its period length is `2^(e-2)`. Here `e ≥ 2`,
so `e - 2` does not truncate.

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex9

def statement : Prop :=
  ∀ e x₀ : ℕ, 2 ≤ e → x₀ < 2 ^ e → x₀ % 4 = 2 → period (coveyou e x₀) = 2 ^ (e - 2)

end TAOCP.S3_2_2.Ex9
