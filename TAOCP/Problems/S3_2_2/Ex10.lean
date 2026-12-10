/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-10 [M29]

Take the Fibonacci generator `X_{n+1} = (X_n + X_{n-1}) mod 2^e` with `X_0` and `X_1` not
both even. Show that its period length is `3 * 2^(e-1)`. Here `e ≥ 1`, so `e - 1` does not
truncate.

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex10

def statement : Prop :=
  ∀ e : ℕ, 1 ≤ e → ∀ X : ℕ → ℕ, (∀ n, X n < 2 ^ e) →
    (∀ n, X (n + 2) = (X (n + 1) + X n) % 2 ^ e) → ¬ (Even (X 0) ∧ Even (X 1)) →
    period X = 3 * 2 ^ (e - 1)

end TAOCP.S3_2_2.Ex10
