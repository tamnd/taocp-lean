/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-2 [M20]

For a truly random sequence the pattern `X_{n-1} < X_{n+1} < X_n` should show up about one
time in six. Show that the Fibonacci generator `X_{n+1} = (X_n + X_{n-1}) mod m` never
produces it. Indices are shifted so that the three terms are `X n`, `X (n + 1)`, `X (n + 2)`.

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex2

def statement : Prop :=
  ∀ (m : ℕ) (X : ℕ → ℕ), (∀ n, X n < m) → (∀ n, X (n + 2) = (X (n + 1) + X n) % m) →
    ∀ n, ¬ (X n < X (n + 2) ∧ X (n + 2) < X (n + 1))

end TAOCP.S3_2_2.Ex2
