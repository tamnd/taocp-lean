/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-32 [M21]

When `X_n = (X_{n-24} + X_{n-55}) mod m`, find recurrences for the subsequences `(X_{2n})`
and `(X_{3n})`. The answer: `X_{2n} = 2 X_{2(n-12)} - X_{2(n-24)} + X_{2(n-55)}` and
`X_{3n} = 3 X_{3(n-8)} - 3 X_{3(n-16)} + X_{3(n-24)} + X_{3(n-55)}`, modulo `m`. Both are
written forward, in `ZMod m`.

Kind: K3.
-/

namespace TAOCP.S3_2_2.Ex32

def statement : Prop :=
  ∀ (m : ℕ) (X : ℕ → ZMod m), (∀ n, X (n + 55) = X (n + 31) + X n) →
    (∀ n, X (2 * n + 110) = 2 * X (2 * n + 86) - X (2 * n + 62) + X (2 * n)) ∧
    ∀ n, X (3 * n + 165) =
      3 * X (3 * n + 141) - 3 * X (3 * n + 117) + X (3 * n + 93) + X (3 * n)

end TAOCP.S3_2_2.Ex32
