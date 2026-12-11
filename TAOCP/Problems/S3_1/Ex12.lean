/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-12 [M31]

With `f` and `X_0` chosen as in exercise 11, find the average length `λ` of the final cycle and
the average length `μ` of the part before it. The answers are `(1 + Q(m)) / 2` and
`(Q(m) - 1) / 2`, so the average of `μ + λ` is `Q(m)`.

Kind: K3.
-/

namespace TAOCP.S3_1.Ex12

def statement : Prop :=
  ∀ m : ℕ, 0 < m →
    (∑ p : (Fin m → Fin m) × Fin m, (lam p.1 p.2 : ℚ)) / ((m : ℚ) ^ m * m) = (1 + Q m) / 2 ∧
      (∑ p : (Fin m → Fin m) × Fin m, (mu p.1 p.2 : ℚ)) / ((m : ℚ) ^ m * m) = (Q m - 1) / 2

end TAOCP.S3_1.Ex12
