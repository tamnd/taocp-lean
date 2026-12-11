/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-5 [15]

Explain why every sequence produced by Algorithm K is known in advance to be eventually periodic.
The statement says that for every ten-digit start `x` there are `μ` and `λ` with the shape
`TAOCP.S3_1.IsRho` (the first `μ + λ` values are distinct and the values repeat with period `λ`
from index `μ` on), and `μ + λ ≤ 10 ^ 10`.

Kind: K1.
-/

namespace TAOCP.S3_1.Ex5

open Function

def statement : Prop :=
  ∀ x : ℕ, x < 10 ^ 10 →
    ∃ μ l : ℕ, IsRho (fun n => algK^[n] x) μ l ∧ μ + l ≤ 10 ^ 10

end TAOCP.S3_1.Ex5
