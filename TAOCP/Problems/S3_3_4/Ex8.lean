/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-8 [M18]

How large can `μ_3` be when `m = 10^10` and `μ_2 = 10^{-6}`? Since `ν_3 ≤ ν_2`, the answer is
`μ_3 ≤ (4/3) μ_2^{3/2} (m/π)^{1/2} = 4/(3 √π) ⋅ 10^{-4}`, about `7.52 ⋅ 10^{-5}`.

Kind: K3.
-/

namespace TAOCP.S3_3_4.Ex8

open TAOCP.S3_3_4

def statement : Prop :=
  ∀ a : ℤ, mu 2 (10 ^ 10) a = 1 / 10 ^ 6 →
    mu 3 (10 ^ 10) a ≤ 4 / (3 * Real.sqrt Real.pi) / 10 ^ 4

end TAOCP.S3_3_4.Ex8
