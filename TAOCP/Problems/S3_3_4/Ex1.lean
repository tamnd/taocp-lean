/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-1 [M10]

Say what the spectral test gives in one dimension, `t = 1`. For every multiplier `a` and every
modulus `m > 0` the answer is `ν_1 = m` and `μ_1 = 2`: the test does not depend on `a`.

Kind: K3.
-/

namespace TAOCP.S3_3_4.Ex1

open TAOCP.S3_3_4

def statement : Prop :=
  ∀ m a : ℤ, 0 < m → nu m a 1 = m ∧ mu 1 m a = 2

end TAOCP.S3_3_4.Ex1
