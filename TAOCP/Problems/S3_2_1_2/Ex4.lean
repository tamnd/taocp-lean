/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_2

/-!
# Exercise 3.2.1.2-4 [M20]

Let the modulus be `2 ^ e` with `e ≥ 1` and the start be `0`. If `a` and `c` satisfy the conditions of Theorem A, what is the value of the term with index `2 ^ (e - 1)`? The statement says that it is `2 ^ (e - 1)`.

Kind: K1.
-/

namespace TAOCP.S3_2_1_2.Ex4

def statement : Prop :=
  ∀ e a c : ℕ, 1 ≤ e → TAOCP.S3_2_1_2.TheoremAConditions (2 ^ e) a c →
    TAOCP.S3_2_1_2.lcg (2 ^ e) a c 0 (2 ^ (e - 1)) = 2 ^ (e - 1)

end TAOCP.S3_2_1_2.Ex4
