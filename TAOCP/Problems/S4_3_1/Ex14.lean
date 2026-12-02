/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-14 [M22]

Prove that Algorithm M is valid. The algorithm multiplies a number of `m` digits by a number of `n` digits in radix `b`, one row of partial products at a time, with a carry. The statement says that the result has `m + n` digits, each in range, and that its value is the product of the two values.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex14

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b : ℕ), 0 < b → ∀ u v : List ℕ, Digits b u → Digits b v →
    (mulDigits b u v).length = u.length + v.length ∧ Digits b (mulDigits b u v) ∧
      val b (mulDigits b u v) = val b u * val b v

end TAOCP.S4_3_1.Ex14
