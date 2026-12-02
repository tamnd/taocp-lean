/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-4 [M21]

Prove that Algorithm A is valid. The algorithm adds two numbers of the same length `n` in radix `b` at least `2`, digit by digit with a carry. The statement says that the digit list it returns has `n` digits in range, that the final carry is `0` or `1`, and that the digits, with the final carry weighted by `b ^ n`, have the value `u + v`.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex4

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ u v : List ℕ, u.length = v.length → Digits b u → Digits b v →
    (addDigits b u v).1.length = u.length ∧ Digits b (addDigits b u v).1 ∧
      (addDigits b u v).2 ≤ 1 ∧
      val b (addDigits b u v).1 + b ^ u.length * (addDigits b u v).2 = val b u + val b v

end TAOCP.S4_3_1.Ex4
