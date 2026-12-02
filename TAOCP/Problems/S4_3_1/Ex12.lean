/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-12 [16]

Algorithm S leaves a borrow when the second operand is the larger one. Design a fix-up that turns the digits `w` it produced into the digits of the absolute difference. The fix-up here subtracts `w` from zero with the same loop and ignores the final borrow. The statement says that when the first borrow is not zero, the resulting digits have the value `v - u`, computed in `ℤ`.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex12

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ u v : List ℕ, u.length = v.length → Digits b u → Digits b v →
    (subDigits b u v).2 ≠ 0 →
    (val b (subDigits b (List.replicate u.length 0) (subDigits b u v).1).1 : ℤ) =
      val b v - val b u

end TAOCP.S4_3_1.Ex12
