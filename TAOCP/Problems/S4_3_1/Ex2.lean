/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-2 [15]

Generalize the addition loop to column addition: add `m` numbers of `n` radix-`b` digits each, where `m` is at most `b`. The statement says that the column loop, started with carry `0`, returns `n` digits and a final carry that is below `m` and below `b`, and that the digits, with the carry weighted by `b ^ n`, have the value of the sum of the `m` numbers.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex2

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b n : ℕ) (us : List (List ℕ)), 0 < us.length → us.length ≤ b →
    (∀ u ∈ us, u.length = n ∧ Digits b u) →
    (colAdd b n 0 us).1.length = n ∧ Digits b (colAdd b n 0 us).1 ∧
      (colAdd b n 0 us).2 < us.length ∧ (colAdd b n 0 us).2 < b ∧
      val b (colAdd b n 0 us).1 + b ^ n * (colAdd b n 0 us).2 = (us.map (val b)).sum

end TAOCP.S4_3_1.Ex2
