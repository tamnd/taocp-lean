/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-9 [21]

Generalize Algorithm A to two numbers of `n` digits in a mixed radix system, where position `j` has the base `b_j`. The statement says that the loop with `b_j` in place of `b` returns `n` digits, each below its base, and a final carry that is `0` or `1`, and that the value of the digits plus the carry weighted by the product `b_0 b_1 ... b_(n-1)` is the sum of the values of the inputs.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex9

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (bs u v : List ℕ), u.length = bs.length → v.length = bs.length →
    List.Forall₂ (fun d b => d < b) u bs → List.Forall₂ (fun d b => d < b) v bs →
    (addMixed 0 bs u v).1.length = bs.length ∧
      List.Forall₂ (fun d b => d < b) (addMixed 0 bs u v).1 bs ∧ (addMixed 0 bs u v).2 ≤ 1 ∧
      valMixed bs (addMixed 0 bs u v).1 + bs.prod * (addMixed 0 bs u v).2 =
        valMixed bs u + valMixed bs v

end TAOCP.S4_3_1.Ex9
