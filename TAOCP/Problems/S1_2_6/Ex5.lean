/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-5 [05]

Use Pascal's triangle to explain that `11 ^ 4 = 14641`. The formal core: the digits of `11 ^ 4` in base 10 are the entries of row 4 of the triangle, because `11 ^ 4 = (10 + 1) ^ 4 = ∑ C(4, k) 10 ^ k` and every entry of the row is less than 10.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex5

def statement : Prop :=
  (∑ k ∈ Finset.range 5, Nat.choose 4 k * 10 ^ k = 11 ^ 4) ∧
    Nat.digits 10 (11 ^ 4) = (List.range 5).map (Nat.choose 4)

end TAOCP.S1_2_6.Ex5
