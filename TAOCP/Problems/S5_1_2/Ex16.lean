/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_2

/-!
# Exercise 5.1.2-16 [M35]

The generating function for the inversions of the permutations of a multiset `{n₁ · x₁, n₂ · x₂, ...}` is the `z`-multinomial coefficient `[n]! / ([n₁]! [n₂]! ...)`, where `[k]! = [1] [2] ... [k]` and `[k] = 1 + z + ... + z^(k-1)`. This generalizes the generating function of the inversions of a set, Eq. 5.1.1-(8). The statement says that the generating function of the inversions of the words of length `n` with the letter counts `c`, times the product of the `q`-factorials `[c_j]!`, is `[n]!`. The words, their inversions and the `q`-factorial are in `TAOCP/V3/S5_1_2.lean`.

Kind: K1.
-/

namespace TAOCP.S5_1_2.Ex16

open TAOCP.S5_1_2

def statement : Prop :=
  ∀ (n m : ℕ) (c : Fin m → ℕ), ∑ j, c j = n → genFun n c * ∏ j, qFact (c j) = qFact n

end TAOCP.S5_1_2.Ex16
