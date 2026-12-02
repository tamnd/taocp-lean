/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_1

/-!
# Exercise 6.2.1-8(a) [M20]

The uniform binary search uses a table of increments, where the `j`-th increment is `δⱼ = ⌊(N + 2^(j-1)) / 2^j⌋`. What do the increments `δ₁, ..., δ_{⌊lg N⌋+2}` add up to? The statement says that the sum is `N`, for every `N`. Here `TAOCP.S6_2_1.delta N j` is the increment, and the exponent `j - 1` does not truncate since `j ≥ 1` on the range of the sum. Part (b), the least and greatest probe of step C2, is not stated.

Kind: K3.
-/

namespace TAOCP.S6_2_1.Ex8

def statement : Prop :=
  ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 (Nat.log 2 N + 2), delta N j = N

end TAOCP.S6_2_1.Ex8
