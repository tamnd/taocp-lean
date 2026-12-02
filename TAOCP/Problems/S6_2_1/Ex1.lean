/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_1

/-!
# Exercise 6.2.1-1 [21]

When a binary search ends without finding the key, what is known about the final range? The statement says that the range is empty, that the key lies strictly between the two keys on either side of the gap, and that the artificial keys beyond both ends of the table play no part. In the model of `TAOCP.S6_2_1.search` the table is `K 1, ..., K N` and the state is `(a, u)` with `l = a + 1`. A failed search of the table ends with `a = u`, which is the book's `u = l - 1`. The key is above `K u` unless `u = 0`, and below `K (u + 1)` unless `u = N`. No order on the table is assumed.

Kind: K3.
-/

namespace TAOCP.S6_2_1.Ex1

def statement : Prop :=
  ∀ (K : ℕ → ℝ) (k : ℝ) (N : ℕ), (search K k 0 N).found = none →
    (search K k 0 N).lo = (search K k 0 N).hi ∧
      ((search K k 0 N).lo = 0 ∨ K (search K k 0 N).lo < k) ∧
      ((search K k 0 N).hi = N ∨ k < K ((search K k 0 N).hi + 1))

end TAOCP.S6_2_1.Ex1
