/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-7 [08]

Run the coupon collector's test, Algorithm C, with `d = 3` and `n = 7` on the digit sequence `1101221022120202001212201010201121`. What are the lengths of the seven segments? The answer is `5, 3, 5, 6, 5, 5, 4`. The algorithm is `couponLengths`, which cuts off a segment as soon as it contains all `d` values. The sequence has 34 digits, as printed in the book, and the seven segments use the first 33.

Kind: K1.
-/

namespace TAOCP.S3_3_2.Ex7

def statement : Prop :=
  couponLengths 3 7 [1, 1, 0, 1, 2, 2, 1, 0, 2, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 2, 1, 2, 2, 0, 1,
    0, 1, 0, 2, 0, 1, 1, 2, 1] = [5, 3, 5, 6, 5, 5, 4]

end TAOCP.S3_3_2.Ex7
