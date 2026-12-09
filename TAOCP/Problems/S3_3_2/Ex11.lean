/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-11 [00]

The example (9) shows the runs up of `1 2 9 8 5 3 6 7 0 4`. What are its runs down? The answer is `1 | 2 | 9 8 5 3 | 6 | 7 0 | 4`. The function `runsBy r` cuts a list into maximal blocks in which each value is related to the next one by `r`, and runs down use `r a b = (b < a)`.

Kind: K1.
-/

namespace TAOCP.S3_3_2.Ex11

def statement : Prop :=
  runsBy (fun a b => decide (b < a)) [1, 2, 9, 8, 5, 3, 6, 7, 0, 4] =
    [[1], [2], [9, 8, 5, 3], [6], [7, 0], [4]]

end TAOCP.S3_3_2.Ex11
