/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_1

/-!
# Exercise 5.4.1-1 [10]

The four-way merge at the start of the section takes the runs `087 503`, `170 908`, `154 426 653` and `612`. Step 4 of the merge outputs the record `426`. The statement says that the merge of these four runs is `087 154 170 426 503 612 653 908`, so that the first four records output are `087 154 170 426`, and that the fourth is `426`.

Kind: K1.
-/

namespace TAOCP.S5_4_1.Ex1

def statement : Prop :=
  (TAOCP.S5_4_1.pmerge id [[87, 503], [170, 908], [154, 426, 653], [612]]).1 =
      [87, 154, 170, 426, 503, 612, 653, 908] ∧
    (TAOCP.S5_4_1.pmerge id [[87, 503], [170, 908], [154, 426, 653], [612]]).1[3]? = some 426

end TAOCP.S5_4_1.Ex1
