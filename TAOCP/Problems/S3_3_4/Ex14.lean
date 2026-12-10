/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-14 [24]

Run Algorithm S by hand with `m = 100`, `a = 41` and `T = 3`. Its outputs are `ν_2² = 50`
(at `±(-5, 5)`) and `ν_3² = 6` (at `±(1, -2, 1)`).

Kind: K5.
-/

namespace TAOCP.S3_3_4.Ex14

open TAOCP.S3_3_4

def statement : Prop :=
  nuSq 100 41 2 = 50 ∧ nuSq 100 41 3 = 6

end TAOCP.S3_3_4.Ex14
