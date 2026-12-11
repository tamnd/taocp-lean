/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-3 [10]

Find the number that comes after `1010101010` in the middle-square method for ten-digit decimal
numbers (`TAOCP.S3_1.msq 10 5`). The answer is `3040504030`.

Kind: K3.
-/

namespace TAOCP.S3_1.Ex3

def statement : Prop := msq 10 5 1010101010 = 3040504030

end TAOCP.S3_1.Ex3
