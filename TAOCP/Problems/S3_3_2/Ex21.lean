/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-21 [19]

Which value `f` does Algorithm P compute for the ordering `(1, 2, 9, 8, 5, 3, 6, 7, 0, 4)`? The answer is `886862`. The algorithm is `algP` on a list of natural numbers: it repeatedly takes the largest of the first `r` values, at position `s`, sets `f ← r f + s - 1`, exchanges it with the value at position `r`, and decreases `r`.

Kind: K1.
-/

namespace TAOCP.S3_3_2.Ex21

def statement : Prop :=
  algP [1, 2, 9, 8, 5, 3, 6, 7, 0, 4] = 886862

end TAOCP.S3_3_2.Ex21
