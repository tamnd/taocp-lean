/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_2

/-!
# Exercise 3.4.2-9 [12]

Let `n = 3`. Algorithm R is applied to a file of 20 records numbered 1 to 20, and the random numbers of step R3 are `4, 1, 6, 7, 5, 3, 5, 11, 11, 3, 7, 9, 3, 11, 4, 5, 4`, one for each of the records 4 to 20. Which records go into the reservoir, and which are in the final sample? The answer is that the reservoir receives the records 1, 2, 3, 5, 9, 13 and 16 in this order, and the final sample is the records 2, 5 and 16. The statement runs `runR` on these numbers.

Kind: K3.
-/

namespace TAOCP.S3_4_2.Ex9

open TAOCP.S3_4_2

def statement : Prop :=
  let r := runR 3 3 id [1, 2, 3] [4, 1, 6, 7, 5, 3, 5, 11, 11, 3, 7, 9, 3, 11, 4, 5, 4]
  r.2 = [1, 2, 3, 5, 9, 13, 16] ∧ sample 3 r.1 = {2, 5, 16}

end TAOCP.S3_4_2.Ex9
