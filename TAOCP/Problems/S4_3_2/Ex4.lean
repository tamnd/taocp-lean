/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_2

/-!
# Exercise 4.3.2-4 [20]

Carry the greedy choice (13) of odd moduli below `100` further: after `99, 97, 95, 91, 89, 83`,
which moduli come next? `TAOCP.S4_3_2.greedy 100` runs the choice to the end, and the statement
gives the whole list. It stops at `17`: every odd number from `3` to `15` shares a prime factor with
`99`, `95` or `91`.

Kind: K3.
-/

namespace TAOCP.S4_3_2.Ex4

def statement : Prop :=
  TAOCP.S4_3_2.greedy 100 =
    [99, 97, 95, 91, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 17]

end TAOCP.S4_3_2.Ex4
