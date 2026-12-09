/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_5

/-!
# Exercise 5.4.5-3 [29]

Chart the work of Algorithm B on three tapes with nine initial runs, find the place where it is
clearly wasteful, and correct the algorithm there.

The chart is `TAOCP.S5_4_5.algB_nine`. The statement is the waste: the operations of Algorithm B
can be cut after some point and finished differently, so that the nine runs are still sorted at
a lower cost. The correction of the algorithm (a new step for the ending) is not stated.

Kind: K3.
-/

namespace TAOCP.S5_4_5.Ex3

def statement : Prop :=
  ∃ k os s, exec 3 ((opsB 2 9).take k ++ os) (St.init 9) = some s ∧ Sorted 3 9 s ∧
    s.cost < costB 2 9

end TAOCP.S5_4_5.Ex3
