/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_5

/-!
# Exercise 5.2.5-11 [16]

The sixteen numbers of Table 1 (`TAOCP.S5_2_5.table1`) have 41 inversions. Count the inversions that remain when the radix sort with `M = 10` omits pass 1 and sorts only on the tens and hundreds digits, and when it omits passes 1 and 2 and sorts only on the hundreds digit. The answers are 0 and 5. The statement gives all three counts: 41, 0 and 5.

Kind: K3.
-/

namespace TAOCP.S5_2_5.Ex11

def statement : Prop :=
  TAOCP.S5_2_1.invs (fun x : ℕ => x) TAOCP.S5_2_5.table1 = 41 ∧
    TAOCP.S5_2_1.invs (fun x : ℕ => x) (TAOCP.S5_2_5.radixPasses 10 [1, 2] id TAOCP.S5_2_5.table1) = 0 ∧
    TAOCP.S5_2_1.invs (fun x : ℕ => x) (TAOCP.S5_2_5.radixPasses 10 [2] id TAOCP.S5_2_5.table1) = 5

end TAOCP.S5_2_5.Ex11
