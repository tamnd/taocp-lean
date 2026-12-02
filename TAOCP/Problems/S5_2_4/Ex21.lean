/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_4

/-!
# Exercise 5.2.4-21 [22]

Counting inversions while sorting. A merge sort is extended so that it also computes the number of inversions of the input. The statement is about the top-down merge sort: `TAOCP.S5_2_4.msortInv` adds, each time a record of the second list is output before the rest of the first list, the length of that rest. The total is the number of inversions of the input list, as defined in Section 5.2.1, and the sorted output is the list `TAOCP.S5_2_4.msort`, which is increasing and a permutation of the input.

Kind: K3.
-/

namespace TAOCP.S5_2_4.Ex21

def statement : Prop :=
  ∀ l : List ℕ,
    TAOCP.S5_2_4.msortInv (fun b : ℕ => b) l = TAOCP.S5_2_1.invs (fun b : ℕ => b) l ∧
      (TAOCP.S5_2_4.msort (fun b : ℕ => b) l).Pairwise (· ≤ ·) ∧
      (TAOCP.S5_2_4.msort (fun b : ℕ => b) l).Perm l

end TAOCP.S5_2_4.Ex21
