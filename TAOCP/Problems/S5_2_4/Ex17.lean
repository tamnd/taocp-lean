/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_4

/-!
# Exercise 5.2.4-17 [20]

Online merge sort (J. McCarthy). When `N` records have arrived, they lie in sorted subfiles whose sizes are the powers of two of the binary form of `N`. The statement is that a new record can be added so that this holds for `N + 1`. The state is a list of sorted subfiles, newest first. `TAOCP.S5_2_4.onlineAdd` puts the new record in a subfile of its own, and merges the two newest subfiles while they have equal size, the older one first. After the records of any list have arrived, in order, the sizes of the subfiles are `2^e` for the places `e` of the one bits of the length, smallest first (`Nat.bitIndices`), each subfile has increasing keys, and the subfiles together hold a permutation of the records.

Kind: K3.
-/

namespace TAOCP.S5_2_4.Ex17

def statement : Prop :=
  ∀ l : List ℕ,
    ((TAOCP.S5_2_4.onlineState (fun b : ℕ => b) l).map List.length =
        l.length.bitIndices.map (fun e => 2 ^ e)) ∧
      (∀ r ∈ TAOCP.S5_2_4.onlineState (fun b : ℕ => b) l, r.Pairwise (· ≤ ·)) ∧
      (TAOCP.S5_2_4.onlineState (fun b : ℕ => b) l).flatten.Perm l

end TAOCP.S5_2_4.Ex17
