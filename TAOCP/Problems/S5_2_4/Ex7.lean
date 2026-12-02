/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_4

/-!
# Exercise 5.2.4-7 [16]

The number of passes of straight two-way merge sort on `N` records, as a function of `N`. The answer is the ceiling of the binary logarithm of `N`, written `Nat.clog 2 N`. The statement is about the bottom-up merge sort `TAOCP.S5_2_4.bsort`, which merges neighbouring runs in pairs in each pass, and about its pass count `TAOCP.S5_2_4.bpasses`.

Kind: K3.
-/

namespace TAOCP.S5_2_4.Ex7

def statement : Prop :=
  ∀ l : List ℕ, TAOCP.S5_2_4.bpasses (fun b : ℕ => b) l = Nat.clog 2 l.length

end TAOCP.S5_2_4.Ex7
