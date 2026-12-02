/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_3

/-!
# Exercise 5.3.3-3 [20]

Selecting the `t`-th largest of `n` records takes strictly more comparisons than selecting the `t`-th largest of `n - 1` records, and the same holds for finding the `t` largest in order, for `1 ≤ t < n`. The statement is written for `m = n - 1` and `m + 1` records, with `1 ≤ t ≤ m`, so that no subtraction occurs.

Kind: K1.
-/

namespace TAOCP.S5_3_3.Ex3

open TAOCP.S5_3_3

def statement : Prop :=
  ∀ m t : ℕ, 1 ≤ t → t ≤ m → V m t < V (m + 1) t ∧ W m t < W (m + 1) t

end TAOCP.S5_3_3.Ex3
