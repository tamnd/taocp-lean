/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_3

/-!
# Exercise 5.3.3-12 [21]

Hadian and Sobel: selecting the fifth largest of `n` records takes at most two comparisons more than selecting the fifth largest of `n - 1` records, `V_5(n) ≤ V_5(n - 1) + 2`. The statement is written for `m = n - 1` records with `m ≥ 5`, so that no subtraction occurs.

Kind: K1.
-/

namespace TAOCP.S5_3_3.Ex12

open TAOCP.S5_3_3

def statement : Prop :=
  ∀ m : ℕ, 5 ≤ m → V (m + 1) 5 ≤ V m 5 + 2

end TAOCP.S5_3_3.Ex12
