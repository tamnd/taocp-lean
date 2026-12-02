/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-11 [10]

Design an algorithm that compares two nonnegative numbers of `n` radix-`b` digits. The method here scans from the most significant digit and stops at the first position where the digits differ. The statement says that the result of the scan is the comparison of the two values.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex11

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b : ℕ) (u v : List ℕ), u.length = v.length → Digits b u → Digits b v →
    cmpDigits u v = compare (val b u) (val b v)

end TAOCP.S4_3_1.Ex11
