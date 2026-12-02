/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-17 [M20]

In the setting of Fig. 6 of the section, assume `v_(n-1) ≥ ⌊b / 2⌋` and `u < b v`. Show that if the leading digit `u_n` of `u` equals `v_(n-1)`, then `q = b - 1` or `q = b - 2`. Here `u` is the number with the leading digits `u_n = v_(n-1)` and `u_(n-1)` followed by a tail `ur` of `k` digits, so `u = (v_(n-1) b + u_(n-1)) b ^ k + ur`, and `v` is the number with leading digit `v_(n-1)` followed by a tail `vr` of `k` digits, with `k = n - 1`. The quotient `q` is the integer division `u / v` of `ℤ`, which is the floor because `v` is positive.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex17

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b : ℤ) (k : ℕ) (un1 ur vt vr : ℤ), 2 ≤ b → 0 ≤ un1 → 0 ≤ ur → ur < b ^ k →
    b / 2 ≤ vt → 0 ≤ vr → vr < b ^ k →
    withTail b k (vt * b + un1) ur < b * withTail b k vt vr →
    withTail b k (vt * b + un1) ur / withTail b k vt vr = b - 1 ∨
      withTail b k (vt * b + un1) ur / withTail b k vt vr = b - 2

end TAOCP.S4_3_1.Ex17
