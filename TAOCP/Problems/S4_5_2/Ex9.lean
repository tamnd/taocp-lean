/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_2

/-!
# Exercise 4.5.2-9 [18]

Find `gcd(31408, 2718)`, and find integers `m` and `n` with `31408 m + 2718 n = gcd(31408, 2718)`. The statement is about the extended algorithm `TAOCP.S4_5_2.extGcd`: it returns the triple `(302, 2, -23)`, so the greatest common divisor is `302` and `31408 * 2 - 2718 * 23 = 302`. The cofactors are those of Mathlib's `Nat.gcdA` and `Nat.gcdB`, which the solution checks.

Kind: K3.
-/

namespace TAOCP.S4_5_2.Ex9

def statement : Prop :=
  Nat.gcd 31408 2718 = 302 ∧ extGcd 31408 2718 = (302, 2, -23)

end TAOCP.S4_5_2.Ex9
