/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.3-1 [22]

Carry the three-product identity of Karatsuba over from radix `2^n` to radix `10^n`, and use it to multiply `1234` by `2341`. The statement has two parts. The identity holds for all digit blocks and every `n`. The computation splits `1234 = 12 · 100 + 34` and `2341 = 23 · 100 + 41` into the three products `12 · 23`, `34 · 41` and `|12 - 34| · |41 - 23| = 22 · 18`, each of which is obtained from three one-digit products by the same identity at radix `10`, and the total is `2888794`.

Kind: K1.
-/

namespace TAOCP.S4_3_3.Ex1

def statement : Prop :=
  (∀ (n : ℕ) (U1 U0 V1 V0 : ℤ),
    (10 ^ n * U1 + U0) * (10 ^ n * V1 + V0) =
      (10 ^ (2 * n) + 10 ^ n) * (U1 * V1) + 10 ^ n * ((U1 - U0) * (V0 - V1)) +
        (10 ^ n + 1) * (U0 * V0)) ∧
  ((12 : ℤ) * 23 = (10 ^ 2 + 10) * (1 * 2) + 10 * ((1 - 2) * (3 - 2)) + (10 + 1) * (2 * 3)) ∧
  ((34 : ℤ) * 41 = (10 ^ 2 + 10) * (3 * 4) + 10 * ((3 - 4) * (1 - 4)) + (10 + 1) * (4 * 1)) ∧
  ((22 : ℤ) * 18 = (10 ^ 2 + 10) * (2 * 1) + 10 * ((2 - 2) * (8 - 1)) + (10 + 1) * (2 * 8)) ∧
  ((1234 : ℤ) * 2341 =
    (10 ^ 4 + 10 ^ 2) * (12 * 23) + 10 ^ 2 * ((12 - 34) * (41 - 23)) + (10 ^ 2 + 1) * (34 * 41)) ∧
  ((12 : ℤ) * 23 = 276 ∧ (34 : ℤ) * 41 = 1394 ∧ (12 - 34 : ℤ) * (41 - 23) = -396) ∧
  (1234 : ℤ) * 2341 = 2888794

end TAOCP.S4_3_3.Ex1
