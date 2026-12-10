/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3

/-!
# Exercise 3.3.3-4 [M19]

Take `m = 10^10` and a full-period linear congruential generator whose multiplier has potency `10`. What is the largest possible value of `d = gcd(a - 1, m)`, the quantity of Theorem P? The answer is `2^10 · 5 = 5120`.

For `m = 10^10` the full-period conditions on the multiplier (Theorem 3.2.1.2A) say that `a - 1` is a multiple of `2`, `5` and `4`, that is of `20`. The hypothesis `1 ≤ a` keeps `a - 1` from truncating.

Kind: K3.
-/

namespace TAOCP.S3_3_3.Ex4

open TAOCP.S3_2_1_3

def answer : ℕ := 5120

def statement : Prop :=
  IsGreatest {d : ℕ | ∃ a : ℕ, 1 ≤ a ∧ 20 ∣ a - 1 ∧ potency (10 ^ 10) a = 10 ∧
    d = Nat.gcd (a - 1) (10 ^ 10)} answer

end TAOCP.S3_3_3.Ex4
