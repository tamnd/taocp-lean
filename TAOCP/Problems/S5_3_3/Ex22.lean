/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_3

/-!
# Exercise 5.3.3-22 [24]

Kirkpatrick: when `4 · 2^k < n - 1 ≤ 5 · 2^k`, the bound `n - 3 + 2 ⌈lg (n - 1)⌉` of Hadian and Sobel for `V_3(n)` can be lowered by one. The statement is written for `n = u + 3`, so that `n - 1 = u + 2` and `n - 3 = u`: if `4 · 2^k < u + 2 ≤ 5 · 2^k` then `V_3(u + 3) + 1 ≤ u + 2 ⌈lg (u + 2)⌉`.

Kind: K1.
-/

namespace TAOCP.S5_3_3.Ex22

open TAOCP.S5_3_3

def statement : Prop :=
  ∀ k u : ℕ, 4 * 2 ^ k < u + 2 → u + 2 ≤ 5 * 2 ^ k →
    V (u + 3) 3 + 1 ≤ u + 2 * Nat.clog 2 (u + 2)

end TAOCP.S5_3_3.Ex22
