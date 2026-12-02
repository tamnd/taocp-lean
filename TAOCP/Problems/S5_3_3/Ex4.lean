/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_3

/-!
# Exercise 5.3.3-4 [M25]

The number of comparisons needed to find the `t` largest of `n` records in order satisfies `W_t(n) ≥ n - t + ⌈lg n^(t-1)⌉`. The statement is written with `t = r + 1`, so that `t - 1 = r` and the left side carries `t` instead of an `ℕ` subtraction: `W_{r+1}(n) + r + 1 ≥ n + ⌈lg n^r⌉` for `r + 1 ≤ n`.

Kind: K1.
-/

namespace TAOCP.S5_3_3.Ex4

open TAOCP.S5_3_3

def statement : Prop :=
  ∀ n r : ℕ, r + 1 ≤ n → n + Nat.clog 2 (n ^ r) ≤ W n (r + 1) + r + 1

end TAOCP.S5_3_3.Ex4
