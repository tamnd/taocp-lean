/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-1 [05]

The section proves a statement `P(n)` for all positive integers by induction. The exercise asks how the method changes when `n` starts at 0. The formal core is the principle itself: if `P(0)` holds, and `P(0)`, ..., `P(n)` together imply `P(n+1)` for every `n ≥ 0`, then `P(n)` holds for every natural number `n`.

Kind: K1.
-/

namespace TAOCP.S1_2_1.Ex1

def statement : Prop :=
  ∀ P : ℕ → Prop, P 0 → (∀ n, (∀ k, k ≤ n → P k) → P (n + 1)) → ∀ n, P n

end TAOCP.S1_2_1.Ex1
