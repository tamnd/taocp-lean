/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_2

/-!
# Exercise 5.3.2-20 [20]

Show that if `M(m, n + 1) ≤ M(m + 1, n)` for all `m ≤ n`, then `M(m, n + 1) ≤ 1 + M(m, n)` for all `m ≤ n`. Here `M(m, n)` is the least height of a comparison tree that merges `m` records with `n` records.

Kind: K1.
-/

namespace TAOCP.S5_3_2.Ex20

open TAOCP.S5_3_2

def statement : Prop :=
  (∀ m n : ℕ, m ≤ n → M m (n + 1) ≤ M (m + 1) n) →
    ∀ m n : ℕ, m ≤ n → M m (n + 1) ≤ 1 + M m n

end TAOCP.S5_3_2.Ex20
