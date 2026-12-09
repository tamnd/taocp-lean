/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_5

/-!
# Exercise 5.4.5-4 [21]

Step B3 of Algorithm B sets `A[l, q]` and `A[l, r]` to negative values. Show that one of the two
assignments is never needed, since the entry it sets is never read.

The statement: for one of the two assignments (`c = true` for `A[l, q]`, `c = false` for
`A[l, r]`), replacing the value by any `v`, or dropping the assignment (`v = none`), gives the
same complete sequences of operations on tapes, for every `T = P + 1 ≥ 3` and every number `S`
of initial runs.

Kind: K2.
-/

namespace TAOCP.S5_4_5.Ex4

def statement : Prop :=
  ∃ c : Bool, ∀ P S : ℕ, 2 ≤ P → ∀ v : Option ℤ, ∀ L : List Op,
    (∃ n b, runB P (if c then v else some (-1)) (if c then some (-2) else v) n
        (BSt.init P S) = some b ∧ b.log = L) ↔
      (∃ n b, algB P S n = some b ∧ b.log = L)

end TAOCP.S5_4_5.Ex4
