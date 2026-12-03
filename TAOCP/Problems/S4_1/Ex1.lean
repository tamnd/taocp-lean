/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_1

/-!
# Exercise 4.1-1 [15]

Write each of the integers `-10, -9, ..., 9, 10` in radix `-2`.

The answer is the table `table` below, which pairs each `n` with its digit list, least
significant digit first: for example `-10` is `(1010)₋₂`, stored as `[0, 1, 0, 1]`. The statement
says that the table covers `-10, ..., 10` in order and that each entry is a representation of `n`
with digits `0` and `1` and no leading zero. By `negabinary_existsUnique` it is the only one.

Kind: K1.
-/

namespace TAOCP.S4_1.Ex1

/-- The radix `-2` digits of `-10, ..., 10`, least significant digit first. -/
def table : List (ℤ × List ℕ) :=
  [(-10, [0, 1, 0, 1]), (-9, [1, 1, 0, 1]), (-8, [0, 0, 0, 1]), (-7, [1, 0, 0, 1]),
    (-6, [0, 1, 1, 1]), (-5, [1, 1, 1, 1]), (-4, [0, 0, 1, 1]), (-3, [1, 0, 1, 1]),
    (-2, [0, 1]), (-1, [1, 1]), (0, []), (1, [1]), (2, [0, 1, 1]), (3, [1, 1, 1]),
    (4, [0, 0, 1]), (5, [1, 0, 1]), (6, [0, 1, 0, 1, 1]), (7, [1, 1, 0, 1, 1]),
    (8, [0, 0, 0, 1, 1]), (9, [1, 0, 0, 1, 1]), (10, [0, 1, 1, 1, 1])]

def statement : Prop :=
  table.map Prod.fst = (List.range 21).map (fun k : ℕ => (k : ℤ) - 10) ∧
    ∀ p ∈ table, (∀ d ∈ p.2, d < 2) ∧ NoTrail p.2 ∧ Nat.ofDigits (-2 : ℤ) p.2 = p.1

end TAOCP.S4_1.Ex1
