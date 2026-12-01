/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-56 [20]

(The combinatorial number system.) For each `n = 0, 1, ..., 20`, find three integers `a, b, c` with `n = C(a, 3) + C(b, 2) + C(c, 1)` and `a > b > c ≥ 0`. The statement gives a triple for each `n` and says that it works. (Each triple is in fact the only one, but the exercise does not ask for that.)

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex56

/-- The triple `(a, b, c)` for each `n` up to `20`. -/
def answer : ℕ → ℕ × ℕ × ℕ
  | 0 => (2, 1, 0)
  | 1 => (3, 1, 0)
  | 2 => (3, 2, 0)
  | 3 => (3, 2, 1)
  | 4 => (4, 1, 0)
  | 5 => (4, 2, 0)
  | 6 => (4, 2, 1)
  | 7 => (4, 3, 0)
  | 8 => (4, 3, 1)
  | 9 => (4, 3, 2)
  | 10 => (5, 1, 0)
  | 11 => (5, 2, 0)
  | 12 => (5, 2, 1)
  | 13 => (5, 3, 0)
  | 14 => (5, 3, 1)
  | 15 => (5, 3, 2)
  | 16 => (5, 4, 0)
  | 17 => (5, 4, 1)
  | 18 => (5, 4, 2)
  | 19 => (5, 4, 3)
  | 20 => (6, 1, 0)
  | _ => (0, 0, 0)

def statement : Prop :=
  ∀ n : ℕ, n ≤ 20 →
    (answer n).2.2 < (answer n).2.1 ∧ (answer n).2.1 < (answer n).1 ∧
      n = (answer n).1.choose 3 + (answer n).2.1.choose 2 + (answer n).2.2.choose 1

end TAOCP.S1_2_6.Ex56
