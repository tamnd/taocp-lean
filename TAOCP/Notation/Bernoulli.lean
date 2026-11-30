/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Bernoulli

/-!
# Bernoulli numbers

The book uses the Bernoulli numbers with `B_1 = -1/2` (Section 1.2.11.2). Mathlib has two sequences: `bernoulli` with `B_1 = -1/2` and `bernoulli'` with `B_1 = 1/2`. The book's `B_n` is `bernoulli n`, and this file pins that choice with a check of the first values.
-/

namespace TAOCP

theorem bernoulli_zero_eq : bernoulli 0 = 1 := _root_.bernoulli_zero

/-- The sign of `B_1` is the sign that the book uses. -/
theorem bernoulli_one_eq : bernoulli 1 = -1 / 2 := _root_.bernoulli_one

theorem bernoulli_two_eq : bernoulli 2 = 1 / 6 := by
  rw [_root_.bernoulli_two]
  norm_num

end TAOCP
