/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_4

/-!
# Exercise 5.4.4-2 [20]

In a table like (1), the rows are the perfect polyphase distributions of Section 5.4.2 with the
tapes permuted in some way from level to level. Do the columns never decrease, or can a tape need
fewer runs at a higher level? The answer is that they never decrease, whatever the permutations:
every count of level `n` is at most every count of a higher level `m`.

Kind: K2.
-/

namespace TAOCP.S5_4_4.Ex2

open TAOCP.S5_4_2 in
def statement : Prop :=
  ∀ P : ℕ, 0 < P → ∀ n m : ℕ, n < m → ∀ i j : ℕ, i < P → j < P → dist P n i ≤ dist P m j

end TAOCP.S5_4_4.Ex2
