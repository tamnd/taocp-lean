/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_3

/-!
# Exercise 5.4.3-6 [M20]

Find a `5 × 5` matrix `Q` such that for every `n ≥ 0` the first row of `Q ^ n` holds the six-tape cascade numbers of level `n`, that is, the run counts of the five tapes in the perfect distribution of level `n`. The entries are taken in the natural numbers, and the tapes are numbered from `0`.

Kind: K1.
-/

namespace TAOCP.S5_4_3.Ex6

open TAOCP.S5_4_3 in
def statement : Prop :=
  ∃ Q : Matrix (Fin 5) (Fin 5) ℕ, ∀ (n : ℕ) (i : Fin 5), (Q ^ n) 0 i = cdist 5 n i

end TAOCP.S5_4_3.Ex6
