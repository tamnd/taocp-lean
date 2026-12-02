/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_2

/-!
# Exercise 5.4.2-13 [22]

Prove the parity rule of the perfect distributions. When the final output will be on the last tape, every other tape holds an odd number of runs. When the final output will be on some other tape, that tape holds an odd number and the other tapes an even number. The statement is for `P ≥ 1` input tapes and every level `n`, with the tapes numbered from `0` and the final tape given by `finalTape`.

Kind: K1.
-/

namespace TAOCP.S5_4_2.Ex13

def statement : Prop :=
  ∀ P n : ℕ, 0 < P →
    (TAOCP.S5_4_2.finalTape P n = P → ∀ i, i < P → Odd (TAOCP.S5_4_2.dist P n i)) ∧
      (TAOCP.S5_4_2.finalTape P n < P → ∀ i, i < P →
        (Odd (TAOCP.S5_4_2.dist P n i) ↔ i = TAOCP.S5_4_2.finalTape P n))

end TAOCP.S5_4_2.Ex13
