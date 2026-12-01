/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_9

/-!
# Exercise 1.2.9-9 [M11]

In the notation of Eqs. (34) and (35), express `h_4` in terms of `S_1, S_2, S_3, S_4`. Here `S_j` is the `j`-th power sum of `x_1, ..., x_n` and `h_m` is the sum of the products of `m` of them with repetition, as in the section file. The answer is a function of the four power sums.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex9

def answer (S₁ S₂ S₃ S₄ : ℚ) : ℚ :=
  S₁ ^ 4 / 24 + S₁ ^ 2 * S₂ / 4 + S₁ * S₃ / 3 + S₂ ^ 2 / 8 + S₄ / 4

def statement : Prop :=
  ∀ (ι : Type) (s : Finset ι) (x : ι → ℚ),
    hh s x 4 = answer (powSum s x 1) (powSum s x 2) (powSum s x 3) (powSum s x 4)

end TAOCP.S1_2_9.Ex9
