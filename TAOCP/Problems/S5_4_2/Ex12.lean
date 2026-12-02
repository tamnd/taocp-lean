/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_2

/-!
# Exercise 5.4.2-12 [M18]

Find a connection between the powers of the `5 × 5` matrix `C` with ones on the superdiagonal and in the last row, and the perfect distributions of the six-tape polyphase merge. The statement says that the last row of `C ^ n` is the level `n` distribution read from the last input tape to the first, and that row `i` of `C ^ (n + 4)` is the level `n + i` distribution read the same way.

Kind: K1.
-/

namespace TAOCP.S5_4_2.Ex12

def statement : Prop :=
  (∀ (n : ℕ) (j : Fin 5),
      (TAOCP.S5_4_2.cMat ^ n) (Fin.last 4) j = TAOCP.S5_4_2.dist 5 n (Fin.rev j : ℕ)) ∧
    ∀ (n : ℕ) (i j : Fin 5),
      (TAOCP.S5_4_2.cMat ^ (n + 4)) i j = TAOCP.S5_4_2.dist 5 (n + i) (Fin.rev j : ℕ)

end TAOCP.S5_4_2.Ex12
