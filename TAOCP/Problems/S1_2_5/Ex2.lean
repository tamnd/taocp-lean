/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-2 [10]

In the notation of Eq. (2), the number `p_n^(k)` of ways to choose `k` of `n` objects and arrange them in a row is `n (n-1) ... (n-k+1)`. Show that `p_n^(n-1) = p_n^(n)` for `n ≥ 1`, and explain why. The statement counts the arrangements as injections of `Fin k` into `Fin n` and writes `n = m + 1`. It states the equality of the two counts. The explanation (the last object is forced) is in the handbook.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex2

def statement : Prop :=
  ∀ m : ℕ, Fintype.card (Fin m ↪ Fin (m + 1)) = Fintype.card (Fin (m + 1) ↪ Fin (m + 1))

end TAOCP.S1_2_5.Ex2
