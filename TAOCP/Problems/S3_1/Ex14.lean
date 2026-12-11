/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-14 [M38]

With `f` chosen as in exercise 11, find the average number of distinct final cycles, over all
starts. A cycle is counted once through its least element: a periodic `y` with `y ≤ f^[k] y` for
every `k`. The answer is `∑_{k=1}^{m} m(m-1)...(m-k+1) / (k m ^ k)`.

Kind: K3.
-/

namespace TAOCP.S3_1.Ex14

open Function

def statement : Prop :=
  ∀ m : ℕ,
    (∑ g : Fin m → Fin m,
        (Nat.card {y : Fin m // y ∈ periodicPts g ∧ ∀ k, y ≤ g^[k] y} : ℚ)) / (m : ℚ) ^ m =
      ∑ k ∈ Finset.Icc 1 m, (m.descFactorial k : ℚ) / (k * (m : ℚ) ^ k)

end TAOCP.S3_1.Ex14
