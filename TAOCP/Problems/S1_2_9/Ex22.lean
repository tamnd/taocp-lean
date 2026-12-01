/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-22 [M21]

Find a generating function `G(z)` with `[z^n] G(z) = ∑ C(r, k_0) C(r, k_1) C(r, k_2) ...` over all `k_0 + 2 k_1 + 4 k_2 + 8 k_3 + ... = n`. This is about formal power series with a natural `r`. The generating function is `1 / (1 - z)^r`, because the product of `(1 + z^(2^j))` is `1 / (1 - z)`. The statement gives the series by its coefficients, `C(n + r - 1, n)` as `Nat.multichoose r n`, says that it times `(1 - z)^r` is `1`, and says that its coefficient is the sum. Only the `k_j` with `j ≤ n` can be nonzero, and each is at most `n`.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex22

noncomputable def answer (r : ℕ) : ℚ⟦X⟧ := ogf (fun n => (Nat.multichoose r n : ℚ))

def statement : Prop :=
  ∀ r : ℕ, answer r * (1 - X) ^ r = 1 ∧
    ∀ n : ℕ, coeff n (answer r) =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (n + 1)).filter
          (fun k => ∑ j : Fin (n + 1), 2 ^ (j : ℕ) * k j = n),
        ∏ j : Fin (n + 1), (r.choose (k j) : ℚ)

end TAOCP.S1_2_9.Ex22
