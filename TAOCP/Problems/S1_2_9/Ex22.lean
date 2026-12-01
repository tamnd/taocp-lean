/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-22 [M21]

Find a generating function `G(z)` with `[z^n] G(z) = ∑ C(r, k_0) C(r, k_1) C(r, k_2) ...`, where the sum is over all `k_0 + 2 k_1 + 4 k_2 + 8 k_3 + ... = n`. Here `r` is any complex number. This is about formal power series. The sum is the coefficient of `z^n` in the product of the series `(1 + z^(2^j))^r` for `j ≥ 0`, and the product of the `1 + z^(2^j)` is `1 / (1 - z)`. So the answer is `1 / (1 - z)^r`. It is given as the binomial series of `(1 + u)^(-r)` with `u = -z`, whose coefficients are `C(-r, n) (-1)^n`. Only the `k_j` with `j ≤ n` can be nonzero, and each is at most `n`, so the statement takes the sum over these.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex22

/-- The series `(1 - z)^(-r)`. -/
noncomputable def answer (r : ℂ) : ℂ⟦X⟧ := rescale (-1 : ℂ) (binomialSeries ℂ (-r))

def statement : Prop :=
  ∀ (r : ℂ) (n : ℕ), coeff n (answer r) =
    ∑ k ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (n + 1)).filter
        (fun k => ∑ j : Fin (n + 1), 2 ^ (j : ℕ) * k j = n),
      ∏ j : Fin (n + 1), Ring.choose r (k j)

end TAOCP.S1_2_9.Ex22
