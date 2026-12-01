/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-53 [M25]

(a) Prove by induction on `m` that `∑_{k=0}^m C(r, k) C(s, n - k) (n r - (r + s) k) = (m + 1) (n - m) C(r, m + 1) C(s, n - m)`, for real `r` and `s`, an integer `n` and a natural `m`. (b) Derive `∑_{k=0}^m C(2k - 1, k) C(2n - 2k, n - k) (-1 / (2k - 1)) = ((n - m) / (2n)) C(2m, m) C(2n - 2m, n - m) + (1/2) C(2n, n)`, for a positive natural `n` and a natural `m`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex53

namespace a

def statement : Prop :=
  ∀ (r s : ℝ) (n : ℤ) (m : ℕ),
    ∑ k ∈ Finset.range (m + 1), binom r k * binom s (n - k) * ((n : ℝ) * r - (r + s) * k) =
      ((m : ℝ) + 1) * ((n : ℝ) - m) * binom r ((m : ℤ) + 1) * binom s (n - m)

end a

namespace b

def statement : Prop :=
  ∀ (n : ℕ) (m : ℕ), 1 ≤ n →
    ∑ k ∈ Finset.range (m + 1),
        binom (2 * (k : ℝ) - 1) k * binom (2 * (n : ℝ) - 2 * k) ((n : ℤ) - k) * (-1 / (2 * (k : ℝ) - 1)) =
      ((n : ℝ) - m) / (2 * n) * binom (2 * (m : ℝ)) m * binom (2 * (n : ℝ) - 2 * m) ((n : ℤ) - m) +
        1 / 2 * binom (2 * (n : ℝ)) n

end b

end TAOCP.S1_2_6.Ex53
