/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_4

/-!
# Exercise 5.2.4-14 [M24]

Write `N = 2^e₁ + 2^e₂ + ... + 2^e_t` with `e₁ > e₂ > ... > e_t ≥ 0`. The largest number of key comparisons that the bottom-up list merge sort makes on `N` records is `1 - 2^e_t + ∑ₖ (eₖ + k - 1) 2^eₖ`, the sum over `k = 1, ..., t`. The sort is `TAOCP.S5_2_4.lsort`, which sorts the first `2^k` records and the rest separately and merges, for `2^k < N ≤ 2^(k+1)`, and `TAOCP.S5_2_4.lcost` counts its comparisons. The exponents are `N.bitIndices` in increasing order, so the list is reversed to get `e₁ > ... > e_t`, and `zipIdx` numbers the places from `0`, which is `k - 1`. The formula is stated in `ℤ`, where `1 - 2^e_t` can be negative.

Kind: K3.
-/

namespace TAOCP.S5_2_4.Ex14

def statement : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    IsGreatest {c : ℤ | ∃ l : List ℕ, l.length = N ∧ (TAOCP.S5_2_4.lcost (fun b : ℕ => b) l : ℤ) = c}
      (1 - 2 ^ (N.bitIndices.headD 0) +
        ((N.bitIndices.reverse.zipIdx).map
          (fun p : ℕ × ℕ => ((p.1 + p.2 : ℕ) : ℤ) * 2 ^ p.1)).sum)

end TAOCP.S5_2_4.Ex14
