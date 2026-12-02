/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.3-9 [M15]

Let `ω` be a complex number with `ω ^ K = 1`, and replace `ω` by `ω ^ q` for a fixed integer `q` in the transform `û_s = ∑_j ω ^ (s j) u_j`. The relation asked for is that the result at index `s` equals the ordinary transform at index `(q s) mod K`. Here `ω ^ q` is an integer power in the units of `ℂ`, and `ω ≠ 0` follows from `ω ^ K = 1` with `K > 0`. The integer remainder `(q s) mod K` is the nonnegative one, since `K > 0`.

Kind: K1.
-/

namespace TAOCP.S4_3_3.Ex9

def statement : Prop :=
  ∀ (K : ℕ), 0 < K → ∀ (ω : ℂ), ω ^ K = 1 → ∀ (u : ℕ → ℂ) (q : ℤ) (s : ℕ),
    ∑ j ∈ Finset.range K, (ω ^ q) ^ (s * j) * u j =
      ∑ j ∈ Finset.range K, ω ^ ((q * s) % (K : ℤ) * j) * u j

end TAOCP.S4_3_3.Ex9
