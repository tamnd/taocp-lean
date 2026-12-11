/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.2.4-9 [HM25]

(P. Diaconis.) Start from any real function `P₀(n)` on the positive integers and average it
again and again by Eq. (9), `P_{m+1}(n) = (P_m(1) + ⋯ + P_m(n)) / n`. Show that for each fixed
`n` the values `P_m(n)` tend to `P₀(1)` as `m → ∞`. The values `P m 0` play no part.

Kind: K7.
-/

namespace TAOCP.S4_2_4.Ex9

open Filter Topology

def statement : Prop :=
  ∀ P : ℕ → ℕ → ℝ,
    (∀ m n, 1 ≤ n → P (m + 1) n = (∑ k ∈ Finset.Icc 1 n, P m k) / n) →
    ∀ n, 1 ≤ n → Tendsto (fun m => P m n) atTop (𝓝 (P 0 1))

end TAOCP.S4_2_4.Ex9
