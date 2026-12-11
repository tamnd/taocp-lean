/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.2.4-17 [HM25]

(M. Tsuji.) The harmonic probability of a property `S(n)` of positive integers is the limit of
`(1 / H_n) ∑_{k=1}^{n} [S(k)] / k` as `n → ∞`, where `H_n = ∑_{k=1}^{n} 1 / k`. Show that the
harmonic probability of `(log₁₀ n) mod 1 < r` exists and equals `r`, for `0 ≤ r ≤ 1`. So the
leading digits of the integers obey the logarithmic law exactly in this sense. The remark that
harmonic probability extends Definition 3.5A is not stated.

Kind: K7.
-/

namespace TAOCP.S4_2_4.Ex17

open Filter Topology Real Set

def statement : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1,
    Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.Icc 1 n, (if Int.fract (logb 10 k) < r then (1 : ℝ) else 0) / k) /
          ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k)
      atTop (𝓝 r)

end TAOCP.S4_2_4.Ex17
