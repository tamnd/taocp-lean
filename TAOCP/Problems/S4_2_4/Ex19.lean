/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_4

/-!
# Exercise 4.2.4-19 [HM25]

(R. L. Duncan.) Show that the leading digits of the Fibonacci numbers obey the logarithmic law:
for `1 ≤ r ≤ 10`, the probability `Pr(10 f_{F_n} < r)` in the sense of Definition 3.5A is
`log₁₀ r`. That is, the fraction of `n < N` with `10 f < r` for `f = TAOCP.S4_2_4.frac 10 F_n`
tends to `log₁₀ r` as `N → ∞`. The first values are checked in the section file
(`TAOCP.S4_2_4.count_fib_lead_one`).

Kind: K7.
-/

namespace TAOCP.S4_2_4.Ex19

open Filter Topology Real Set

def statement : Prop :=
  ∀ r ∈ Icc (1 : ℝ) 10,
    Tendsto (fun N : ℕ =>
        (((Finset.range N).filter (fun n => 10 * frac 10 (Nat.fib n) < r)).card : ℝ) / N)
      atTop (𝓝 (logb 10 r))

end TAOCP.S4_2_4.Ex19
