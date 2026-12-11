/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.2.4-7 [HM28]

Show that no distribution function `F` satisfies Eq. (5),
`∑_m (F(b ^ m r) - F(b ^ m)) = log_b r` with `m` over all integers, for every integer base
`b ≥ 2` and every real `r` with `1 ≤ r ≤ b`. Here a distribution function of positive data is a
nondecreasing `F` with `F(u) → 0` as `u → 0` from above and `F(u) → 1` as `u → ∞`, and Eq. (5)
is read as a convergent sum (`HasSum`).

Kind: K7.
-/

namespace TAOCP.S4_2_4.Ex7

open Filter Topology Real

def statement : Prop :=
  ¬ ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F (𝓝[>] 0) (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
    ∀ b : ℕ, 2 ≤ b → ∀ r : ℝ, 1 ≤ r → r ≤ b →
      HasSum (fun m : ℤ => F ((b : ℝ) ^ m * r) - F ((b : ℝ) ^ m)) (logb b r)

end TAOCP.S4_2_4.Ex7
