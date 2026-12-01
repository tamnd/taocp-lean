/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-20 [HM22]

Let `f(x) = ∑ a_k x^k`, and suppose that this series converges at `x₀` with sum `F = f(x₀)`. Show that `∑ a_k x₀^k H_k` equals `∫₀¹ (f(x₀) - f(x₀ y)) / (1 - y) dy`. Both series are limits of their partial sums, so they may converge only conditionally. For `0 ≤ y < 1` the series `f(x₀ y)` converges absolutely, and the statement writes it as a `tsum`. The integral is improper at `y = 1`: it is the limit of the integral from 0 to `t` as `t` tends to 1 from below.

The convergence of `f` at `x₀` alone does not make the left side converge. For `a_k = (-1)^k / ln (k + 2)` and `x₀ = 1` the series `f(1)` converges, but the terms `a_k H_k` do not tend to 0. So the statement also assumes that `∑ a_k x₀^k H_k` converges, with sum `S`, and then shows that the integral is `S`.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_7.Ex20

def statement : Prop :=
  ∀ (a : ℕ → ℝ) (x₀ F S : ℝ),
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k * x₀ ^ k) atTop (𝓝 F) →
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k * x₀ ^ k * ((harmonic k : ℚ) : ℝ)) atTop (𝓝 S) →
    Tendsto (fun t : ℝ => ∫ y in (0 : ℝ)..t, (F - ∑' k : ℕ, a k * (x₀ * y) ^ k) / (1 - y))
      (𝓝[<] 1) (𝓝 S)

end TAOCP.S1_2_7.Ex20
