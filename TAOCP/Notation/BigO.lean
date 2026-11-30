/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Knuth's O with explicit constants

The book defines `f(n) = O(g(n))` to mean that there are constants `M` and `n₀` with `|f(n)| ≤ M |g(n)|` for all `n ≥ n₀` (Section 1.2.11.1). In Lean an equation `f = g + O(h)` becomes `(f - g) =O[atTop] h` with `Asymptotics.IsBigO`. When the book gives the constants, or when the constant must be uniform in a second variable, the statement uses `TAOCP.BigOWith` with the constants written out.
-/

open Filter Asymptotics

namespace TAOCP

/-- `BigOWith M n₀ f g`: `|f n| ≤ M |g n|` for every `n ≥ n₀`. -/
def BigOWith (M : ℝ) (n₀ : ℕ) (f g : ℕ → ℝ) : Prop :=
  ∀ n, n₀ ≤ n → |f n| ≤ M * |g n|

/-- The bridge to Mathlib: explicit constants give `f =O[atTop] g`. -/
theorem BigOWith.isBigO {M : ℝ} {n₀ : ℕ} {f g : ℕ → ℝ} (h : BigOWith M n₀ f g) :
    f =O[atTop] g :=
  IsBigO.of_bound M (eventually_atTop.2 ⟨n₀, fun n hn => by
    simpa only [Real.norm_eq_abs] using h n hn⟩)

end TAOCP
