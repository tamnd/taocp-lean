/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Knuth's O, Ω and Θ with explicit constants

The book defines `f(n) = O(g(n))` to mean that there are constants `M` and `n₀` with `|f(n)| ≤ M |g(n)|` for all `n ≥ n₀` (Section 1.2.11.1). In Lean an equation `f = g + O(h)` becomes `(f - g) =O[atTop] h` with `Asymptotics.IsBigO`. When the book gives the constants, or when the constant must be uniform in a second variable, the statement uses `TAOCP.BigOWith` with the constants written out.

The book also uses `f(n) = Ω(g(n))` when there are constants `L > 0` and `n₀` with `|f(n)| ≥ L |g(n)|` for all `n ≥ n₀`, and `f(n) = Θ(g(n))` when both hold (Section 1.2.11.1). These are `TAOCP.BigOmegaWith` and `TAOCP.ThetaWith`. The bridges are `g =O[atTop] f` and `Asymptotics.IsTheta`.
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

/-- `BigOmegaWith L n₀ f g`: `L |g n| ≤ |f n|` for every `n ≥ n₀`. -/
def BigOmegaWith (L : ℝ) (n₀ : ℕ) (f g : ℕ → ℝ) : Prop :=
  ∀ n, n₀ ≤ n → L * |g n| ≤ |f n|

/-- The bridge to Mathlib: with `L > 0`, `f = Ω(g)` gives `g =O[atTop] f`. -/
theorem BigOmegaWith.isBigO {L : ℝ} {n₀ : ℕ} {f g : ℕ → ℝ} (hL : 0 < L)
    (h : BigOmegaWith L n₀ f g) : g =O[atTop] f :=
  IsBigO.of_bound L⁻¹ (eventually_atTop.2 ⟨n₀, fun n hn => by
    simp only [Real.norm_eq_abs]
    rw [inv_mul_eq_div, le_div_iff₀ hL]
    linarith [h n hn]⟩)

/-- `ThetaWith L M n₀ f g`: both bounds hold from `n₀` on. -/
def ThetaWith (L M : ℝ) (n₀ : ℕ) (f g : ℕ → ℝ) : Prop :=
  BigOmegaWith L n₀ f g ∧ BigOWith M n₀ f g

/-- The bridge to Mathlib: with `L > 0`, `f = Θ(g)` gives `f =Θ[atTop] g`. -/
theorem ThetaWith.isTheta {L M : ℝ} {n₀ : ℕ} {f g : ℕ → ℝ} (hL : 0 < L)
    (h : ThetaWith L M n₀ f g) : f =Θ[atTop] g :=
  ⟨h.2.isBigO, h.1.isBigO hL⟩

end TAOCP
