/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.4-7 [M18]

Let `w > 0`, let `0 < α ≤ x ≤ α + 1 / w`, and let `u` be an integer with `0 ≤ u ≤ w`. Then `⌊u x⌋` is `⌊α u⌋` or `⌊α u⌋ + 1`. Moreover `⌊u x⌋ = ⌊α u⌋` if `u < α w` and `1 / α` is an integer. The book's text prints a letter `r` for `x` and `m` for `αw` in places. The statement follows the PDF, which has `u < α w`.

Kind: K1.
-/

namespace TAOCP.S4_4.Ex7

def statement : Prop :=
  ∀ (w : ℕ) (α x : ℚ) (u : ℕ), 0 < w → 0 < α → α ≤ x → x ≤ α + 1 / w → u ≤ w →
    (⌊(u : ℚ) * x⌋ = ⌊α * u⌋ ∨ ⌊(u : ℚ) * x⌋ = ⌊α * u⌋ + 1) ∧
    ((∃ k : ℤ, α⁻¹ = k) → (u : ℚ) < α * w → ⌊(u : ℚ) * x⌋ = ⌊α * u⌋)

end TAOCP.S4_4.Ex7
