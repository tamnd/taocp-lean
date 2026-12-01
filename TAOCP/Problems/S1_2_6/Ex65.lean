/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-65 [HM35]

Prove Eqs. (59) and (60). For each natural `k` the Stirling numbers `{n, n - k}` and `[n, n - k]`, as functions of the natural number `n ≥ k`, are the values of polynomials in `n`, and these polynomials define `{r, r - k}` and `[r, r - k]` for complex `r`. The falling power of `z` with complex exponent `w` is `Γ(z + 1) / Γ(z - w + 1)`. Eq. (59): for complex `r` and `Re z > 0`, the series `∑_{k ≥ 0} {r, r - k} z ^ (falling r - k)` converges to `z ^ r`. Eq. (60): for natural `m`, the falling power of `z` with exponent `r` is `∑_{k=0}^m [r, r - k] (-1) ^ k z ^ (r - k) + O(z ^ (r - m - 1))` as `z` tends to infinity. The book does not name the region in which `z` grows; the statement takes the half plane `Re z > 0`, where Eq. (59) holds. The statement takes any two families of polynomials that agree with the Stirling numbers at the natural numbers, and the powers of `z` are principal powers.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex65

open Filter Topology

/-- The falling power of `z` with complex exponent `w`, `Γ(z + 1) / Γ(z - w + 1)`. At a pole of the denominator Mathlib's `Complex.Gamma` is `0`, so the quotient is `0`, which is the limiting value. -/
noncomputable def fallingC (z w : ℂ) : ℂ := Complex.Gamma (z + 1) / Complex.Gamma (z - w + 1)

/-- In `n - k` the subtraction on `ℕ` does not truncate, because `k ≤ n`. -/
def statement : Prop :=
  ∀ P Q : ℕ → Polynomial ℂ,
    (∀ k n : ℕ, k ≤ n → (P k).eval (n : ℂ) = stirling2 n (n - k)) →
    (∀ k n : ℕ, k ≤ n → (Q k).eval (n : ℂ) = stirling1 n (n - k)) →
    (∀ r z : ℂ, 0 < z.re →
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (P k).eval r * fallingC z (r - k)) atTop
        (𝓝 (z ^ r))) ∧
    ∀ (r : ℂ) (m : ℕ),
      (fun z : ℂ => fallingC z r - ∑ k ∈ Finset.range (m + 1), (Q k).eval r * (-1) ^ k * z ^ (r - k))
        =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}] fun z : ℂ => z ^ (r - m - 1)

end TAOCP.S1_2_6.Ex65
