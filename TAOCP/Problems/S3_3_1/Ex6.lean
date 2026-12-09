/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-6 [M20]

For a fixed `x`, find the probability distribution of the value `F_n(x)` of the empirical distribution function (10) for `n` independent observations with the distribution function `F`, and its mean and standard deviation. The statement uses a finite model: each observation is `X a` for an outcome `a` of a finite type with the probabilities `p a`, so `F(x)` is the total probability of the outcomes with `X a ≤ x`, and the `n` observations have the joint probability `weight p ω`. It says that `F_n(x) = s/n` with probability `C(n, s) F(x)^s (1 - F(x))^(n - s)` for `0 ≤ s ≤ n` (the subtraction `n - s` does not truncate since `s ≤ n`), that the mean is `F(x)`, and that the variance is the square of `√(F(x) (1 - F(x)) / n)`.

Kind: K1.
-/

namespace TAOCP.S3_3_1.Ex6

def statement : Prop :=
  ∀ {α : Type} [Fintype α] (p X : α → ℝ) (x : ℝ) (n : ℕ),
    (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → 0 < n →
    let F := ∑ a ∈ Finset.univ.filter (fun a => X a ≤ x), p a
    (∀ s ≤ n, ∑ ω : Fin n → α,
        (if empirical (fun i => X (ω i)) x = (s : ℝ) / n then weight p ω else 0) =
          n.choose s * F ^ s * (1 - F) ^ (n - s)) ∧
    ∑ ω : Fin n → α, empirical (fun i => X (ω i)) x * weight p ω = F ∧
    ∑ ω : Fin n → α, (empirical (fun i => X (ω i)) x - F) ^ 2 * weight p ω =
      √(F * (1 - F) / n) ^ 2

end TAOCP.S3_3_1.Ex6
