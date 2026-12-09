/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-2 [20]

Two dice are loaded: on the first, the face 1 comes up exactly twice as often as each other face, and on the second the face 6 does. What are the probabilities of the totals `2, ..., 12`? Faces `0, ..., 5` stand for `1, ..., 6`, the dice have the face probabilities `d₁` and `d₂` (rational numbers that add up to `1`), and the total `s + 2` is at index `s`. The answer is `c_s / 49` with `c = 2, 3, 4, 5, 6, 9, 6, 5, 4, 3, 2`.

Kind: K3.
-/

namespace TAOCP.S3_3_1.Ex2

def statement : Prop :=
  ∀ d₁ d₂ : Fin 6 → ℚ, ∑ i, d₁ i = 1 → ∑ i, d₂ i = 1 →
    (∀ i, i ≠ 0 → d₁ 0 = 2 * d₁ i) → (∀ i, i ≠ 5 → d₂ 5 = 2 * d₂ i) →
    ∀ s : Fin 11,
      ∑ x ∈ Finset.univ.filter (fun x : Fin 6 × Fin 6 => x.1.val + x.2.val = s.val),
        d₁ x.1 * d₂ x.2 = (![2, 3, 4, 5, 6, 9, 6, 5, 4, 3, 2] : Fin 11 → ℚ) s / 49

end TAOCP.S3_3_1.Ex2
