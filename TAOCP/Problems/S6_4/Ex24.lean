/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 6.4-24 [M20]

The keys that can occur number `M P`, and exactly `P` of them hash to each of the `M` addresses. Seven distinct keys are chosen at random, one after the other, so that every sequence of seven distinct keys is equally likely. What is the exact probability that the hash sequence is `1 2 6 2 1 6 1`, as a function of `M` and `P`? The keys are the pairs `(address, number)` in `Fin M × Fin P`, with `M ≥ 7`. The statement gives the probability as a count of sequences of distinct keys with the wanted addresses, divided by the count `(M P)(M P - 1) ... (M P - 6)` of all sequences of seven distinct keys, and says it equals `P ^ 3 (P - 1) ^ 3 (P - 2)` over `(M P)(M P - 1) ... (M P - 6)`. It is stated for `P ≥ 3`, so that no factor of the numerator is negative; for `P < 3` the count is `0`.

Kind: K3.
-/

namespace TAOCP.S6_4.Ex24

/-- The addresses `1 2 6 2 1 6 1` of the seven keys, as a function of the position. -/
def addr : Fin 7 → ℕ := ![1, 2, 6, 2, 1, 6, 1]

/-- The sequences of seven distinct keys whose addresses are `1 2 6 2 1 6 1`. -/
def count (M P : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin 7 → Fin M × Fin P =>
    Function.Injective f ∧ ∀ j, ((f j).1 : ℕ) = addr j).card

def statement : Prop :=
  ∀ M P : ℕ, 7 ≤ M → 3 ≤ P →
    (count M P : ℚ) / (Finset.univ.filter fun f : Fin 7 → Fin M × Fin P =>
      Function.Injective f).card =
      ((P : ℚ) ^ 3 * ((P : ℚ) - 1) ^ 3 * ((P : ℚ) - 2)) /
        (((M : ℚ) * P) * ((M : ℚ) * P - 1) * ((M : ℚ) * P - 2) * ((M : ℚ) * P - 3) *
          ((M : ℚ) * P - 4) * ((M : ℚ) * P - 5) * ((M : ℚ) * P - 6))

end TAOCP.S6_4.Ex24
