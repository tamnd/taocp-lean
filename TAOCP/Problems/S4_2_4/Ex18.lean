/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.2.4-18 [HM30]

Let `P` be a real function defined on a family `D` of sets of positive integers (not necessarily
all of them) with these properties: (i) if `S, T ∈ D` are disjoint then `S ∪ T ∈ D` and
`P(S ∪ T) = P(S) + P(T)`; (ii) if `S ∈ D` then `S + 1 ∈ D` and `P(S + 1) = P(S)`; (iii) if
`S ∈ D` then `2 S ∈ D` and `P(2 S) = P(S) / 2`; (iv) the set of all positive integers is in `D`
with value `1`; (v) `P(S) ≥ 0` on `D`. Suppose also that every `L_a` is in `D`, where `L_a` is
the set of integers `n ≥ 1` with `10 ^ m a ≤ n < 10 ^ m (a + 1)` for some integer `m`, possibly
negative (so `1` lies in `L_10` as well as in `L_1`). Show that `P(L_a) = log₁₀ (1 + 1 / a)` for
every `a ≥ 1`.

Kind: K7.
-/

namespace TAOCP.S4_2_4.Ex18

open Real Set

/-- The integers whose decimal representation begins with the digits of `a`. -/
def L (a : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ ∃ m : ℤ, (10 : ℝ) ^ m * a ≤ n ∧ (n : ℝ) < 10 ^ m * (a + 1)}

def statement : Prop :=
  ∀ (D : Set (Set ℕ)) (P : Set ℕ → ℝ),
    (∀ S ∈ D, ∀ n ∈ S, 1 ≤ n) →
    (∀ S ∈ D, ∀ T ∈ D, Disjoint S T → S ∪ T ∈ D ∧ P (S ∪ T) = P S + P T) →
    (∀ S ∈ D, (fun n => n + 1) '' S ∈ D ∧ P ((fun n => n + 1) '' S) = P S) →
    (∀ S ∈ D, (fun n => 2 * n) '' S ∈ D ∧ P ((fun n => 2 * n) '' S) = P S / 2) →
    {n | 1 ≤ n} ∈ D → P {n | 1 ≤ n} = 1 →
    (∀ S ∈ D, 0 ≤ P S) →
    (∀ a, 1 ≤ a → L a ∈ D) →
    ∀ a, 1 ≤ a → P (L a) = logb 10 (1 + 1 / (a : ℝ))

end TAOCP.S4_2_4.Ex18
