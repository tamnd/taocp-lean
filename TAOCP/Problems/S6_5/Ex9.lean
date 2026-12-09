/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 6.5-9 [M20]

Write the `v = 3 ^ n` objects as ternary numbers of `n` digits. For each digit place `k`, take the triples whose three members agree in the digits before place `k`, have the digits `0`, `1`, `2` at place `k`, and have digits after place `k` that sum to `0` modulo `3` in each place. The exercise asks to prove that these triples form a Steiner triple system: every pair of distinct objects lies in exactly one of them.

An object is its vector of digits, `Fin n → ZMod 3`, with place `0` the leading digit. The statement says that every triple has three members and that each pair of distinct objects lies in exactly one triple.

Kind: K1.
-/

namespace TAOCP.S6_5.Ex9

/-- The triples of the exercise: a place `k`, and three objects `u`, `v`, `w` with equal digits before `k`, digits `0`, `1`, `2` at `k`, and digits summing to `0` after `k`. -/
def IsTriple {n : ℕ} (T : Finset (Fin n → ZMod 3)) : Prop :=
  ∃ k : Fin n, ∃ u v w : Fin n → ZMod 3, T = {u, v, w} ∧
    (∀ i, i < k → u i = v i ∧ v i = w i) ∧ u k = 0 ∧ v k = 1 ∧ w k = 2 ∧
    ∀ i, k < i → u i + v i + w i = 0

def statement : Prop :=
  ∀ n : ℕ, (∀ T : Finset (Fin n → ZMod 3), IsTriple T → T.card = 3) ∧
    ∀ x y : Fin n → ZMod 3, x ≠ y → ∃! T : Finset (Fin n → ZMod 3), IsTriple T ∧ x ∈ T ∧ y ∈ T

end TAOCP.S6_5.Ex9
