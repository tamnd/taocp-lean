/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-10 [M32]

A Kirkman triple system of order `v` arranges `v + 1` objects `x_0, ..., x_v` into triples so that every pair lies in exactly one triple, except the `v` pairs `{x_i, x_((i+1) mod v)}` for `0 ≤ i < v`, which lie in none. The triples `{x_0, x_2, x_4}` and `{x_1, x_3, x_4}` form one of order `4`. The exercise asks to prove (a) that a system of order `v` needs `v mod 6 = 0` or `4`, then gives two constructions, (b) and (c), that double the order of a Steiner or a Kirkman system, and asks to prove (d) that Kirkman systems exist for all `v ≥ 0` with `v mod 6 = 0` or `4`, and Steiner triple systems for all `v ≥ 1` with `v mod 6 = 1` or `3`.

The statement is (a) and (d), with `IsKirkman` and `IsSteiner` of the section file. Parts (b) and (c) are the steps of the proof of (d) and are not stated apart. The section file checks the system of order `4` as `kirkman_four`.

Kind: K1.
-/

namespace TAOCP.S6_5.Ex10

open Finset

def statement : Prop :=
  (∀ v : ℕ, ∀ B : Finset (Finset (Fin (v + 1))), IsKirkman v B → v % 6 = 0 ∨ v % 6 = 4) ∧
  (∀ v : ℕ, v % 6 = 0 ∨ v % 6 = 4 → ∃ B : Finset (Finset (Fin (v + 1))), IsKirkman v B) ∧
  ∀ v : ℕ, 1 ≤ v → v % 6 = 1 ∨ v % 6 = 3 →
    ∃ B : Finset (Finset (Fin v)), IsSteiner univ B 3

end TAOCP.S6_5.Ex10
