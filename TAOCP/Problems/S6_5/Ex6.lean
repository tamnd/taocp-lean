/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-6 [M20]

A combinatorial hash function sends each record of `m` bits to a list, and `L(t)` is the mean number of lists that a basic query with `t` specified bits must read, over all `C(m, t) 2 ^ t` such queries. A composite function on `m₁ + m₂` bits hashes the first `m₁` bits with a function of means `L₁(t)` and the last `m₂` bits with a function of means `L₂(t)`, and its lists are the pairs of lists. The exercise asks for `L(t)` in terms of `L₁` and `L₂`.

The answer: `L(t) = Σ_j C(m₁, j) C(m₂, t - j) L₁(j) L₂(t - j) / C(m₁ + m₂, t)`. The sum runs over the pairs `(j, t - j)` of `antidiagonal t`, so no subtraction appears. The columns are any two finite types `ι` and `κ`, and the composite function is `composite` of the section file.

Kind: K3.
-/

namespace TAOCP.S6_5.Ex6

open Finset

def statement : Prop :=
  ∀ (ι κ α β : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq α]
    [DecidableEq β] (h₁ : Record ι → α) (h₂ : Record κ → β) (t : ℕ),
    avgLocs (composite h₁ h₂) t =
      (∑ p ∈ antidiagonal t, ((Fintype.card ι).choose p.1 * (Fintype.card κ).choose p.2 : ℚ) *
        avgLocs h₁ p.1 * avgLocs h₂ p.2) / (Fintype.card ι + Fintype.card κ).choose t

end TAOCP.S6_5.Ex6
