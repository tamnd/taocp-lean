/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-2 [00]

Is `1 + 0.23999...`, with nines in every place after the 3, a decimal expansion?

Eq. (2) of the section fixes the digits of a real number `x` by bounds of the form `n + d₁/10 + ... + d_k/10^k ≤ x < n + d₁/10 + ... + d_k/10^k + 1/10^k`. A consequence is that the digits of an expansion are all less than 10 and are not all 9 from some place on. The statement uses this description as `IsDecimalExpansion`. The digits `d₁, d₂, ...` are the values `d 0, d 1, ...`, so the index is shifted by one.

Kind: K2.
-/

namespace TAOCP.S1_2_2.Ex2

/-- An integer part `n` and digits `d` form a decimal expansion in the sense of Eq. (2). -/
def IsDecimalExpansion (_n : ℤ) (d : ℕ → ℕ) : Prop :=
  (∀ i, d i < 10) ∧ ¬∃ k, ∀ i, k ≤ i → d i = 9

/-- The digits `2, 3, 9, 9, 9, ...`. -/
def digits (i : ℕ) : ℕ := if i = 0 then 2 else if i = 1 then 3 else 9

def answer : Bool := false

def statement : Prop := IsDecimalExpansion 1 digits ↔ answer = true

end TAOCP.S1_2_2.Ex2
