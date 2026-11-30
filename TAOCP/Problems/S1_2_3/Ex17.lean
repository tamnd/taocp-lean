/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-17 [M00]

For a set `S` of integers, what is the sum of 1 over the `j` in `S`? The statement takes a finite set, because the sum does not converge for an infinite set.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex17

def answer (S : Finset ℤ) : ℕ := S.card

def statement : Prop :=
  ∀ S : Finset ℤ, ∑ _j ∈ S, (1 : ℕ) = answer S

end TAOCP.S1_2_3.Ex17
