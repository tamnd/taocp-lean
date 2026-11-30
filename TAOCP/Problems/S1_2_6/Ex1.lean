/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-1 [00]

How many combinations of `n` things taken `n - 1` at a time are there? The count is the number of `(n - 1)`-element subsets of an `n`-element set, for `n ≥ 1`. The subtraction `n - 1` does not truncate because `n ≥ 1`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex1

def answer (n : ℕ) : ℕ := n

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((Finset.univ : Finset (Fin n)).powersetCard (n - 1)).card = answer n

end TAOCP.S1_2_6.Ex1
