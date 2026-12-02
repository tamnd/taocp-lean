/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_3

/-!
# Exercise 4.6.3-30 [20]

An addition-subtraction chain allows a step to be a difference of two earlier values as well as a sum. Show that for some `n` such a chain for `n` can be shorter than `l(n)`, the length of a shortest addition chain. The statement says that some positive `n` has an addition-subtraction chain with fewer steps (one less than the number of elements) than `ell n`. The chains are lists of integers, newest element first.

Kind: K3.
-/

namespace TAOCP.S4_6_3.Ex30

open TAOCP.S4_6_3

def statement : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ l : List ℤ, IsAddSubChain l ∧ l.head? = some (n : ℤ) ∧
    l.length < ell n + 1

end TAOCP.S4_6_3.Ex30
