/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.1.4-29 [HM25]

At most `C(n, t) * (n! / t!)` of the `n!` permutations of `n` letters have an increasing subsequence of `t` terms, so that the probability is at most `C(n, t) / t!`. Only this count is stated.

Kind: K1.
-/

namespace TAOCP.S5_1_4.Ex29

def statement : Prop :=
  ∀ n t : ℕ,
    Nat.card {σ : Equiv.Perm (Fin n) // ∃ s : Finset (Fin n), s.card = t ∧ StrictMonoOn σ s} ≤
      n.choose t * (n.factorial / t.factorial)

end TAOCP.S5_1_4.Ex29
