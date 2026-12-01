/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-64 [M20]

Show that `{n, m}` is the number of ways to partition a set of `n` elements into `m` nonempty disjoint subsets. The statement counts the sets `P` of subsets of `Fin n` that are nonempty, pairwise disjoint, with union the whole set, and with `m` members.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex64

open Classical in
def statement : Prop :=
  ∀ n m : ℕ,
    ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter fun P : Finset (Finset (Fin n)) =>
        (∀ B ∈ P, B.Nonempty) ∧ (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          P.sup id = Finset.univ ∧ P.card = m).card = stirling2 n m

end TAOCP.S1_2_6.Ex64
