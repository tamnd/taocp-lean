/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-1 [10]

(a) Find the inversion table of the permutation `2 7 1 8 4 5 9 3 6`. (b) Find the permutation whose inversion table is `5 0 1 2 1 2 0 0`. The answers are the table `2 0 5 2 2 3 0 0 0` and the permutation `2 7 3 5 4 1 8 6`. The statement numbers the places and the values from `0`, so every entry is one less in the permutations, and the table is indexed by the values from `0`. Part (a) says that the permutation exists and has this table. Part (b) says that a permutation with the given values has the given table. The table determines the permutation (`TAOCP.S5_1_1.invTableFin_bijective`), so (b) names the only one.

Kind: K3.
-/

namespace TAOCP.S5_1_1.Ex1

/-- The permutation of (a), with entries one less than in the book. -/
def permA : Fin 9 → Fin 9 := ![1, 6, 0, 7, 3, 4, 8, 2, 5]

/-- The inversion table of (a). -/
def tableA : Fin 9 → ℕ := ![2, 0, 5, 2, 2, 3, 0, 0, 0]

/-- The permutation of (b), with entries one less than in the book. -/
def permB : Fin 8 → Fin 8 := ![1, 6, 2, 4, 3, 0, 7, 5]

/-- The inversion table of (b). -/
def tableB : Fin 8 → ℕ := ![5, 0, 1, 2, 1, 2, 0, 0]

def statement : Prop :=
  (∃ σ : Equiv.Perm (Fin 9), (∀ i, σ i = permA i) ∧ ∀ j, invTable σ j = tableA j) ∧
  (∃ σ : Equiv.Perm (Fin 8), (∀ i, σ i = permB i) ∧ ∀ j, invTable σ j = tableB j)

end TAOCP.S5_1_1.Ex1
