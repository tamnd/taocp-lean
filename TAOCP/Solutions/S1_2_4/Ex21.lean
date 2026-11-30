/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex21

/-! # Exercise 1.2.4-21: a solution -/

namespace TAOCP.S1_2_4.Ex21

/-- The solution of exercise 1.2.4-21. -/
theorem solved : statement := by
  intro n hn
  refine ⟨n.primeFactorsList, ⟨fun p hp => Nat.prime_of_mem_primeFactorsList hp, ?_, Nat.prod_primeFactorsList (by omega)⟩, ?_⟩
  · exact List.sortedLE_iff_pairwise.1 (Nat.primeFactorsList_sorted n)
  · rintro l ⟨hp, hs, hprod⟩
    have hperm : l.Perm n.primeFactorsList :=
      Nat.primeFactorsList_unique hprod (fun p hp' => hp p hp')
    exact List.Perm.eq_of_pairwise (fun a _ b _ h1 h2 => le_antisymm h1 h2) hs
      (List.sortedLE_iff_pairwise.1 (Nat.primeFactorsList_sorted n)) hperm

end TAOCP.S1_2_4.Ex21
