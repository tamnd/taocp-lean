/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S4_5_4.Ex3

/-! # Exercise 4.5.4-3: a solution

Take `P` to be the product of the primes below 1000. A prime `n ≥ 1000` is
prime to each of them. A composite `n ≤ 1000000` has a least prime factor
whose square is at most `n`, so that factor is below 1000 and divides both
`n` and `P`.
-/

namespace TAOCP.S4_5_4.Ex3

/-- The solution of exercise 4.5.4-3. -/
theorem solved : statement := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = (Finset.range 1000).filter Nat.Prime := ⟨_, rfl⟩
  refine ⟨∏ p ∈ s, p, fun n h1 h2 => ?_⟩
  constructor
  · intro hn
    show Nat.Coprime _ _
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    rw [hs, Finset.mem_filter, Finset.mem_range] at hp
    exact (Nat.coprime_primes hn hp.2).mpr (by omega)
  · intro hg
    by_contra hn
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hn
    have hle : n.minFac < 1000 := by
      by_contra hc
      rw [not_lt] at hc
      rcases hc.lt_or_eq with hc | hc
      · nlinarith
      · rw [← hc] at hm
        norm_num at hm
    have hmem : n.minFac ∈ s := by
      rw [hs, Finset.mem_filter, Finset.mem_range]
      exact ⟨hle, hm⟩
    have hd : n.minFac ∣ Nat.gcd n (∏ p ∈ s, p) :=
      Nat.dvd_gcd (Nat.minFac_dvd n) (Finset.dvd_prod_of_mem (fun p => p) hmem)
    rw [hg] at hd
    exact hm.one_lt.ne' (Nat.dvd_one.mp hd)

end TAOCP.S4_5_4.Ex3
