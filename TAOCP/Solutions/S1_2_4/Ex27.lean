/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex27

/-! # Exercise 1.2.4-27: a solution -/

namespace TAOCP.S1_2_4.Ex27

/-- The function `phi` here is Mathlib's totient. -/
theorem phi_eq (n : ℕ) : phi n = Nat.totient n := by
  unfold phi Nat.totient
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [Nat.coprime_comm]

/-- The solution of exercise 1.2.4-27. -/
theorem solved : statement := by
  intro p hp
  refine ⟨by rw [phi_eq, Nat.totient_prime hp], ?_⟩
  intro e he
  rw [phi_eq, Nat.totient_prime_pow hp (by omega)]
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  simp only [answer, Nat.add_sub_cancel, pow_succ]
  have := hp.one_lt
  rw [Nat.mul_sub, mul_one]

end TAOCP.S1_2_4.Ex27
