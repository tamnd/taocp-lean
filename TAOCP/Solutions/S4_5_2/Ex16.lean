/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_2
import TAOCP.Problems.S4_5_2.Ex16

/-! # Exercise 4.5.2-16: a solution -/

namespace TAOCP.S4_5_2.Ex16

/-- The solution of exercise 4.5.2-16. The witness is `modDiv u v m`. Two solutions below `m`
agree, because `v` is prime to `m` and can be cancelled. -/
theorem solved : statement := by
  intro u v m hm hc
  obtain ⟨hlt, hmod⟩ := modDiv_spec u v m hm hc
  refine ⟨modDiv u v m, ⟨hlt, hmod⟩, ?_⟩
  rintro w ⟨hw, hwm⟩
  have h : v * w ≡ v * modDiv u v m [MOD m] := hwm.symm.trans hmod
  have h' : w ≡ modDiv u v m [MOD m] :=
    Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hc) h
  exact Nat.ModEq.eq_of_lt_of_lt h' hw hlt

end TAOCP.S4_5_2.Ex16
