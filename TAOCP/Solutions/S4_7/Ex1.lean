/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_7.Ex1

/-! # Exercise 4.7-1: a solution -/

namespace TAOCP.S4_7.Ex1

open PowerSeries

/-- The solution of exercise 4.7-1. -/
theorem solved : statement := by
  intro K _ U V V' m hV hV'
  refine ⟨⟨?_, fun h => ?_⟩, fun Q hQ => ?_⟩
  · rintro ⟨Q, rfl⟩ j hj
    rw [hV, mul_left_comm, coeff_X_pow_mul', ite_eq_right (by omega)]
  · obtain ⟨R, hR⟩ := X_pow_dvd_iff.2 h
    refine ⟨R * V'⁻¹, ?_⟩
    rw [hR, hV]
    linear_combination (-(X ^ m * R)) * PowerSeries.inv_mul_cancel V' hV'
  · have e : mk (fun i => coeff (i + m) U) = Q * V' := by
      ext i
      rw [coeff_mk, hQ, hV, mul_left_comm, coeff_X_pow_mul', ite_eq_left (by omega),
        Nat.add_sub_cancel]
    rw [e, mul_assoc, PowerSeries.mul_inv_cancel _ hV', mul_one]

end TAOCP.S4_7.Ex1
