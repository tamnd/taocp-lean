/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_7.Ex5

/-! # Exercise 4.7-5: a solution -/

namespace TAOCP.S4_7.Ex5

open PowerSeries

/-- The solution of exercise 4.7-5. -/
theorem solved : statement := by
  intro K _ P Q hP hP1 hQ hPQ
  have hQs : HasSubst Q := HasSubst.of_constantCoeff_zero' hQ
  refine ⟨subst_eq_X_of_subst_eq_X P hP (isUnit_iff_ne_zero.2 hP1) hQs hPQ, fun R hR hQR => ?_⟩
  have hRs : HasSubst R := HasSubst.of_constantCoeff_zero' hR
  have e := subst_comp_subst_apply hQs hRs P
  rw [hPQ, hQR, subst_X hRs, X_subst] at e
  exact e

end TAOCP.S4_7.Ex5
