/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex9

/-! # Exercise 1.2.9-9: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex9

/-- The solution of exercise 1.2.9-9. -/
theorem solved : statement := by
  intro ι s x
  have h := eq39 s x 3
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Nat.cast_ofNat] at h
  rw [hh_zero, hh_one, hh_two, hh_three] at h
  norm_num at h
  simp only [answer]
  linarith

end TAOCP.S1_2_9.Ex9
