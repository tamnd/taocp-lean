/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_7
import TAOCP.Problems.S4_7.Ex9

/-! # Exercise 4.7-9: a solution -/

namespace TAOCP.S4_7.Ex9

open PowerSeries

/-- The solution of exercise 4.7-9. The series is `catRev`, and its powers up to `z⁵` come from
the convolution rule `mulL`, evaluated by `decide`. -/
theorem solved : statement := by
  intro W h0 h
  rw [eq_catRev h0 h]
  have c : coeffs 6 (catRev ℤ) = [0, 1, 1, 2, 5, 14] := by
    have e : coeffs 6 (catRev ℤ) = (List.range 6).map fun i =>
        if i = 0 then (0 : ℤ) else (((i - 1).centralBinom / i : ℕ) : ℤ) := by
      unfold coeffs
      refine List.map_congr_left fun i _ => ?_
      cases i with
      | zero => simp
      | succ i => simp [catalan_eq_centralBinom_div]
    rw [e]
    decide
  have hpow : ∀ k : ℕ, coeffs 6 (catRev ℤ ^ (k + 1)) =
      (fun x => mulL 6 x [0, 1, 1, 2, 5, 14])^[k] [0, 1, 1, 2, 5, 14] := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, c]; rfl
    | succ k ih =>
      rw [pow_succ, ← mulL_coeffs, ih, c, Function.iterate_succ_apply']
  have e : ∀ m n : ℕ, n < 5 → coeff (n + 1) (catRev ℤ ^ (m + 1)) =
      ((fun x => mulL 6 x [0, 1, 1, 2, 5, 14])^[m] [0, 1, 1, 2, 5, 14]).getD (n + 1) 0 :=
    fun m n hn => by rw [← hpow, getD_coeffs _ (by omega)]
  have r : (List.range 5).map (fun m => (List.range 5).map fun n =>
      coeff (n + 1) (catRev ℤ ^ (m + 1))) =
      (List.range 5).map (fun m => (List.range 5).map fun n =>
        ((fun x => mulL 6 x [0, 1, 1, 2, 5, 14])^[m] [0, 1, 1, 2, 5, 14]).getD (n + 1) 0) :=
    List.map_congr_left fun m _ =>
      List.map_congr_left fun n hn => e m n (List.mem_range.1 hn)
  rw [r]
  decide

end TAOCP.S4_7.Ex9
