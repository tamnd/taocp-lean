/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex8

/-! # Exercise 4.1-8: a solution -/

namespace TAOCP.S4_1.Ex8

/-- The solution of exercise 4.1-8: every integer is `k J + r` with `0 ≤ r < k` in exactly one
way, so the series can be summed block by block. -/
theorem solved : statement := by
  intro b k a x hb hk h
  haveI : NeZero k := ⟨hk.ne'⟩
  have h2 := ((Int.divModEquiv k).symm.hasSum_iff).2 h
  refine h2.prod_fiberwise fun J => ?_
  rw [Finset.sum_mul]
  convert hasSum_fintype (fun r : Fin k => a (k * J + r) * b ^ (r : ℕ) * (b ^ k) ^ J) using 1
  funext r
  have e : (Int.divModEquiv k).symm (J, r) = k * J + r := by
    simp [Int.divModEquiv, mul_comm]
  simp only [Function.comp_apply, e]
  rw [zpow_add₀ hb, zpow_mul, zpow_natCast, zpow_natCast]
  ring

end TAOCP.S4_1.Ex8
