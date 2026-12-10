/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex2

namespace TAOCP.S4_2_2.Ex2

open TAOCP.S4_2_1

/-- `u ≤ u ⊕ x` for `x ≥ 0`, from (6), (2) and (8). -/
theorem le_fadd {b p : ℕ} (hb : 1 < b) (hp : 1 ≤ p) {u x : ℝ} (hu : IsFP b p u) (hx : 0 ≤ x) :
    u ≤ fadd b p u x := by
  calc u = fadd b p 0 u := by rw [fadd_comm, fadd_zero hb hu]
    _ ≤ fadd b p x u := fadd_mono hb hp u hx
    _ = fadd b p u x := fadd_comm _ _

theorem solved : statement := by
  intro b p hb hp u v x y hu hv _ _ hx hy
  calc fadd b p u v ≤ fadd b p (fadd b p u x) v := fadd_mono hb hp v (le_fadd hb hp hu hx)
    _ = fadd b p v (fadd b p u x) := fadd_comm _ _
    _ ≤ fadd b p (fadd b p v y) (fadd b p u x) := fadd_mono hb hp _ (le_fadd hb hp hv hy)
    _ = fadd b p (fadd b p u x) (fadd b p v y) := fadd_comm _ _

end TAOCP.S4_2_2.Ex2
