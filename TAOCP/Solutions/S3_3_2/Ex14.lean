/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_2.Ex14

open Finset

namespace TAOCP.S3_3_2.Ex14

theorem solved : statement := by
  refine ⟨fun n r h => ?_, fun n t h => ?_⟩
  · have c := card_run_exact (n := n) (r := r) h
    have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hr : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have hr1 : ((r + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (r + 1).factorial_ne_zero
    have hr1' : (r : ℚ) + 1 ≠ 0 := by positivity
    have hC : ((univ.filter fun π : Equiv.Perm (Fin n) =>
        Inc (⇑π) 0 r ∧ ¬ Inc (⇑π) 0 (r + 1)).card : ℚ) =
          r * n.factorial / (r + 1).factorial := by
      rw [eq_div_iff hr1]
      exact_mod_cast (by rw [mul_comm]; exact c : (univ.filter fun π : Equiv.Perm (Fin n) =>
        Inc (⇑π) 0 r ∧ ¬ Inc (⇑π) 0 (r + 1)).card * (r + 1).factorial = r * n.factorial)
    rw [hC, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · have c := card_inc (i := 0) (p := t) (n := n) (by omega)
    have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have ht : (t.factorial : ℚ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
    rw [div_eq_div_iff hn ht, one_mul]
    exact_mod_cast (by rw [mul_comm]; exact c : (univ.filter fun π : Equiv.Perm (Fin n) =>
      Inc (⇑π) 0 t).card * t.factorial = n.factorial)

end TAOCP.S3_3_2.Ex14
