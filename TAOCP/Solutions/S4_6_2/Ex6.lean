/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex6

/-!
# Solution of Exercise 4.6.2-6

This is Eq. (9), `X_pow_sub_X_eq_prod`, with the product over the residues `s` of `ZMod p`
rewritten as a product over `k < p` through `k ↦ (k : ZMod p)`.
-/

namespace TAOCP.S4_6_2.Ex6

open Polynomial TAOCP.S4_6_2

theorem solved : statement := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [X_pow_sub_X_eq_prod]
  symm
  refine Finset.prod_nbij' (fun k : ℕ => (k : ZMod p)) (fun s : ZMod p => s.val) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro s _
    exact Finset.mem_range.2 (ZMod.val_lt s)
  · intro k hk
    exact ZMod.val_cast_of_lt (Finset.mem_range.1 hk)
  · intro s _
    exact ZMod.natCast_zmod_val s
  · intro k _
    rfl

end TAOCP.S4_6_2.Ex6
