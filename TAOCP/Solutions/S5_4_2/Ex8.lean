/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_2.Ex8

namespace TAOCP.S5_4_2.Ex8

theorem solved : statement := by
  intro p m hp
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun l => (TAOCP.S5_4_2.mem_comps m l).symm)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact TAOCP.S5_4_2.comps_card hp m

end TAOCP.S5_4_2.Ex8
