/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_1.Ex7

namespace TAOCP.S3_4_1.Ex7

open Finset

theorem solved : statement := by
  refine ⟨fun k n w hw => ?_, fun k hk p hp hsum => TAOCP.S3_4_1.alias_table_exists hk p hp hsum⟩
  obtain ⟨a, y, hb, hm⟩ :=
    TAOCP.S3_4_1.alias_exists_nat n univ w (by rw [hw, card_univ, Fintype.card_fin])
  exact ⟨a, y, fun i => (hb i (mem_univ _)).1, fun j => hm j (mem_univ _)⟩

end TAOCP.S3_4_1.Ex7
