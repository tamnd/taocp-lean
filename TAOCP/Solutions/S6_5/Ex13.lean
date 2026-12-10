/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_5.Ex13
import TAOCP.V3.S6_5

namespace TAOCP.S6_5.Ex13

open Finset

theorem solved : statement := by
  intro n
  letI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 2) := Classical.decEq _
  have hF : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  have hcard : Fintype.card (Fin n → GaloisField 2 2) = Fintype.card (Fin (4 ^ n)) := by
    simp [Fintype.card_fun, hF]
  have h := (lines_steiner (F := GaloisField 2 2) (n := n)).map (Fintype.equivOfCardEq hcard)
  rw [hF] at h
  exact ⟨_, h⟩

end TAOCP.S6_5.Ex13
