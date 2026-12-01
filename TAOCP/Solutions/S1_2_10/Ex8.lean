/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_10.Ex8

/-! # Exercise 1.2.10-8: a solution -/

namespace TAOCP.S1_2_10.Ex8

/-- The solution of exercise 1.2.10-8. -/
theorem solved : statement := by
  intro M n
  have h : (Finset.univ.filter (fun f : Fin n → Fin M => Function.Injective f)).card =
      M.descFactorial n := by
    rw [← Fintype.card_subtype]
    have := Fintype.card_embedding_eq (α := Fin n) (β := Fin M)
    simp only [Fintype.card_fin] at this
    rw [← this]
    exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
  rw [h]
  rfl

end TAOCP.S1_2_10.Ex8
