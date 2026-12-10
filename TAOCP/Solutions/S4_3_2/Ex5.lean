/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_2.Ex5

namespace TAOCP.S4_3_2.Ex5

/-- The bound of part (b): the least common multiple of `1, ..., 256`. -/
def bound : ℕ :=
  16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

/-- Every number from `1` to `256` divides the bound. -/
theorem dvd_bound : ∀ x ≤ 256, 0 < x → x ∣ bound := by
  decide +kernel

/-- A pairwise coprime list of numbers from `1` to `256` has a product dividing the bound. -/
theorem prod_dvd_bound :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x ∧ x ≤ 256) → l.Pairwise Nat.Coprime → l.prod ∣ bound := by
  intro l
  induction l with
  | nil => intro _ _; exact one_dvd _
  | cons a l ih =>
    intro hl hco
    rw [List.pairwise_cons] at hco
    rw [List.prod_cons]
    have ha := hl a (List.mem_cons.2 (Or.inl rfl))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_list_prod_right_iff.2 hco.1)
      (dvd_bound a ha.2 ha.1) (ih (fun x hx => hl x (List.mem_cons.2 (Or.inr hx))) hco.2)

theorem solved : statement := by
  refine ⟨⟨[81, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
      83, 89, 97], by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, ?_⟩
  · refine ⟨[256, 243, 125, 49, 121, 169, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
      73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
      173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251], by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · rintro p ⟨l, hl, hco, rfl⟩
    exact Nat.le_of_dvd (by decide) (prod_dvd_bound l hl hco)

end TAOCP.S4_3_2.Ex5
