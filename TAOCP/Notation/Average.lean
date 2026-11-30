/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import TAOCP.Notation.Iverson

/-!
# Averages over a finite set

The analysis of an algorithm often takes the average of a quantity over all inputs of a finite set, each with the same probability (Section 1.2.10). For example, the book takes the average over the `n!` permutations of `n` distinct elements. This file defines the average `TAOCP.avg` over a `Fintype` and the probability `TAOCP.prob` of a property. A statement about a random permutation uses `avg` over `Equiv.Perm (Fin n)`. A statement with a distribution that is not uniform uses `PMF`.
-/

namespace TAOCP

variable {α K : Type*} [Fintype α] [Field K]

/-- The average of `f` over all elements of `α`, each with the same weight. -/
def avg (f : α → K) : K := (∑ x, f x) / Fintype.card α

/-- The probability of the property `P` when each element of `α` has the same weight. -/
def prob (P : α → Prop) [DecidablePred P] : K := avg fun x => (iverson (P x) : K)

theorem avg_const [Nonempty α] [CharZero K] (c : K) : avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ c h]

theorem avg_add (f g : α → K) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg, avg, avg, Finset.sum_add_distrib, add_div]

/-- The average over the permutations of `n` elements divides by `n!`. -/
theorem avg_perm {n : ℕ} (f : Equiv.Perm (Fin n) → K) :
    avg f = (∑ σ, f σ) / (n.factorial : K) := by
  rw [avg, Fintype.card_perm, Fintype.card_fin]

end TAOCP
