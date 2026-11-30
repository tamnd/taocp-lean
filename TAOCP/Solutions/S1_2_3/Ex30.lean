/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex30

/-! # Exercise 1.2.3-30: a solution -/

namespace TAOCP.S1_2_3.Ex30

/-- The solution of exercise 1.2.3-30. -/
theorem solved : statement := by
  intro R _ n a b x y
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ∀ f : ℕ → R, ∑ j ∈ Finset.Icc 1 (n + 1), f j = ∑ j ∈ Finset.Icc 1 n, f j + f (n + 1) :=
      fun f => Finset.sum_Icc_succ_top (by omega) f
    have e2 : ∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.Ioc j (n + 1),
        (a j * b k - a k * b j) * (x j * y k - x k * y j) =
        ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ioc j n,
          (a j * b k - a k * b j) * (x j * y k - x k * y j) +
        ∑ j ∈ Finset.Icc 1 n,
          (a j * b (n + 1) - a (n + 1) * b j) * (x j * y (n + 1) - x (n + 1) * y j) := by
      rw [e1]
      have : ∀ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ioc j (n + 1),
          (a j * b k - a k * b j) * (x j * y k - x k * y j) =
          ∑ k ∈ Finset.Ioc j n, (a j * b k - a k * b j) * (x j * y k - x k * y j) +
            (a j * b (n + 1) - a (n + 1) * b j) * (x j * y (n + 1) - x (n + 1) * y j) := by
        intro j hj
        rw [Finset.sum_Ioc_succ_top (by simp at hj; omega)]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      simp
    have e3 : ∑ j ∈ Finset.Icc 1 n,
        (a j * b (n + 1) - a (n + 1) * b j) * (x j * y (n + 1) - x (n + 1) * y j) =
        b (n + 1) * y (n + 1) * ∑ j ∈ Finset.Icc 1 n, a j * x j
        - b (n + 1) * x (n + 1) * ∑ j ∈ Finset.Icc 1 n, a j * y j
        - a (n + 1) * y (n + 1) * ∑ j ∈ Finset.Icc 1 n, b j * x j
        + a (n + 1) * x (n + 1) * ∑ j ∈ Finset.Icc 1 n, b j * y j := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e2, e3]
    simp only [e1 fun j => a j * x j, e1 fun j => b j * y j, e1 fun j => a j * y j,
      e1 fun j => b j * x j]
    linear_combination ih

end TAOCP.S1_2_3.Ex30
