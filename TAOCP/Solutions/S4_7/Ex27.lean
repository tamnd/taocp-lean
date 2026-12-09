/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_7.Ex27

/-! # Exercise 4.7-27: a solution -/

namespace TAOCP.S4_7.Ex27

open Finset PowerSeries

/-- The solution of exercise 4.7-27, from the identity `W(qz) V(z) = W(z) V(q^m z)`. -/
theorem solved : statement := by
  intro K _ q m V hq hV W
  have hV0 : coeff 0 V = 1 := by rwa [coeff_zero_eq_constantCoeff_apply]
  have hkey : rescale q W * V = W * rescale (q ^ m) V := by
    have a := Finset.prod_range_succ' (fun j => rescale (q ^ j) V) m
    have b := Finset.prod_range_succ (fun j => rescale (q ^ j) V) m
    simp only [pow_zero, rescale_one, RingHom.id_apply] at a
    simp only [W, map_prod, rescale_rescale, ← pow_succ]
    rw [← a, b]
  refine ⟨?_, fun n => ?_⟩
  · simp only [W]
    rw [coeff_zero_eq_constantCoeff_apply, map_prod]
    exact Finset.prod_eq_one fun j _ => by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, hV0]
  have e2 : q ^ (n + 1) * coeff (n + 1) W +
      ∑ p ∈ antidiagonal n, q ^ p.1 * coeff p.1 W * coeff (p.2 + 1) V =
      coeff (n + 1) W + ∑ p ∈ antidiagonal n, (q ^ m) ^ (p.2 + 1) * coeff p.1 W *
        coeff (p.2 + 1) V := by
    have e := congrArg (coeff (n + 1)) hkey
    rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ',
      Finset.Nat.sum_antidiagonal_succ'] at e
    simp only [coeff_rescale, hV0, pow_zero, mul_one] at e
    convert e using 2
    ring_nf
  rw [eq_div_iff (sub_ne_zero.2 (hq n))]
  have s : ∑ p ∈ antidiagonal n, (q ^ (m * (p.2 + 1)) - q ^ p.1) * coeff (p.2 + 1) V *
      coeff p.1 W = ∑ p ∈ antidiagonal n, (q ^ m) ^ (p.2 + 1) * coeff p.1 W * coeff (p.2 + 1) V -
        ∑ p ∈ antidiagonal n, q ^ p.1 * coeff p.1 W * coeff (p.2 + 1) V := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [s]
  linear_combination e2

end TAOCP.S4_7.Ex27
