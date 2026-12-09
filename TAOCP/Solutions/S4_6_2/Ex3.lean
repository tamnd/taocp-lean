/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex3

/-!
# Solution of Exercise 4.6.2-3

Over a field, `S[x]` is a principal ideal domain, so relatively prime polynomials generate
coprime ideals and the Chinese remainder theorem for ideals (`Ideal.exists_forall_sub_mem_ideal`)
gives some `r` with `r ≡ w_j (mod u_j)` for all `j`. Its remainder `v` modulo
`U = u_1 ... u_r` still works and has degree below `deg U`. Two solutions differ by a multiple
of every `u_j`, hence of `U` (the `u_j` are pairwise coprime), and by a polynomial of degree
below `deg U`, so they are equal.

Over `ℤ` the answer is no. The polynomials `x` and `x - 2` have no common divisor except `±1`,
but no `v` has `v ≡ 0 (mod x)` and `v ≡ 1 (mod x - 2)`: that would make `v(0) = 0` and
`v(2) = 1`, while `2 = 2 - 0` divides `v(2) - v(0)`.
-/

namespace TAOCP.S4_6_2.Ex3

open Polynomial

theorem field_crt (S : Type) [Field S] : CRT S := by
  classical
  intro r u w hu hrel
  have hcop : Pairwise (fun j k => IsCoprime (u j) (u k)) :=
    fun j k hjk => isRelPrime_iff_isCoprime.1 (hrel hjk)
  obtain ⟨r0, hr0⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun j => Ideal.span {u j})
    (fun j k hjk => (Ideal.isCoprime_span_singleton_iff _ _).2 (hcop hjk)) w
  set U := ∏ j, u j with hUdef
  have hU0 : U ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hu j
  have hUdeg : U.degree = ((∑ j, (u j).natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hU0, natDegree_prod _ _ fun j _ => hu j]
  have hdvdU : ∀ j, u j ∣ U := fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  refine ⟨r0 % U, ⟨?_, fun j => ?_⟩, ?_⟩
  · rw [← hUdeg]
    exact EuclideanDomain.mod_lt r0 hU0
  · have h := EuclideanDomain.mod_add_div r0 U
    have : r0 % U - w j = (r0 - w j) - U * (r0 / U) := by linear_combination h
    rw [this]
    exact dvd_sub (Ideal.mem_span_singleton.1 (hr0 j)) (dvd_mul_of_dvd_left (hdvdU j) _)
  · rintro y ⟨hy, hyc⟩
    have hv : (r0 % U).degree < U.degree := EuclideanDomain.mod_lt r0 hU0
    have hd : U ∣ y - r0 % U := by
      apply Finset.prod_dvd_of_coprime
      · intro j _ k _ hjk
        exact hcop hjk
      · intro j _
        have hv' : u j ∣ r0 % U - w j := by
          have h := EuclideanDomain.mod_add_div r0 U
          have : r0 % U - w j = (r0 - w j) - U * (r0 / U) := by linear_combination h
          rw [this]
          exact dvd_sub (Ideal.mem_span_singleton.1 (hr0 j)) (dvd_mul_of_dvd_left (hdvdU j) _)
        have : y - r0 % U = (y - w j) - (r0 % U - w j) := by ring
        rw [this]
        exact dvd_sub (hyc j) hv'
    have hlt : (y - r0 % U).degree < U.degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hUdeg ▸ hy) hv)
    exact sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hd hlt)

theorem isRelPrime_X_X_sub_two : IsRelPrime (X : ℤ[X]) (X - C 2) := by
  intro d h1 h2
  have h3 : d ∣ C 2 := by
    have := dvd_sub h1 h2
    rwa [sub_sub_cancel] at this
  rcases irreducible_X.dvd_iff.1 h1 with hd | ha
  · exact hd
  · exfalso
    have h4 : (X : ℤ[X]) ∣ C 2 := ha.dvd.trans h3
    rw [X_dvd_iff, coeff_C_zero] at h4
    norm_num at h4

theorem not_crt_int : ¬ CRT ℤ := by
  intro h
  obtain ⟨v, ⟨-, hv⟩, -⟩ := h 2 ![X, X - C 2] ![0, 1]
    (fun j => by fin_cases j
                 · exact X_ne_zero
                 · exact X_sub_C_ne_zero 2)
    (fun j k hjk => by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact isRelPrime_X_X_sub_two
      · exact isRelPrime_X_X_sub_two.symm
      · exact absurd rfl hjk)
  have h0 := eval_dvd (x := 0) (hv 0)
  have h1 := eval_dvd (x := 2) (hv 1)
  simp at h0 h1
  have h2 := sub_dvd_eval_sub 2 0 v
  rw [sub_eq_zero.1 h1, h0] at h2
  norm_num at h2

theorem solved : statement := ⟨fun S _ => field_crt S, not_crt_int⟩

end TAOCP.S4_6_2.Ex3
