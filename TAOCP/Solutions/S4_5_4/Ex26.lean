/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.V2.S4_5_4
import TAOCP.Problems.S4_5_4.Ex26

/-! # Exercise 4.5.4-26: a solution

Let `q` be the least prime factor of `N`. For each prime `p ∣ f`, the residue
of `x_p` modulo `q` has `x_p^(N-1) = 1` but `x_p^((N-1)/p) ≠ 1`, since a
common factor `q` of `x_p^((N-1)/p) - 1` and `N` is ruled out. So the power
of `p` in `f` divides the order of `x_p` modulo `q`, which divides `q - 1`.
Hence `f ∣ q - 1` and `q > f`. If `N` were composite, then
`(f + 1)^2 ≤ q^2 ≤ N = f r + 1 < (f + 1)^2`, using `r ≤ f + 1`.
-/

namespace TAOCP.S4_5_4.Ex26

/-- The solution of exercise 4.5.4-26. -/
theorem solved : statement := by
  intro N f r hN hr hrf h
  have hf : f ≠ 0 := by
    rintro rfl
    obtain ⟨x, h2, -⟩ := h 2 Nat.prime_two (dvd_zero 2)
    subst hN
    simp at h2
  have hN1 : N - 1 = f * r := by
    rw [hN, Nat.add_sub_cancel]
  have hfr : 1 ≤ f * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hf (by omega))
  have hN2 : 2 ≤ N := by omega
  by_contra hNp
  set q := N.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hsq : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  have : Fact q.Prime := ⟨hq⟩
  have hfq : f ∣ q - 1 := by
    apply TAOCP.S4_5_4.dvd_of_forall_prime_pow hf (by have := hq.two_le; omega)
    intro p hp hpf
    obtain ⟨x, h1, h2⟩ := h p hp hpf
    have hpN : p ∣ N - 1 := hN1 ▸ hpf.mul_right r
    have hmod : ∀ k : ℕ, ((x : ZMod q) ^ k = 1 ↔ (q : ℤ) ∣ x ^ k - 1) := by
      intro k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one,
        sub_eq_zero]
    have ha1 : (x : ZMod q) ^ (N - 1) = 1 := by
      rw [hmod]
      have hNd : (N : ℤ) ∣ x ^ (N - 1) - 1 := by
        have h1N : (1 : ℤ) % (N : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
        have hme : (1 : ℤ) ≡ x ^ (N - 1) [ZMOD (N : ℤ)] := by
          unfold Int.ModEq
          rw [h1N, h1]
        exact hme.dvd
      exact (Int.natCast_dvd_natCast.mpr hqN).trans hNd
    have ha2 : (x : ZMod q) ^ ((N - 1) / p) ≠ 1 := by
      rw [Ne, hmod]
      intro hd
      have := Int.dvd_gcd hd (Int.natCast_dvd_natCast.mpr hqN)
      rw [h2] at this
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
    have ha0 : (x : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at ha1
      exact zero_ne_one ha1
    have ho := TAOCP.S4_5_4.pow_factorization_dvd_orderOf hp hpN (by omega) ha1 ha2
    have hle : f.factorization p ≤ (N - 1).factorization p :=
      (Nat.factorization_le_iff_dvd hf (by omega)).mpr (hN1 ▸ dvd_mul_right f r) p
    exact (Nat.pow_dvd_pow p hle).trans (ho.trans (ZMod.orderOf_dvd_card_sub_one ha0))
  have hfq' : f + 1 ≤ q := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega) hfq
    omega
  have h1 : (f + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hfq' 2
  have h2 : f * r ≤ f * (f + 1) := Nat.mul_le_mul_left f hrf
  have h3 : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr hf
  nlinarith

end TAOCP.S4_5_4.Ex26
