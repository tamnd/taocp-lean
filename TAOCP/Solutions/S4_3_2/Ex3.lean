/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_2.Ex3

namespace TAOCP.S4_3_2.Ex3

/-- `gcd(lcm(a, b), c) = lcm(gcd(a, c), gcd(b, c))`, by comparing prime exponents. -/
theorem gcd_lcm_distrib {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have hac : Nat.gcd a c ≠ 0 := (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hc)).ne'
  have hbc : Nat.gcd b c ≠ 0 := (Nat.gcd_pos_of_pos_right b (Nat.pos_of_ne_zero hc)).ne'
  have hab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  apply Nat.eq_of_factorization_eq
  · exact (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hc)).ne'
  · exact Nat.lcm_ne_zero hac hbc
  · intro p
    rw [Nat.factorization_gcd hab hc, Nat.factorization_lcm hac hbc, Nat.factorization_lcm ha hb,
      Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
    simp only [Finsupp.sup_apply, Finsupp.inf_apply]
    exact inf_sup_right _ _ _

/-- If `gcd(m_j, c)` divides `z` for every `j ∈ s`, then so does `gcd(lcm_{j ∈ s} m_j, c)`. -/
theorem gcd_lcm_dvd {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (hm : ∀ j, 0 < m j) {c : ℕ}
    (hc : 0 < c) (z : ℕ) (s : Finset ι) :
    (∀ j ∈ s, Nat.gcd (m j) c ∣ z) → Nat.gcd (s.lcm m) c ∣ z ∧ s.lcm m ≠ 0 := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro b s _ ih h
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hb := h b (Finset.mem_insert_self b s)
    rw [Finset.lcm_insert]
    change Nat.gcd (Nat.lcm (m b) (s.lcm m)) c ∣ z ∧ Nat.lcm (m b) (s.lcm m) ≠ 0
    refine ⟨?_, Nat.lcm_ne_zero (hm b).ne' h2⟩
    rw [gcd_lcm_distrib (hm b).ne' h2 hc.ne']
    exact Nat.lcm_dvd hb h1

/-- Existence of a common solution, by adding one modulus at a time. -/
theorem exists_sol {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (u : ι → ℤ) (hm : ∀ j, 0 < m j)
    (hc : ∀ i j, u i ≡ u j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) (s : Finset ι) :
    ∃ x : ℤ, ∀ j ∈ s, x ≡ u j [ZMOD (m j : ℤ)] := by
  refine Finset.induction_on s ⟨0, by simp⟩ ?_
  intro c s _ ih
  obtain ⟨x, hx⟩ := ih
  have hg : ∀ j ∈ s, Nat.gcd (m j) (m c) ∣ (u c - x).natAbs := by
    intro j hj
    apply Int.ofNat_dvd_left.1
    have e1 : x ≡ u j [ZMOD (Nat.gcd (m j) (m c) : ℤ)] :=
      (hx j hj).of_dvd (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _))
    exact (e1.trans (hc j c)).dvd
  obtain ⟨hd, -⟩ := gcd_lcm_dvd m hm (hm c) _ s hg
  obtain ⟨q, hq⟩ := Int.ofNat_dvd_left.2 hd
  obtain ⟨A, B, hbez⟩ : ∃ A B : ℤ,
      ((Nat.gcd (s.lcm m) (m c) : ℕ) : ℤ) = (s.lcm m : ℕ) * A + (m c : ℕ) * B :=
    ⟨_, _, Nat.gcd_eq_gcd_ab (s.lcm m) (m c)⟩
  refine ⟨x + (s.lcm m : ℕ) * A * q, fun j hj => ?_⟩
  rcases Finset.mem_insert.1 hj with h | hj
  · subst h
    apply Int.modEq_iff_dvd.2
    exact ⟨B * q, by linear_combination hq + q * hbez⟩
  · have h1 : x + (s.lcm m : ℕ) * A * q ≡ x [ZMOD (s.lcm m : ℕ)] :=
      Int.modEq_iff_dvd.2 ⟨-(A * q), by ring⟩
    exact (h1.of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_lcm hj))).trans (hx j hj)

theorem solved : statement := by
  intro r m a u hm
  set M : ℕ := Finset.univ.lcm m with hMdef
  have hdvd : ∀ j, (m j : ℤ) ∣ (M : ℤ) :=
    fun j => Int.natCast_dvd_natCast.2 (Finset.dvd_lcm (Finset.mem_univ j))
  have hM : 0 < M := Nat.pos_of_ne_zero (by
    rw [hMdef, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨j, -, hj⟩
    exact (hm j).ne' hj)
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  constructor
  · intro hc
    obtain ⟨x0, hx0⟩ := exists_sol m u hm hc Finset.univ
    have hlo := Int.emod_nonneg (x0 - a) hM'.ne'
    have hhi := Int.emod_lt_of_pos (x0 - a) hM'
    have h1 : a + (x0 - a) % M ≡ x0 [ZMOD M] := by
      have := (Int.mod_modEq (x0 - a) M).add_left a
      rwa [show a + (x0 - a) = x0 by ring] at this
    have hx : ∀ j, a + (x0 - a) % M ≡ u j [ZMOD m j] :=
      fun j => (h1.of_dvd (hdvd j)).trans (hx0 j (Finset.mem_univ j))
    refine ⟨a + (x0 - a) % M, ⟨by linarith, by linarith, hx⟩, ?_⟩
    rintro y ⟨hy1, hy2, hy⟩
    have hdiv : (M : ℤ) ∣ y - (a + (x0 - a) % M) := by
      apply Int.ofNat_dvd_left.2
      rw [hMdef]
      apply Finset.lcm_dvd
      intro j _
      apply Int.ofNat_dvd_left.1
      exact ((hx j).trans (hy j).symm).dvd
    have h0 := Int.eq_zero_of_abs_lt_dvd hdiv (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
    linarith
  · intro hc ⟨x, hx⟩
    apply hc
    intro i j
    exact ((hx i).of_dvd (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _))).symm.trans
      ((hx j).of_dvd (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)))

end TAOCP.S4_3_2.Ex3
