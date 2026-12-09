/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_1

/-!
# Section 4.6.2: factorization of polynomials

This file proves the facts that the factoring methods of the section rest on.

* Squared factors and the derivative: if `u = v ^ 2 w` then `v` divides `u'` (Eq. (3)), so
  every repeated factor divides `gcd(u, u')` (Eq. (4)). Over a perfect field (every field of
  characteristic `0`, and `ZMod p`) `gcd(u, u') = 1` holds exactly when `u` is squarefree. A monic
  `u` has `gcd(u, u') = u` exactly when `u' = 0`, and over `ZMod p` a polynomial with `u' = 0` is
  a `p`-th power, `u = v(x ^ p) = v(x) ^ p` (Eq. (5)).
* Berlekamp's method over `ZMod p`: the identities `x ^ p - x = ∏ₛ (x - s)` (Eq. (9)) and
  `v ^ p - v = ∏ₛ (v - s)` (Eq. (10)); the solutions of `v ^ p ≡ v (mod u)` (Eq. (8)) form a
  subalgebra; every solution is congruent to a constant modulo each irreducible factor of `u`
  (the form (7)), and conversely; and the splitting `u = ∏ₛ gcd(u, v - s)` (Eq. (14)).
* Distinct-degree factorization: an irreducible `f` divides `x ^ (p ^ d) - x` exactly when
  `deg f` divides `d`; the polynomial `x ^ (p ^ d) - x` is squarefree and equals the product of
  the monic irreducibles whose degree divides `d`; so `gcd(x ^ (p ^ d) - x, u)` collects the
  irreducible factors of `u` of degree dividing `d`, and of degree exactly `d` once the smaller
  degrees are cast out (step D3). The irreducibility test of exercise 16 follows.
* The count of monic irreducible polynomials of degree `n` modulo `p`: `∑_{d ∣ n} d a_d = p ^ n`
  and, by Möbius inversion, `n a_n = ∑_{d ∣ n} μ(n / d) p ^ d`.
* Arithmetic on coefficient lists (product, power, the powers `x ^ (p ^ k) mod f`), so that small
  factorizations can be checked by `decide +kernel`: the example `x ^ 4 + x = x (x + 1)
  (x ^ 2 + x + 1)` modulo `2` split by Berlekamp's `v = x ^ 2 + x`, and the factorization (19)
  of the polynomial (15) modulo `13` into irreducibles of degrees `4`, `3` and `1`.

Left out: Algorithm N (null spaces of matrices), the running time estimates, the
Cantor and Zassenhaus probabilities, Hensel's lemma and the factorization over the integers.
-/

namespace TAOCP.S4_6_2

open Polynomial

/-! ### Squared factors and the derivative -/

section Derivative

/-- Eq. (3): if `u = v ^ 2 w` then the derivative `u'` is a multiple of `v`. -/
theorem dvd_derivative_of_eq_sq_mul {R : Type*} [CommRing R] {u v w : R[X]}
    (h : u = v ^ 2 * w) : v ∣ derivative u :=
  ⟨C 2 * derivative v * w + v * derivative w, by
    rw [h, derivative_mul, derivative_sq]; ring⟩

variable {K : Type*} [Field K] [DecidableEq K]

/-- Eq. (4): a squared factor `v ^ 2` of `u` makes `v` a divisor of `gcd(u, u')`. -/
theorem dvd_gcd_derivative_of_sq_dvd {u v : K[X]} (h : v ^ 2 ∣ u) :
    v ∣ gcd u (derivative u) := by
  obtain ⟨w, rfl⟩ := h
  exact dvd_gcd (dvd_mul_of_dvd_left (dvd_pow_self v two_ne_zero) w)
    (dvd_derivative_of_eq_sq_mul rfl)

omit [DecidableEq K] in
/-- Over a perfect field `u` and `u'` are relatively prime exactly when `u` is squarefree. Every
field of characteristic `0` is perfect, and so is every finite field. -/
theorem isCoprime_derivative_iff_squarefree [PerfectField K] {u : K[X]} :
    IsCoprime u (derivative u) ↔ Squarefree u := by
  rw [← separable_def]
  exact PerfectField.separable_iff_squarefree

/-- The test of step B1: over a perfect field the monic `gcd(u, u')` is `1` exactly when `u` is
squarefree. -/
theorem gcd_derivative_eq_one_iff [PerfectField K] {u : K[X]} :
    gcd u (derivative u) = 1 ↔ Squarefree u := by
  rw [← isCoprime_derivative_iff_squarefree, ← gcd_isUnit_iff]
  constructor
  · intro h
    rw [h]
    exact isUnit_one
  · intro h
    rw [← normalize_gcd]
    exact normalize_eq_one.2 h

/-- The case `d = u` of the text: for monic `u`, `gcd(u, u') = u` exactly when `u' = 0`. -/
theorem gcd_derivative_eq_self_iff {u : K[X]} (hu : u.Monic) :
    gcd u (derivative u) = u ↔ derivative u = 0 := by
  rw [gcd_eq_left_iff _ _ hu.normalize_eq_self]
  exact dvd_derivative_iff

/-- Eq. (5): over `ZMod p`, `v(x ^ p) = v(x) ^ p`. -/
theorem expand_eq_pow {p : ℕ} [Fact p.Prime] (v : (ZMod p)[X]) : expand (ZMod p) p v = v ^ p :=
  ZMod.expand_card v

/-- Over `ZMod p`, a polynomial whose derivative is `0` is a `p`-th power: `u = v ^ p` with `v`
the polynomial whose coefficient of `x ^ k` is the coefficient of `x ^ (p k)` in `u`. -/
theorem eq_contract_pow_of_derivative_eq_zero {p : ℕ} [Fact p.Prime] {u : (ZMod p)[X]}
    (h : derivative u = 0) : u = contract p u ^ p := by
  rw [← expand_eq_pow, expand_contract p h (Fact.out : p.Prime).ne_zero]

end Derivative

/-! ### Berlekamp's method -/

section Berlekamp

variable {p : ℕ} [Fact p.Prime]

/-- Eq. (9): modulo `p`, `x ^ p - x` is the product of `x - s` over all residues `s`. -/
theorem X_pow_sub_X_eq_prod : (X ^ p - X : (ZMod p)[X]) = ∏ s : ZMod p, (X - C s) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hm : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hp
  have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hr
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p := natDegree_X_pow_sub_X hp
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    (by rw [hr, hdeg, Finset.card_val, Finset.card_univ, ZMod.card])
  rw [← this, hr, Finset.prod_eq_multiset_prod]

/-- Eq. (10): for every polynomial `v` modulo `p`, `v ^ p - v = ∏ₛ (v - s)`. -/
theorem pow_sub_self_eq_prod (v : (ZMod p)[X]) : v ^ p - v = ∏ s : ZMod p, (v - C s) := by
  have := congrArg (aeval v) (X_pow_sub_X_eq_prod (p := p))
  simpa [map_prod, algebraMap_eq] using this

/-- For distinct residues `s ≠ t` the polynomials `v - s` and `v - t` are relatively prime. -/
theorem isCoprime_sub_C (v : (ZMod p)[X]) {s t : ZMod p} (h : s ≠ t) :
    IsCoprime (v - C s) (v - C t) := by
  refine ⟨C (t - s)⁻¹, -C (t - s)⁻¹, ?_⟩
  have : C (t - s)⁻¹ * (v - C s) + -C (t - s)⁻¹ * (v - C t) = C ((t - s)⁻¹ * (t - s)) := by
    rw [C_mul, C_sub]
    ring
  rw [this, inv_mul_cancel₀ (sub_ne_zero.2 h.symm), C_1]

/-- The solutions `v` of the congruence `v ^ p ≡ v (mod u)` of Eq. (8). They form a subalgebra:
the map `v ↦ v ^ p` respects sums and products and fixes the constants. -/
def solutions (u : (ZMod p)[X]) : Subalgebra (ZMod p) (ZMod p)[X] where
  carrier := {v | u ∣ v ^ p - v}
  mul_mem' {a b} ha hb := by
    have : (a * b) ^ p - a * b = (a ^ p - a) * b ^ p + a * (b ^ p - b) := by ring
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  add_mem' {a b} ha hb := by
    have : (a + b) ^ p - (a + b) = (a ^ p - a) + (b ^ p - b) := by
      rw [add_pow_char]
      ring
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [this]
    exact dvd_add ha hb
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, algebraMap_eq, ← C_pow, ZMod.pow_card, sub_self, dvd_zero]

theorem mem_solutions {u v : (ZMod p)[X]} : v ∈ solutions u ↔ u ∣ v ^ p - v := Iff.rfl

/-- Every solution of (8) has the form (7): modulo each irreducible factor `q` of `u` it is
congruent to a constant. -/
theorem exists_C_of_mem_solutions {u v q : (ZMod p)[X]} (hv : v ∈ solutions u)
    (hq : Irreducible q) (hqu : q ∣ u) : ∃ s : ZMod p, q ∣ v - C s := by
  have h : q ∣ ∏ s : ZMod p, (v - C s) := by
    rw [← pow_sub_self_eq_prod]
    exact hqu.trans hv
  obtain ⟨s, -, hs⟩ := hq.prime.exists_mem_finset_dvd h
  exact ⟨s, hs⟩

/-- Conversely, if `u` is the product of pairwise relatively prime factors `q i` and `v` is
congruent to a constant modulo each of them, then `v` solves (8). -/
theorem mem_solutions_of_forall {ι : Type*} (S : Finset ι) (q : ι → (ZMod p)[X])
    (hq : Set.Pairwise S (fun i j => IsCoprime (q i) (q j))) (v : (ZMod p)[X]) (t : ι → ZMod p)
    (hv : ∀ i ∈ S, q i ∣ v - C (t i)) : v ∈ solutions (∏ i ∈ S, q i) := by
  apply Finset.prod_dvd_of_coprime hq
  intro i hi
  refine (hv i hi).trans ?_
  rw [pow_sub_self_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)

/-- A common divisor of `u` and a product divides the product of the gcds. -/
theorem gcd_prod_dvd_prod_gcd {ι : Type*} (S : Finset ι) (u : (ZMod p)[X]) (f : ι → (ZMod p)[X]) :
    gcd u (∏ i ∈ S, f i) ∣ ∏ i ∈ S, gcd u (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (gcd_mul_dvd_mul_gcd _ _ _).trans (mul_dvd_mul_left _ ih)

/-- Eq. (14), exercise 7: if `u` is monic and `v ^ p ≡ v (mod u)`, then
`u = ∏ₛ gcd(u, v - s)`. -/
theorem prod_gcd_eq {u v : (ZMod p)[X]} (hu : u.Monic) (hv : v ∈ solutions u) :
    ∏ s : ZMod p, gcd u (v - C s) = u := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hmon : (∏ s : ZMod p, gcd u (v - C s)).Monic := by
    apply monic_prod_of_monic
    intro s _
    rw [← normalize_gcd]
    exact monic_normalize (gcd_ne_zero_of_left hu0)
  apply eq_of_monic_of_associated hmon hu
  apply associated_of_dvd_dvd
  · apply Finset.prod_dvd_of_coprime
    · intro s _ t _ hst
      exact ((isCoprime_sub_C v hst).of_isCoprime_of_dvd_left
        (gcd_dvd_right _ _)).of_isCoprime_of_dvd_right
        (gcd_dvd_right _ _)
    · intro s _
      exact gcd_dvd_left _ _
  · have h1 : u ∣ gcd u (∏ s : ZMod p, (v - C s)) := by
      apply dvd_gcd dvd_rfl
      rw [← pow_sub_self_eq_prod]
      exact hv
    exact h1.trans (gcd_prod_dvd_prod_gcd _ _ _)

end Berlekamp

/-! ### Distinct-degree factorization -/

section DistinctDegree

variable {p : ℕ} [Fact p.Prime]

/-- An irreducible `f` divides `x ^ (p ^ d) - x` exactly when its degree divides `d`. This is
`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X` of Mathlib, for `ZMod p`. -/
theorem dvd_X_pow_pow_sub_X_iff {f : (ZMod p)[X]} (hf : Irreducible f) (d : ℕ) :
    f ∣ X ^ p ^ d - X ↔ f.natDegree ∣ d := by
  have := hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)
  rw [Nat.card_zmod] at this
  exact this.symm

theorem X_pow_pow_sub_X_monic {d : ℕ} (hd : 0 < d) : (X ^ p ^ d - X : (ZMod p)[X]).Monic := by
  apply monic_X_pow_sub
  rw [degree_X]
  exact_mod_cast Nat.one_lt_pow hd.ne' (Fact.out : p.Prime).one_lt

/-- For `d > 0`, the polynomial `x ^ (p ^ d) - x` is squarefree. -/
theorem squarefree_X_pow_pow_sub_X {d : ℕ} (hd : 0 < d) :
    Squarefree (X ^ p ^ d - X : (ZMod p)[X]) :=
  (galois_poly_separable p (p ^ d) (dvd_pow_self p hd.ne')).squarefree

/-- The monic irreducible polynomials modulo `p` whose degree divides `d` (for `d > 0`), as the
distinct normalized factors of `x ^ (p ^ d) - x`. -/
noncomputable def irreducibles (p d : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (UniqueFactorizationMonoid.normalizedFactors (X ^ p ^ d - X : (ZMod p)[X])).toFinset

/-- The members of `irreducibles p d` are exactly the monic irreducibles of degree dividing `d`. -/
theorem mem_irreducibles {d : ℕ} (hd : 0 < d) {f : (ZMod p)[X]} :
    f ∈ irreducibles p d ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ d := by
  rw [irreducibles, Multiset.mem_toFinset,
    UniqueFactorizationMonoid.mem_normalizedFactors_iff' (X_pow_pow_sub_X_monic hd).ne_zero]
  constructor
  · rintro ⟨hi, hn, hdvd⟩
    refine ⟨?_, hi, (dvd_X_pow_pow_sub_X_iff hi d).1 hdvd⟩
    rw [← hn]
    exact monic_normalize hi.ne_zero
  · rintro ⟨hm, hi, hdvd⟩
    exact ⟨hi, hm.normalize_eq_self, (dvd_X_pow_pow_sub_X_iff hi d).2 hdvd⟩

/-- The text before step D1: `x ^ (p ^ d) - x` is the product of all monic irreducible polynomials
whose degree divides `d`. -/
theorem prod_irreducibles {d : ℕ} (hd : 0 < d) :
    ∏ f ∈ irreducibles p d, f = (X ^ p ^ d - X : (ZMod p)[X]) := by
  have h0 := (X_pow_pow_sub_X_monic (p := p) hd).ne_zero
  have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors h0).1
    (squarefree_X_pow_pow_sub_X hd)
  have hprod : ∏ f ∈ irreducibles p d, f =
      (UniqueFactorizationMonoid.normalizedFactors (X ^ p ^ d - X : (ZMod p)[X])).prod := by
    rw [irreducibles, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.2 hnd, Multiset.map_id']
  rw [hprod]
  apply eq_of_monic_of_associated _ (X_pow_pow_sub_X_monic hd)
    (UniqueFactorizationMonoid.prod_normalizedFactors h0)
  refine Multiset.prod_induction Monic _ (fun a b ha hb => ha.mul hb) monic_one ?_
  intro f hf
  have :=(UniqueFactorizationMonoid.mem_normalizedFactors_iff' h0).1 hf
  rw [← this.2.1]
  exact monic_normalize this.1.ne_zero

/-- `gcd(x ^ (p ^ d) - x, u)` collects the irreducible factors of `u` whose degree divides `d`. -/
theorem irreducible_dvd_gcd_iff {d : ℕ} (u : (ZMod p)[X]) {f : (ZMod p)[X]} (hf : Irreducible f) :
    f ∣ gcd (X ^ p ^ d - X) u ↔ f ∣ u ∧ f.natDegree ∣ d := by
  rw [dvd_gcd_iff, dvd_X_pow_pow_sub_X_iff hf, and_comm]

/-- The gcd of step D3 is squarefree, so it has each of those factors once. -/
theorem squarefree_gcd {d : ℕ} (hd : 0 < d) (u : (ZMod p)[X]) :
    Squarefree (gcd (X ^ p ^ d - X) u) :=
  (squarefree_X_pow_pow_sub_X hd).squarefree_of_dvd (gcd_dvd_left _ _)

/-- Step D3 as the algorithm computes it: with `w = x ^ (p ^ d) mod v`, the gcd of `w - x` and
`v` is the gcd of `x ^ (p ^ d) - x` and `v`. -/
theorem gcd_mod_sub_X (d : ℕ) (v : (ZMod p)[X]) :
    gcd (X ^ p ^ d % v - X) v = gcd (X ^ p ^ d - X) v := by
  have h : X ^ p ^ d - X = (X ^ p ^ d % v - X) + v * (X ^ p ^ d / v) := by
    have := EuclideanDomain.mod_add_div (X ^ p ^ d : (ZMod p)[X]) v
    linear_combination -this
  have h' : X ^ p ^ d % v - X = (X ^ p ^ d - X) - v * (X ^ p ^ d / v) := by
    rw [h]
    ring
  apply dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
  · refine dvd_gcd ?_ (gcd_dvd_right _ _)
    rw [h]
    exact dvd_add (gcd_dvd_left _ _) (dvd_mul_of_dvd_left (gcd_dvd_right _ _) _)
  · refine dvd_gcd ?_ (gcd_dvd_right _ _)
    rw [h']
    exact dvd_sub (gcd_dvd_left _ _) (dvd_mul_of_dvd_left (gcd_dvd_right _ _) _)

/-- The invariant of step D2: when `v` has no irreducible factor of degree below `d`, the gcd
of step D3 collects the irreducible factors of `v` of degree exactly `d`. -/
theorem irreducible_dvd_gcd_iff_of_forall {d : ℕ} (hd : 0 < d) (v : (ZMod p)[X])
    (hv : ∀ g, Irreducible g → g ∣ v → d ≤ g.natDegree) {f : (ZMod p)[X]} (hf : Irreducible f) :
    f ∣ gcd (X ^ p ^ d - X) v ↔ f ∣ v ∧ f.natDegree = d := by
  rw [irreducible_dvd_gcd_iff v hf]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, le_antisymm (Nat.le_of_dvd hd h2) (hv f hf h1)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 ▸ dvd_rfl⟩

/-- The irreducibility test of exercise 16: a polynomial `f` of degree `n > 0` modulo `p` is
irreducible when `f` divides `x ^ (p ^ n) - x` and is prime to `x ^ (p ^ (n / q)) - x` for every
prime `q` dividing `n`. -/
theorem irreducible_of_test {f : (ZMod p)[X]} (hn : 0 < f.natDegree)
    (h1 : f ∣ X ^ p ^ f.natDegree - X)
    (h2 : ∀ q, q.Prime → q ∣ f.natDegree → IsCoprime f (X ^ p ^ (f.natDegree / q) - X)) :
    Irreducible f := by
  obtain ⟨g, hg, hgf⟩ := exists_irreducible_of_natDegree_pos hn
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hn
  have hgn : g.natDegree ∣ f.natDegree := (dvd_X_pow_pow_sub_X_iff hg _).1 (hgf.trans h1)
  have hle : f.natDegree ≤ g.natDegree := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨k, hk⟩ := hgn
    have hk1 : k ≠ 1 := by
      rintro rfl
      omega
    have hk0 : k ≠ 0 := by
      rintro rfl
      omega
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
    have hqn : q ∣ f.natDegree := hk ▸ dvd_mul_of_dvd_right hqk _
    have hgd : g.natDegree ∣ f.natDegree / q := by
      obtain ⟨j, rfl⟩ := hqk
      refine ⟨j, ?_⟩
      rw [hk, ← mul_assoc, mul_comm _ q, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
    have hg2 : g ∣ X ^ p ^ (f.natDegree / q) - X := (dvd_X_pow_pow_sub_X_iff hg _).2 hgd
    exact hg.not_isUnit ((h2 q hq hqn).isUnit_of_dvd' hgf hg2)
  exact (associated_of_dvd_of_natDegree_le hgf hf0 hle).irreducible hg

end DistinctDegree

/-! ### The number of irreducible polynomials -/

section Count

variable {p : ℕ} [Fact p.Prime]

/-- `numIrred p n` is the number of monic irreducible polynomials of degree `n` modulo `p`. -/
noncomputable def numIrred (p n : ℕ) : ℕ :=
  Nat.card {f : (ZMod p)[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n}

theorem numIrred_eq_card {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    numIrred p d = ((irreducibles p n).filter (fun f => f.natDegree = d)).card := by
  rw [numIrred, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  rw [Finset.mem_filter, mem_irreducibles hn]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2, h3 ▸ hd⟩, h3⟩
  · rintro ⟨⟨h1, h2, -⟩, h3⟩
    exact ⟨h1, h2, h3⟩

/-- Comparing degrees in `x ^ (p ^ n) - x = ∏ f`: `∑_{d ∣ n} d a_d = p ^ n`. -/
theorem sum_divisors_mul_numIrred {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * numIrred p d = p ^ n := by
  have hdeg := congrArg natDegree (prod_irreducibles (p := p) hn)
  rw [natDegree_prod_of_monic _ _ (fun f hf => ((mem_irreducibles hn).1 hf).1),
    natDegree_X_pow_sub_X (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt)] at hdeg
  rw [← hdeg, ← Finset.sum_fiberwise_of_maps_to (g := natDegree) (t := n.divisors)]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [numIrred_eq_card hn (Nat.dvd_of_mem_divisors hd), Finset.sum_congr rfl
      (fun f hf => (Finset.mem_filter.1 hf).2), Finset.sum_const, smul_eq_mul, mul_comm]
  · intro f hf
    exact Nat.mem_divisors.2 ⟨((mem_irreducibles hn).1 hf).2.2, hn.ne'⟩

/-- Möbius inversion of `sum_divisors_mul_numIrred` (exercise 4): for `n > 0`,
`n a_n = ∑_{d ∣ n} μ(n / d) p ^ d`. -/
theorem mul_numIrred_eq {n : ℕ} (hn : 0 < n) :
    (n * numIrred p n : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * (p : ℤ) ^ x.2 := by
  have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (d * numIrred p d : ℤ)) (g := fun n => (p : ℤ) ^ n)).1
    (fun n hn => by exact_mod_cast sum_divisors_mul_numIrred hn) n hn
  exact this.symm

end Count

/-! ### Coefficient lists -/

section Lists

open TAOCP.S4_6_1

variable {R : Type*} [CommRing R]

/-- The sum of two coefficient lists. -/
def addL : List R → List R → List R
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

/-- The product of a coefficient list by a constant. -/
def smulL (c : R) (l : List R) : List R := l.map (c * ·)

/-- The product of two coefficient lists, by the schoolbook rule. -/
def mulL : List R → List R → List R
  | [], _ => []
  | a :: l, m => addL (smulL a m) (0 :: mulL l m)

/-- The difference of two coefficient lists. -/
def subL (l m : List R) : List R := addL l (smulL (-1) m)

theorem ofList_addL : ∀ l m : List R, ofList (addL l m) = ofList l + ofList m
  | [], m => by simp [addL, ofList]
  | a :: l, [] => by simp [addL, ofList]
  | a :: l, b :: m => by
    simp only [addL, ofList, ofList_addL l m, C_add]
    ring

theorem ofList_smulL (c : R) : ∀ l : List R, ofList (smulL c l) = C c * ofList l
  | [] => by simp [smulL, ofList]
  | a :: l => by
    have := ofList_smulL c l
    simp only [smulL, List.map_cons, ofList, C_mul] at this ⊢
    rw [this]
    ring

theorem ofList_mulL : ∀ l m : List R, ofList (mulL l m) = ofList l * ofList m
  | [], m => by simp [mulL, ofList]
  | a :: l, m => by
    simp only [mulL, ofList_addL, ofList_smulL, ofList, ofList_mulL l m, map_zero]
    ring

theorem ofList_subL (l m : List R) : ofList (subL l m) = ofList l - ofList m := by
  simp only [subL, ofList_addL, ofList_smulL, map_neg, map_one]
  ring

variable {K : Type*} [Field K] [DecidableEq K]

/-- `a ^ n mod f`, reducing after each product. -/
def powModL (a f : List K) : ℕ → List K
  | 0 => [1]
  | n + 1 => modL (mulL (powModL a f n) a) f

/-- The list `x ^ (q ^ k) mod f`, by `k` rounds of raising to the power `q` modulo `f`; this is
step D2 of the distinct-degree method, and gives the rows `x ^ (q k)` of Berlekamp's matrix. -/
def frobL (q : ℕ) (f : List K) : ℕ → List K
  | 0 => [0, 1]
  | k + 1 => powModL (frobL q f k) f q

/-- `f` divides `u - (u mod f)`. -/
theorem dvd_sub_modL (u f : List K) (hf : f ≠ []) (hl : f.getD (f.length - 1) 0 ≠ 0) :
    ofList f ∣ ofList u - ofList (modL u f) := by
  obtain ⟨q, hq, -⟩ := modL_spec u f hf hl
  exact ⟨ofList q, by rw [hq]; ring⟩

theorem dvd_pow_sub_powModL (a f : List K) (hf : f ≠ []) (hl : f.getD (f.length - 1) 0 ≠ 0) :
    ∀ n, ofList f ∣ ofList a ^ n - ofList (powModL a f n)
  | 0 => by simp [powModL, ofList]
  | n + 1 => by
    have h1 := dvd_pow_sub_powModL a f hf hl n
    have h2 := dvd_sub_modL (mulL (powModL a f n) a) f hf hl
    rw [ofList_mulL] at h2
    have : ofList a ^ (n + 1) - ofList (powModL a f (n + 1)) =
        (ofList a ^ n - ofList (powModL a f n)) * ofList a +
        (ofList (powModL a f n) * ofList a - ofList (modL (mulL (powModL a f n) a) f)) := by
      simp only [powModL]
      ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2

/-- `frobL q f k` is congruent to `x ^ (q ^ k)` modulo `f`. -/
theorem dvd_X_pow_sub_frobL (q : ℕ) (f : List K) (hf : f ≠ []) (hl : f.getD (f.length - 1) 0 ≠ 0) :
    ∀ k, ofList f ∣ X ^ q ^ k - ofList (frobL q f k)
  | 0 => by simp [frobL, ofList]
  | k + 1 => by
    have h1 := dvd_X_pow_sub_frobL q f hf hl k
    have h2 := dvd_pow_sub_powModL (frobL q f k) f hf hl q
    have h3 : X ^ q ^ k - ofList (frobL q f k) ∣ (X ^ q ^ k) ^ q - ofList (frobL q f k) ^ q :=
      sub_dvd_pow_sub_pow _ _ _
    have : X ^ q ^ (k + 1) - ofList (frobL q f (k + 1)) =
        ((X ^ q ^ k) ^ q - ofList (frobL q f k) ^ q) +
        (ofList (frobL q f k) ^ q - ofList (powModL (frobL q f k) f q)) := by
      simp only [frobL]
      ring
    rw [this]
    exact dvd_add (h1.trans h3) h2

/-- A decidable certificate that `f` divides `x ^ (q ^ k) - x`. -/
theorem dvd_X_pow_pow_sub_X_of_frobL (q : ℕ) (f : List K) (hf : f ≠ [])
    (hl : f.getD (f.length - 1) 0 ≠ 0) (k : ℕ) (h : trim (subL (frobL q f k) [0, 1]) = []) :
    ofList f ∣ X ^ q ^ k - X := by
  have h0 : ofList (subL (frobL q f k) [0, 1]) = 0 := by rw [← ofList_trim, h]; rfl
  rw [ofList_subL] at h0
  have hX : ofList ([0, 1] : List K) = X := by simp [ofList]
  rw [hX, sub_eq_zero] at h0
  have := dvd_X_pow_sub_frobL q f hf hl k
  rwa [h0] at this

/-- A decidable certificate that `f` is prime to `x ^ (q ^ k) - x`: Euclid's algorithm on `f` and
`(x ^ (q ^ k) mod f) - x` ends with a nonzero constant. -/
theorem isCoprime_X_pow_pow_sub_X_of_frobL (q : ℕ) (f : List K) (hf : f ≠ [])
    (hl : f.getD (f.length - 1) 0 ≠ 0) (k : ℕ)
    (h : (trim (euclid f (subL (frobL q f k) [0, 1]))).length = 1) :
    IsCoprime (ofList f) (X ^ q ^ k - X) := by
  obtain ⟨c, hc1⟩ := List.length_eq_one_iff.1 h
  have hc : c ≠ 0 := by
    have := trim_last (euclid f (subL (frobL q f k) [0, 1])) (by rw [hc1]; simp)
    simpa [hc1] using this
  obtain ⟨-, -, a, b, hab⟩ := euclid_spec f (subL (frobL q f k) [0, 1])
  rw [← ofList_trim, hc1, ofList_subL] at hab
  have hX : ofList ([0, 1] : List K) = X := by simp [ofList]
  have hc' : ofList [c] = C c := by simp [ofList]
  rw [hX, hc'] at hab
  obtain ⟨r, hr⟩ := dvd_X_pow_sub_frobL q f hf hl k
  refine ⟨C c⁻¹ * (a - b * r), C c⁻¹ * b, ?_⟩
  have e : X ^ q ^ k - X = (ofList (frobL q f k) - X) + ofList f * r := by
    rw [← hr]
    ring
  rw [e]
  calc _ = C c⁻¹ * (a * ofList f + b * (ofList (frobL q f k) - X)) := by ring
    _ = 1 := by rw [← hab, ← C_mul, inv_mul_cancel₀ hc, C_1]

/-- The monic gcd of two polynomials given by lists is the result of Euclid's algorithm, when that
result is monic. -/
theorem gcd_eq_euclid (u v : List K) (hm : (ofList (euclid u v)).Monic) :
    gcd (ofList u) (ofList v) = ofList (euclid u v) := by
  obtain ⟨h1, h2, -⟩ := euclid_spec u v
  have h3 : gcd (ofList u) (ofList v) ∣ ofList (euclid u v) :=
    dvd_euclid u v _ (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have h4 : ofList (euclid u v) ∣ gcd (ofList u) (ofList v) := dvd_gcd h1 h2
  have hg0 : gcd (ofList u) (ofList v) ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at h3
    exact hm.ne_zero h3
  refine eq_of_monic_of_associated ?_ hm (associated_of_dvd_dvd h3 h4)
  rw [← normalize_gcd]
  exact monic_normalize hg0

omit [DecidableEq K] in
/-- A list with last entry `1` gives a monic polynomial. -/
theorem monic_ofList (l : List K) (n : ℕ) (hl : l.length = n + 1) (h1 : l.getD n 0 = 1) :
    (ofList l).Monic := by
  have hd := degree_ofList_eq l n hl (by rw [h1]; exact one_ne_zero)
  rw [Monic, leadingCoeff, natDegree_eq_of_degree_eq_some hd, coeff_ofList, h1]

omit [DecidableEq K] in
theorem natDegree_ofList (l : List K) (n : ℕ) (hl : l.length = n + 1) (h1 : l.getD n 0 ≠ 0) :
    (ofList l).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_ofList_eq l n hl h1)

/-- The irreducibility test, as a certificate that `decide` can check: a list `f` of length
`n + 1` with nonzero last entry gives an irreducible polynomial modulo `p` when
`x ^ (p ^ n) mod f = x` and Euclid's algorithm on `f` and `x ^ (p ^ m) mod f - x` ends with a
nonzero constant for every proper divisor `m` of `n`. -/
theorem irreducible_ofList_of_frobL {p : ℕ} [Fact p.Prime] (f : List (ZMod p)) (n : ℕ)
    (hl : f.length = n + 1) (hlast : f.getD n 0 ≠ 0) (hn : 0 < n)
    (h1 : trim (subL (frobL p f n) [0, 1]) = [])
    (h2 : ∀ m < n, m ∣ n → (trim (euclid f (subL (frobL p f m) [0, 1]))).length = 1) :
    Irreducible (ofList f) := by
  have hf : f ≠ [] := by
    rintro rfl
    simp at hl
  have hl' : f.getD (f.length - 1) 0 ≠ 0 := by rwa [hl, Nat.add_sub_cancel]
  have hdeg := natDegree_ofList f n hl hlast
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [hdeg]; exact hn),
    Nat.card_zmod, hdeg]
  refine ⟨dvd_X_pow_pow_sub_X_of_frobL p f hf hl' n h1, fun m hm hmn => ?_⟩
  exact isCoprime_X_pow_pow_sub_X_of_frobL p f hf hl' m
    (h2 m (lt_of_le_of_ne (Nat.le_of_dvd hn hm) hmn) hm)

end Lists

/-! ### Examples -/

section Examples

open TAOCP.S4_6_1

theorem two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  have := CharP.cast_eq_zero (ZMod 2)[X] 2
  exact_mod_cast this

/-- Berlekamp's method on `u = x ^ 4 + x` modulo `2`: `v = x ^ 2 + x` solves (8) (in fact
`v ^ 2 - v = u`), and the gcds of Eq. (14) are `gcd(u, v) = x ^ 2 + x` and
`gcd(u, v - 1) = x ^ 2 + x + 1`, so `u = (x ^ 2 + x)(x ^ 2 + x + 1)`. The gcds are computed by
Euclid's algorithm in the kernel. -/
theorem berlekamp_example :
    (X ^ 2 + X : (ZMod 2)[X]) ∈ solutions (X ^ 4 + X) ∧
    gcd (X ^ 4 + X) (X ^ 2 + X - C 0 : (ZMod 2)[X]) = X ^ 2 + X ∧
    gcd (X ^ 4 + X) (X ^ 2 + X - C 1 : (ZMod 2)[X]) = X ^ 2 + X + 1 ∧
    ∏ s : ZMod 2, gcd (X ^ 4 + X) (X ^ 2 + X - C s) = (X ^ 4 + X : (ZMod 2)[X]) := by
  have hsol : (X ^ 2 + X : (ZMod 2)[X]) ∈ solutions (X ^ 4 + X) := by
    rw [mem_solutions]
    exact ⟨1, by linear_combination (X ^ 3 - X) * two_eq_zero⟩
  have hu : ofList ([0, 1, 0, 0, 1] : List (ZMod 2)) = X ^ 4 + X := by
    simp only [ofList, map_zero, map_one]
    ring
  have hv1 : ofList ([-1, 1, 1] : List (ZMod 2)) = X ^ 2 + X - C 1 := by
    simp only [ofList, map_one, map_neg]
    ring
  have hg0 : ofList ([0, 1, 1] : List (ZMod 2)) = X ^ 2 + X := by
    simp only [ofList, map_zero, map_one]
    ring
  have hg1 : ofList ([1, 1, 1] : List (ZMod 2)) = X ^ 2 + X + 1 := by
    simp only [ofList, map_one]
    ring
  have e0 : euclid ([0, 1, 0, 0, 1] : List (ZMod 2)) [0, 1, 1] = [0, 1, 1] := by decide +kernel
  have e1 : euclid ([0, 1, 0, 0, 1] : List (ZMod 2)) [-1, 1, 1] = [1, 1, 1] := by decide +kernel
  have m0 := monic_ofList ([0, 1, 1] : List (ZMod 2)) 2 rfl rfl
  have m1 := monic_ofList ([1, 1, 1] : List (ZMod 2)) 2 rfl rfl
  have g0 := gcd_eq_euclid ([0, 1, 0, 0, 1] : List (ZMod 2)) [0, 1, 1] (by rw [e0]; exact m0)
  have g1 := gcd_eq_euclid ([0, 1, 0, 0, 1] : List (ZMod 2)) [-1, 1, 1] (by rw [e1]; exact m1)
  rw [e0, hu, hg0] at g0
  rw [e1, hu, hv1, hg1] at g1
  refine ⟨hsol, by rw [C_0, sub_zero]; exact g0, g1, prod_gcd_eq ?_ hsol⟩
  exact (monic_X_pow 4).add_of_left (by rw [degree_X, degree_X_pow]; norm_num)

instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The factorization (19): modulo `13` the polynomial (15) is the product of irreducible factors
of degrees `4`, `3` and `1`. The product is checked on coefficient lists and the two larger factors
by the test of exercise 16, all in the kernel. -/
theorem factorization_19 :
    (X ^ 8 + X ^ 6 + 10 * X ^ 4 + 10 * X ^ 3 + 8 * X ^ 2 + 2 * X + 8 : (ZMod 13)[X]) =
      (X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 4 * X + 6) * (X ^ 3 + 8 * X ^ 2 + 4 * X + 12) * (X + 3) ∧
    Irreducible (X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 4 * X + 6 : (ZMod 13)[X]) ∧
    Irreducible (X ^ 3 + 8 * X ^ 2 + 4 * X + 12 : (ZMod 13)[X]) ∧
    Irreducible (X + 3 : (ZMod 13)[X]) := by
  have hf : ofList ([6, 4, 3, 2, 1] : List (ZMod 13)) =
      X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 4 * X + 6 := by
    simp only [ofList, map_one, map_ofNat]
    ring
  have hg : ofList ([12, 4, 8, 1] : List (ZMod 13)) = X ^ 3 + 8 * X ^ 2 + 4 * X + 12 := by
    simp only [ofList, map_one, map_ofNat]
    ring
  have hh : ofList ([3, 1] : List (ZMod 13)) = X + 3 := by
    simp only [ofList, map_one, map_ofNat]
    ring
  have hu : ofList ([8, 2, 8, 10, 10, 0, 1, 0, 1] : List (ZMod 13)) =
      X ^ 8 + X ^ 6 + 10 * X ^ 4 + 10 * X ^ 3 + 8 * X ^ 2 + 2 * X + 8 := by
    simp only [ofList, map_zero, map_one, map_ofNat]
    ring
  have hm : mulL (mulL ([6, 4, 3, 2, 1] : List (ZMod 13)) [12, 4, 8, 1]) [3, 1] =
      [8, 2, 8, 10, 10, 0, 1, 0, 1] := by decide +kernel
  have hprod := congrArg ofList hm
  rw [ofList_mulL, ofList_mulL, hf, hg, hh, hu] at hprod
  refine ⟨hprod.symm, ?_, ?_, ?_⟩
  · rw [← hf]
    exact irreducible_ofList_of_frobL _ 4 rfl (by decide) (by norm_num) (by decide +kernel)
      (by decide +kernel)
  · rw [← hg]
    exact irreducible_ofList_of_frobL _ 3 rfl (by decide) (by norm_num) (by decide +kernel)
      (by decide +kernel)
  · apply irreducible_of_degree_eq_one
    compute_degree!

end Examples

end TAOCP.S4_6_2
