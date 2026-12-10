/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 3.3.4: The spectral test

This file sets up the spectral test of a linear congruential generator with multiplier `a` and
modulus `m` through integer vectors.

* The linear form `u₁ + a u₂ + ⋯ + a^{t-1} u_t` of congruence (15) (`qform`), the integer
  vectors that satisfy (15) (`Dual`), and the accuracy `ν_t` of Eq. (16) as the least squared
  length of a nonzero solution (`nuSq`, `nu`). Coordinates are indexed from `0`.
* The lattice `L₀` of Eq. (10) for the generator (`L0`); the points `(s^i(x) - s^i(0))/m` of
  a period lie in it (`iterate_point_mem_L0`). A real vector `U` gives a family of parallel
  hyperplanes `U · X = q` (`q ∈ ℤ`) that covers `L₀` if and only if `U` is an integer solution
  of (15) (`covers_iff`); neighbouring hyperplanes are `1/|U|` apart (`gap_eq`); so `1/ν_t` is
  the largest distance between neighbouring hyperplanes over all families that cover `L₀`
  (`isGreatest_gap`).
* `ν_{t+1} ≤ ν_t` (`nuSq_succ_le`), `ν_1 = |m|` (`nu_one`, Exercise 1) and `ν_2² ≤ 1 + a²`.
* The two-dimensional case by Gauss reduction (`gaussLoop`): the reduction keeps the lattice and
  the determinant up to sign, and ends with a basis `p, q` such that `2|p · q| ≤ p · p ≤ q · q`;
  two solutions with determinant `m` span all solutions (`inSpan_iff_of_det`), and a reduced
  basis has `p` as a shortest nonzero vector (`reduced_le`, Exercise 4); hence `ν_2²` is
  the squared length of the first output vector (`nuSq_two_eq_gauss`). The values of `ν_2²` in
  all 21 lines of Table 1 are checked by `decide +kernel` (`table1`).
* The bound `3 ν_2⁴ ≤ 4 m²` (`three_mul_nuSq_sq_le`), that is `ν_2² ≤ γ_2 m` with Hermite's
  constant `γ_2 = (4/3)^{1/2}` (`nu_two_sq_le`).
* The figure of merit `μ_t` of Eq. (35) (`mu`), its values for `t = 1, 2, 3`, and the bound
  `μ_2 ≤ π (4/3)^{1/2}`.
* A box search for `ν_t` in higher dimensions (`le_nuSq_of_boxCheck`), used to check the values
  of `ν_3` to `ν_6` for line 5 of Table 1 and Exercise 14 by `decide +kernel`.
* The values of `ν_3` and `ν_4` for two generators of potency 2 (`potency_two_examples`), the
  cases that Exercise 3 sets apart.
* Steps S1 to S3 of Algorithm S (`algS2`), checked against Table 1 (`algS2_table1`); Exercise 5
  states that they compute `ν_2²` in general.

Left out: the general lattice reduction of steps S4 to S11 of Algorithm S, Lemma A for general
quadratic forms, the bounds (40) and the table of `γ_t` for `t ≥ 3`, and the discrepancy
estimates of Theorem N.
-/

open Finset

namespace TAOCP.S3_3_4

/-! ## The dual lattice and `ν_t` -/

/-- The linear form `u₁ + a u₂ + ⋯ + a^{t-1} u_t` of congruence (15), indexed from `0`. -/
def qform {t : ℕ} (a : ℤ) (u : Fin t → ℤ) : ℤ := ∑ i : Fin t, a ^ i.val * u i

/-- The integer vectors `u` with `u₁ + a u₂ + ⋯ + a^{t-1} u_t ≡ 0 (mod m)`, congruence (15). -/
def Dual (m a : ℤ) (t : ℕ) : Set (Fin t → ℤ) := {u | m ∣ qform a u}

/-- The squared length `u₁² + ⋯ + u_t²`. -/
def normSq {t : ℕ} (u : Fin t → ℤ) : ℤ := ∑ i, u i ^ 2

/-- `ν_t²`, Eq. (16): the least squared length of a nonzero solution of (15). -/
noncomputable def nuSq (m a : ℤ) (t : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ u ∈ Dual m a t, u ≠ 0 ∧ normSq u = n}

/-- The accuracy `ν_t` of the generator in `t` dimensions. -/
noncomputable def nu (m a : ℤ) (t : ℕ) : ℝ := Real.sqrt (nuSq m a t)

variable {m a : ℤ} {t : ℕ}

theorem normSq_nonneg (u : Fin t → ℤ) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun i _ => sq_nonneg (u i)

theorem sq_le_normSq (u : Fin t → ℤ) (i : Fin t) : u i ^ 2 ≤ normSq u :=
  Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)

theorem normSq_pos {u : Fin t → ℤ} (hu : u ≠ 0) : 0 < normSq u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have : 0 < u i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
  exact lt_of_lt_of_le this (sq_le_normSq u i)

theorem single_mem_dual (m a : ℤ) (t : ℕ) :
    (Pi.single 0 m : Fin (t + 1) → ℤ) ∈ Dual m a (t + 1) := by
  simp [Dual, qform, Pi.single_apply]

theorem exists_nuSq (hm : m ≠ 0) (ht : 0 < t) :
    ∃ u ∈ Dual m a t, u ≠ 0 ∧ normSq u = nuSq m a t := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ht.ne'
  have hne : {n : ℕ | ∃ u ∈ Dual m a (t + 1), u ≠ 0 ∧ normSq u = n}.Nonempty := by
    refine ⟨(normSq (Pi.single 0 m : Fin (t + 1) → ℤ)).toNat, Pi.single 0 m,
      single_mem_dual m a t, fun h => hm (by simpa using congrFun h 0), ?_⟩
    exact (Int.toNat_of_nonneg (normSq_nonneg _)).symm
  exact Nat.sInf_mem hne

theorem nuSq_le {u : Fin t → ℤ} (hu : u ∈ Dual m a t) (h0 : u ≠ 0) :
    (nuSq m a t : ℤ) ≤ normSq u := by
  have h := Nat.sInf_le (s := {n : ℕ | ∃ u ∈ Dual m a t, u ≠ 0 ∧ normSq u = n})
    ⟨u, hu, h0, (Int.toNat_of_nonneg (normSq_nonneg u)).symm⟩
  calc (nuSq m a t : ℤ) ≤ ((normSq u).toNat : ℤ) := Nat.cast_le.mpr h
    _ = normSq u := Int.toNat_of_nonneg (normSq_nonneg u)

theorem le_nuSq (hm : m ≠ 0) (ht : 0 < t) {n : ℤ}
    (h : ∀ u ∈ Dual m a t, u ≠ 0 → n ≤ normSq u) : n ≤ nuSq m a t := by
  obtain ⟨u, hu, h0, he⟩ := exists_nuSq (a := a) hm ht
  rw [← he]
  exact h u hu h0

theorem nuSq_pos (hm : m ≠ 0) (ht : 0 < t) : 0 < nuSq m a t := by
  obtain ⟨u, -, h0, he⟩ := exists_nuSq (a := a) hm ht
  have := normSq_pos h0
  omega

/-- A solution of (15) in `t` dimensions gives one in `t + 1` dimensions, so `ν_{t+1} ≤ ν_t`. -/
theorem nuSq_succ_le (hm : m ≠ 0) (ht : 0 < t) : nuSq m a (t + 1) ≤ nuSq m a t := by
  obtain ⟨u, hu, h0, he⟩ := exists_nuSq (a := a) hm ht
  have hmem : (Fin.snoc u 0 : Fin (t + 1) → ℤ) ∈ Dual m a (t + 1) := by
    simpa [Dual, qform, Fin.sum_univ_castSucc] using hu
  have hne : (Fin.snoc u 0 : Fin (t + 1) → ℤ) ≠ 0 := by
    intro h
    apply h0
    funext i
    simpa using congrFun h (Fin.castSucc i)
  have h1 := nuSq_le hmem hne
  have h2 : normSq (Fin.snoc u 0 : Fin (t + 1) → ℤ) = normSq u := by
    simp [normSq, Fin.sum_univ_castSucc]
  omega

theorem nu_succ_le (hm : m ≠ 0) (ht : 0 < t) : nu m a (t + 1) ≤ nu m a t :=
  Real.sqrt_le_sqrt (by exact_mod_cast nuSq_succ_le hm ht)

/-- `ν_1 = |m|`: in one dimension the solutions of (15) are the multiples of `m`. -/
theorem nuSq_one (hm : m ≠ 0) : (nuSq m a 1 : ℤ) = m ^ 2 := by
  apply le_antisymm
  · have h := nuSq_le (single_mem_dual m a 0) (fun h => hm (by simpa using congrFun h 0))
    simpa [normSq] using h
  · apply le_nuSq hm one_pos
    intro u hu h0
    have hu0 : u 0 ≠ 0 := fun h => h0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    have hd : m ∣ u 0 := by simpa [Dual, qform] using hu
    have h1 : |m| ≤ |u 0| := Int.le_of_dvd (abs_pos.mpr hu0) ((abs_dvd_abs _ _).mpr hd)
    have h2 : m ^ 2 ≤ u 0 ^ 2 := by
      rw [← sq_abs m, ← sq_abs (u 0)]
      exact pow_le_pow_left₀ (abs_nonneg m) h1 2
    simpa [normSq] using h2

theorem nu_one (hm : m ≠ 0) : nu m a 1 = |(m : ℝ)| := by
  have h : ((nuSq m a 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast nuSq_one (a := a) hm
  rw [nu, h, Real.sqrt_sq_eq_abs]

/-! ## The lattice `L₀` and covering by hyperplanes -/

/-- The lattice `L₀` of Eq. (10) for the generator: all points
`(x/m, x a/m, …, x a^{t-1}/m) + (k₁, …, k_t)` with integers `x` and `k_j`. -/
def L0 (m a : ℤ) (t : ℕ) : Set (Fin t → ℝ) :=
  {v | ∃ (x : ℤ) (k : Fin t → ℤ), v = fun i : Fin t => (x : ℝ) * (a : ℝ) ^ i.val / m + k i}

/-- The hyperplanes `U · X = q`, for integers `q`, contain every point of `S`. -/
def Covers (S : Set (Fin t → ℝ)) (U : Fin t → ℝ) : Prop :=
  ∀ v ∈ S, ∃ q : ℤ, ∑ i, v i * U i = q

/-- The point `(x mod m, a x mod m, …, a^{t-1} x mod m)/m` lies in `L₀`. -/
theorem point_mem_L0 (x : ℤ) :
    (fun i : Fin t => (((x * a ^ i.val) % m : ℤ) : ℝ) / m) ∈ L0 m a t := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, 0, by funext i; simp⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  refine ⟨x, fun i => -((x * a ^ i.val) / m), ?_⟩
  funext i
  rw [Int.emod_def]
  push_cast
  field_simp
  ring

/-- For the generator `s(y) = (a y + c) mod m`, the point `(s^i(x) - s^i(0))/m`, `0 ≤ i < t`,
lies in `L₀`: the points of a period are the points of `L₀` shifted by `(s^i(0)/m)`. -/
theorem iterate_point_mem_L0 (c x : ℤ) :
    (fun i : Fin t => ((((fun y => (a * y + c) % m)^[i] x : ℤ) : ℝ)
      - (((fun y => (a * y + c) % m)^[i] 0 : ℤ) : ℝ)) / m) ∈ L0 m a t := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨0, 0, ?_⟩
    funext i
    simp
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have key : ∀ n : ℕ, ∃ k : ℤ, (fun y => (a * y + c) % m)^[n] x
      - (fun y => (a * y + c) % m)^[n] 0 = a ^ n * x + m * k := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨a * k - (a * (fun y => (a * y + c) % m)^[n] x + c) / m
        + (a * (fun y => (a * y + c) % m)^[n] 0 + c) / m, ?_⟩
      simp only [Function.iterate_succ_apply']
      rw [Int.emod_def, Int.emod_def]
      linear_combination a * hk
  choose k hk using key
  refine ⟨x, fun i => k i, ?_⟩
  funext i
  have h := congrArg (fun z : ℤ => (z : ℝ)) (hk i)
  push_cast at h
  rw [h]
  field_simp

/-- A real vector `U` covers `L₀` with hyperplanes `U · X = q`, `q ∈ ℤ`, if and only if it is an
integer solution of (15). -/
theorem covers_iff (hm : m ≠ 0) (U : Fin t → ℝ) :
    Covers (L0 m a t) U ↔ ∃ u ∈ Dual m a t, U = fun i => (u i : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  constructor
  · intro h
    have hint : ∀ j, ∃ q : ℤ, U j = q := by
      intro j
      obtain ⟨q, hq⟩ := h _ ⟨0, Pi.single j 1, rfl⟩
      refine ⟨q, ?_⟩
      rw [← hq]
      simp [Pi.single_apply]
    choose u hu using hint
    have hU : U = fun i => (u i : ℝ) := funext hu
    refine ⟨u, ?_, hU⟩
    obtain ⟨q, hq⟩ := h _ ⟨1, 0, rfl⟩
    have h2 : (∑ i : Fin t, (a : ℝ) ^ i.val * u i) = q * m := by
      simp only [hU, Int.cast_one, one_mul, Pi.zero_apply, Int.cast_zero, add_zero,
        div_mul_eq_mul_div, ← Finset.sum_div] at hq
      rwa [div_eq_iff hm'] at hq
    have h3 : qform a u = q * m := by
      have : ((qform a u : ℤ) : ℝ) = ((q * m : ℤ) : ℝ) := by
        push_cast [qform]
        exact h2
      exact_mod_cast this
    exact ⟨q, by rw [h3, mul_comm]⟩
  · rintro ⟨u, ⟨r, hr⟩, rfl⟩ v ⟨x, k, rfl⟩
    refine ⟨x * r + ∑ i, k i * u i, ?_⟩
    have h1 : (∑ i : Fin t, (a : ℝ) ^ i.val * u i) = m * r := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hr
      push_cast [qform] at this
      exact this
    calc ∑ i : Fin t, ((x : ℝ) * (a : ℝ) ^ i.val / m + k i) * u i
        = (x / m) * (∑ i : Fin t, (a : ℝ) ^ i.val * u i) + ∑ i, (k i : ℝ) * u i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ((x * r + ∑ i, k i * u i : ℤ) : ℝ) := by
          rw [h1]
          push_cast
          field_simp

/-- The distance from the hyperplane `U · X = 0` to the hyperplane `U · X = 1`. -/
noncomputable def gap (U : Fin t → ℝ) : ℝ :=
  sInf ((fun X : Fin t → ℝ => Real.sqrt (∑ i, X i ^ 2)) '' {X | ∑ i, X i * U i = 1})

theorem gap_eq {U : Fin t → ℝ} (hU : U ≠ 0) : gap U = 1 / Real.sqrt (∑ i, U i ^ 2) := by
  have hSpos : 0 < ∑ i, U i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hU
    have : 0 < U i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
    exact lt_of_lt_of_le this
      (Finset.single_le_sum (f := fun j => U j ^ 2) (fun j _ => sq_nonneg (U j)) (mem_univ i))
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨fun i => U i / ∑ j, U j ^ 2, ?_, ?_⟩
    · show ∑ i, U i / (∑ j, U j ^ 2) * U i = 1
      rw [show (∑ i, U i / (∑ j, U j ^ 2) * U i) = (∑ j, U j ^ 2) / ∑ j, U j ^ 2 by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring]
      exact div_self hSpos.ne'
    · show Real.sqrt (∑ i, (U i / ∑ j, U j ^ 2) ^ 2) = 1 / Real.sqrt (∑ i, U i ^ 2)
      have : (∑ i, (U i / ∑ j, U j ^ 2) ^ 2) = 1 / ∑ i, U i ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
        field_simp
      rw [this, one_div, one_div, Real.sqrt_inv]
  · rintro d ⟨X, hX, rfl⟩
    have hX' : ∑ i, X i * U i = 1 := hX
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ X U
    rw [hX', one_pow] at hcs
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hSpos),
      ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (X i))]
    have := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_one] at this

/-- `1/ν_t` is the largest distance between neighbouring hyperplanes over all families of
parallel hyperplanes that cover `L₀`. -/
theorem isGreatest_gap (hm : m ≠ 0) (ht : 0 < t) :
    IsGreatest {d | ∃ U : Fin t → ℝ, U ≠ 0 ∧ Covers (L0 m a t) U ∧ d = gap U}
      (1 / nu m a t) := by
  have cast_sum : ∀ u : Fin t → ℤ, (∑ i, ((u i : ℝ)) ^ 2) = ((normSq u : ℤ) : ℝ) := by
    intro u
    push_cast [normSq]
    rfl
  have cast_ne : ∀ u : Fin t → ℤ, u ≠ 0 → (fun i => (u i : ℝ)) ≠ 0 := by
    intro u hu h
    apply hu
    funext i
    simpa using congrFun h i
  constructor
  · obtain ⟨u, hu, h0, he⟩ := exists_nuSq (a := a) hm ht
    refine ⟨fun i => (u i : ℝ), cast_ne u h0, (covers_iff hm _).2 ⟨u, hu, rfl⟩, ?_⟩
    rw [gap_eq (cast_ne u h0), cast_sum, he, nu]
    rfl
  · rintro d ⟨U, hU, hc, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (covers_iff hm U).1 hc
    have h0 : u ≠ 0 := by
      rintro rfl
      exact hU (by funext i; simp)
    rw [gap_eq hU, cast_sum, nu]
    have hle := nuSq_le hu h0
    have hpos : (0 : ℝ) < nuSq m a t := by exact_mod_cast nuSq_pos hm ht
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos)
    apply Real.sqrt_le_sqrt
    exact_mod_cast hle

/-! ## Two dimensions: Gauss reduction -/

/-- The dot product of two integer pairs. -/
def dot2 (p q : ℤ × ℤ) : ℤ := p.1 * q.1 + p.2 * q.2

/-- The determinant of the matrix with rows `p` and `q`. -/
def det2 (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

/-- `y` is an integer combination `x₁ p + x₂ q`. -/
def InSpan (p q y : ℤ × ℤ) : Prop :=
  ∃ x₁ x₂ : ℤ, y = (x₁ * p.1 + x₂ * q.1, x₁ * p.2 + x₂ * q.2)

/-- A reduced basis: `2|p · q| ≤ p · p ≤ q · q`, the condition of Exercise 4(b). -/
def Reduced (p q : ℤ × ℤ) : Prop := 2 * |dot2 p q| ≤ dot2 p p ∧ dot2 p p ≤ dot2 q q

/-- One reduction step: subtract from `q` the multiple `k p` of `p` with
`k = ⌊(2 p·q + p·p)/(2 p·p)⌋`, the integer nearest to `p·q / p·p`. -/
def gaussStep (p q : ℤ × ℤ) : ℤ × ℤ :=
  (q.1 - (2 * dot2 p q + dot2 p p) / (2 * dot2 p p) * p.1,
    q.2 - (2 * dot2 p q + dot2 p p) / (2 * dot2 p p) * p.2)

/-- Gauss reduction with fuel `n`: reduce `q` against `p`; if the result is shorter than `p`,
swap the two vectors and repeat. -/
def gaussLoop : ℕ → ℤ × ℤ → ℤ × ℤ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0, p, q => (p, q)
  | n + 1, p, q =>
    if dot2 (gaussStep p q) (gaussStep p q) < dot2 p p then gaussLoop n (gaussStep p q) p
    else (p, gaussStep p q)

theorem dot2_self_nonneg (p : ℤ × ℤ) : 0 ≤ dot2 p p := by
  unfold dot2
  nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]

theorem dot2_pos_of_det {p q : ℤ × ℤ} (h : det2 p q ≠ 0) : 0 < dot2 p p := by
  rcases (dot2_self_nonneg p).eq_or_lt with h0 | h0
  · exfalso
    apply h
    unfold dot2 at h0
    have h1 : p.1 * p.1 = 0 := by nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
    have h2 : p.2 * p.2 = 0 := by nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
    simp [det2, mul_self_eq_zero.mp h1, mul_self_eq_zero.mp h2]
  · exact h0

theorem gaussStep_dot (p q : ℤ × ℤ) (hp : 0 < dot2 p p) :
    2 * |dot2 p (gaussStep p q)| ≤ dot2 p p := by
  have he : dot2 p (gaussStep p q)
      = dot2 p q - (2 * dot2 p q + dot2 p p) / (2 * dot2 p p) * dot2 p p := by
    simp only [gaussStep, dot2]
    ring
  rw [he]
  have h1 := Int.mul_ediv_add_emod (2 * dot2 p q + dot2 p p) (2 * dot2 p p)
  have h2 := Int.emod_nonneg (2 * dot2 p q + dot2 p p) (show 2 * dot2 p p ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * dot2 p q + dot2 p p) (show 0 < 2 * dot2 p p by omega)
  have : |2 * (dot2 p q - (2 * dot2 p q + dot2 p p) / (2 * dot2 p p) * dot2 p p)| ≤ dot2 p p :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rwa [abs_mul, abs_two] at this

theorem det2_gaussStep_left (p q : ℤ × ℤ) : det2 (gaussStep p q) p = -det2 p q := by
  simp only [gaussStep, det2]
  ring

theorem det2_gaussStep_right (p q : ℤ × ℤ) : det2 p (gaussStep p q) = det2 p q := by
  simp only [gaussStep, det2]
  ring

theorem inSpan_swap {p q y : ℤ × ℤ} : InSpan q p y ↔ InSpan p q y := by
  constructor
  · rintro ⟨x₁, x₂, rfl⟩
    exact ⟨x₂, x₁, by congr 1 <;> ring⟩
  · rintro ⟨x₁, x₂, rfl⟩
    exact ⟨x₂, x₁, by congr 1 <;> ring⟩

theorem inSpan_gaussStep {p q y : ℤ × ℤ} : InSpan p (gaussStep p q) y ↔ InSpan p q y := by
  simp only [InSpan, gaussStep]
  constructor
  · rintro ⟨x₁, x₂, rfl⟩
    exact ⟨x₁ - x₂ * ((2 * dot2 p q + dot2 p p) / (2 * dot2 p p)), x₂, by congr 1 <;> ring⟩
  · rintro ⟨x₁, x₂, rfl⟩
    exact ⟨x₁ + x₂ * ((2 * dot2 p q + dot2 p p) / (2 * dot2 p p)), x₂, by congr 1 <;> ring⟩

/-- Gauss reduction keeps the lattice and changes the determinant at most in sign. -/
theorem gaussLoop_inv : ∀ (n : ℕ) (p q : ℤ × ℤ),
    (det2 (gaussLoop n p q).1 (gaussLoop n p q).2 = det2 p q ∨
      det2 (gaussLoop n p q).1 (gaussLoop n p q).2 = -det2 p q) ∧
    ∀ y, InSpan (gaussLoop n p q).1 (gaussLoop n p q).2 y ↔ InSpan p q y
  | 0, p, q => ⟨Or.inl rfl, fun _ => Iff.rfl⟩
  | n + 1, p, q => by
    rw [gaussLoop]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := gaussLoop_inv n (gaussStep p q) p
      refine ⟨?_, fun y => (h2 y).trans (inSpan_swap.trans inSpan_gaussStep)⟩
      rw [det2_gaussStep_left] at h1
      rcases h1 with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (by rw [h1, neg_neg])
    · exact ⟨Or.inl (det2_gaussStep_right p q), fun _ => inSpan_gaussStep⟩

/-- With fuel at least `p · p`, Gauss reduction of a nonsingular basis ends with a reduced
basis: `p · p` drops at each swap. -/
theorem gaussLoop_reduced : ∀ (n : ℕ) (p q : ℤ × ℤ), det2 p q ≠ 0 → dot2 p p ≤ n →
    Reduced (gaussLoop n p q).1 (gaussLoop n p q).2
  | 0, p, q, hd, hn => by
    have := dot2_pos_of_det hd
    push_cast at hn
    omega
  | n + 1, p, q, hd, hn => by
    rw [gaussLoop]
    split_ifs with h
    · apply gaussLoop_reduced n
      · rw [det2_gaussStep_left]
        exact neg_ne_zero.mpr hd
      · push_cast at hn
        omega
    · exact ⟨gaussStep_dot p q (dot2_pos_of_det hd), not_lt.mp h⟩

/-- Exercise 4(b): the first vector of a reduced basis is a shortest nonzero vector of the
lattice it spans. -/
theorem reduced_le {p q : ℤ × ℤ} (h : Reduced p q) (x₁ x₂ : ℤ) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) :
    dot2 p p ≤ dot2 (x₁ * p.1 + x₂ * q.1, x₁ * p.2 + x₂ * q.2)
      (x₁ * p.1 + x₂ * q.1, x₁ * p.2 + x₂ * q.2) := by
  have hexp : dot2 (x₁ * p.1 + x₂ * q.1, x₁ * p.2 + x₂ * q.2)
      (x₁ * p.1 + x₂ * q.1, x₁ * p.2 + x₂ * q.2)
      = x₁ ^ 2 * dot2 p p + 2 * x₁ * x₂ * dot2 p q + x₂ ^ 2 * dot2 q q := by
    simp only [dot2]
    ring
  rw [hexp]
  obtain ⟨hB, hC⟩ := h
  generalize dot2 p p = A at hB hC ⊢
  generalize dot2 p q = B at hB ⊢
  generalize dot2 q q = C at hC ⊢
  have hA : 0 ≤ A := le_trans (by positivity) hB
  have h1 : -(|x₁| * |x₂| * A) ≤ 2 * x₁ * x₂ * B := by
    have : |2 * x₁ * x₂ * B| ≤ |x₁| * |x₂| * A := by
      rw [show 2 * x₁ * x₂ * B = x₁ * x₂ * (2 * B) by ring, abs_mul, abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left hB (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact (abs_le.mp this).1
  have h2 : x₂ ^ 2 * A ≤ x₂ ^ 2 * C := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  have hk : 1 ≤ x₁ ^ 2 - |x₁| * |x₂| + x₂ ^ 2 := by
    rw [← sq_abs x₁, ← sq_abs x₂]
    rcases hx with hx | hx
    · have h3 : 0 < |x₁| := abs_pos.mpr hx
      rcases (abs_nonneg x₂).eq_or_lt with h4 | h4
      · rw [← h4]
        nlinarith
      · nlinarith [sq_nonneg (|x₁| - |x₂|), mul_pos h3 h4]
    · have h3 : 0 < |x₂| := abs_pos.mpr hx
      rcases (abs_nonneg x₁).eq_or_lt with h4 | h4
      · rw [← h4]
        nlinarith
      · nlinarith [sq_nonneg (|x₁| - |x₂|), mul_pos h3 h4]
  nlinarith [mul_le_mul_of_nonneg_left hk hA]

theorem qform_two (a : ℤ) (u : Fin 2 → ℤ) : qform a u = u 0 + a * u 1 := by
  simp [qform, Fin.sum_univ_two]

theorem normSq_two (u : Fin 2 → ℤ) : normSq u = u 0 ^ 2 + u 1 ^ 2 := by
  simp [normSq, Fin.sum_univ_two]

theorem inSpan_start_iff {y : ℤ × ℤ} : InSpan (m, 0) (-a, 1) y ↔ m ∣ y.1 + a * y.2 := by
  constructor
  · rintro ⟨x₁, x₂, rfl⟩
    exact ⟨x₁, by ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, y.2, Prod.ext (by simp; linarith) (by simp)⟩

/-- Exercise 4(a): two solutions `p, q` of `y₁ + a y₂ ≡ 0 (mod m)` with `det (p, q) = m` span
all solutions. -/
theorem inSpan_iff_of_det (hm : m ≠ 0) {p q : ℤ × ℤ} (hp : m ∣ p.1 + a * p.2)
    (hq : m ∣ q.1 + a * q.2) (hdet : det2 p q = m) (y : ℤ × ℤ) :
    InSpan p q y ↔ m ∣ y.1 + a * y.2 := by
  constructor
  · rintro ⟨x₁, x₂, rfl⟩
    show m ∣ (x₁ * p.1 + x₂ * q.1) + a * (x₁ * p.2 + x₂ * q.2)
    have e : (x₁ * p.1 + x₂ * q.1) + a * (x₁ * p.2 + x₂ * q.2)
        = x₁ * (p.1 + a * p.2) + x₂ * (q.1 + a * q.2) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd⟩ := hp
    obtain ⟨e, he⟩ := hq
    unfold det2 at hdet
    refine ⟨c * q.2 - y.2 * e, d * y.2 - p.2 * c, Prod.ext ?_ ?_⟩
    · apply mul_left_cancel₀ hm
      linear_combination (-y.1) * hdet + (p.1 * q.2 - q.1 * p.2) * hc - p.1 * y.2 * he
        + q.1 * y.2 * hd
    · apply mul_left_cancel₀ hm
      linear_combination (-y.2) * hdet - p.2 * y.2 * he + q.2 * y.2 * hd

/-- If `p, q` is a reduced basis of the solutions of `y₁ + a y₂ ≡ 0 (mod m)`, then
`ν_2² = p · p`. -/
theorem nuSq_two_of_reduced (hm : m ≠ 0) {p q : ℤ × ℤ}
    (hspan : ∀ y, InSpan p q y ↔ m ∣ y.1 + a * y.2) (hdet : det2 p q ≠ 0)
    (hred : Reduced p q) : (nuSq m a 2 : ℤ) = dot2 p p := by
  apply le_antisymm
  · have hmem : ![p.1, p.2] ∈ Dual m a 2 := by
      have := (hspan p).1 ⟨1, 0, by simp⟩
      simpa [Dual, qform_two] using this
    have hne : ![p.1, p.2] ≠ 0 := by
      intro h
      have h1 : p.1 = 0 := by simpa using congrFun h 0
      have h2 : p.2 = 0 := by simpa using congrFun h 1
      apply hdet
      simp [det2, h1, h2]
    have := nuSq_le hmem hne
    rw [normSq_two] at this
    simpa [dot2, sq] using this
  · apply le_nuSq hm two_pos
    intro u hu h0
    obtain ⟨x₁, x₂, hx⟩ := (hspan (u 0, u 1)).2 (by simpa [Dual, qform_two] using hu)
    have hx0 : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨rfl, rfl⟩ := hc
      have e : u 0 = 0 ∧ u 1 = 0 := by simpa using hx
      apply h0
      ext i
      fin_cases i
      · exact e.1
      · exact e.2
    have := reduced_le hred x₁ x₂ hx0
    rw [← hx] at this
    rw [normSq_two]
    simpa [dot2, sq] using this

theorem det2_start : det2 (m, 0) (-a, 1) = m := by
  simp [det2]

theorem gauss_spec (n : ℕ) :
    (det2 (gaussLoop n (m, 0) (-a, 1)).1 (gaussLoop n (m, 0) (-a, 1)).2 = m ∨
      det2 (gaussLoop n (m, 0) (-a, 1)).1 (gaussLoop n (m, 0) (-a, 1)).2 = -m) ∧
    ∀ y, InSpan (gaussLoop n (m, 0) (-a, 1)).1 (gaussLoop n (m, 0) (-a, 1)).2 y ↔
      m ∣ y.1 + a * y.2 := by
  obtain ⟨h1, h2⟩ := gaussLoop_inv n (m, 0) (-a, 1)
  rw [det2_start] at h1
  exact ⟨h1, fun y => (h2 y).trans inSpan_start_iff⟩

theorem nuSq_two_of_gauss_reduced (hm : m ≠ 0) (n : ℕ)
    (h : Reduced (gaussLoop n (m, 0) (-a, 1)).1 (gaussLoop n (m, 0) (-a, 1)).2) :
    (nuSq m a 2 : ℤ) = dot2 (gaussLoop n (m, 0) (-a, 1)).1 (gaussLoop n (m, 0) (-a, 1)).1 := by
  obtain ⟨h1, h2⟩ := gauss_spec (m := m) (a := a) n
  refine nuSq_two_of_reduced hm h2 ?_ h
  rcases h1 with h1 | h1 <;> rw [h1] <;> simpa using hm

theorem gauss_reduced (hm : m ≠ 0) :
    Reduced (gaussLoop (m * m).toNat (m, 0) (-a, 1)).1
      (gaussLoop (m * m).toNat (m, 0) (-a, 1)).2 :=
  gaussLoop_reduced _ _ _ (by rw [det2_start]; exact hm)
    (by simp [dot2])

/-- `ν_2²` is the squared length of the first vector that Gauss reduction returns when it starts
from the basis `(m, 0), (-a, 1)` of the solutions of `y₁ + a y₂ ≡ 0 (mod m)`. -/
theorem nuSq_two_eq_gauss (hm : m ≠ 0) :
    (nuSq m a 2 : ℤ) = dot2 (gaussLoop (m * m).toNat (m, 0) (-a, 1)).1
      (gaussLoop (m * m).toNat (m, 0) (-a, 1)).1 :=
  nuSq_two_of_gauss_reduced hm _ (gauss_reduced hm)

/-- A Boolean check that Gauss reduction with fuel `n` ends with a reduced basis whose first
vector has squared length `v`. -/
def gaussCheck (n : ℕ) (m a v : ℤ) : Bool :=
  match gaussLoop n (m, 0) (-a, 1) with
  | (p, q) => m != 0 && decide (-dot2 p p ≤ 2 * dot2 p q) && decide (2 * dot2 p q ≤ dot2 p p) &&
      decide (dot2 p p ≤ dot2 q q) && decide (dot2 p p = v)

theorem nuSq_two_of_check {n : ℕ} {m a v : ℤ} (h : gaussCheck n m a v = true) :
    (nuSq m a 2 : ℤ) = v := by
  unfold gaussCheck at h
  generalize hr : gaussLoop n (m, 0) (-a, 1) = r at h
  obtain ⟨p, q⟩ := r
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hm, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have key := nuSq_two_of_gauss_reduced (a := a) hm n
  rw [hr] at key
  rw [← h4]
  refine key ⟨?_, h3⟩
  rw [show 2 * |dot2 p q| = |2 * dot2 p q| by rw [abs_mul, abs_two]]
  exact abs_le.mpr ⟨h1, h2⟩

/-- The 21 lines of Table 1 as triples `(a, m, ν_2²)`. -/
def table1Data : List (ℤ × ℤ × ℤ) :=
  [(23, 10 ^ 8 + 1, 530), (2 ^ 7 + 1, 2 ^ 35, 16642), (2 ^ 18 + 1, 2 ^ 35, 34359738368),
    (3141592653, 2 ^ 35, 2997222016), (137, 256, 274), (3141592621, 10 ^ 10, 4577114792),
    (3141592221, 10 ^ 10, 4293881050), (4219755981, 10 ^ 10, 10721093248),
    (4160984121, 10 ^ 10, 9183801602), (2 ^ 24 + 2 ^ 13 + 5, 2 ^ 35, 8364058),
    (5 ^ 13, 2 ^ 35, 33161885770), (2 ^ 16 + 3, 2 ^ 29, 536936458),
    (1812433253, 2 ^ 32, 4326934538), (1566083941, 2 ^ 32, 4659748970),
    (69069, 2 ^ 32, 4243209856), (2650845021, 2 ^ 32, 4938969760),
    (314159269, 2 ^ 31 - 1, 1432232969), (62089911, 2 ^ 31 - 1, 1977289717),
    (16807, 2 ^ 31 - 1, 282475250), (48271, 2 ^ 31 - 1, 1990735345),
    (40692, 2 ^ 31 - 249, 1655838865)]

theorem table1_check : (table1Data.all fun e => gaussCheck 100 e.2.1 e.1 e.2.2) = true := by
  decide +kernel

/-- `ν_2²` in every line of Table 1. -/
theorem table1 : ∀ e ∈ table1Data, (nuSq e.2.1 e.1 2 : ℤ) = e.2.2 :=
  fun e he => nuSq_two_of_check (List.all_eq_true.mp table1_check e he)

/-- Line 6 of Table 1, the example worked in the text: `ν_2² = 67654² + 226²`. -/
theorem line6_nuSq_two : nuSq (10 ^ 10) 3141592621 2 = 67654 ^ 2 + 226 ^ 2 := by
  have : (nuSq (10 ^ 10) 3141592621 2 : ℤ) = 67654 ^ 2 + 226 ^ 2 :=
    nuSq_two_of_check (n := 100) (by decide +kernel)
  exact_mod_cast this

/-! ## The bounds of Hermite and the figure of merit -/

theorem lagrange2 (p q : ℤ × ℤ) : dot2 p p * dot2 q q - dot2 p q ^ 2 = det2 p q ^ 2 := by
  simp only [dot2, det2]
  ring

/-- Hermite's bound in two dimensions: `3 ν_2⁴ ≤ 4 m²`. -/
theorem three_mul_nuSq_sq_le (hm : m ≠ 0) : 3 * (nuSq m a 2 : ℤ) ^ 2 ≤ 4 * m ^ 2 := by
  have hred := gauss_reduced (a := a) hm
  obtain ⟨h1, -⟩ := gauss_spec (m := m) (a := a) (m * m).toNat
  rw [nuSq_two_eq_gauss hm]
  generalize gaussLoop (m * m).toNat (m, 0) (-a, 1) = r at hred h1 ⊢
  have hl := lagrange2 r.1 r.2
  have hdet : det2 r.1 r.2 ^ 2 = m ^ 2 := by
    rcases h1 with h | h
    · rw [h]
    · rw [h]; ring
  obtain ⟨hB, hC⟩ := hred
  have hA : 0 ≤ dot2 r.1 r.1 := dot2_self_nonneg _
  have hB2 : 4 * dot2 r.1 r.2 ^ 2 ≤ dot2 r.1 r.1 ^ 2 := by
    have : (2 * |dot2 r.1 r.2|) ^ 2 ≤ dot2 r.1 r.1 ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
    nlinarith [sq_abs (dot2 r.1 r.2)]
  nlinarith [mul_le_mul_of_nonneg_left hC hA]

/-- `ν_2² ≤ γ_2 |m|`, with Hermite's constant `γ_2 = (4/3)^{1/2}`: Eq. (40) for `t = 2`. -/
theorem nu_two_sq_le (hm : m ≠ 0) : nu m a 2 ^ 2 ≤ Real.sqrt (4 / 3) * |(m : ℝ)| := by
  have h := three_mul_nuSq_sq_le (a := a) hm
  have h' : ((nuSq m a 2 : ℝ)) ^ 2 ≤ 4 / 3 * (m : ℝ) ^ 2 := by
    have : (3 : ℝ) * (nuSq m a 2 : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  rw [nu, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (by norm_num)]
  calc (nuSq m a 2 : ℝ) = Real.sqrt ((nuSq m a 2 : ℝ) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h'

/-- The vector `(-a, 1)` solves (15), so `ν_2² ≤ 1 + a²`. -/
theorem nuSq_two_le : (nuSq m a 2 : ℤ) ≤ 1 + a ^ 2 := by
  have hmem : ![-a, 1] ∈ Dual m a 2 := by simp [Dual, qform_two]
  have h := nuSq_le hmem (fun h => by simpa using congrFun h 1)
  rw [normSq_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith [neg_sq a]

/-- The figure of merit `μ_t = π^{t/2} ν_t^t / ((t/2)! m)` of Eq. (35), with
`(t/2)! = Γ(t/2 + 1)`. -/
noncomputable def mu (t : ℕ) (m a : ℤ) : ℝ :=
  Real.pi ^ ((t : ℝ) / 2) * nu m a t ^ t / (Real.Gamma ((t : ℝ) / 2 + 1) * m)

theorem mu_one (m a : ℤ) : mu 1 m a = 2 * nu m a 1 / m := by
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hp : Real.pi ^ ((1 : ℝ) / 2) = Real.sqrt Real.pi := (Real.sqrt_eq_rpow _).symm
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rcases eq_or_ne (m : ℝ) 0 with h | h
  · simp [mu, h]
  · simp only [mu, Nat.cast_one, hG, hp, pow_one]
    field_simp

theorem mu_two (m a : ℤ) : mu 2 m a = Real.pi * nu m a 2 ^ 2 / m := by
  norm_num [mu, Real.Gamma_two]

theorem mu_three (m a : ℤ) : mu 3 m a = 4 / 3 * Real.pi * nu m a 3 ^ 3 / m := by
  have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rcases eq_or_ne (m : ℝ) 0 with h | h
  · simp [mu, h]
  · simp only [mu, Nat.cast_ofNat, hG, hp]
    field_simp

/-- `μ_2 ≤ π γ_2 = π (4/3)^{1/2}`. -/
theorem mu_two_le (hm : 0 < m) : mu 2 m a ≤ Real.pi * Real.sqrt (4 / 3) := by
  rw [mu_two]
  have h := nu_two_sq_le (a := a) hm.ne'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_of_pos hm'] at h
  rw [div_le_iff₀ hm']
  have := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  linarith

/-! ## A box search in higher dimensions -/

/-- `qform` on a list `[u₁, …, u_t]`, by Horner's rule. -/
def qformL (a : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: l => x + a * qformL a l

/-- `normSq` on a list. -/
def normSqL : List ℤ → ℤ
  | [] => 0
  | x :: l => x * x + normSqL l

/-- All lists of length `t` with entries between `-B` and `B`. -/
def boxL (B : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | t + 1 => (List.range (2 * B + 1)).flatMap fun (j : ℕ) =>
      (boxL B t).map fun l => ((j : ℤ) - B) :: l

/-- Every nonzero solution of (15) in the box `[-B, B]^t` has squared length at least `n`. -/
def boxCheck (m a n : ℤ) (B t : ℕ) : Bool :=
  (boxL B t).all fun l => l.all (fun x => x == 0) || qformL a l % m != 0 || decide (n ≤ normSqL l)

theorem qformL_ofFn (a : ℤ) : ∀ {t : ℕ} (u : Fin t → ℤ), qformL a (List.ofFn u) = qform a u
  | 0, u => by simp [qformL, qform]
  | t + 1, u => by
    rw [List.ofFn_succ, qformL, qformL_ofFn a (fun i => u i.succ)]
    simp only [qform, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem normSqL_ofFn : ∀ {t : ℕ} (u : Fin t → ℤ), normSqL (List.ofFn u) = normSq u
  | 0, u => by simp [normSqL, normSq]
  | t + 1, u => by
    rw [List.ofFn_succ, normSqL, normSqL_ofFn (fun i => u i.succ)]
    simp [normSq, Fin.sum_univ_succ, sq]

theorem ofFn_mem_boxL (B : ℕ) :
    ∀ {t : ℕ} (u : Fin t → ℤ), (∀ i, |u i| ≤ B) → List.ofFn u ∈ boxL B t
  | 0, u, _ => by simp [boxL]
  | t + 1, u, h => by
    have h0 := abs_le.mp (h 0)
    rw [List.ofFn_succ, boxL, List.mem_flatMap]
    refine ⟨(u 0 + B).toNat, ?_, List.mem_map.mpr
      ⟨_, ofFn_mem_boxL B (fun i => u i.succ) (fun i => h i.succ), ?_⟩⟩
    · rw [List.mem_range]
      omega
    · congr 1
      omega

/-- A lower bound for `ν_t²` from a search of the box `[-B, B]^t`, where `n ≤ (B + 1)²`. -/
theorem le_nuSq_of_boxCheck (ht : 0 < t) (hm : m ≠ 0) (B : ℕ) {n : ℤ}
    (hB : n ≤ ((B : ℤ) + 1) ^ 2) (h : boxCheck m a n B t = true) : n ≤ nuSq m a t := by
  apply le_nuSq hm ht
  intro u hu h0
  by_contra hlt
  push Not at hlt
  have hbox : ∀ i, |u i| ≤ B := by
    intro i
    have h1 : u i ^ 2 < ((B : ℤ) + 1) ^ 2 :=
      lt_of_le_of_lt (sq_le_normSq u i) (lt_of_lt_of_le hlt hB)
    have h2 := abs_lt_of_sq_lt_sq' h1 (by positivity)
    rw [abs_le]
    constructor <;> omega
  have hl := List.all_eq_true.mp h _ (ofFn_mem_boxL B u hbox)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hl
  rcases hl with (hl | hl) | hl
  · apply h0
    funext i
    have := List.all_eq_true.mp hl (u i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa using this
  · apply hl
    rw [qformL_ofFn]
    exact Int.emod_eq_zero_of_dvd hu
  · rw [normSqL_ofFn] at hl
    linarith

theorem nuSq_le_of_list {u : Fin t → ℤ} (hu : qformL a (List.ofFn u) % m = 0) (h0 : u ≠ 0) :
    (nuSq m a t : ℤ) ≤ normSqL (List.ofFn u) := by
  rw [normSqL_ofFn]
  rw [qformL_ofFn] at hu
  exact nuSq_le (Int.dvd_of_emod_eq_zero hu) h0

/-- `ν_t² = n` from a box search and a solution of (15) of squared length `n`. -/
theorem nuSq_eq_of_check (hm : m ≠ 0) (B : ℕ) {n : ℤ}
    (hB : n ≤ ((B : ℤ) + 1) ^ 2) (hbox : boxCheck m a n B (t + 1) = true)
    (u : Fin (t + 1) → ℤ) (hu : qformL a (List.ofFn u) % m = 0) (h0 : u 0 ≠ 0)
    (hn : normSqL (List.ofFn u) = n) : (nuSq m a (t + 1) : ℤ) = n :=
  le_antisymm (hn ▸ nuSq_le_of_list hu fun h => h0 (by simp [h]))
    (le_nuSq_of_boxCheck t.succ_pos hm B hB hbox)

/-- Line 5 of Table 1 (`a = 137`, `m = 256`): `ν_3² = 30`, `ν_4² = 14`, `ν_5² = 6` and
`ν_6² = 4`. -/
theorem line5_nuSq :
    nuSq 256 137 3 = 30 ∧ nuSq 256 137 4 = 14 ∧ nuSq 256 137 5 = 6 ∧ nuSq 256 137 6 = 4 := by
  have h3 : (nuSq 256 137 3 : ℤ) = 30 := nuSq_eq_of_check (by norm_num) 5
    (by norm_num) (by decide +kernel) ![-2, -5, -1] (by decide +kernel) (by decide)
    (by decide +kernel)
  have h4 : (nuSq 256 137 4 : ℤ) = 14 := nuSq_eq_of_check (by norm_num) 3
    (by norm_num) (by decide +kernel) ![-3, 0, 1, 2] (by decide +kernel) (by decide)
    (by decide +kernel)
  have h5 : (nuSq 256 137 5 : ℤ) = 6 := nuSq_eq_of_check (by norm_num) 2
    (by norm_num) (by decide +kernel) ![-1, 0, 2, 0, -1] (by decide +kernel) (by decide)
    (by decide +kernel)
  have h6 : (nuSq 256 137 6 : ℤ) = 4 := nuSq_eq_of_check (by norm_num) 1
    (by norm_num) (by decide +kernel) ![-1, 1, 0, 0, 1, -1] (by decide +kernel) (by decide)
    (by decide +kernel)
  omega

/-- The generator `a = 41`, `m = 100` of Exercise 14: `ν_2² = 50` and `ν_3² = 6`. -/
theorem ex14_nuSq : nuSq 100 41 2 = 50 ∧ nuSq 100 41 3 = 6 := by
  have h2 : (nuSq 100 41 2 : ℤ) = 50 := nuSq_two_of_check (n := 20) (by decide +kernel)
  have h3 : (nuSq 100 41 3 : ℤ) = 6 := nuSq_eq_of_check (by norm_num) 2
    (by norm_num) (by decide +kernel) ![-1, 2, -1] (by decide +kernel) (by decide)
    (by decide +kernel)
  omega

/-- Two generators of potency 2 for Exercise 3 where `ν_3` and `ν_4` are below the values
`ν_3² = 6`, `ν_4² = 4` of the general case: `a = 5`, `m = 8` has `ν_3² = ν_4² = 2`, and
`a = 4`, `m = 9` has `ν_3² = 5`, `ν_4² = 2`. -/
theorem potency_two_examples :
    nuSq 8 5 3 = 2 ∧ nuSq 8 5 4 = 2 ∧ nuSq 9 4 3 = 5 ∧ nuSq 9 4 4 = 2 := by
  have h1 : (nuSq 8 5 3 : ℤ) = 2 := nuSq_eq_of_check (by norm_num) 1
    (by norm_num) (by decide +kernel) ![-1, 0, 1] (by decide +kernel) (by decide)
    (by decide +kernel)
  have h2 : (nuSq 8 5 4 : ℤ) = 2 := nuSq_eq_of_check (by norm_num) 1
    (by norm_num) (by decide +kernel) ![-1, 0, 1, 0] (by decide +kernel) (by decide)
    (by decide +kernel)
  have h3 : (nuSq 9 4 3 : ℤ) = 5 := nuSq_eq_of_check (by norm_num) 2
    (by norm_num) (by decide +kernel) ![-2, 0, -1] (by decide +kernel) (by decide)
    (by decide +kernel)
  have h4 : (nuSq 9 4 4 : ℤ) = 2 := nuSq_eq_of_check (by norm_num) 1
    (by norm_num) (by decide +kernel) ![-1, 0, 0, 1] (by decide +kernel) (by decide)
    (by decide +kernel)
  omega

/-! ## Steps S1 to S3 of Algorithm S -/

/-- Step S2 of Algorithm S with fuel `n` on the state `h, h', p, p', s`, followed by step S3 once
the loop of S2 stops. -/
def algS2Loop : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, _, _, s => s
  | n + 1, h, h', p, p', s =>
    let q := h' / h
    let u := h' - q * h
    let v := p' - q * p
    if u ^ 2 + v ^ 2 < s then algS2Loop n u h v p (u ^ 2 + v ^ 2)
    else if (u - h) ^ 2 + (v - p) ^ 2 < s then (u - h) ^ 2 + (v - p) ^ 2 else s

/-- Steps S1 to S3 of Algorithm S: the value of `s` after step S3. Each pass through S2 that
goes on replaces `h` by a remainder of division by `h`, so `m + 1` passes are enough when
`0 < a < m`. -/
def algS2 (m a : ℤ) : ℤ := algS2Loop (m.toNat + 1) a m 1 0 (1 + a ^ 2)

/-- Steps S1 to S3 give `ν_2²` in every line of Table 1 and in Exercise 14. -/
theorem algS2_table1 :
    (table1Data.all fun e => algS2 e.2.1 e.1 == e.2.2) = true ∧ algS2 100 41 = 50 := by
  decide +kernel

end TAOCP.S3_3_4
