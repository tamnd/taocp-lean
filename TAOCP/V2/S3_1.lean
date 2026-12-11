/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 3.1: Introduction

A sequence `X_{n+1} = f (X_n)` is the iteration `n ↦ f^[n] x` of a map `f`. Its preperiod `mu f x` is the first index whose value lies on a cycle of `f` (`Function.periodicPts`), and its period `lam f x` is the minimal period (`Function.minimalPeriod`) of that value. `IsRho X μ l` says that `X 0, ..., X (μ + l - 1)` are distinct and that `X (n + l) = X n` for `n ≥ μ`.

The file proves that a sequence whose values stay in a finite set of `m` elements is eventually periodic, enters the cycle at index `mu`, and has `mu + lam ≤ m` (`mu_add_lam_le`, `rho_of_lt`, `rho_fintype`); that `IsRho` holds for `(mu, lam)` and for no other pair (`isRho`, `IsRho.eq`); and that `X_i = X_j` exactly when `i = j`, or `i` and `j` are both at least `mu` and congruent modulo `lam` (`iterate_eq_iff`). The number of distinct values is `mu + lam` (`card_image_range`).

Cycle detection: Floyd's test `X_n = X_{2n}` holds for `n > 0` exactly when `mu ≤ n` and `lam ∣ n` (`floyd_iff`), and the three-phase method `floydMuLam` returns `(mu, lam)`. Brent's test `X_n = X_{ℓ(n) - 1}`, with `ℓ(n)` the largest power of 2 not above `n`, first holds at `n = 2^⌈lg max(μ+1, λ)⌉ - 1 + λ` (`brent_isLeast`), and `brentLam` returns `lam`. Both algorithms are run through a generic search loop `find` whose result is proved once (`find_eq`).

The middle-square method `msq b n` on `2n`-digit numbers in base `b`: the ten-digit example, the four-digit cycle `6100, 2100, 4100, 8100` and the fixed point `3792`, and a cycle of length 142 for 20-bit numbers, all checked by `decide +kernel`; a complete analysis of the two-digit case; the decay to zero of numbers below `b^n` (`msq_iterate_eq_zero`) and the behaviour of numbers ending in `n` zeros (`msq_iterate_mul_pow`, `reach_zero_iff`).

Algorithm K: each of the steps K3 to K12 is a function `k3`, ..., `k12`; a pass (steps K2 to K12) starts at the step chosen by the second digit, and `algK` makes `Y + 1` passes, where `Y` is the leading digit. The table of the text (the fixed point `6065038420`), Fluhrer's fixed point `5008502835` and 3-cycle, and the chain of exercise 4 are checked by `decide +kernel`; `algK` maps 10-digit numbers to 10-digit numbers, so its sequences are eventually periodic (`algK_rho`).

The count of maps of `Fin m` without fixed points, `(m - 1)^m`, and its limit `e⁻¹` as a fraction of all maps (`card_no_fixed`, `prob_lam_ne_one`, `tendsto_lam_ne_one`), and the function `Q m` of Section 1.2.11.3 (in `ℚ`) used by the exercise statements.

Left out: the informal discussion of what a random sequence is, and the period structure of `msq` beyond the cases above. Floyd's lemma in the form used for Pollard's rho method is `TAOCP.S4_5_4.floyd`.
-/

open Function Filter Topology

namespace TAOCP.S3_1

/-! ## Eventually periodic sequences -/

section Rho

variable {α : Type*} (f : α → α)

/-- The preperiod `μ` of the sequence `x, f x, f (f x), ...`: the first index whose value lies on a cycle of `f`. It is meaningful when some value of the sequence is periodic. -/
noncomputable def mu (x : α) : ℕ := sInf {n | f^[n] x ∈ periodicPts f}

/-- The period `λ` of the sequence `x, f x, f (f x), ...`: the minimal period of its value at index `μ`. -/
noncomputable def lam (x : α) : ℕ := minimalPeriod f (f^[mu f x] x)

/-- The shape of exercise 6(a): `l > 0`, the values `X 0, ..., X (μ + l - 1)` are distinct, and `X (n + l) = X n` for every `n ≥ μ`. -/
def IsRho (X : ℕ → α) (μ l : ℕ) : Prop :=
  0 < l ∧ (∀ i j, i < μ + l → j < μ + l → X i = X j → i = j) ∧ ∀ n, μ ≤ n → X (n + l) = X n

variable {f} {x : α}

theorem mu_mem (h : ∃ n, f^[n] x ∈ periodicPts f) : f^[mu f x] x ∈ periodicPts f :=
  Nat.sInf_mem (s := {n | f^[n] x ∈ periodicPts f}) h

theorem mu_le {n : ℕ} (h : f^[n] x ∈ periodicPts f) : mu f x ≤ n := Nat.sInf_le h

theorem lam_pos (h : ∃ n, f^[n] x ∈ periodicPts f) : 0 < lam f x :=
  minimalPeriod_pos_of_mem_periodicPts (mu_mem h)

/-- A value that comes back later in the sequence is periodic. -/
theorem mem_periodicPts_of_eq {i j : ℕ} (hij : i < j) (h : f^[i] x = f^[j] x) :
    f^[i] x ∈ periodicPts f := by
  refine mk_mem_periodicPts (n := j - i) (by omega) ?_
  show f^[j - i] (f^[i] x) = f^[i] x
  rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, h]

/-- From index `μ` on, `X_n = X_{μ + (n - μ) mod λ}`. -/
theorem iterate_eq_mod {n : ℕ} (hn : mu f x ≤ n) :
    f^[n] x = f^[mu f x + (n - mu f x) % lam f x] x := by
  have e1 : f^[n] x = f^[n - mu f x] (f^[mu f x] x) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hn]
  have e2 : f^[mu f x + (n - mu f x) % lam f x] x =
      f^[(n - mu f x) % lam f x] (f^[mu f x] x) := by
    rw [← iterate_add_apply, Nat.add_comm]
  rw [e1, e2]
  exact iterate_mod_minimalPeriod_eq.symm

theorem sub_mod_eq_of_modEq {m i j l : ℕ} (hi : m ≤ i) (hj : m ≤ j) (h : i ≡ j [MOD l]) :
    (i - m) % l = (j - m) % l :=
  Nat.ModEq.add_right_cancel' m (by rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj])

theorem modEq_of_iterate_eq (h : ∃ n, f^[n] x ∈ periodicPts f) {i j : ℕ} (hi : mu f x ≤ i)
    (hj : mu f x ≤ j) (hij : f^[i] x = f^[j] x) : i ≡ j [MOD lam f x] := by
  have hp := lam_pos h
  have e : ∀ r, f^[mu f x + r] x = f^[r] (f^[mu f x] x) := fun r => by
    rw [Nat.add_comm, iterate_add_apply]
  rw [iterate_eq_mod hi, iterate_eq_mod hj, e, e] at hij
  have h2 : (i - mu f x) % lam f x = (j - mu f x) % lam f x :=
    iterate_injOn_Iio_minimalPeriod (f := f) (x := f^[mu f x] x)
      (Set.mem_Iio.2 (Nat.mod_lt _ hp)) (Set.mem_Iio.2 (Nat.mod_lt _ hp)) hij
  have h3 := Nat.ModEq.add_right (mu f x) (h2 : i - mu f x ≡ j - mu f x [MOD lam f x])
  rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at h3

/-- Two values of the sequence agree exactly when the indices are equal, or both are at least `μ`
and congruent modulo `λ`. -/
theorem iterate_eq_iff (h : ∃ n, f^[n] x ∈ periodicPts f) {i j : ℕ} :
    f^[i] x = f^[j] x ↔ i = j ∨ (mu f x ≤ i ∧ mu f x ≤ j ∧ i ≡ j [MOD lam f x]) := by
  constructor
  · intro hij
    rcases lt_trichotomy i j with hl | rfl | hl
    · have hi := mu_le (mem_periodicPts_of_eq hl hij)
      exact Or.inr ⟨hi, by omega, modEq_of_iterate_eq h hi (by omega) hij⟩
    · exact Or.inl rfl
    · have hj := mu_le (mem_periodicPts_of_eq hl hij.symm)
      exact Or.inr ⟨by omega, hj, modEq_of_iterate_eq h (by omega) hj hij⟩
  · rintro (rfl | ⟨hi, hj, hm⟩)
    · rfl
    · rw [iterate_eq_mod hi, iterate_eq_mod hj, sub_mod_eq_of_modEq hi hj hm]

theorem iterate_add_lam (h : ∃ n, f^[n] x ∈ periodicPts f) {n : ℕ} (hn : mu f x ≤ n) :
    f^[n + lam f x] x = f^[n] x :=
  (iterate_eq_iff h).2 (Or.inr ⟨by omega, hn, Nat.add_mod_right n (lam f x)⟩)

/-- The values `X_0, ..., X_{μ+λ-1}` are distinct. -/
theorem iterate_injOn (h : ∃ n, f^[n] x ∈ periodicPts f) {i j : ℕ} (hi : i < mu f x + lam f x)
    (hj : j < mu f x + lam f x) (hij : f^[i] x = f^[j] x) : i = j := by
  rcases (iterate_eq_iff h).1 hij with e | ⟨h1, h2, hm⟩
  · exact e
  · have := sub_mod_eq_of_modEq h1 h2 hm
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- `(μ, λ)` has the shape of exercise 6(a). -/
theorem isRho (h : ∃ n, f^[n] x ∈ periodicPts f) :
    IsRho (fun n => f^[n] x) (mu f x) (lam f x) :=
  ⟨lam_pos h, fun _ _ hi hj e => iterate_injOn h hi hj e, fun _ hn => iterate_add_lam h hn⟩

/-- The pair `(μ, λ)` of exercise 6(a) is unique. -/
theorem IsRho.eq {μ l : ℕ} (hr : IsRho (fun n => f^[n] x) μ l) : μ = mu f x ∧ l = lam f x := by
  obtain ⟨hl, hinj, hper⟩ := hr
  have hpμ : f^[μ] x ∈ periodicPts f := mk_mem_periodicPts hl (by
    show f^[l] (f^[μ] x) = f^[μ] x
    rw [← iterate_add_apply, Nat.add_comm]
    exact hper μ le_rfl)
  have h : ∃ n, f^[n] x ∈ periodicPts f := ⟨μ, hpμ⟩
  have hmu : mu f x ≤ μ := mu_le hpμ
  have hlp := lam_pos h
  have h1 : l ≤ lam f x := by
    by_contra hc
    have := hinj (μ + lam f x) μ (by omega) (by omega) (iterate_add_lam h (by omega))
    omega
  have h2 : lam f x ≤ l := by
    rcases (iterate_eq_iff h).1 (hper μ le_rfl) with e | ⟨_, _, hm⟩
    · omega
    · have := (Nat.modEq_iff_dvd' (Nat.le_add_right μ l)).1 hm.symm
      rw [Nat.add_sub_cancel_left] at this
      exact Nat.le_of_dvd hl this
  have h3 : μ ≤ mu f x := by
    by_contra hc
    have := hinj (mu f x + lam f x) (mu f x) (by omega) (by omega) (iterate_add_lam h le_rfl)
    omega
  omega

/-- If `X_{N+p} = X_N` with `p > 0`, then `μ ≤ N` and `λ` divides `p`. -/
theorem mu_le_and_lam_dvd {N p : ℕ} (hN : f^[N + p] x = f^[N] x) (hp : 0 < p) :
    (∃ n, f^[n] x ∈ periodicPts f) ∧ mu f x ≤ N ∧ lam f x ∣ p := by
  have hN' := mem_periodicPts_of_eq (by omega : N < N + p) hN.symm
  have h : ∃ n, f^[n] x ∈ periodicPts f := ⟨N, hN'⟩
  refine ⟨h, mu_le hN', ?_⟩
  rcases (iterate_eq_iff h).1 hN with e | ⟨_, _, hm⟩
  · omega
  · have := (Nat.modEq_iff_dvd' (Nat.le_add_right N p)).1 hm.symm
    rwa [Nat.add_sub_cancel_left] at this

/-- A sequence that stays in a finite set `s` reaches a cycle. -/
theorem exists_periodic_of_mem (s : Finset α) (hs : ∀ n, f^[n] x ∈ s) :
    ∃ n, f^[n] x ∈ periodicPts f := by
  obtain ⟨a, _, b, _, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (s.card + 1)) (t := s) (f := fun n => f^[n] x) (by simp)
    (fun n _ => hs n)
  rcases lt_or_gt_of_ne hab with hl | hl
  · exact ⟨a, mem_periodicPts_of_eq hl he⟩
  · exact ⟨b, mem_periodicPts_of_eq hl he.symm⟩

/-- A sequence that stays in a finite set `s` has `μ + λ ≤ |s|`. -/
theorem mu_add_lam_le (s : Finset α) (hs : ∀ n, f^[n] x ∈ s) : mu f x + lam f x ≤ s.card := by
  have h := exists_periodic_of_mem s hs
  have := Finset.card_le_card_of_injOn (s := Finset.range (mu f x + lam f x)) (t := s)
    (fun n => f^[n] x) (fun n _ => hs n)
    (fun i hi j hj hij => iterate_injOn h (by simpa using hi) (by simpa using hj) hij)
  simpa using this

/-- The values of a sequence below `m`, for a map of `{0, ..., m - 1}` into itself. -/
theorem iterate_lt_of {g : ℕ → ℕ} {m : ℕ} (hg : ∀ y < m, g y < m) {y : ℕ} (hy : y < m) (n : ℕ) :
    g^[n] y < m := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [iterate_succ_apply']; exact hg _ ih

/-- Exercise 6(a): a map of `{0, ..., m - 1}` into itself gives an eventually periodic sequence
from any start below `m`, with `μ + λ ≤ m`. -/
theorem rho_of_lt {g : ℕ → ℕ} {m : ℕ} (hg : ∀ y < m, g y < m) {y : ℕ} (hy : y < m) :
    (∃ n, g^[n] y ∈ periodicPts g) ∧ IsRho (fun n => g^[n] y) (mu g y) (lam g y) ∧
      mu g y + lam g y ≤ m := by
  have hs : ∀ n, g^[n] y ∈ Finset.range m := fun n => Finset.mem_range.2 (iterate_lt_of hg hy n)
  have h := exists_periodic_of_mem _ hs
  exact ⟨h, isRho h, by simpa using mu_add_lam_le _ hs⟩

/-- Every sequence in a finite type is eventually periodic, and enters its cycle at index `μ`,
with `μ + λ` at most the number of elements. -/
theorem rho_fintype [Fintype α] (f : α → α) (x : α) :
    f^[mu f x] x ∈ periodicPts f ∧ IsRho (fun n => f^[n] x) (mu f x) (lam f x) ∧
      mu f x + lam f x ≤ Fintype.card α := by
  have hs : ∀ n, f^[n] x ∈ (Finset.univ : Finset α) := fun _ => Finset.mem_univ _
  have h := exists_periodic_of_mem _ hs
  exact ⟨mu_mem h, isRho h, by simpa using mu_add_lam_le _ hs⟩

/-- The sequence takes exactly `μ + λ` distinct values, all among its first `N ≥ μ + λ` terms. -/
theorem card_image_range [DecidableEq α] (h : ∃ n, f^[n] x ∈ periodicPts f) {N : ℕ}
    (hN : mu f x + lam f x ≤ N) :
    ((Finset.range N).image fun n => f^[n] x).card = mu f x + lam f x := by
  have hp := lam_pos h
  have e : (Finset.range N).image (fun n => f^[n] x) =
      (Finset.range (mu f x + lam f x)).image (fun n => f^[n] x) := by
    refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.range_mono hN))
    intro y hy
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hy
    rcases Nat.lt_or_ge n (mu f x) with hn | hn
    · exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
    · refine Finset.mem_image.2 ⟨mu f x + (n - mu f x) % lam f x, ?_, (iterate_eq_mod hn).symm⟩
      have := Nat.mod_lt (n - mu f x) hp
      exact Finset.mem_range.2 (by omega)
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact iterate_injOn h (by simpa using hi) (by simpa using hj) hij

/-- A sequence that reaches a fixed point `z` does so by index `N` whenever `X_{N+p} = X_N` for
some `p > 0`. -/
theorem reaches_iff {z : α} (hz : f z = z) {N p : ℕ} (hN : f^[N + p] x = f^[N] x) (hp : 0 < p) :
    (∃ n, f^[n] x = z) ↔ f^[N] x = z := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨N, h⟩⟩
  obtain ⟨h, hmu, -⟩ := mu_le_and_lam_dvd hN hp
  have hz' : f^[n] x = f^[n + 1] x := by rw [iterate_succ_apply', hn, hz]
  rcases (iterate_eq_iff h).1 hz' with e | ⟨h1, _, hm⟩
  · omega
  · have h1' := (Nat.modEq_iff_dvd' (Nat.le_succ n)).1 hm
    rw [show n.succ - n = 1 by omega, Nat.dvd_one] at h1'
    rw [← hn]
    exact (iterate_eq_iff h).2 (Or.inr ⟨hmu, h1, by rw [h1']; exact Nat.modEq_one⟩)

/-- A start `x` with `X_{N+p} = X_N` (`p > 0`) is periodic exactly when `X_p = X_0`. -/
theorem mem_periodicPts_iff {N p : ℕ} (hN : f^[N + p] x = f^[N] x) (hp : 0 < p) :
    x ∈ periodicPts f ↔ f^[p] x = x := by
  refine ⟨fun hx => ?_, fun hx => mk_mem_periodicPts hp hx⟩
  obtain ⟨h, -, hd⟩ := mu_le_and_lam_dvd hN hp
  have h0 : mu f x = 0 := Nat.le_zero.1 (mu_le (n := 0) hx)
  exact ((iterate_eq_iff h).2 (Or.inr ⟨by omega, by omega,
    (Nat.modEq_iff_dvd' (Nat.zero_le p)).2 (by simpa using hd)⟩)).symm

/-- The minimal period of `y` is `n` when `f^[n] y = y` and no smaller positive iterate returns
to `y`. The hypotheses are in a form that `decide` can check. -/
theorem minimalPeriod_eq_of {y : α} {n : ℕ} (hn : 0 < n) (hy : f^[n] y = y)
    (hmin : ∀ k, k < n → 0 < k → f^[k] y ≠ y) : minimalPeriod f y = n := by
  have hp : IsPeriodicPt f n y := hy
  have h1 := hp.minimalPeriod_le hn
  have h2 := minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts hn hp)
  by_contra hne
  exact hmin _ (by omega) h2 iterate_minimalPeriod

end Rho

/-! ## Floyd's and Brent's cycle detection -/

section Detect

variable {α : Type*} {f : α → α} {x : α}

/-- Exercise 6(b): for `n > 0`, `X_n = X_{2n}` exactly when `μ ≤ n` and `λ ∣ n`. -/
theorem floyd_iff (h : ∃ n, f^[n] x ∈ periodicPts f) {n : ℕ} (hn : 0 < n) :
    f^[n] x = f^[2 * n] x ↔ mu f x ≤ n ∧ lam f x ∣ n := by
  rw [iterate_eq_iff h]
  constructor
  · rintro (e | ⟨h1, _, hm⟩)
    · omega
    · refine ⟨h1, ?_⟩
      have := (Nat.modEq_iff_dvd' (by omega : n ≤ 2 * n)).1 hm
      rwa [show 2 * n - n = n by omega] at this
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨h1, by omega, (Nat.modEq_iff_dvd' (by omega)).2 ?_⟩
    rwa [show 2 * n - n = n by omega]

/-- Exercise 6(b): some `n` with `0 < n ≤ μ + λ` has `X_n = X_{2n}`. -/
theorem floyd_exists (h : ∃ n, f^[n] x ∈ periodicPts f) :
    ∃ n, 0 < n ∧ n ≤ mu f x + lam f x ∧ f^[n] x = f^[2 * n] x := by
  have hl := lam_pos h
  refine ⟨lam f x * (mu f x / lam f x + 1), Nat.mul_pos hl (Nat.succ_pos _), ?_, ?_⟩
  · have := Nat.mul_div_le (mu f x) (lam f x)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · refine (floyd_iff h (Nat.mul_pos hl (Nat.succ_pos _))).2 ⟨?_, Dvd.intro _ rfl⟩
    exact (Nat.lt_mul_div_succ (mu f x) hl).le

/-- Exercise 6(b): the least `n > 0` with `X_n = X_{2n}` lies between `μ` and `μ + λ`. -/
theorem floyd_least (h : ∃ n, f^[n] x ∈ periodicPts f) {n : ℕ}
    (hn : IsLeast {n | 0 < n ∧ f^[n] x = f^[2 * n] x} n) : mu f x ≤ n ∧ n ≤ mu f x + lam f x := by
  obtain ⟨⟨hn0, hnx⟩, hlow⟩ := hn
  obtain ⟨c, hc0, hc, hcx⟩ := floyd_exists h
  exact ⟨((floyd_iff h hn0).1 hnx).1, (hlow ⟨hc0, hcx⟩).trans hc⟩

/-- Exercise 6(b): all `n > 0` with `X_n = X_{2n}` give the same value `X_n`. -/
theorem floyd_unique (h : ∃ n, f^[n] x ∈ periodicPts f) {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hnx : f^[n] x = f^[2 * n] x) (hrx : f^[r] x = f^[2 * r] x) : f^[n] x = f^[r] x := by
  obtain ⟨h1, h2⟩ := (floyd_iff h hn).1 hnx
  obtain ⟨h3, h4⟩ := (floyd_iff h hr).1 hrx
  exact (iterate_eq_iff h).2 (Or.inr ⟨h1, h3,
    (Nat.mod_eq_zero_of_dvd h2).trans (Nat.mod_eq_zero_of_dvd h4).symm⟩)

/-- `ℓ(n)` of exercise 7: the largest power of 2 that is at most `n`, for `n > 0`. -/
def ell (n : ℕ) : ℕ := 2 ^ Nat.log 2 n

theorem ell_succ {n : ℕ} (hn : 0 < n) :
    ell (n + 1) = if n + 1 = 2 * ell n then 2 * ell n else ell n := by
  unfold ell
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rw [pow_succ] at h2
  split_ifs with hc
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := Nat.log 2 n + 1) (by rw [pow_succ]; omega)
      (by rw [pow_succ, pow_succ]; omega), pow_succ, Nat.mul_comm]
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := Nat.log 2 n) (by omega) (by rw [pow_succ]; omega)]

theorem two_pow_clog_le {M : ℕ} (hM : 0 < M) : 2 ^ Nat.clog 2 M ≤ 2 * M := by
  rcases hc : Nat.clog 2 M with _ | e
  · simp only [pow_zero]; omega
  · have : ¬ M ≤ 2 ^ e := fun h => by have := Nat.clog_le_of_le_pow h; omega
    rw [pow_succ]; omega

/-- Exercise 7(a): the least `n > 0` with `X_n = X_{ℓ(n)-1}` is `2^⌈lg max(μ+1, λ)⌉ - 1 + λ`. -/
theorem brent_isLeast (h : ∃ n, f^[n] x ∈ periodicPts f) :
    IsLeast {n | 0 < n ∧ f^[n] x = f^[ell n - 1] x}
      (2 ^ Nat.clog 2 (max (mu f x + 1) (lam f x)) - 1 + lam f x) := by
  have hl := lam_pos h
  have hML := Nat.le_pow_clog (b := 2) (by norm_num) (max (mu f x + 1) (lam f x))
  have hmuM : mu f x + 1 ≤ max (mu f x + 1) (lam f x) := le_max_left _ _
  have hlM : lam f x ≤ max (mu f x + 1) (lam f x) := le_max_right _ _
  have hL1 : 1 ≤ 2 ^ Nat.clog 2 (max (mu f x + 1) (lam f x)) := Nat.one_le_two_pow
  constructor
  · refine ⟨by omega, ?_⟩
    have hlog : Nat.log 2 (2 ^ Nat.clog 2 (max (mu f x + 1) (lam f x)) - 1 + lam f x) =
        Nat.clog 2 (max (mu f x + 1) (lam f x)) :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    rw [ell, hlog]
    exact (iterate_eq_iff h).2 (Or.inr ⟨by omega, by omega, Nat.add_mod_right _ _⟩)
  · rintro n ⟨hn, hx⟩
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h0 : 1 ≤ 2 ^ Nat.log 2 n := Nat.one_le_two_pow
    rw [pow_succ] at h2
    rw [ell] at hx
    rcases (iterate_eq_iff h).1 hx with e | ⟨_, hm2, hm⟩
    · omega
    · have hd := (Nat.modEq_iff_dvd' (by omega : 2 ^ Nat.log 2 n - 1 ≤ n)).1 hm.symm
      have hd' := Nat.le_of_dvd (by omega) hd
      have hME : max (mu f x + 1) (lam f x) ≤ 2 ^ Nat.log 2 n := max_le (by omega) (by omega)
      have hEe := Nat.clog_le_of_le_pow hME
      rcases Nat.eq_or_lt_of_le hEe with hq | hq
      · rw [hq]; omega
      · have := Nat.pow_le_pow_right (by norm_num : 2 > 0) hq
        rw [pow_succ] at this
        omega

end Detect

/-! ## A generic search loop, and the two algorithms -/

section Search

/-- Run the step `g` from state `s` at index `i` until the test `t` holds, for at most `k` rounds,
and return the final index and state. -/
def find {σ : Type*} (g : σ → σ) (t : σ → Bool) : ℕ → σ → ℕ → ℕ × σ
  | 0, s, i => (i, s)
  | k + 1, s, i => if t s then (i, s) else find g t k (g s) (i + 1)

/-- If the state at index `j` is `h j`, the test at `j` is `P j`, and `n` is the first index at
least `i` where `P` holds, then the loop started at `i` with at least `n - i` rounds stops at `n`. -/
theorem find_eq {σ : Type*} (g : σ → σ) (t : σ → Bool) (h : ℕ → σ) (P : ℕ → Prop) (i₀ : ℕ)
    (hstep : ∀ j, i₀ ≤ j → g (h j) = h (j + 1)) (ht : ∀ j, t (h j) = true ↔ P j) {n : ℕ}
    (hn : P n) : ∀ k i, i₀ ≤ i → i ≤ n → n ≤ i + k → (∀ j, i ≤ j → j < n → ¬ P j) →
      find g t k (h i) i = (n, h n) := by
  intro k
  induction k with
  | zero =>
    intro i _ h1 h2 _
    obtain rfl : i = n := by omega
    rfl
  | succ k ih =>
    intro i hi h1 h2 hmin
    rw [find]
    by_cases hin : i = n
    · subst hin
      rw [ite_eq_left_of_eq_true _ _ (eq_true ((ht i).2 hn))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun c => hmin i le_rfl (by omega) ((ht i).1 c))),
        hstep i hi]
      exact ih (i + 1) (by omega) (by omega) (by omega) (fun j hj hjn => hmin j (by omega) hjn)

variable {α : Type*} [DecidableEq α] (f : α → α)

/-- Floyd's first phase: step `(X_n, X_{2n})` from `n = 1` until the two agree. -/
def floyd1 (x : α) (N : ℕ) : ℕ × (α × α) :=
  find (fun q : α × α => (f q.1, f (f q.2))) (fun q => decide (q.1 = q.2)) N (f x, f (f x)) 1

/-- Floyd's second phase: step `(X_i, X_{n+i})` from `i = 0` until the two agree; given `X_n`. -/
def floyd2 (x y : α) (N : ℕ) : ℕ × (α × α) :=
  find (fun q : α × α => (f q.1, f q.2)) (fun q => decide (q.1 = q.2)) N (x, y) 0

/-- Floyd's third phase: step `X_{μ+j}` from `j = 1` until it comes back to `y = X_μ`. -/
def floyd3 (y : α) (N : ℕ) : ℕ × α :=
  find f (fun z => decide (z = y)) N (f y) 1

/-- Exercise 6(c): compute `(μ, λ)` with three loops of at most `N` rounds each, keeping only two
values of the sequence and two counters. -/
def floydMuLam (x : α) (N : ℕ) : ℕ × ℕ :=
  let p := floyd1 f x N
  let r := floyd2 f x p.2.1 N
  (r.1, (floyd3 f r.2.1 N).1)

/-- One step of Brent's method on the state `(X_n, X_{ℓ(n)-1}, n, ℓ(n))`. -/
def brentStep (q : α × α × ℕ × ℕ) : α × α × ℕ × ℕ :=
  if q.2.2.1 + 1 = 2 * q.2.2.2 then (f q.1, q.1, q.2.2.1 + 1, 2 * q.2.2.2)
  else (f q.1, q.2.1, q.2.2.1 + 1, q.2.2.2)

/-- Exercise 7(b): Brent's method, at most `N` rounds. It stops at the first `n` with
`X_n = X_{ℓ(n)-1}` and returns `n + 1 - ℓ(n)`. -/
def brentLam (x : α) (N : ℕ) : ℕ :=
  let r := find (brentStep f) (fun q => decide (q.1 = q.2.1)) N (f x, x, 1, 1) 1
  r.1 + 1 - r.2.2.2.2

variable {f} {x : α}

/-- Exercise 6(c): Floyd's method returns `(μ, λ)` once `N ≥ μ + λ`. -/
theorem floydMuLam_eq (h : ∃ n, f^[n] x ∈ periodicPts f) {N : ℕ} (hN : mu f x + lam f x ≤ N) :
    floydMuLam f x N = (mu f x, lam f x) := by
  have hl := lam_pos h
  have hex : ∃ n, 0 < n ∧ f^[n] x = f^[2 * n] x := by
    obtain ⟨c, hc0, -, hcx⟩ := floyd_exists h
    exact ⟨c, hc0, hcx⟩
  obtain ⟨n₀, ⟨hn0, hnx⟩, hmin⟩ : ∃ n, (0 < n ∧ f^[n] x = f^[2 * n] x) ∧
      ∀ j, j < n → ¬ (0 < j ∧ f^[j] x = f^[2 * j] x) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hle : n₀ ≤ mu f x + lam f x := by
    obtain ⟨c, hc0, hc, hcx⟩ := floyd_exists h
    by_contra hc'
    exact hmin c (by omega) ⟨hc0, hcx⟩
  obtain ⟨-, hdvd⟩ := (floyd_iff h hn0).1 hnx
  -- phase 1
  have e1 : floyd1 f x N = (n₀, (f^[n₀] x, f^[2 * n₀] x)) := by
    have := find_eq (fun q : α × α => (f q.1, f (f q.2))) (fun q => decide (q.1 = q.2))
      (fun j => (f^[j] x, f^[2 * j] x)) (fun j => f^[j] x = f^[2 * j] x) 1
      (fun j _ => by
        refine Prod.ext (iterate_succ_apply' f j x).symm ?_
        show f (f (f^[2 * j] x)) = f^[2 * (j + 1)] x
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, iterate_succ_apply', iterate_succ_apply'])
      (fun j => by simp) hnx N 1 le_rfl hn0 (by omega)
      (fun j hj hjn hP => hmin j hjn ⟨by omega, hP⟩)
    exact this
  -- phase 2
  have hP : ∀ j, f^[j] x = f^[n₀ + j] x ↔ mu f x ≤ j := fun j => by
    rw [iterate_eq_iff h]
    constructor
    · rintro (e | ⟨h1, -, -⟩)
      · omega
      · exact h1
    · intro hj
      refine Or.inr ⟨hj, by omega, ?_⟩
      have := Nat.mod_eq_zero_of_dvd hdvd
      show j % lam f x = (n₀ + j) % lam f x
      rw [Nat.add_mod, this, Nat.zero_add, Nat.mod_mod]
  have e2 : floyd2 f x (f^[n₀] x) N = (mu f x, (f^[mu f x] x, f^[n₀ + mu f x] x)) := by
    have := find_eq (fun q : α × α => (f q.1, f q.2)) (fun q => decide (q.1 = q.2))
      (fun j => (f^[j] x, f^[n₀ + j] x)) (fun j => f^[j] x = f^[n₀ + j] x) 0
      (fun j _ => by
        refine Prod.ext (iterate_succ_apply' f j x).symm ?_
        show f (f^[n₀ + j] x) = f^[n₀ + (j + 1)] x
        rw [← Nat.add_assoc, iterate_succ_apply'])
      (fun j => by simp) ((hP _).2 le_rfl) N 0 le_rfl (Nat.zero_le _) (by omega)
      (fun j _ hj hP' => by have := (hP j).1 hP'; omega)
    exact this
  -- phase 3
  have e3 : floyd3 f (f^[mu f x] x) N = (lam f x, f^[lam f x] (f^[mu f x] x)) := by
    have := find_eq f (fun z => decide (z = f^[mu f x] x)) (fun j => f^[j] (f^[mu f x] x))
      (fun j => f^[j] (f^[mu f x] x) = f^[mu f x] x) 1
      (fun j _ => (iterate_succ_apply' f j _).symm) (fun j => by simp)
      (show f^[lam f x] (f^[mu f x] x) = f^[mu f x] x from iterate_minimalPeriod) N 1 le_rfl hl
      (by omega)
      (fun j hj hjl hP' => by
        have := IsPeriodicPt.minimalPeriod_le (by omega) (hP' : IsPeriodicPt f j (f^[mu f x] x))
        unfold lam at hjl
        omega)
    exact this
  simp only [floydMuLam, e1, e2, e3]

/-- Exercise 7(b): Brent's method returns `λ` once `N ≥ 3 (μ + λ)`. -/
theorem brentLam_eq (h : ∃ n, f^[n] x ∈ periodicPts f) {N : ℕ}
    (hN : 3 * (mu f x + lam f x) ≤ N) : brentLam f x N = lam f x := by
  have hl := lam_pos h
  obtain ⟨⟨hn0, hnx⟩, hlow⟩ := brent_isLeast h
  have hML := Nat.le_pow_clog (b := 2) (by norm_num) (max (mu f x + 1) (lam f x))
  have hLE := two_pow_clog_le (M := max (mu f x + 1) (lam f x)) (by omega)
  have hmuM : mu f x + 1 ≤ max (mu f x + 1) (lam f x) := le_max_left _ _
  have hlM : lam f x ≤ max (mu f x + 1) (lam f x) := le_max_right _ _
  have hL1 : 1 ≤ 2 ^ Nat.clog 2 (max (mu f x + 1) (lam f x)) := Nat.one_le_two_pow
  have hlog : ell (2 ^ Nat.clog 2 (max (mu f x + 1) (lam f x)) - 1 + lam f x) =
      2 ^ Nat.clog 2 (max (mu f x + 1) (lam f x)) := by
    rw [ell, Nat.log_eq_of_pow_le_of_lt_pow (m := Nat.clog 2 (max (mu f x + 1) (lam f x)))
      (by omega) (by rw [pow_succ]; omega)]
  have hstate := find_eq (brentStep f) (fun q => decide (q.1 = q.2.1))
    (fun j => (f^[j] x, f^[ell j - 1] x, j, ell j)) (fun j => f^[j] x = f^[ell j - 1] x) 1
    (fun j hj => by
      have hs := ell_succ (n := j) (by omega)
      have hj1 : 1 ≤ ell j := Nat.one_le_two_pow
      unfold brentStep
      dsimp only
      split_ifs with hc
      · rw [hs, ite_eq_left_of_eq_true _ _ (eq_true hc)]
        refine Prod.ext (iterate_succ_apply' f j x).symm (Prod.ext ?_ rfl)
        show f^[j] x = f^[2 * ell j - 1] x
        rw [show 2 * ell j - 1 = j by omega]
      · rw [hs, ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact Prod.ext (iterate_succ_apply' f j x).symm rfl)
    (fun j => by simp) hnx N 1 le_rfl hn0 (by omega)
    (fun j hj hjn hP => absurd (hlow ⟨by omega, hP⟩) (by omega))
  have h1 : find (brentStep f) (fun q => decide (q.1 = q.2.1)) N (f x, x, 1, 1) 1 =
      find (brentStep f) (fun q => decide (q.1 = q.2.1)) N
        ((fun j => (f^[j] x, f^[ell j - 1] x, j, ell j)) 1) 1 := by
    congr 1
  unfold brentLam
  dsimp only
  rw [h1, hstate]
  dsimp only
  rw [hlog]
  omega

end Search

/-! ## The middle-square method -/

/-- The middle-square method for `2n`-digit numbers in base `b`: the middle `2n` digits of `x²`. -/
def msq (b n x : ℕ) : ℕ := x ^ 2 / b ^ n % b ^ (2 * n)

/-- The ten-digit example of the text. -/
theorem msq_example : msq 10 5 5772156649 = 7923805949 := by decide +kernel

/-- Exercise 3. -/
theorem msq_1010101010 : msq 10 5 1010101010 = 3040504030 := by decide +kernel

/-- Forsythe's four-digit cycle `6100, 2100, 4100, 8100`. -/
theorem msq_forsythe : msq 10 2 6100 = 2100 ∧ msq 10 2 2100 = 4100 ∧ msq 10 2 4100 = 8100 ∧
    msq 10 2 8100 = 6100 := by decide +kernel

theorem minimalPeriod_forsythe : minimalPeriod (msq 10 2) 6100 = 4 :=
  minimalPeriod_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)

/-- `3792` reproduces itself in the four-digit method, since `3792² = 14379264`. -/
theorem msq_3792 : msq 10 2 3792 = 3792 := by decide +kernel

/-- For 20-bit numbers, the start `3809` lies on a cycle of length 142, the longest of the
13 cycles found by Metropolis. -/
theorem minimalPeriod_msq_20bit : minimalPeriod (msq 2 10) 3809 = 142 :=
  minimalPeriod_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)

theorem msq_zero (b n : ℕ) : msq b n 0 = 0 := by simp [msq]

/-- Exercise 9: below `b^n`, the middle square of a positive number is smaller. -/
theorem msq_lt_self {b n x : ℕ} (hx : x < b ^ n) (h0 : 0 < x) : msq b n x < x := by
  unfold msq
  calc x ^ 2 / b ^ n % b ^ (2 * n) ≤ x ^ 2 / b ^ n := Nat.mod_le _ _
    _ < x := by
      rw [Nat.div_lt_iff_lt_mul (by omega), pow_two]
      exact Nat.mul_lt_mul_of_pos_left hx h0

/-- Exercise 9: from a start below `b^n`, every value is below `b^n`, and the values decrease
strictly until they reach zero. -/
theorem msq_iterate_lt {b n x : ℕ} (hx : x < b ^ n) (k : ℕ) :
    (msq b n)^[k] x < b ^ n ∧ ((msq b n)^[k] x = 0 ∨ (msq b n)^[k] x + k ≤ x) := by
  induction k with
  | zero => exact ⟨hx, Or.inr (by simp)⟩
  | succ k ih =>
    rw [iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    rcases Nat.eq_zero_or_pos ((msq b n)^[k] x) with hy | hy
    · rw [hy, msq_zero]; exact ⟨by omega, Or.inl rfl⟩
    · have := msq_lt_self h1 hy
      refine ⟨by omega, Or.inr ?_⟩
      rcases h2 with h2 | h2 <;> omega

/-- Exercise 9: from a start `x < b^n`, the value is zero from index `x` on. -/
theorem msq_iterate_eq_zero {b n x : ℕ} (hx : x < b ^ n) {k : ℕ} (hk : x ≤ k) :
    (msq b n)^[k] x = 0 := by
  obtain ⟨-, h | h⟩ := msq_iterate_lt hx k
  · exact h
  · omega

/-- Exercise 10: a number ending in `n` zeros goes to a number of the same form. -/
theorem msq_mul_pow (b n c : ℕ) : msq b n (c * b ^ n) = (c ^ 2 % b ^ n) * b ^ n := by
  unfold msq
  rcases Nat.eq_zero_or_pos (b ^ n) with hb | hb
  · simp [hb]
  · rw [show (c * b ^ n) ^ 2 = c ^ 2 * b ^ n * b ^ n by ring, Nat.mul_div_cancel _ hb,
      show 2 * n = n + n by ring, pow_add, Nat.mul_mod_mul_right]

/-- Exercise 10: from `a b^n` with `a < b^n`, the `k`-th value is `(a^(2^k) mod b^n) b^n`. -/
theorem msq_iterate_mul_pow {b n a : ℕ} (ha : a < b ^ n) (k : ℕ) :
    (msq b n)^[k] (a * b ^ n) = (a ^ 2 ^ k % b ^ n) * b ^ n := by
  induction k with
  | zero => rw [iterate_zero_apply, pow_zero, pow_one, Nat.mod_eq_of_lt ha]
  | succ k ih =>
    rw [iterate_succ_apply', ih, msq_mul_pow, ← Nat.pow_mod, ← pow_mul, pow_succ]

/-- Exercise 10: with `n > 0` and `a < b^n`, the sequence from `a b^n` reaches zero exactly when
every prime factor of `b` divides `a`. -/
theorem reach_zero_iff {b n a : ℕ} (hn : 0 < n) (ha : a < b ^ n) :
    (∃ k, (msq b n)^[k] (a * b ^ n) = 0) ↔ ∀ p, p.Prime → p ∣ b → p ∣ a := by
  have hb : 0 < b ^ n := by omega
  have hb1 : 0 < b := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_pow hn.ne'] at hb
    omega
  constructor
  · rintro ⟨k, hk⟩ p hp hpb
    rw [msq_iterate_mul_pow ha, Nat.mul_eq_zero] at hk
    rcases hk with hk | hk
    · exact hp.dvd_of_dvd_pow ((dvd_pow hpb hn.ne').trans (Nat.dvd_of_mod_eq_zero hk))
    · omega
  · intro h
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · exact ⟨0, by simp [ha0]⟩
    refine ⟨b * n, ?_⟩
    rw [msq_iterate_mul_pow ha]
    have hd : b ∣ a ^ b := by
      rw [← Nat.factorization_le_iff_dvd hb1.ne' (pow_pos ha0 b).ne', Finsupp.le_def]
      intro p
      by_contra hc
      rw [not_le] at hc
      have hp : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        omega
      obtain ⟨hpp, hpb, -⟩ := Nat.mem_primeFactors.1 hp
      have h1 := hpp.factorization_pos_of_dvd ha0.ne' (h p hpp hpb)
      have h2 := Nat.factorization_lt p hb1.ne'
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hc
      have : b ≤ b * a.factorization p := Nat.le_mul_of_pos_right b h1
      omega
    have h1 : b ^ n ∣ a ^ (b * n) := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd n
    have h2 : a ^ (b * n) ∣ a ^ 2 ^ (b * n) := pow_dvd_pow a Nat.lt_two_pow_self.le
    rw [Nat.mod_eq_zero_of_dvd (h1.trans h2), Nat.zero_mul]

/-- Exercise 10: if moreover `b ∣ a`, the value is zero as soon as `2^k ≥ n`. -/
theorem msq_eq_zero_of_dvd {b n a : ℕ} (ha : a < b ^ n) (hba : b ∣ a) {k : ℕ}
    (hk : n ≤ 2 ^ k) : (msq b n)^[k] (a * b ^ n) = 0 := by
  rw [msq_iterate_mul_pow ha,
    Nat.mod_eq_zero_of_dvd ((pow_dvd_pow b hk).trans (pow_dvd_pow_of_dvd hba _)), Nat.zero_mul]

/-! ### Two-digit numbers (exercise 8) -/

/-- Every two-digit start repeats with period dividing 2 from index 16 on. -/
theorem msq2_period : ∀ x < 100, (msq 10 1)^[16 + 2] x = (msq 10 1)^[16] x := by decide +kernel

/-- The example of exercise 8(a): `43, 84, 05, 02, 00`. -/
theorem msq2_43 : msq 10 1 43 = 84 ∧ msq 10 1 84 = 5 ∧ msq 10 1 5 = 2 ∧ msq 10 1 2 = 0 := by
  decide +kernel

/-- The starts below 100 that reach a fixed point `z`. -/
theorem msq2_basin {z : ℕ} (hz : msq 10 1 z = z) :
    {x | x < 100 ∧ ∃ n, (msq 10 1)^[n] x = z} =
      ↑((Finset.range 100).filter fun x => (msq 10 1)^[16] x = z) := by
  ext x
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, (reaches_iff hz (msq2_period x hx) (by norm_num)).1 h⟩,
    fun ⟨hx, h⟩ => ⟨hx, 16, h⟩⟩

/-- Exercise 8(a,b): 62 starts reach `00`, 19 reach `10`, 15 reach `60` and one reaches `50`. -/
theorem msq2_basins :
    {x | x < 100 ∧ ∃ n, (msq 10 1)^[n] x = 0}.ncard = 62 ∧
      {x | x < 100 ∧ ∃ n, (msq 10 1)^[n] x = 10}.ncard = 19 ∧
      {x | x < 100 ∧ ∃ n, (msq 10 1)^[n] x = 60}.ncard = 15 ∧
      {x | x < 100 ∧ ∃ n, (msq 10 1)^[n] x = 50}.ncard = 1 := by
  rw [msq2_basin (z := 0) (by decide +kernel), msq2_basin (z := 10) (by decide +kernel),
    msq2_basin (z := 60) (by decide +kernel), msq2_basin (z := 50) (by decide +kernel)]
  simp only [Set.ncard_coe_finset]
  decide +kernel

/-- Exercise 8(b): the periodic two-digit numbers are `00, 10, 24, 50, 57, 60`. -/
theorem msq2_periodic {x : ℕ} (hx : x < 100) :
    x ∈ periodicPts (msq 10 1) ↔ x ∈ ({0, 10, 24, 50, 57, 60} : Finset ℕ) := by
  rw [mem_periodicPts_iff (msq2_period x hx) (by norm_num)]
  revert x
  decide +kernel

/-- Exercise 8(b): the cycles are `00`, `10`, `50`, `60` and `24, 57`. -/
theorem msq2_cycles : msq 10 1 0 = 0 ∧ msq 10 1 10 = 10 ∧ msq 10 1 50 = 50 ∧
    msq 10 1 60 = 60 ∧ msq 10 1 24 = 57 ∧ msq 10 1 57 = 24 := by decide +kernel

/-- The number of distinct values `μ + λ` of a two-digit sequence. -/
theorem msq2_mu_add_lam {x : ℕ} (hx : x < 100) : mu (msq 10 1) x + lam (msq 10 1) x =
    ((Finset.range 18).image fun n => (msq 10 1)^[n] x).card := by
  obtain ⟨h, hmu, hd⟩ := mu_le_and_lam_dvd (msq2_period x hx) (by norm_num)
  have := Nat.le_of_dvd (by norm_num) hd
  exact (card_image_range h (by omega)).symm

/-- Exercise 8(c): at most 15 distinct values, and exactly 15 for the starts 42 and 69. -/
theorem msq2_longest {x : ℕ} (hx : x < 100) :
    mu (msq 10 1) x + lam (msq 10 1) x ≤ 15 ∧
      (mu (msq 10 1) x + lam (msq 10 1) x = 15 ↔ x = 42 ∨ x = 69) := by
  rw [msq2_mu_add_lam hx]
  revert x
  decide +kernel

/-! ## Algorithm K -/

-- The subtraction `x % 10 - 1` truncates on purpose: a digit 0 stays 0.
/-- Step K9 on the lowest `k` digits: each nonzero digit goes down by one. -/
def decDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => decDigits k (x / 10) * 10 + (x % 10 - 1)

/-- Step K11 for at most `k` rounds: multiply by 10 while the value is below `10^9`. Ten rounds
suffice for every nonzero number below `10^10`; from `0` the step of the text never ends. -/
def normalize : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => normalize k (if x < 10 ^ 9 then 10 * x else x)

/-- Step K3. -/
def k3 (x : ℕ) : ℕ := if x < 5000000000 then x + 5000000000 else x
/-- Step K4. -/
def k4 (x : ℕ) : ℕ := x ^ 2 / 10 ^ 5 % 10 ^ 10
/-- Steps K5 and K8. -/
def k5 (x : ℕ) : ℕ := 1001001001 * x % 10 ^ 10
/-- Step K6. -/
def k6 (x : ℕ) : ℕ := if x < 100000000 then x + 9814055677 else 10 ^ 10 - x
/-- Step K7. -/
def k7 (x : ℕ) : ℕ := 10 ^ 5 * (x % 10 ^ 5) + x / 10 ^ 5
/-- Step K9. -/
def k9 (x : ℕ) : ℕ := decDigits 10 x
/-- Step K10. -/
def k10 (x : ℕ) : ℕ := if x < 10 ^ 5 then x ^ 2 + 99999 else x - 99999
/-- Step K11. -/
def k11 (x : ℕ) : ℕ := normalize 10 x
/-- Step K12. -/
def k12 (x : ℕ) : ℕ := x * (x - 1) / 10 ^ 5 % 10 ^ 10

/-- Steps K3 to K12 in order; K8 is K5 again. -/
def kSteps : List (ℕ → ℕ) := [k3, k4, k5, k6, k7, k5, k9, k10, k11, k12]

/-- Steps K2 to K12: jump to step `K(3 + Z)`, where `Z` is the second digit, and run to K12. -/
def kPass (x : ℕ) : ℕ := (kSteps.drop (x / 10 ^ 8 % 10)).foldl (fun y g => g y) x

/-- Algorithm K: `Y + 1` passes, where `Y` is the leading digit of the start. -/
def algK (x : ℕ) : ℕ := kPass^[x / 10 ^ 9 + 1] x

theorem decDigits_lt (k x : ℕ) : decDigits k x < 10 ^ k := by
  induction k generalizing x with
  | zero => simp [decDigits]
  | succ k ih =>
    rw [decDigits, pow_succ]
    have h1 := ih (x / 10)
    have h2 : x % 10 < 10 := Nat.mod_lt _ (by norm_num)
    generalize 10 ^ k = P at *
    generalize decDigits k (x / 10) = d at *
    omega

theorem normalize_lt (k : ℕ) {x : ℕ} (hx : x < 10 ^ 10) : normalize k x < 10 ^ 10 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [normalize]
    exact ih (by split_ifs <;> omega)

theorem kSteps_lt : ∀ g ∈ kSteps, ∀ x, x < 10 ^ 10 → g x < 10 ^ 10 := by
  intro g hg x hx
  simp only [kSteps, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold k3; split_ifs <;> omega
  · exact Nat.mod_lt _ (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)
  · unfold k6; split_ifs <;> omega
  · unfold k7; omega
  · exact Nat.mod_lt _ (by norm_num)
  · exact decDigits_lt 10 x
  · unfold k10
    split_ifs with h
    · have : x ^ 2 ≤ 99999 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      generalize x ^ 2 = s at *
      omega
    · omega
  · exact normalize_lt 10 hx
  · exact Nat.mod_lt _ (by norm_num)

theorem foldl_lt (l : List (ℕ → ℕ)) (hl : ∀ g ∈ l, ∀ x, x < 10 ^ 10 → g x < 10 ^ 10) {x : ℕ}
    (hx : x < 10 ^ 10) : l.foldl (fun y g => g y) x < 10 ^ 10 := by
  induction l generalizing x with
  | nil => exact hx
  | cons g l ih =>
    rw [List.foldl_cons]
    exact ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) (hl g (by simp) x hx)

theorem kPass_lt {x : ℕ} (hx : x < 10 ^ 10) : kPass x < 10 ^ 10 :=
  foldl_lt _ (fun g hg => kSteps_lt g (List.mem_of_mem_drop hg)) hx

/-- Algorithm K maps 10-digit numbers to 10-digit numbers. -/
theorem algK_lt {x : ℕ} (hx : x < 10 ^ 10) : algK x < 10 ^ 10 :=
  iterate_lt_of (fun _ hy => kPass_lt hy) hx _

/-- Exercise 5: every sequence of Algorithm K is eventually periodic, with `μ + λ ≤ 10^10`. -/
theorem algK_rho {x : ℕ} (hx : x < 10 ^ 10) :
    IsRho (fun n => algK^[n] x) (mu algK x) (lam algK x) ∧ mu algK x + lam algK x ≤ 10 ^ 10 :=
  let h := rho_of_lt (fun _ hy => algK_lt hy) hx
  ⟨h.2.1, h.2.2⟩

/-- Exercise 4(a): the value that reaches step K11 is never zero. K11 comes after K10, or right
after K2 when the second digit is 8. -/
theorem k11_input_ne_zero (x : ℕ) (hz : x / 10 ^ 8 % 10 ≤ 8) :
    ((kSteps.take 8).drop (x / 10 ^ 8 % 10)).foldl (fun y g => g y) x ≠ 0 := by
  have hpos : ∀ y, k10 y ≠ 0 := fun y => by
    unfold k10
    split_ifs
    · positivity
    · omega
  have h8 : x / 10 ^ 8 % 10 = 8 → x ≠ 0 := by omega
  generalize x / 10 ^ 8 % 10 = z at hz h8
  interval_cases z
  all_goals first | exact hpos _ | exact h8 rfl

/-- Exercise 4(a): from `0`, step K11 never reaches `10^9`. -/
theorem k11_zero (j : ℕ) : (fun y => 10 * y)^[j] 0 < 10 ^ 9 := by
  rw [iterate_fixed (by simp)]
  norm_num

/-- The pass of steps K2 to K12 in a pass starts at K11 exactly when the second digit is 8, and
`kPass` agrees with the steps before K11 followed by K11 and K12. -/
theorem kPass_eq (x : ℕ) (hz : x / 10 ^ 8 % 10 ≤ 8) :
    kPass x = k12 (k11 (((kSteps.take 8).drop (x / 10 ^ 8 % 10)).foldl (fun y g => g y) x)) := by
  unfold kPass
  generalize x / 10 ^ 8 % 10 = z at hz
  interval_cases z <;> rfl

/-- Table 1: the passes from `6065038420`, and `6065038420` is a fixed point. -/
theorem algK_table1 :
    kPass 6065038420 = 323372207 ∧ kPass 323372207 = 1905867781 ∧
      kPass 1905867781 = 3319967479 ∧ kPass 3319967479 = 1226919902 ∧
      kPass 1226919902 = 5870802097 ∧ kPass 5870802097 = 3172562687 ∧
      kPass 3172562687 = 6065038420 ∧ algK 6065038420 = 6065038420 := by decide +kernel

/-- Fluhrer's second fixed point. -/
theorem algK_fluhrer : algK 5008502835 = 5008502835 := by decide +kernel

/-- Fluhrer's 3-cycle. -/
theorem algK_three_cycle : algK 225923640 = 2811514413 ∧ algK 2811514413 = 590051662 ∧
    algK 590051662 = 225923640 := by decide +kernel

theorem minimalPeriod_algK_three : minimalPeriod algK 225923640 = 3 :=
  minimalPeriod_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)

/-- Exercise 4(b): the sequence from `3830951656`. -/
theorem algK_3830951656 : algK 3830951656 = 5870802097 ∧ algK 5870802097 = 1226919902 ∧
    algK 1226919902 = 3172562687 ∧ algK 3172562687 = 3319967479 ∧
    algK 3319967479 = 6065038420 ∧ algK 6065038420 = 6065038420 := by decide +kernel

/-- Exercise 21: the claimed list of five cycles misses Fluhrer's 3-cycle. -/
theorem not_five_cycles : ¬ ∃ c : Fin 5 → ℕ, (∀ i, c i < 10 ^ 10 ∧
      minimalPeriod algK (c i) = ![3178, 1606, 1024, 943, 1] i) ∧
    ∀ y, y < 10 ^ 10 → y ∈ periodicPts algK → ∃ i n, algK^[n] (c i) = y := by
  rintro ⟨c, hc, hall⟩
  have hy : 225923640 ∈ periodicPts algK :=
    minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [minimalPeriod_algK_three]; norm_num)
  obtain ⟨i, n, hn⟩ := hall _ (by norm_num) hy
  have hci : c i ∈ periodicPts algK :=
    minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [(hc i).2]; fin_cases i <;> decide)
  have := minimalPeriod_apply_iterate hci n
  rw [hn, minimalPeriod_algK_three, (hc i).2] at this
  fin_cases i <;> simp at this

/-! ## Random mappings -/

/-- `Q(m)` of Section 1.2.11.3, Eq. (2), as a rational number. -/
def Q (m : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 m, (m.descFactorial k : ℚ) / (m : ℚ) ^ k

/-- No final cycle has length 1 exactly when there is no fixed point. -/
theorem forall_lam_ne_one_iff {α : Type*} (g : α → α) :
    (∀ x, lam g x ≠ 1) ↔ ∀ x, g x ≠ x := by
  constructor
  · intro h x hx
    have hp : x ∈ periodicPts g := mk_mem_periodicPts one_pos (show g^[1] x = x from hx)
    have h0 : mu g x = 0 := Nat.le_zero.1 (mu_le (n := 0) hp)
    apply h x
    rw [lam, h0, iterate_zero_apply]
    exact minimalPeriod_eq_one_iff_isFixedPt.2 hx
  · intro h x hx
    rw [lam] at hx
    exact h _ (minimalPeriod_eq_one_iff_isFixedPt.1 hx)

/-- The maps of `Fin m` into itself without fixed points number `(m - 1)^m`. -/
theorem card_no_fixed (m : ℕ) : Nat.card {g : Fin m → Fin m // ∀ x, g x ≠ x} = (m - 1) ^ m := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun a b => b ≠ a)), Nat.card_pi]
  simp

theorem card_lam_ne_one (m : ℕ) :
    Nat.card {g : Fin m → Fin m // ∀ x, lam g x ≠ 1} = (m - 1) ^ m := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun g => forall_lam_ne_one_iff g), card_no_fixed]

/-- Exercise 15: the fraction of maps with no final cycle of length 1 is `(1 - 1/m)^m`. -/
theorem prob_lam_ne_one {m : ℕ} (hm : 0 < m) :
    (Nat.card {g : Fin m → Fin m // ∀ x, lam g x ≠ 1} : ℝ) / (m : ℝ) ^ m =
      (1 - 1 / (m : ℝ)) ^ m := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  rw [card_lam_ne_one, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, ← div_pow, sub_div,
    div_self hm']

/-- Exercise 15: the fraction tends to `e⁻¹`. -/
theorem tendsto_lam_ne_one :
    Tendsto (fun m : ℕ => (Nat.card {g : Fin m → Fin m // ∀ x, lam g x ≠ 1} : ℝ) / (m : ℝ) ^ m)
      atTop (𝓝 (Real.exp (-1))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-1)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [prob_lam_ne_one hm, neg_div, ← sub_eq_add_neg]

/-- Exercise 6(a): the rotation `x ↦ (x + 1) mod m` from `0` has `μ = 0` and `λ = m`. -/
theorem rho_rotate {m : ℕ} (hm : 0 < m) :
    mu (fun y => (y + 1) % m) 0 = 0 ∧ lam (fun y => (y + 1) % m) 0 = m := by
  have e : ∀ n, (fun y => (y + 1) % m)^[n] 0 = n % m := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, Nat.mod_add_mod]
  have hr : IsRho (fun n => (fun y => (y + 1) % m)^[n] 0) 0 m := by
    refine ⟨hm, fun i j hi hj hij => ?_, fun n _ => ?_⟩
    · simp only [e] at hij
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
    · simp only [e, Nat.add_mod_right]
  obtain ⟨h1, h2⟩ := hr.eq
  exact ⟨h1.symm, h2.symm⟩

/-- Exercise 6(a): the map `x ↦ min (x + 1) (m - 1)` from `0` has `μ = m - 1` and `λ = 1`. -/
theorem rho_clamp (m : ℕ) :
    mu (fun y => min (y + 1) (m - 1)) 0 = m - 1 ∧ lam (fun y => min (y + 1) (m - 1)) 0 = 1 := by
  have e : ∀ n, (fun y => min (y + 1) (m - 1))^[n] 0 = min n (m - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih]
      omega
  have hr : IsRho (fun n => (fun y => min (y + 1) (m - 1))^[n] 0) (m - 1) 1 := by
    refine ⟨one_pos, fun i j hi hj hij => ?_, fun n hn => ?_⟩
    · simp only [e] at hij
      omega
    · simp only [e]
      omega
  obtain ⟨h1, h2⟩ := hr.eq
  exact ⟨h1.symm, h2.symm⟩

end TAOCP.S3_1
