/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 3.2.2: other methods

This file covers generators other than the plain linear congruential method.

Definitions:
* `EvPer` and `period`: eventual periods and the period length of a sequence, with
  `period_iterate` linking it to `Function.minimalPeriod` for orbits of a map.
* `FullCycle`: a decidable form of "the orbit of `0` visits all of `0, ..., m - 1`".
* `qstep` and `qcg`: the quadratic congruential sequence
  `X_{n+1} = (d X_n^2 + a X_n + c) mod m`, and `QuadConditions`, its full-period conditions.
* `coveyou`: Coveyou's sequence `X_{n+1} = X_n (X_n + 1) mod 2^e`.
* `shift`: the shift operator on sequences over a commutative ring.
* `lagStep` and `fibStep`: lagged Fibonacci and Fibonacci generators on windows of values.
* `binStep`: the binary shift-register method with a mask `A`; `binStep'`: the variant of
  exercise 7.
* `invStep`: the inversive generator modulo a prime on `{0, ..., p - 1, ∞}`; `inv2Step`: the
  inversive generator modulo `2^e`.

Results:
* `qcg_period_iff`: the quadratic sequence has period length `m` exactly under
  `QuadConditions` (exercise 8), with `fullCycle_eight` checking all coefficients for `m = 8`;
  `coveyou_period`: period length `2^(e-2)` (exercise 9).
* `periodic_of_dvd` and `lagged_periodic`: a sequence killed by `P(shift)` is periodic with
  period `l` when `P ∣ X^l - 1`; this is how primitive polynomials modulo 2 give long periods.
* `lag_2_5_mod_two`, `lag_3_7_mod_two`, `lag_2_5_mod_eight`: lagged Fibonacci periods `31`,
  `127` and `4 * 31`; `fig_one_bits`, `fig_one_period`, `binStep_seven`: the binary method
  with `x^4 + x + 1` (Fig. 1) and `x^7 + x^3 + 1`.
* `fib_no_middle` (exercise 2); `fib_period_small` (exercise 10 for `e ≤ 4`).
* `period_add_coprime` (exercise 13), `period_add_dvd_lcm` and `period_sub_coprime`: combining
  two generators.
* `complete_small` (exercise 7 for `k = 4, 5`), `inversive_count_small` (exercise 35 for
  `p ≤ 7`), `inv2_period_small` (exercise 36 for `e ≤ 5`), `lagged_subsequences`
  (exercise 32).

Left out: Algorithms M and B (shuffling), the primitivity criteria for polynomials modulo `p`,
general proofs of exercises 7, 10, 24, 34, 35 and 36 (stated in `TAOCP/Problems/S3_2_2/`),
and the remaining exercises. All finite checks use `decide +kernel`.
-/

namespace TAOCP.S3_2_2

open Function

/-! ## Eventual periods -/

section Period

variable {α : Type*} {X : ℕ → α}

/-- `l` is an eventual period of `X`: from some index on, `X (n + l) = X n`. -/
def EvPer (X : ℕ → α) (l : ℕ) : Prop := ∃ μ, ∀ n, μ ≤ n → X (n + l) = X n

/-- The period length of a sequence: its least positive eventual period, or `0` when the
sequence is not eventually periodic. -/
noncomputable def period (X : ℕ → α) : ℕ := sInf {l | 0 < l ∧ EvPer X l}

theorem EvPer.zero (X : ℕ → α) : EvPer X 0 := ⟨0, fun _ _ => rfl⟩

theorem EvPer.add {a b : ℕ} (ha : EvPer X a) (hb : EvPer X b) : EvPer X (a + b) := by
  obtain ⟨μ, hμ⟩ := ha
  obtain ⟨ν, hν⟩ := hb
  refine ⟨μ + ν, fun n hn => ?_⟩
  rw [← Nat.add_assoc, hν (n + a) (by omega), hμ n (by omega)]

theorem EvPer.mul {a : ℕ} (ha : EvPer X a) (k : ℕ) : EvPer X (k * a) := by
  induction k with
  | zero => simpa using EvPer.zero X
  | succ k ih => rw [Nat.succ_mul]; exact ih.add ha

theorem EvPer.sub {a b : ℕ} (ha : EvPer X a) (hb : EvPer X b) (hba : b ≤ a) :
    EvPer X (a - b) := by
  obtain ⟨μ, hμ⟩ := ha
  obtain ⟨ν, hν⟩ := hb
  refine ⟨μ + ν, fun n hn => ?_⟩
  have h1 := hν (n + (a - b)) (by omega)
  rw [Nat.add_assoc, Nat.sub_add_cancel hba, hμ n (by omega)] at h1
  exact h1.symm

theorem EvPer.mod {a b : ℕ} (ha : EvPer X a) (hb : EvPer X b) : EvPer X (a % b) := by
  have h := Nat.mod_add_div a b
  have hm := hb.mul (a / b)
  rw [Nat.mul_comm] at hm
  generalize b * (a / b) = t at h hm
  have e : a % b = a - t := by omega
  rw [e]
  exact ha.sub hm (by omega)

theorem EvPer.gcd {a b : ℕ} (ha : EvPer X a) (hb : EvPer X b) : EvPer X (Nat.gcd a b) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => simpa using hb
  | H1 m n _ ih => rw [Nat.gcd_rec]; exact ih (hb.mod ha) ha

theorem period_pos {l : ℕ} (hl : 0 < l) (h : EvPer X l) : 0 < period X := by
  have hne : ({l | 0 < l ∧ EvPer X l} : Set ℕ).Nonempty := ⟨l, hl, h⟩
  exact (Nat.sInf_mem hne).1

theorem period_spec (h : 0 < period X) : EvPer X (period X) :=
  (Nat.sInf_mem (Nat.nonempty_of_pos_sInf h)).2

theorem period_le {l : ℕ} (hl : 0 < l) (h : EvPer X l) : period X ≤ l := Nat.sInf_le ⟨hl, h⟩

/-- Every eventual period is a multiple of the period length. -/
theorem period_dvd (hp : 0 < period X) {l : ℕ} (h : EvPer X l) : period X ∣ l := by
  have hg := (period_spec hp).gcd h
  have hgpos : 0 < Nat.gcd (period X) l := Nat.gcd_pos_of_pos_left _ hp
  have e : Nat.gcd (period X) l = period X :=
    le_antisymm (Nat.gcd_le_left l hp) (period_le hgpos hg)
  rw [← e]
  exact Nat.gcd_dvd_right _ _

theorem evPer_iff_period_dvd (hp : 0 < period X) {l : ℕ} : EvPer X l ↔ period X ∣ l := by
  refine ⟨period_dvd hp, ?_⟩
  rintro ⟨k, rfl⟩
  rw [Nat.mul_comm]
  exact (period_spec hp).mul k

/-- An injective relabelling of the values does not change the period. -/
theorem period_comp {β : Type*} {φ : α → β} (hφ : Injective φ) (X : ℕ → α) :
    period (fun n => φ (X n)) = period X := by
  unfold period EvPer
  simp only [hφ.eq_iff]

end Period

/-! ## Sequences given by iterating a map -/

section Iterate

variable {α : Type*}

theorem evPer_iterate_iff {f : α → α} {x : α} {l : ℕ} :
    EvPer (fun n => f^[n] x) l ↔ ∃ μ, IsPeriodicPt f l (f^[μ] x) := by
  constructor
  · rintro ⟨μ, h⟩
    refine ⟨μ, ?_⟩
    have h1 : f^[μ + l] x = f^[μ] x := h μ le_rfl
    show f^[l] (f^[μ] x) = f^[μ] x
    rw [← iterate_add_apply, Nat.add_comm]
    exact h1
  · rintro ⟨μ, h⟩
    refine ⟨μ, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    show f^[μ + k + l] x = f^[μ + k] x
    rw [show μ + k + l = k + (l + μ) by omega, iterate_add_apply f k (l + μ) x,
      iterate_add_apply f l μ x, h.eq, ← iterate_add_apply f k μ x, Nat.add_comm k μ]

/-- Once the orbit of `x` reaches a periodic point, the period length of the orbit is the
minimal period of that point. -/
theorem period_iterate {f : α → α} {x : α} (μ : ℕ) (hx : f^[μ] x ∈ periodicPts f) :
    period (fun n => f^[n] x) = minimalPeriod f (f^[μ] x) := by
  have hp := minimalPeriod_pos_of_mem_periodicPts hx
  have hev : EvPer (fun n => f^[n] x) (minimalPeriod f (f^[μ] x)) :=
    evPer_iterate_iff.2 ⟨μ, isPeriodicPt_minimalPeriod f _⟩
  have hpos := period_pos hp hev
  refine le_antisymm (period_le hp hev) ?_
  obtain ⟨ν, hν⟩ := evPer_iterate_iff.1 (period_spec hpos)
  have h1 := hν.apply_iterate μ
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply] at h1
  have h2 := IsPeriodicPt.minimalPeriod_le hpos h1
  rwa [minimalPeriod_apply_iterate hx] at h2

theorem period_iterate₀ {f : α → α} {x : α} (hx : x ∈ periodicPts f) :
    period (fun n => f^[n] x) = minimalPeriod f x :=
  period_iterate 0 hx

end Iterate

/-! ## Maps of `{0, 1, ..., m - 1}` into itself -/

section Range

/-- The orbit of `0` under `f` returns to `0` after exactly `m` steps and not before. -/
def FullCycle (f : ℕ → ℕ) (m : ℕ) : Prop :=
  f^[m] 0 = 0 ∧ ∀ i < m, 0 < i → f^[i] 0 ≠ 0

instance (f : ℕ → ℕ) (m : ℕ) : Decidable (FullCycle f m) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {m : ℕ} {f : ℕ → ℕ}

theorem iterate_lt (hf : ∀ x < m, f x < m) {x : ℕ} (hx : x < m) (n : ℕ) : f^[n] x < m := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iterate_succ_apply']; exact hf _ ih

/-- A point of minimal period `m` visits all of `{0, ..., m - 1}`. -/
theorem exists_iterate_eq (hf : ∀ x < m, f x < m) {y : ℕ} (hy : y < m)
    (hp : minimalPeriod f y = m) {z : ℕ} (hz : z < m) : ∃ i, f^[i] y = z := by
  have hinj : Set.InjOn (fun i => f^[i] y) (Finset.range m : Set ℕ) := by
    rw [Finset.coe_range, ← hp]
    exact iterate_injOn_Iio_minimalPeriod
  have hsub : (Finset.range m).image (fun i => f^[i] y) ⊆ Finset.range m := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_range.2 (iterate_lt hf hy i)
  have hcard : ((Finset.range m).image (fun i => f^[i] y)).card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hmem : z ∈ (Finset.range m).image (fun i => f^[i] y) := by
    rw [heq]
    exact Finset.mem_range.2 hz
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
  exact ⟨i, hi⟩

/-- A periodic point whose orbit covers `{0, ..., m - 1}` has minimal period `m`. -/
theorem minimalPeriod_eq_of_cover (hf : ∀ x < m, f x < m) {y : ℕ} (hy : y < m)
    (hper : y ∈ periodicPts f) (hcov : ∀ z < m, ∃ i, f^[i] y = z) :
    minimalPeriod f y = m := by
  have hqpos : 0 < minimalPeriod f y := minimalPeriod_pos_of_mem_periodicPts hper
  apply le_antisymm
  · have hinj : Set.InjOn (fun i => f^[i] y) (Finset.range (minimalPeriod f y) : Set ℕ) := by
      rw [Finset.coe_range]
      exact iterate_injOn_Iio_minimalPeriod
    have hsub : (Finset.range (minimalPeriod f y)).image (fun i => f^[i] y) ⊆
        Finset.range m := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact Finset.mem_range.2 (iterate_lt hf hy i)
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at h
  · have hsub : Finset.range m ⊆
        (Finset.range (minimalPeriod f y)).image (fun i => f^[i] y) := by
      intro z hz
      obtain ⟨i, rfl⟩ := hcov z (Finset.mem_range.1 hz)
      exact Finset.mem_image.2
        ⟨i % minimalPeriod f y, Finset.mem_range.2 (Nat.mod_lt _ hqpos),
          iterate_mod_minimalPeriod_eq⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_range] at h
    exact (h.trans Finset.card_image_le).trans (le_of_eq (Finset.card_range _))

theorem fullCycle_iff (hm : 0 < m) : FullCycle f m ↔ minimalPeriod f 0 = m := by
  constructor
  · rintro ⟨h1, h2⟩
    have hper : IsPeriodicPt f m 0 := h1
    have hpos := hper.minimalPeriod_pos hm
    refine le_antisymm (IsPeriodicPt.minimalPeriod_le hm hper) (not_lt.1 fun hlt => ?_)
    exact h2 _ hlt hpos iterate_minimalPeriod
  · intro h
    refine ⟨?_, fun i hi hi0 hfix => ?_⟩
    · have h1 := iterate_minimalPeriod (f := f) (x := 0)
      rwa [h] at h1
    · have := IsPeriodicPt.minimalPeriod_le hi0 hfix
      omega

/-- For a map of `{0, ..., m - 1}` into itself, an orbit starting there has period length `m`
exactly when the orbit of `0` is a single cycle of length `m`. -/
theorem period_eq_iff_fullCycle (hf : ∀ x < m, f x < m) {x₀ : ℕ} (hx : x₀ < m) :
    period (fun n => f^[n] x₀) = m ↔ FullCycle f m := by
  have hm : 0 < m := by omega
  rw [fullCycle_iff hm]
  constructor
  · intro h
    have hpos : 0 < period (fun n => f^[n] x₀) := by rw [h]; exact hm
    obtain ⟨μ, hμ⟩ := evPer_iterate_iff.1 (period_spec hpos)
    rw [h] at hμ
    have hmem : f^[μ] x₀ ∈ periodicPts f := mk_mem_periodicPts hm hμ
    have h1 : minimalPeriod f (f^[μ] x₀) = m := by rw [← period_iterate μ hmem, h]
    obtain ⟨i, hi⟩ := exists_iterate_eq hf (iterate_lt hf hx μ) h1 hm
    rw [← hi, minimalPeriod_apply_iterate hmem, h1]
  · intro h
    have hper : IsPeriodicPt f m 0 := by
      rw [← h]
      exact isPeriodicPt_minimalPeriod f 0
    obtain ⟨i, rfl⟩ := exists_iterate_eq hf hm h hx
    have hmem : 0 ∈ periodicPts f := mk_mem_periodicPts hm hper
    rw [period_iterate₀ (mk_mem_periodicPts hm (hper.apply_iterate i)),
      minimalPeriod_apply_iterate hmem, h]

end Range

/-! ## The quadratic congruential generator -/

section Quadratic

/-- One step of the quadratic congruential generator `X ↦ (d X² + a X + c) mod m`. -/
def qstep (m d a c x : ℕ) : ℕ := (d * x ^ 2 + a * x + c) % m

/-- The quadratic congruential sequence with seed `x₀`. -/
def qcg (m d a c x₀ n : ℕ) : ℕ := (qstep m d a c)^[n] x₀

/-- The same quadratic over the integers, without reduction. -/
def quad (d a c x : ℤ) : ℤ := d * x ^ 2 + a * x + c

/-- The full-period conditions of exercise 3.2.2-8. The congruence `d + 1 ≡ a` stands for the
book's `d ≡ a - 1`, so that no natural subtraction is needed. -/
def QuadConditions (m d a c : ℕ) : Prop :=
  Nat.Coprime c m ∧
  (∀ p, p.Prime → p ≠ 2 → p ∣ m → p ∣ d ∧ a ≡ 1 [MOD p]) ∧
  (4 ∣ m → 2 ∣ d ∧ d + 1 ≡ a [MOD 4]) ∧
  (2 ∣ m → d + 1 ≡ a [MOD 2]) ∧
  (9 ∣ m → ¬ d ≡ 3 * c [MOD 9])

theorem qcg_modEq (m d a c x₀ n : ℕ) :
    (qcg m d a c x₀ n : ℤ) ≡ (quad d a c)^[n] (x₀ : ℤ) [ZMOD m] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qcg] at ih ⊢
    rw [iterate_succ_apply', iterate_succ_apply']
    have h : ((qstep m d a c ((qstep m d a c)^[n] x₀) : ℕ) : ℤ) ≡
        quad d a c ((qstep m d a c)^[n] x₀ : ℕ) [ZMOD m] := by
      simp only [qstep, quad]
      push_cast
      exact Int.mod_modEq _ _
    refine h.trans ?_
    unfold quad
    exact (((ih.pow 2).mul_left _).add (ih.mul_left _)).add_right _

theorem qstep_lt {m : ℕ} (hm : 0 < m) (d a c : ℕ) : ∀ x < m, qstep m d a c x < m :=
  fun _ _ => Nat.mod_lt _ hm

theorem quad_sub (d a c u v : ℤ) : quad d a c u - quad d a c v = (u - v) * (d * (u + v) + a) := by
  unfold quad
  ring

variable {x : ℕ → ℤ}

/-- If the quadratic moves every point by `c` modulo `p`, then `x n ≡ x 0 + n c`. -/
theorem seq_sub_dvd {p d a c : ℤ} (hx : ∀ n, x (n + 1) = quad d a c (x n))
    (hq : ∀ y, p ∣ quad d a c y - y - c) (n : ℕ) : p ∣ x n - (x 0 + n * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x (n + 1) - (x 0 + ((n + 1 : ℕ) : ℤ) * c) =
        (x n - (x 0 + n * c)) + (quad d a c (x n) - x n - c) := by
      rw [hx n]
      push_cast
      ring
    rw [e]
    exact ih.add (hq _)

theorem seq_eq_iterate {d a c : ℤ} (hx : ∀ n, x (n + 1) = quad d a c (x n)) (n : ℕ) :
    x n = (quad d a c)^[n] (x 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hx, ih, iterate_succ_apply']

/-- The quadratic map on `ZMod q`. -/
def zquad (q : ℕ) (d a c : ℤ) (y : ZMod q) : ZMod q := d * y ^ 2 + a * y + c

theorem cast_quad_iterate (q : ℕ) (d a c z : ℤ) (n : ℕ) :
    (((quad d a c)^[n] z : ℤ) : ZMod q) = (zquad q d a c)^[n] (z : ZMod q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    simp [quad, zquad]

theorem isPeriodicPt_zquad_iff (q : ℕ) (d a c z : ℤ) (l : ℕ) :
    IsPeriodicPt (zquad q d a c) l (z : ZMod q) ↔ (q : ℤ) ∣ (quad d a c)^[l] z - z := by
  rw [IsPeriodicPt, IsFixedPt, ← cast_quad_iterate, ZMod.intCast_eq_intCast_iff_dvd_sub,
    dvd_sub_comm]

/-- The prime power case: if `p^(j+1)` divides `x (p^(j+1)) - x 0` but not `x (p^j) - x 0`,
then the multiples of `p^(j+1)` are exactly the returns modulo `p^(j+1)`. -/
theorem pow_dvd_iff {p : ℕ} (hp : p.Prime) (j : ℕ) {d a c : ℤ}
    (hx : ∀ n, x (n + 1) = quad d a c (x n))
    (hN : ¬ (p : ℤ) ^ (j + 1) ∣ x (p ^ j) - x 0)
    (hD : (p : ℤ) ^ (j + 1) ∣ x (p ^ (j + 1)) - x 0) (l : ℕ) :
    (p : ℤ) ^ (j + 1) ∣ x l - x 0 ↔ p ^ (j + 1) ∣ l := by
  have := Fact.mk hp
  have key : ∀ n, IsPeriodicPt (zquad (p ^ (j + 1)) d a c) n (x 0 : ZMod (p ^ (j + 1))) ↔
      (p : ℤ) ^ (j + 1) ∣ x n - x 0 := by
    intro n
    rw [isPeriodicPt_zquad_iff, seq_eq_iterate hx n, Nat.cast_pow]
  have hmin : minimalPeriod (zquad (p ^ (j + 1)) d a c) (x 0 : ZMod (p ^ (j + 1))) =
      p ^ (j + 1) :=
    minimalPeriod_eq_prime_pow (by rw [key]; exact hN) (by rw [key]; exact hD)
  rw [← key, isPeriodicPt_iff_minimalPeriod_dvd, hmin]

/-- The case of a first power. -/
theorem dvd_iff_of_one {p : ℕ} (hp : p.Prime) {d a c : ℤ}
    (hx : ∀ n, x (n + 1) = quad d a c (x n))
    (hq : ∀ y, (p : ℤ) ∣ quad d a c y - y - c) (hc : ¬ (p : ℤ) ∣ c) (l : ℕ) :
    (p : ℤ) ^ (0 + 1) ∣ x l - x 0 ↔ p ^ (0 + 1) ∣ l := by
  apply pow_dvd_iff hp 0 hx
  · intro h
    apply hc
    simp only [zero_add, pow_zero, pow_one] at h
    have h1 := seq_sub_dvd hx hq 1
    have h2 := dvd_sub h h1
    convert h2 using 1
    push_cast
    ring
  · have h1 := seq_sub_dvd hx hq p
    have h2 := dvd_add h1 (dvd_mul_right (p : ℤ) c)
    simp only [zero_add, pow_one]
    convert h2 using 1
    ring

/-- The algebra behind the lifting step. -/
theorem step_aux {p r : ℤ} (g : ℕ) (D w : ℕ → ℤ)
    (hD : ∀ n, D (n + 1) = D n * (1 + p * w n) + p * r * D n ^ 2)
    (h0 : p ^ (g + 1) ∣ D 0) (n : ℕ) :
    p ^ (g + 3) ∣ D n - D 0 * (1 + p * ∑ i ∈ Finset.range n, w i) ∧ p ^ (g + 1) ∣ D n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    obtain ⟨⟨e, he⟩, ⟨t, ht⟩⟩ := ih
    obtain ⟨t0, ht0⟩ := h0
    constructor
    · refine ⟨e * (1 + p * w n) + t0 * (∑ i ∈ Finset.range n, w i) * w n + p ^ g * r * t ^ 2,
        ?_⟩
      rw [hD, Finset.sum_range_succ]
      linear_combination (1 + p * w n) * he
        + (p ^ 2 * (∑ i ∈ Finset.range n, w i) * w n) * ht0
        + (p * r * (D n + p ^ (g + 1) * t)) * ht
    · rw [hD, ht]
      exact ⟨t * (1 + p * w n) + p * r * p ^ (g + 1) * t ^ 2, by ring⟩

/-- The lifting step: for `d = p r` and `a = 1 + p s`, if `p^(g+1)` divides
`x L - x 0` and `p ∣ L`, then `x (p L) - x 0 ≡ p (x L - x 0)` modulo `p^(g+3)`. -/
theorem lift_step {p : ℕ} {r s c : ℤ}
    (hx : ∀ n, x (n + 1) = quad (p * r) (1 + p * s) c (x n)) (g : ℕ) {L : ℕ} (hL : p ∣ L)
    (h0 : (p : ℤ) ^ (g + 1) ∣ x L - x 0) :
    (p : ℤ) ^ (g + 3) ∣ (x (p * L) - x 0) - p * (x L - x 0) := by
  have hD : ∀ n, x (L + (n + 1)) - x (n + 1) =
      (x (L + n) - x n) * (1 + p * (2 * r * x n + s)) + p * r * (x (L + n) - x n) ^ 2 := by
    intro n
    rw [show L + (n + 1) = (L + n) + 1 by omega, hx (L + n), hx n]
    unfold quad
    ring
  have hstep := step_aux (p := (p : ℤ)) (r := r) g (fun n => x (L + n) - x n)
    (fun n => 2 * r * x n + s) hD h0
  have htel : x (p * L) - x 0 = ∑ j ∈ Finset.range p, (x (L + j * L) - x (j * L)) := by
    have h := Finset.sum_range_sub (fun j => x (j * L)) p
    simp only [zero_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (j + 1) * L = L + j * L by ring]
  have hpd : (p : ℤ) ∣ quad (p * r) (1 + p * s) c 0 - 0 - c := ⟨0, by unfold quad; ring⟩
  have hq : ∀ y, (p : ℤ) ∣ quad (p * r) (1 + p * s) c y - y - c :=
    fun y => ⟨r * y ^ 2 + s * y, by unfold quad; ring⟩
  have hS0 : ∀ N : ℕ, (p : ℤ) ∣ ∑ i ∈ Finset.range N, (2 * r * x i + s) -
      (N * (2 * r * x 0 + s) + r * c * N * (N - 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have e : ∑ i ∈ Finset.range N, (2 * r * x i + s) + (2 * r * x N + s) -
          (((N + 1 : ℕ) : ℤ) * (2 * r * x 0 + s) +
            r * c * ((N + 1 : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) - 1)) =
          (∑ i ∈ Finset.range N, (2 * r * x i + s) -
            (N * (2 * r * x 0 + s) + r * c * N * (N - 1))) +
          2 * r * (x N - (x 0 + N * c)) := by
        push_cast
        ring
      rw [e]
      exact ih.add ((seq_sub_dvd hx hq N).mul_left _)
  have hS : ∀ j, (p : ℤ) ∣ ∑ i ∈ Finset.range (j * L), (2 * r * x i + s) := by
    intro j
    have hN : (p : ℤ) ∣ ((j * L : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.dvd.mul_left hL j)
    have hQ : (p : ℤ) ∣ ((j * L : ℕ) : ℤ) * (2 * r * x 0 + s) +
        r * c * ((j * L : ℕ) : ℤ) * (((j * L : ℕ) : ℤ) - 1) :=
      (hN.mul_right _).add ((hN.mul_left (r * c)).mul_right _)
    have h := (hS0 (j * L)).add hQ
    rwa [sub_add_cancel] at h
  have key : x (p * L) - x 0 - p * (x L - x 0) = ∑ j ∈ Finset.range p,
      (((x (L + j * L) - x (j * L)) -
          (x L - x 0) * (1 + p * ∑ i ∈ Finset.range (j * L), (2 * r * x i + s)))
        + p * (x L - x 0) * ∑ i ∈ Finset.range (j * L), (2 * r * x i + s)) := by
    have e : x (p * L) - x 0 - p * (x L - x 0) = ∑ j ∈ Finset.range p,
        (x (L + j * L) - x (j * L)) - ∑ j ∈ Finset.range p, (x L - x 0) := by
      rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [key]
  refine Finset.dvd_sum fun j _ => ?_
  have h1 := (hstep (j * L)).1
  simp only [Nat.add_zero] at h1
  refine h1.add ?_
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨u, hu⟩ := hS j
  rw [ht0, hu]
  exact ⟨t0 * u, by ring⟩

/-- Repeating the lifting step. -/
theorem lift_all {p : ℕ} (hp : p.Prime) {r s c : ℤ}
    (hx : ∀ n, x (n + 1) = quad (p * r) (1 + p * s) c (x n))
    (hN1 : ¬ (p : ℤ) ^ 2 ∣ x p - x 0) (hD1 : (p : ℤ) ∣ x p - x 0) (j : ℕ) :
    ¬ (p : ℤ) ^ (j + 2) ∣ x (p ^ (j + 1)) - x 0 ∧ (p : ℤ) ^ (j + 1) ∣ x (p ^ (j + 1)) - x 0 := by
  induction j with
  | zero => simpa using ⟨hN1, hD1⟩
  | succ j ih =>
    obtain ⟨ihN, ihD⟩ := ih
    show ¬ (p : ℤ) ^ (j + 3) ∣ x (p ^ (j + 2)) - x 0 ∧ (p : ℤ) ^ (j + 2) ∣ x (p ^ (j + 2)) - x 0
    have hL : p ∣ p ^ (j + 1) := dvd_pow_self p (by omega)
    have hs := lift_step hx j hL ihD
    rw [show p * p ^ (j + 1) = p ^ (j + 2) by ring] at hs
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hB : (p : ℤ) ^ (j + 2) ∣ p * (x (p ^ (j + 1)) - x 0) := by
      rw [show (p : ℤ) ^ (j + 2) = p * p ^ (j + 1) by ring]
      exact mul_dvd_mul_left _ ihD
    have h32 : (p : ℤ) ^ (j + 2) ∣ (p : ℤ) ^ (j + 3) := pow_dvd_pow _ (by omega)
    constructor
    · intro hA
      apply ihN
      have h := dvd_sub hA hs
      rw [sub_sub_cancel, show (p : ℤ) ^ (j + 3) = p * p ^ (j + 2) by ring] at h
      exact (mul_dvd_mul_iff_left hp0).1 h
    · have h := dvd_add (h32.trans hs) hB
      rwa [sub_add_cancel] at h

/-- The exact formula `x n - x 0 = n c + p Σ (r x_i² + s x_i)`. -/
theorem seq_sub_eq {p r s c : ℤ} (hx : ∀ n, x (n + 1) = quad (p * r) (1 + p * s) c (x n))
    (n : ℕ) : x n - x 0 = n * c + p * ∑ i ∈ Finset.range n, (r * x i ^ 2 + s * x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, hx n]
    unfold quad
    push_cast
    linear_combination ih

theorem two_mul_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem six_mul_sum_range_sq (n : ℕ) :
    6 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_quad_range (r s c z : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (r * (z + i * c) ^ 2 + s * (z + i * c)) =
      n * (r * z ^ 2 + s * z) + (2 * r * z * c + s * c) * ∑ i ∈ Finset.range n, (i : ℤ)
        + r * c ^ 2 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The base of the lifting: `p²` does not divide `x p - x 0` when the given residue is not
zero modulo `p`. -/
theorem not_sq_dvd {p : ℕ} (hp : p.Prime) {r s c : ℤ}
    (hx : ∀ n, x (n + 1) = quad (p * r) (1 + p * s) c (x n))
    (hcond : ¬ (p : ℤ) ∣ c + ∑ i ∈ Finset.range p, (r * (x 0 + i * c) ^ 2 + s * (x 0 + i * c))) :
    ¬ (p : ℤ) ^ 2 ∣ x p - x 0 := by
  intro h
  apply hcond
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [seq_sub_eq hx p, show (p : ℤ) * c + p * ∑ i ∈ Finset.range p, (r * x i ^ 2 + s * x i) =
    p * (c + ∑ i ∈ Finset.range p, (r * x i ^ 2 + s * x i)) by ring, pow_two] at h
  have h1 := (mul_dvd_mul_iff_left hp0).1 h
  have hq : ∀ y, (p : ℤ) ∣ quad (p * r) (1 + p * s) c y - y - c :=
    fun y => ⟨r * y ^ 2 + s * y, by unfold quad; ring⟩
  have h2 : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (r * x i ^ 2 + s * x i) -
      ∑ i ∈ Finset.range p, (r * (x 0 + i * c) ^ 2 + s * (x 0 + i * c)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨t, ht⟩ := seq_sub_dvd hx hq i
    refine ⟨t * (r * (x i + (x 0 + i * c)) + s), ?_⟩
    linear_combination (r * (x i + (x 0 + i * c)) + s) * ht
  have h3 := dvd_sub h1 h2
  convert h3 using 1
  ring

theorem dvd_of_dvd_mul_lt {p : ℕ} (hp : p.Prime) {k t : ℤ} (hk : 0 < k) (hkp : k < p)
    (h : (p : ℤ) ∣ k * t) : (p : ℤ) ∣ t := by
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h1
  · exact absurd (Int.le_of_dvd hk h1) (not_le.2 hkp)
  · exact h1

/-- The residue of `not_sq_dvd` is nonzero under the conditions of exercise 8. -/
theorem base_cond {p : ℕ} (hp : p.Prime) {r s c z : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (h2 : p = 2 → (p : ℤ) ∣ r - s) (h3 : p = 3 → ¬ (p : ℤ) ∣ r - c) :
    ¬ (p : ℤ) ∣ c + ∑ i ∈ Finset.range p, (r * (z + i * c) ^ 2 + s * (z + i * c)) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2' := h2 rfl
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hc h2' ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ⊢
    push_cast at hc h2' ⊢
    revert hc h2'
    generalize (c : ZMod 2) = C
    generalize (r : ZMod 2) = R
    generalize (s : ZMod 2) = S
    generalize (z : ZMod 2) = Z
    revert C R S Z
    decide +kernel
  by_cases hp3 : p = 3
  · subst hp3
    have h3' := h3 rfl
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hc h3' ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ⊢
    push_cast at hc h3' ⊢
    revert hc h3'
    generalize (c : ZMod 3) = C
    generalize (r : ZMod 3) = R
    generalize (s : ZMod 3) = S
    generalize (z : ZMod 3) = Z
    revert C R S Z
    decide +kernel
  have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hT1 : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (i : ℤ) := by
    refine dvd_of_dvd_mul_lt hp (k := 2) (by norm_num) (by omega) ?_
    rw [two_mul_sum_range]
    exact dvd_mul_right _ _
  have hT2 : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (i : ℤ) ^ 2 := by
    refine dvd_of_dvd_mul_lt hp (k := 3) (by norm_num) (by omega) ?_
    refine dvd_of_dvd_mul_lt hp (k := 2) (by norm_num) (by omega) ?_
    rw [← mul_assoc, show (2 : ℤ) * 3 = 6 by norm_num, six_mul_sum_range_sq]
    exact (dvd_mul_right _ _).mul_right _
  intro h
  apply hc
  rw [sum_quad_range] at h
  have h4 : (p : ℤ) ∣ p * (r * z ^ 2 + s * z) + (2 * r * z * c + s * c) *
      ∑ i ∈ Finset.range p, (i : ℤ) + r * c ^ 2 * ∑ i ∈ Finset.range p, (i : ℤ) ^ 2 :=
    ((dvd_mul_right _ _).add (hT1.mul_left _)).add (hT2.mul_left _)
  have h5 := dvd_sub h h4
  rwa [add_sub_cancel_right] at h5

/-- Under the conditions of exercise 8, for every prime power `p^k` dividing `m`, the
integer orbit returns modulo `p^k` exactly at the multiples of `p^k`. -/
theorem quad_pow_dvd_iff {m d a c : ℕ} (h : QuadConditions m d a c) (z : ℤ) {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hpk : p ^ k ∣ m) (l : ℕ) :
    (p : ℤ) ^ k ∣ (quad d a c)^[l] z - z ↔ p ^ k ∣ l := by
  obtain ⟨hcop, hodd, h4, h2, h9⟩ := h
  have hpm : p ∣ m := (dvd_pow_self p (by omega)).trans hpk
  have hc : ¬ (p : ℤ) ∣ c := by
    rw [Int.natCast_dvd_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_right hpm hcop).symm
  have hx : ∀ n, (fun n => (quad d a c)^[n] z) (n + 1) =
      quad d a c ((fun n => (quad d a c)^[n] z) n) := fun n => iterate_succ_apply' _ _ _
  show (p : ℤ) ^ k ∣ (fun n => (quad d a c)^[n] z) l - (fun n => (quad d a c)^[n] z) 0 ↔ _
  generalize (fun n => (quad d a c)^[n] z) = x at hx
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · obtain rfl : k = 1 := by omega
    refine dvd_iff_of_one hp hx (fun y => ?_) hc l
    by_cases hp2 : p = 2
    · subst hp2
      have had := Nat.modEq_iff_dvd.1 (h2 hpm)
      push_cast at had
      have he : (2 : ℤ) ∣ y * (y - 1) := even_iff_two_dvd.1 (Int.even_mul_pred_self y)
      have e : quad d a c y - y - c = d * (y * (y - 1)) + (a - (d + 1)) * y + 2 * d * y := by
        unfold quad
        ring
      rw [e, Nat.cast_ofNat]
      exact ((he.mul_left _).add (had.mul_right _)).add ((dvd_mul_right 2 (d : ℤ)).mul_right _)
    · obtain ⟨hd, ha⟩ := hodd p hp hp2 hpm
      have hd' : (p : ℤ) ∣ d := Int.natCast_dvd_natCast.2 hd
      have ha' : (p : ℤ) ∣ (a : ℤ) - 1 := by
        have := Nat.modEq_iff_dvd.1 ha.symm
        simpa using this
      have e : quad d a c y - y - c = d * y ^ 2 + (a - 1) * y := by
        unfold quad
        ring
      rw [e]
      exact (hd'.mul_right _).add (ha'.mul_right _)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    obtain ⟨r, s, hr, hs, hr2, hr3⟩ : ∃ r s : ℤ, (d : ℤ) = p * r ∧ (a : ℤ) = 1 + p * s ∧
        (p = 2 → (p : ℤ) ∣ r - s) ∧ (p = 3 → ¬ (p : ℤ) ∣ r - c) := by
      by_cases hp2 : p = 2
      · subst hp2
        have h4m : 4 ∣ m := by
          have := (pow_dvd_pow 2 (by omega : 2 ≤ j + 2)).trans hpk
          simpa using this
        obtain ⟨⟨r, rfl⟩, had⟩ := h4 h4m
        obtain ⟨u, hu⟩ := Nat.modEq_iff_dvd.1 had
        push_cast at hu
        refine ⟨r, r + 2 * u, by push_cast; ring, by push_cast; linarith,
          fun _ => ⟨-u, by push_cast; ring⟩, fun h => absurd h (by norm_num)⟩
      · obtain ⟨hd, ha⟩ := hodd p hp hp2 hpm
        obtain ⟨r, rfl⟩ := hd
        obtain ⟨s, hs⟩ := Nat.modEq_iff_dvd.1 ha.symm
        push_cast at hs
        refine ⟨r, s, by push_cast; ring, by linarith, fun h => absurd h hp2, fun h3 => ?_⟩
        subst h3
        intro hdiv
        have h9m : 9 ∣ m := by
          have := (pow_dvd_pow 3 (by omega : 2 ≤ j + 2)).trans hpk
          simpa using this
        apply h9 h9m
        rw [Nat.modEq_iff_dvd]
        obtain ⟨t, ht⟩ := hdiv
        refine ⟨-t, ?_⟩
        push_cast at ht ⊢
        linarith
    have hx' : ∀ n, x (n + 1) = quad (p * r) (1 + p * s) c (x n) := fun n => by
      rw [hx n, hr, hs]
    have hq : ∀ y, (p : ℤ) ∣ quad (p * r) (1 + p * s) c y - y - c :=
      fun y => ⟨r * y ^ 2 + s * y, by unfold quad; ring⟩
    have hd1 : (p : ℤ) ∣ x p - x 0 := by
      have h1 := dvd_add (seq_sub_dvd hx' hq p) (dvd_mul_right (p : ℤ) c)
      convert h1 using 1
      ring
    have hn1 : ¬ (p : ℤ) ^ 2 ∣ x p - x 0 := not_sq_dvd hp hx' (base_cond hp hc hr2 hr3)
    exact pow_dvd_iff hp (j + 1) hx' (lift_all hp hx' hn1 hd1 j).1
      (lift_all hp hx' hn1 hd1 (j + 1)).2 l

/-- Under the conditions of exercise 8, the integer orbit returns modulo `m` exactly at the
multiples of `m`. -/
theorem quad_dvd_iff {m d a c : ℕ} (h : QuadConditions m d a c) (z : ℤ) (l : ℕ) :
    (m : ℤ) ∣ (quad d a c)^[l] z - z ↔ m ∣ l := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  refine forall_congr' fun p => forall_congr' fun k =>
    imp_congr_right fun hp => imp_congr_right fun hpk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← Int.natCast_dvd, Nat.cast_pow]
    exact quad_pow_dvd_iff h z hp hk hpk l

theorem isPeriodicPt_qstep_iff {m d a c x₀ : ℕ} (hx : x₀ < m) (l : ℕ) :
    IsPeriodicPt (qstep m d a c) l x₀ ↔ (m : ℤ) ∣ (quad d a c)^[l] (x₀ : ℤ) - x₀ := by
  have hm : 0 < m := by omega
  have hlt : qcg m d a c x₀ l < m := iterate_lt (qstep_lt hm d a c) hx l
  have h1 := qcg_modEq m d a c x₀ l
  rw [dvd_sub_comm, ← Int.modEq_iff_dvd]
  constructor
  · intro h
    have h' : qcg m d a c x₀ l = x₀ := h
    rw [h'] at h1
    exact h1.symm
  · intro h
    have h2 := Int.natCast_modEq_iff.1 (h1.trans h)
    show qcg m d a c x₀ l = x₀
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hx] at h2

/-- Sufficiency in exercise 8: the conditions give the minimal period `m`. -/
theorem minimalPeriod_qstep {m d a c x₀ : ℕ} (hx : x₀ < m) (h : QuadConditions m d a c) :
    minimalPeriod (qstep m d a c) x₀ = m := by
  have key : ∀ l, IsPeriodicPt (qstep m d a c) l x₀ ↔ m ∣ l := fun l => by
    rw [isPeriodicPt_qstep_iff hx, quad_dvd_iff h]
  have hper := (key m).2 dvd_rfl
  exact Nat.dvd_antisymm hper.minimalPeriod_dvd
    ((key (minimalPeriod (qstep m d a c) x₀)).1 (isPeriodicPt_minimalPeriod (qstep m d a c) x₀))

/-- Sufficiency in exercise 8, stated for the period length of the sequence. -/
theorem qcg_period_of_conditions {m d a c x₀ : ℕ} (hx : x₀ < m) (h : QuadConditions m d a c) :
    period (qcg m d a c x₀) = m := by
  have hm : 0 < m := by omega
  have hmin := minimalPeriod_qstep hx h
  have hper : IsPeriodicPt (qstep m d a c) m x₀ := by
    have := isPeriodicPt_minimalPeriod (qstep m d a c) x₀
    rwa [hmin] at this
  show period (fun n => (qstep m d a c)^[n] x₀) = m
  rw [period_iterate₀ (mk_mem_periodicPts hm hper), hmin]

/-! ### Necessity -/

theorem qstep_mod_coef (r d a c : ℕ) : qstep r d a c = qstep r (d % r) (a % r) (c % r) := by
  funext y
  simp only [qstep]
  exact ((((Nat.mod_modEq d r).symm.mul_right _).add ((Nat.mod_modEq a r).symm.mul_right _)).add
    (Nat.mod_modEq c r).symm)

theorem qstep_mod {m r : ℕ} (hr : r ∣ m) (d a c y : ℕ) :
    qstep m d a c y % r = qstep r d a c (y % r) := by
  simp only [qstep]
  rw [Nat.mod_mod_of_dvd _ hr]
  exact ((((Nat.mod_modEq y r).symm.pow 2).mul_left d).add
    ((Nat.mod_modEq y r).symm.mul_left a)).add_right c

theorem qstep_iterate_mod {m r : ℕ} (hr : r ∣ m) (d a c : ℕ) (n y : ℕ) :
    (qstep m d a c)^[n] y % r = (qstep r d a c)^[n] (y % r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', qstep_mod hr, ih]

/-- The hint of exercise 8: a full cycle modulo `m` gives a full cycle modulo each divisor. -/
theorem fullCycle_of_dvd {m r d a c : ℕ} (hm : 0 < m) (hr : 0 < r) (hrm : r ∣ m)
    (h : FullCycle (qstep m d a c) m) : FullCycle (qstep r d a c) r := by
  have hmin := (fullCycle_iff hm).1 h
  rw [fullCycle_iff hr]
  have hper : IsPeriodicPt (qstep r d a c) m 0 := by
    show (qstep r d a c)^[m] 0 = 0
    have e := qstep_iterate_mod hrm d a c m 0
    rw [Nat.zero_mod] at e
    rw [← e, h.1, Nat.zero_mod]
  apply minimalPeriod_eq_of_cover (qstep_lt hr d a c) hr (mk_mem_periodicPts hm hper)
  intro z hz
  obtain ⟨i, hi⟩ := exists_iterate_eq (qstep_lt hm d a c) hm hmin
    (lt_of_lt_of_le hz (Nat.le_of_dvd hm hrm))
  refine ⟨i, ?_⟩
  have e := qstep_iterate_mod hrm d a c i 0
  rw [Nat.zero_mod] at e
  rw [← e, hi, Nat.mod_eq_of_lt hz]

theorem eq_of_cast_eq {p a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- Necessity for an odd prime modulus, by an argument in the field `ZMod p`. -/
theorem odd_prime_conditions {p d a c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : FullCycle (qstep p d a c) p) : p ∣ d ∧ a ≡ 1 [MOD p] ∧ ¬ p ∣ c := by
  have := Fact.mk hp
  have hp0 : 0 < p := hp.pos
  have hmin := (fullCycle_iff hp0).1 h
  have hall : ∀ y < p, minimalPeriod (qstep p d a c) y = p := by
    intro y hy
    obtain ⟨i, rfl⟩ := exists_iterate_eq (qstep_lt hp0 d a c) hp0 hmin hy
    rw [minimalPeriod_apply_iterate (mk_mem_periodicPts hp0 h.1), hmin]
  have hiter : ∀ y < p, (qstep p d a c)^[p] y = y := by
    intro y hy
    have e := iterate_minimalPeriod (f := qstep p d a c) (x := y)
    rwa [hall y hy] at e
  let G : ZMod p → ZMod p := fun y => d * y ^ 2 + a * y + c
  have hsemi : ∀ y, ((qstep p d a c y : ℕ) : ZMod p) = G y := by
    intro y
    simp [qstep, G, ZMod.natCast_mod]
  have hnofix : ∀ y, G y ≠ y := by
    intro y hy
    have hv := ZMod.val_lt y
    have h1 : qstep p d a c y.val = y.val := by
      refine eq_of_cast_eq (a := qstep p d a c y.val) (b := y.val) (Nat.mod_lt _ hp0) hv ?_
      rw [hsemi, ZMod.natCast_zmod_val, hy]
    have e := hall _ hv
    rw [minimalPeriod_eq_one_iff_isFixedPt.2 h1] at e
    have := hp.two_le
    omega
  have hGinj : Injective G := by
    intro u v huv
    have hu := ZMod.val_lt u
    have hv := ZMod.val_lt v
    have h1 : qstep p d a c u.val = qstep p d a c v.val := by
      refine eq_of_cast_eq (a := qstep p d a c u.val) (b := qstep p d a c v.val)
        (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) ?_
      rw [hsemi, hsemi, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, huv]
    have hsucc : ∀ y, (qstep p d a c)^[p] y = (qstep p d a c)^[p - 1] (qstep p d a c y) := by
      intro y
      rw [← iterate_succ_apply]
      congr 1
      omega
    have h2 : u.val = v.val := by
      rw [← hiter _ hu, ← hiter _ hv, hsucc, hsucc, h1]
    exact ZMod.val_injective p h2
  have hD : (d : ZMod p) = 0 := by
    by_contra hD
    have hu : (d : ZMod p) * (-(a : ZMod p) * (d : ZMod p)⁻¹) = -a := by
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hD, mul_one]
    have h1 : G (-(a : ZMod p) * (d : ZMod p)⁻¹) = G 0 := by
      simp only [G]
      linear_combination (-(a : ZMod p) * (d : ZMod p)⁻¹) * hu
    have h2 := hGinj h1
    rw [mul_eq_zero, neg_eq_zero, inv_eq_zero] at h2
    have hA : (a : ZMod p) = 0 := h2.resolve_right hD
    have h3 : G (-1) = G 1 := by
      simp only [G, hA]
      ring
    have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
    exact ZMod.neg_one_ne_one (hGinj h3)
  have hA1 : (a : ZMod p) = 1 := by
    by_contra hA
    have h1A : (1 - (a : ZMod p)) ≠ 0 := sub_ne_zero.2 (Ne.symm hA)
    apply hnofix ((c : ZMod p) * (1 - (a : ZMod p))⁻¹)
    simp only [G, hD]
    have e : (1 - (a : ZMod p)) * (1 - (a : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ h1A
    linear_combination (-(c : ZMod p)) * e
  have hC : (c : ZMod p) ≠ 0 := by
    intro hC
    apply hnofix 0
    simp [G, hC]
  refine ⟨(ZMod.natCast_eq_zero_iff d p).1 hD, ?_,
    fun hc => hC ((ZMod.natCast_eq_zero_iff c p).2 hc)⟩
  have e : ((a : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [Nat.cast_one]; exact hA1
  exact (ZMod.natCast_eq_natCast_iff' a 1 p).1 e

theorem check_two : ∀ d < 2, ∀ a < 2, ∀ c < 2,
    FullCycle (qstep 2 d a c) 2 → c = 1 ∧ (d + 1) % 2 = a := by
  decide +kernel

theorem check_four : ∀ d < 4, ∀ a < 4, ∀ c < 4,
    FullCycle (qstep 4 d a c) 4 → d % 2 = 0 ∧ (d + 1) % 4 = a := by
  decide +kernel

theorem check_nine : ∀ d < 9, ∀ a < 9, ∀ c < 9,
    FullCycle (qstep 9 d a c) 9 → d ≠ 3 * c % 9 := by
  decide +kernel

theorem two_conditions {d a c : ℕ} (h : FullCycle (qstep 2 d a c) 2) :
    ¬ 2 ∣ c ∧ d + 1 ≡ a [MOD 2] := by
  rw [qstep_mod_coef] at h
  have := check_two (d % 2) (Nat.mod_lt _ (by norm_num)) (a % 2) (Nat.mod_lt _ (by norm_num))
    (c % 2) (Nat.mod_lt _ (by norm_num)) h
  unfold Nat.ModEq
  omega

theorem four_conditions {d a c : ℕ} (h : FullCycle (qstep 4 d a c) 4) :
    2 ∣ d ∧ d + 1 ≡ a [MOD 4] := by
  rw [qstep_mod_coef] at h
  have := check_four (d % 4) (Nat.mod_lt _ (by norm_num)) (a % 4) (Nat.mod_lt _ (by norm_num))
    (c % 4) (Nat.mod_lt _ (by norm_num)) h
  unfold Nat.ModEq
  omega

theorem nine_condition {d a c : ℕ} (h : FullCycle (qstep 9 d a c) 9) :
    ¬ d ≡ 3 * c [MOD 9] := by
  rw [qstep_mod_coef] at h
  have := check_nine (d % 9) (Nat.mod_lt _ (by norm_num)) (a % 9) (Nat.mod_lt _ (by norm_num))
    (c % 9) (Nat.mod_lt _ (by norm_num)) h
  unfold Nat.ModEq
  omega

/-- Necessity in exercise 8. -/
theorem conditions_of_period {m d a c x₀ : ℕ} (hx : x₀ < m) (h : period (qcg m d a c x₀) = m) :
    QuadConditions m d a c := by
  have hm : 0 < m := by omega
  have hfc : FullCycle (qstep m d a c) m := (period_eq_iff_fullCycle (qstep_lt hm d a c) hx).1 h
  have hr : ∀ r, 0 < r → r ∣ m → FullCycle (qstep r d a c) r :=
    fun r hr hrm => fullCycle_of_dvd hm hr hrm hfc
  have hodd : ∀ p, p.Prime → p ≠ 2 → p ∣ m → p ∣ d ∧ a ≡ 1 [MOD p] ∧ ¬ p ∣ c :=
    fun p hp hp2 hpm => odd_prime_conditions hp hp2 (hr p hp.pos hpm)
  refine ⟨?_, fun p hp hp2 hpm => ⟨(hodd p hp hp2 hpm).1, (hodd p hp hp2 hpm).2.1⟩,
    fun h4 => four_conditions (hr 4 (by norm_num) h4),
    fun h2 => (two_conditions (hr 2 (by norm_num) h2)).2,
    fun h9 => nine_condition (hr 9 (by norm_num) h9)⟩
  apply Nat.coprime_of_dvd
  intro p hp hpc hpm
  by_cases hp2 : p = 2
  · subst hp2
    exact (two_conditions (hr 2 (by norm_num) hpm)).1 hpc
  · exact (hodd p hp hp2 hpm).2.2 hpc

/-- Exercise 3.2.2-8: the quadratic congruential sequence has period length `m` exactly when
the conditions `QuadConditions` hold. -/
theorem qcg_period_iff {m d a c x₀ : ℕ} (hx : x₀ < m) :
    period (qcg m d a c x₀) = m ↔ QuadConditions m d a c :=
  ⟨conditions_of_period hx, qcg_period_of_conditions hx⟩

/-- A machine check for `m = 8`: the full cycles of `X ↦ (d X² + a X + c) mod 8` are exactly
those with `c` odd, `d` even and `d + 1 ≡ a` modulo 4. -/
theorem fullCycle_eight : ∀ d < 8, ∀ a < 8, ∀ c < 8,
    (FullCycle (qstep 8 d a c) 8 ↔ (c % 2 = 1 ∧ d % 2 = 0 ∧ (d + 1) % 4 = a % 4)) := by
  decide +kernel

end Quadratic

/-! ## Coveyou's generator -/

section Coveyou

/-- Coveyou's sequence (4): `X ↦ X (X + 1) mod 2^e`. -/
def coveyou (e x₀ n : ℕ) : ℕ := (fun x => x * (x + 1) % 2 ^ e)^[n] x₀

theorem mod_four_mul (w M : ℕ) (hM : 0 < M) : (4 * w + 2) % (4 * M) = 4 * (w % M) + 2 := by
  have h1 := Nat.div_add_mod w M
  have h2 := Nat.mod_lt w hM
  have e : 4 * w + 2 = (4 * (w % M) + 2) + (4 * M) * (w / M) := by
    calc 4 * w + 2 = 4 * (M * (w / M) + w % M) + 2 := by rw [h1]
    _ = _ := by ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Writing `X = 4 Y + 2` turns Coveyou's sequence into a quadratic congruential sequence
modulo `2^e`. -/
theorem coveyou_eq (e : ℕ) {x₀ : ℕ} (h : x₀ % 4 = 2) (n : ℕ) :
    coveyou (e + 2) x₀ n = 4 * qcg (2 ^ e) 4 5 1 (x₀ / 4) n + 2 := by
  induction n with
  | zero =>
    simp only [coveyou, qcg, iterate_zero, id_eq]
    omega
  | succ n ih =>
    simp only [coveyou, qcg] at ih ⊢
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    generalize (qstep (2 ^ e) 4 5 1)^[n] (x₀ / 4) = Y
    simp only [qstep]
    rw [show (4 * Y + 2) * (4 * Y + 2 + 1) = 4 * (4 * Y ^ 2 + 5 * Y + 1) + 2 by ring, pow_add,
      show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm (2 ^ e) 4, mod_four_mul _ _ (by positivity)]

theorem coveyou_conditions (f : ℕ) : QuadConditions (2 ^ f) 4 5 1 := by
  refine ⟨Nat.coprime_one_left _, fun p hp hp2 hpm => absurd ((Nat.prime_dvd_prime_iff_eq hp
    Nat.prime_two).1 (hp.dvd_of_dvd_pow hpm)) hp2, fun _ => ⟨by norm_num, by decide⟩,
    fun _ => by decide, fun h9 => absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3)
      ((by norm_num : 3 ∣ 9).trans h9)) (by norm_num)⟩

/-- Exercise 3.2.2-9: Coveyou's sequence has period length `2^(e-2)`. -/
theorem coveyou_period {e x₀ : ℕ} (he : 2 ≤ e) (hx : x₀ < 2 ^ e) (h : x₀ % 4 = 2) :
    period (coveyou e x₀) = 2 ^ (e - 2) := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hfun : coveyou (f + 2) x₀ = fun n => 4 * qcg (2 ^ f) 4 5 1 (x₀ / 4) n + 2 :=
    funext (coveyou_eq f h)
  have hinj : Injective (fun y : ℕ => 4 * y + 2) := by
    intro u v huv
    simp only at huv
    omega
  rw [hfun]
  refine (period_comp hinj (qcg (2 ^ f) 4 5 1 (x₀ / 4))).trans ?_
  apply qcg_period_of_conditions _ (coveyou_conditions f)
  rw [pow_add] at hx
  norm_num at hx
  omega

end Coveyou

/-! ## Checking a minimal period -/

/-- A minimal period is pinned down by one return and the absence of returns at the proper
divisors. -/
theorem minimalPeriod_eq_of_check {α : Type*} {f : α → α} {x : α} {n : ℕ} (hn : 0 < n)
    (h : f^[n] x = x) (h' : ∀ i < n, 0 < i → i ∣ n → f^[i] x ≠ x) :
    minimalPeriod f x = n := by
  have h0 : IsPeriodicPt f n x := h
  have hpos := h0.minimalPeriod_pos hn
  have hd := h0.minimalPeriod_dvd
  by_contra hne
  exact h' _ (lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne) hpos hd (isPeriodicPt_minimalPeriod f x)

/-- A Boolean form of the hypotheses of `minimalPeriod_eq_of_check`, cheap to decide. -/
def periodCheck {α : Type*} [DecidableEq α] (f : α → α) (n : ℕ) (x : α) : Bool :=
  decide (f^[n] x = x) &&
    (List.range n).all (fun i => decide (i = 0) || decide (¬ i ∣ n) || decide (f^[i] x ≠ x))

theorem periodCheck_spec {α : Type*} [DecidableEq α] {f : α → α} {n : ℕ} {x : α}
    (h : periodCheck f n x = true) :
    f^[n] x = x ∧ ∀ i < n, 0 < i → i ∣ n → f^[i] x ≠ x := by
  simp only [periodCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  refine ⟨h.1, fun i hi hi0 hd => ?_⟩
  rcases h.2 i hi with (h1 | h1) | h1
  · omega
  · exact absurd hd h1
  · exact h1

theorem minimalPeriod_of_periodCheck {α : Type*} [DecidableEq α] {f : α → α} {n : ℕ} {x : α}
    (hn : 0 < n) (h : periodCheck f n x = true) : minimalPeriod f x = n :=
  minimalPeriod_eq_of_check hn (periodCheck_spec h).1 (periodCheck_spec h).2

/-! ## Linear recurrences and polynomials -/

section Linear

open Polynomial

variable {R : Type*} [CommRing R]

/-- The shift operator on sequences, `x ↦ (n ↦ x (n + 1))`. -/
def shift : Module.End R (ℕ → R) := LinearMap.funLeft R R (fun n => n + 1)

theorem shift_pow_apply (j : ℕ) (x : ℕ → R) (n : ℕ) : (shift ^ j) x n = x (n + j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_apply_eq_comp, ih]; rfl

/-- Evaluating a polynomial at the shift gives the corresponding linear combination of terms. -/
theorem aeval_shift_apply (P : R[X]) (x : ℕ → R) (n : ℕ) :
    aeval (shift (R := R)) P x n =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x (n + i) := by
  rw [aeval_eq_sum_range]
  simp [LinearMap.sum_apply, Finset.sum_apply, shift_pow_apply]

/-- If a sequence is killed by the polynomial `P` of the shift and `P` divides `X^l - 1`, then
the sequence is periodic with period `l`. -/
theorem periodic_of_dvd {P : R[X]} {x : ℕ → R} (hx : aeval (shift (R := R)) P x = 0) {l : ℕ}
    (hl : P ∣ X ^ l - 1) (n : ℕ) : x (n + l) = x n := by
  obtain ⟨Q, hQ⟩ := hl
  have h : aeval (shift (R := R)) ((X : R[X]) ^ l - 1) x = 0 := by
    rw [hQ, mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]
  have h1 := congrFun h n
  rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, one_apply_eq_self,
    Pi.sub_apply, shift_pow_apply, Pi.zero_apply, sub_eq_zero] at h1
  exact h1

/-- A lagged Fibonacci sequence `x (n + k) = x (n + j) + x n` is periodic with period `l`
whenever `X^k - X^j - 1` divides `X^l - 1`. Over `ZMod 2` with a primitive trinomial this
gives the period `2^k - 1`. -/
theorem lagged_periodic {k j : ℕ} {x : ℕ → R} (hx : ∀ n, x (n + k) = x (n + j) + x n) {l : ℕ}
    (hl : (X ^ k - X ^ j - 1 : R[X]) ∣ X ^ l - 1) (n : ℕ) : x (n + l) = x n := by
  refine periodic_of_dvd ?_ hl n
  funext t
  rw [map_sub, map_sub, map_pow, map_pow, aeval_X, map_one, LinearMap.sub_apply,
    LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, Pi.sub_apply, shift_pow_apply,
    shift_pow_apply, hx, Pi.zero_apply]
  ring

end Linear

/-! ## Lagged Fibonacci generators: small cases -/

section Lagged

/-- One step of `X_n = (X_{n-l} + X_{n-k}) mod m` acting on the window
`[X_{n-k}, ..., X_{n-1}]`, whose entry at index `k - l` is `X_{n-l}` (the lags satisfy
`l ≤ k`, so `k - l` does not truncate). -/
def lagStep (m l k : ℕ) (s : List ℕ) : List ℕ := s.tail ++ [(s.getD (k - l) 0 + s.getD 0 0) % m]

/-- Lags `(2, 5)` modulo 2: the window `00001` returns after `2^5 - 1 = 31` steps. -/
theorem lag_2_5_mod_two : minimalPeriod (lagStep 2 2 5) [0, 0, 0, 0, 1] = 31 :=
  minimalPeriod_eq_of_check (by norm_num) (by decide +kernel) (by decide +kernel)

/-- Lags `(3, 7)` modulo 2: the period length is `2^7 - 1 = 127`. -/
theorem lag_3_7_mod_two : minimalPeriod (lagStep 2 3 7) [0, 0, 0, 0, 0, 0, 1] = 127 :=
  minimalPeriod_eq_of_check (by norm_num) (by decide +kernel) (by decide +kernel)

/-- Lags `(2, 5)` modulo 8: the period length is `2^(3-1) (2^5 - 1) = 124`. -/
theorem lag_2_5_mod_eight : minimalPeriod (lagStep 8 2 5) [0, 0, 0, 0, 1] = 124 :=
  minimalPeriod_eq_of_check (by norm_num) (by decide +kernel) (by decide +kernel)

end Lagged

/-! ## The Fibonacci generator -/

section Fibonacci

/-- One step of `X_{n+1} = (X_n + X_{n-1}) mod m` on the pair `(X_{n-1}, X_n)`. -/
def fibStep (m : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.2, (s.1 + s.2) % m)

variable {m : ℕ} {X : ℕ → ℕ}

theorem fib_eq_iterate (hX : ∀ n, X (n + 2) = (X (n + 1) + X n) % m) (n : ℕ) :
    (fibStep m)^[n] (X 0, X 1) = (X n, X (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    show (X (n + 1), (X n + X (n + 1)) % m) = (X (n + 1), X (n + 2))
    rw [hX, Nat.add_comm (X n)]

theorem period_fib (hX : ∀ n, X (n + 2) = (X (n + 1) + X n) % m) :
    period X = period (fun n => (fibStep m)^[n] (X 0, X 1)) := by
  have hf : (fun n => (fibStep m)^[n] (X 0, X 1)) = fun n => (X n, X (n + 1)) :=
    funext (fib_eq_iterate hX)
  have e : ∀ l, EvPer X l ↔ EvPer (fun n => (X n, X (n + 1))) l := fun l => by
    constructor
    · rintro ⟨μ, h⟩
      refine ⟨μ, fun n hn => ?_⟩
      have h1 := h (n + 1) (by omega)
      rw [Nat.add_right_comm] at h1
      simp only [Prod.mk.injEq]
      exact ⟨h n hn, h1⟩
    · rintro ⟨μ, h⟩
      exact ⟨μ, fun n hn => congrArg Prod.fst (h n hn)⟩
  rw [hf]
  unfold period
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq, e]

/-- Exercise 3.2.2-2: the Fibonacci generator never gives `X_{n-1} < X_{n+1} < X_n`. -/
theorem fib_no_middle (hlt : ∀ n, X n < m) (hX : ∀ n, X (n + 2) = (X (n + 1) + X n) % m)
    (n : ℕ) : ¬ (X n < X (n + 2) ∧ X (n + 2) < X (n + 1)) := by
  rintro ⟨h1, h2⟩
  have a := hlt n
  have b := hlt (n + 1)
  rw [hX] at h1 h2
  by_cases hs : X (n + 1) + X n < m
  · rw [Nat.mod_eq_of_lt hs] at h2
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega

theorem fib_period_of_check {L : ℕ} (hX : ∀ n, X (n + 2) = (X (n + 1) + X n) % m)
    (hL : 0 < L) (h : (fibStep m)^[L] (X 0, X 1) = (X 0, X 1))
    (h' : ∀ i < L, 0 < i → i ∣ L → (fibStep m)^[i] (X 0, X 1) ≠ (X 0, X 1)) :
    period X = L := by
  rw [period_fib hX, period_iterate₀ (mk_mem_periodicPts hL h)]
  exact minimalPeriod_eq_of_check hL h h'

/-- The finite check behind exercise 3.2.2-10 for one modulus `2^e`. -/
def FibCheck (e : ℕ) : Prop :=
  ∀ x < 2 ^ e, ∀ y < 2 ^ e, x % 2 = 1 ∨ y % 2 = 1 →
    periodCheck (fibStep (2 ^ e)) (3 * 2 ^ (e - 1)) (x, y) = true

instance (e : ℕ) : Decidable (FibCheck e) := by unfold FibCheck; infer_instance

theorem fibCheck_small : FibCheck 1 ∧ FibCheck 2 ∧ FibCheck 3 ∧ FibCheck 4 := by
  decide +kernel

/-- Exercise 3.2.2-10 for `1 ≤ e ≤ 4`: the Fibonacci generator modulo `2^e`, started with
`X_0` and `X_1` not both even, has period length `3 * 2^(e-1)`. -/
theorem fib_period_small {e : ℕ} (he1 : 1 ≤ e) (he4 : e ≤ 4) (hlt : ∀ n, X n < 2 ^ e)
    (hX : ∀ n, X (n + 2) = (X (n + 1) + X n) % 2 ^ e) (hodd : ¬ (Even (X 0) ∧ Even (X 1))) :
    period X = 3 * 2 ^ (e - 1) := by
  have hc : FibCheck e := by
    obtain ⟨h1, h2, h3, h4⟩ := fibCheck_small
    interval_cases e <;> assumption
  have hpar : X 0 % 2 = 1 ∨ X 1 % 2 = 1 := by
    rw [Nat.even_iff, Nat.even_iff] at hodd
    omega
  obtain ⟨h, h'⟩ := periodCheck_spec (hc (X 0) (hlt 0) (X 1) (hlt 1) hpar)
  exact fib_period_of_check hX (by positivity) h h'

end Fibonacci

/-! ## Combining two generators -/

section Combine

variable {α : Type*} {G : Type*} [AddCommGroup G]

theorem EvPer.of_dvd {X : ℕ → α} {a b : ℕ} (ha : EvPer X a) (h : a ∣ b) : EvPer X b := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_comm]
  exact ha.mul k

theorem EvPer.congr {X Y : ℕ → α} {l μ : ℕ} (h : ∀ n, μ ≤ n → X n = Y n) (hY : EvPer Y l) :
    EvPer X l := by
  obtain ⟨ν, hν⟩ := hY
  exact ⟨μ + ν, fun n hn => by rw [h n (by omega), h (n + l) (by omega), hν n (by omega)]⟩

theorem EvPer.map {β : Type*} {X : ℕ → α} {l : ℕ} (f : α → β) (h : EvPer X l) :
    EvPer (fun n => f (X n)) l := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, fun n hn => congrArg f (hμ n hn)⟩

theorem EvPer.add_seq {X Y : ℕ → G} {l : ℕ} (hX : EvPer X l) (hY : EvPer Y l) :
    EvPer (fun n => X n + Y n) l := by
  obtain ⟨μ, hμ⟩ := hX
  obtain ⟨ν, hν⟩ := hY
  exact ⟨μ + ν, fun n hn => by simp only [hμ n (by omega), hν n (by omega)]⟩

theorem EvPer.diff {X : ℕ → G} {a : ℕ} (L : ℕ) (h : EvPer X a) :
    EvPer (fun n => X (n + L) - X n) a := by
  obtain ⟨μ, hμ⟩ := h
  refine ⟨μ, fun n hn => ?_⟩
  simp only
  rw [Nat.add_right_comm, hμ (n + L) (by omega), hμ n hn]

theorem shift_mul {X : ℕ → G} {L ν : ℕ} {c : G} (h : ∀ n, ν ≤ n → X (n + L) - X n = c)
    (j : ℕ) {n : ℕ} (hn : ν ≤ n) : X (n + j * L) = X n + j • c := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (n + j * L) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc, succ_nsmul, ← add_assoc, ← ih, ← h1]
    abel

/-- The sum of two eventually periodic sequences has a period dividing the lcm of theirs. -/
theorem period_add_dvd_lcm {X Y : ℕ → G} (hX : 0 < period X) (hY : 0 < period Y) :
    period (fun n => X n + Y n) ∣ Nat.lcm (period X) (period Y) := by
  have h : EvPer (fun n => X n + Y n) (Nat.lcm (period X) (period Y)) :=
    ((period_spec hX).of_dvd (Nat.dvd_lcm_left _ _)).add_seq
      ((period_spec hY).of_dvd (Nat.dvd_lcm_right _ _))
  exact period_dvd (period_pos (Nat.lcm_pos hX hY) h) h

/-- Exercise 3.2.2-13: if the periods are coprime, the sum has period length their product. -/
theorem period_add_coprime {X Y : ℕ → G} (hX : 0 < period X) (hY : 0 < period Y)
    (hc : Nat.Coprime (period X) (period Y)) :
    period (fun n => X n + Y n) = period X * period Y := by
  set a := period X with ha
  set b := period Y with hb
  have hZ : EvPer (fun n => X n + Y n) (a * b) :=
    ((period_spec hX).of_dvd (dvd_mul_right a b)).add_seq
      ((period_spec hY).of_dvd (dvd_mul_left b a))
  have hpos := period_pos (Nat.mul_pos hX hY) hZ
  have hdvd := period_dvd hpos hZ
  set L := period (fun n => X n + Y n) with hL
  obtain ⟨μ, hμ⟩ := period_spec hpos
  have hDE : ∀ n, μ ≤ n → X (n + L) - X n = -(Y (n + L) - Y n) := fun n hn => by
    have h1 : X (n + L) + Y (n + L) = X n + Y n := hμ n hn
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (Y n), ← h1, add_comm]
  have hDa := (period_spec hX).diff L
  have hDb : EvPer (fun n => X (n + L) - X n) b :=
    EvPer.congr hDE (((period_spec hY).diff L).map (fun g => -g))
  have hD1 := hDa.gcd hDb
  rw [hc.gcd_eq_one] at hD1
  obtain ⟨ν, hν⟩ := hD1
  have hconst : ∀ n, ν ≤ n → X (n + L) - X n = X (ν + L) - X ν := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [← ih]; exact hν n hn
  set c := X (ν + L) - X ν
  have hYc : ∀ n, μ + ν ≤ n → Y (n + L) - Y n = -c := fun n hn => by
    rw [← hconst n (by omega), hDE n (by omega), neg_neg]
  obtain ⟨μa, hμa⟩ := (period_spec hX).of_dvd (dvd_mul_right a L)
  obtain ⟨μb, hμb⟩ := (period_spec hY).of_dvd (dvd_mul_right b L)
  have hac : a • c = 0 := by
    have h1 := shift_mul hconst a (n := ν + μa) (by omega)
    rw [hμa (ν + μa) (by omega)] at h1
    exact add_left_cancel (h1.symm.trans (add_zero _).symm)
  have hbc : b • c = 0 := by
    have h1 := shift_mul hYc b (n := μ + ν + μb) (by omega)
    rw [hμb (μ + ν + μb) (by omega), smul_neg] at h1
    exact neg_eq_zero.1 (add_left_cancel (h1.symm.trans (add_zero _).symm))
  have hc0 : c = 0 := by
    have h1 : addOrderOf c ∣ Nat.gcd a b := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hac)
      (addOrderOf_dvd_of_nsmul_eq_zero hbc)
    rwa [hc.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1
  have hXL : EvPer X L := ⟨ν, fun n hn => sub_eq_zero.1 (by rw [hconst n hn, hc0])⟩
  have hYL : EvPer Y L := ⟨μ + ν, fun n hn => sub_eq_zero.1 (by rw [hYc n hn, hc0, neg_zero])⟩
  exact Nat.dvd_antisymm hdvd (hc.mul_dvd_of_dvd_of_dvd (period_dvd hX hXL) (period_dvd hY hYL))

/-- The combination `(X_n - Y_n) mod m`: with coprime periods its period length is the
product, which is then the lcm. -/
theorem period_sub_coprime {X Y : ℕ → G} (hX : 0 < period X) (hY : 0 < period Y)
    (hc : Nat.Coprime (period X) (period Y)) :
    period (fun n => X n - Y n) = Nat.lcm (period X) (period Y) := by
  have hn : period (fun n => -Y n) = period Y := period_comp neg_injective Y
  have h := period_add_coprime (Y := fun n => -Y n) hX (hn ▸ hY) (hn ▸ hc)
  simp only [← sub_eq_add_neg] at h
  rw [h, hn, hc.lcm_eq_mul]

end Combine

/-! ## The binary shift-register method -/

section Binary

/-- One step of the binary method: shift the `k`-bit word `x` left, and if a bit falls off the
top, xor the remaining word with the mask `A`. The subtraction happens only when
`2 ^ k ≤ 2 * x`. -/
def binStep (k A x : ℕ) : ℕ := if 2 * x < 2 ^ k then 2 * x else (2 * x - 2 ^ k) ^^^ A

/-- Fig. 1: with `k = 4` and mask `0011` (the trinomial `x^4 + x + 1`), starting from `1011`,
the low-order bits are `110101111000100`, and then they repeat. -/
theorem fig_one_bits :
    (List.range 15).map (fun n => (binStep 4 3)^[n] 11 % 2) =
      [1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0] ∧ (binStep 4 3)^[15] 11 = 11 := by
  decide +kernel

/-- Every nonzero 4-bit word has period `2^4 - 1 = 15` under the mask `0011`. -/
theorem fig_one_period : ∀ x, 0 < x → x < 16 → minimalPeriod (binStep 4 3) x = 15 := by
  have h : ∀ x < 16, 0 < x → periodCheck (binStep 4 3) 15 x = true := by decide +kernel
  intro x hx hx'
  exact minimalPeriod_of_periodCheck (by norm_num) (h x hx' hx)

/-- The primitive trinomial `x^7 + x^3 + 1` (mask `0001001`) gives period `2^7 - 1 = 127`. -/
theorem binStep_seven : minimalPeriod (binStep 7 9) 1 = 127 :=
  minimalPeriod_eq_of_check (by norm_num) (by decide +kernel) (by decide +kernel)

/-- The modified program of exercise 3.2.2-7: the word `0` goes to `A`, and the word
`10...0` goes to `0` instead of `A`. -/
def binStep' (k A x : ℕ) : ℕ :=
  if x = 0 then A else if 2 * x < 2 ^ k then 2 * x else
    if 2 * x - 2 ^ k = 0 then 0 else (2 * x - 2 ^ k) ^^^ A

/-- The window of `k` consecutive low-order bits starting at step `n` of exercise 3.2.2-7. -/
def bitWindow (k A n : ℕ) : List ℕ := (List.range k).map (fun i => (binStep' k A)^[n + i] 0 % 2)

/-- Exercise 3.2.2-7 for `k = 4`, mask `0011`, and `k = 5`, mask `00101`: the modified program
has period `2^k`, and its `2^k` windows of `k` bits are distinct. -/
theorem complete_small :
    minimalPeriod (binStep' 4 3) 0 = 16 ∧
      (∀ i < 16, ∀ j < 16, bitWindow 4 3 i = bitWindow 4 3 j → i = j) ∧
    minimalPeriod (binStep' 5 5) 0 = 32 ∧
      (∀ i < 32, ∀ j < 32, bitWindow 5 5 i = bitWindow 5 5 j → i = j) := by
  refine ⟨minimalPeriod_eq_of_check (by norm_num) (by decide +kernel) (by decide +kernel),
    by decide +kernel, minimalPeriod_eq_of_check (by norm_num) (by decide +kernel)
    (by decide +kernel), by decide +kernel⟩

end Binary

/-! ## Inversive congruential generators -/

section Inversive

/-- The inversive step `x ↦ (a x⁻¹ + c) mod p` on `{0, ..., p - 1, ∞}`, with `∞` coded as `p`,
`0⁻¹ = ∞` and `∞⁻¹ = 0`. For prime `p` and `0 < x < p` the power `x ^ (p - 2)` is the inverse
of `x` (`mul_pow_sub_two`). -/
def invStep (p a c x : ℕ) : ℕ :=
  if x = p then c % p else if x = 0 then p else (a * x ^ (p - 2) + c) % p

theorem mul_pow_sub_two {p x : ℕ} (hp : p.Prime) (hx0 : 0 < x) (hxp : x < p) :
    x * x ^ (p - 2) % p = 1 := by
  have := Fact.mk hp
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hx : (x : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hx0 h) (by omega)
  have h := ZMod.pow_card_sub_one_eq_one hx
  have h2 : x * x ^ (p - 2) = x ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    have := hp.two_le
    omega
  rw [h2, ← ZMod.val_natCast, Nat.cast_pow, h, ZMod.val_one]

/-- Exercise 3.2.2-35 for `p ≤ 7`: the number of pairs `(a, c)` giving the full period `p + 1`
is `(p - 1) φ(p + 1) / 2`. -/
theorem inversive_count_small : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ),
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun ac => FullCycle (invStep p ac.1 ac.2) (p + 1))).card =
      (p - 1) * Nat.totient (p + 1) / 2 := by
  decide +kernel

/-- The inversive step modulo `2^e` on odd numbers, with the inverse computed as
`x ^ (2^(e-1) - 1)`; `e ≥ 1` here, so the exponent does not truncate. -/
def inv2Step (e a c x : ℕ) : ℕ := (a * x ^ (2 ^ (e - 1) - 1) + c) % 2 ^ e

/-- The finite check behind exercise 3.2.2-36 for one exponent `e`. -/
def Inv2Check (e : ℕ) : Prop :=
  (∀ x < 2 ^ e, x % 2 = 1 → x * x ^ (2 ^ (e - 1) - 1) % 2 ^ e = 1) ∧
  ∀ a < 2 ^ e, ∀ c < 2 ^ e, a % 4 = 1 → c % 4 = 2 →
    periodCheck (inv2Step e a c) (2 ^ (e - 1)) 1 = true

instance (e : ℕ) : Decidable (Inv2Check e) := by unfold Inv2Check; infer_instance

theorem inv2Check_small : Inv2Check 3 ∧ Inv2Check 4 ∧ Inv2Check 5 := by
  decide +kernel

theorem inv2_step_eq {e a c : ℕ} (he : 1 ≤ e)
    (hinv : ∀ x < 2 ^ e, x % 2 = 1 → x * x ^ (2 ^ (e - 1) - 1) % 2 ^ e = 1)
    {x y : ℕ} (hx : x < 2 ^ e) (hy : x * y % 2 ^ e = 1) :
    (a * y + c) % 2 ^ e = inv2Step e a c x := by
  have h2 : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have hM : 1 < 2 ^ e := Nat.one_lt_two_pow (by omega)
  have hodd : x % 2 = 1 := by
    by_contra h
    have h3 : 2 ∣ x * y % 2 ^ e := (Nat.dvd_mod_iff h2).2 (dvd_mul_of_dvd_left (by omega) y)
    omega
  set z := x ^ (2 ^ (e - 1) - 1)
  have hz : x * z ≡ 1 [MOD 2 ^ e] := by
    show x * z % 2 ^ e = 1 % 2 ^ e
    rw [hinv x hx hodd, Nat.mod_eq_of_lt hM]
  have hy' : x * y ≡ 1 [MOD 2 ^ e] := by
    show x * y % 2 ^ e = 1 % 2 ^ e
    rw [hy, Nat.mod_eq_of_lt hM]
  have hyz : y ≡ z [MOD 2 ^ e] := by
    have h1 := (Nat.ModEq.mul_left y hz).symm
    have h2 := Nat.ModEq.mul_left z hy'
    rw [mul_one] at h1 h2
    exact h1.trans (by rw [show y * (x * z) = z * (x * y) by ring]; exact h2)
  exact Nat.ModEq.add_right c (Nat.ModEq.mul_left a hyz)

/-- Exercise 3.2.2-36 for `3 ≤ e ≤ 5`: the inversive sequence modulo `2^e` started at `1`, with
`a mod 4 = 1` and `c mod 4 = 2`, has period length `2^(e-1)`. -/
theorem inv2_period_small {e a c : ℕ} (he3 : 3 ≤ e) (he5 : e ≤ 5) (ha : a % 4 = 1)
    (hc : c % 4 = 2) {X : ℕ → ℕ} (h0 : X 0 = 1) (hlt : ∀ n, X n < 2 ^ e)
    (hX : ∀ n, ∃ y, X n * y % 2 ^ e = 1 ∧ X (n + 1) = (a * y + c) % 2 ^ e) :
    period X = 2 ^ (e - 1) := by
  have hck : Inv2Check e := by
    obtain ⟨h3, h4, h5⟩ := inv2Check_small
    interval_cases e <;> assumption
  have hseq : ∀ n, X n = (inv2Step e a c)^[n] 1 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      obtain ⟨y, hy, hn⟩ := hX n
      rw [hn, inv2_step_eq (by omega) hck.1 (hlt n) hy, ih, iterate_succ_apply']
  have hred : inv2Step e a c = inv2Step e (a % 2 ^ e) (c % 2 ^ e) := by
    funext x
    exact ((Nat.mod_modEq a _).symm.mul_right _).add (Nat.mod_modEq c _).symm
  have h4 : 4 ∣ 2 ^ e := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨h1, h2⟩ := periodCheck_spec (hck.2 (a % 2 ^ e) (Nat.mod_lt _ (by positivity))
    (c % 2 ^ e) (Nat.mod_lt _ (by positivity)) (by rw [Nat.mod_mod_of_dvd _ h4]; exact ha)
    (by rw [Nat.mod_mod_of_dvd _ h4]; exact hc))
  rw [← hred] at h1 h2
  have hfun : X = fun n => (inv2Step e a c)^[n] 1 := funext hseq
  rw [hfun, period_iterate₀ (mk_mem_periodicPts (by positivity) h1)]
  exact minimalPeriod_eq_of_check (by positivity) h1 h2

end Inversive

/-! ## Subsequences of the lagged Fibonacci sequence -/

/-- Exercise 3.2.2-32: if `x (n + 55) = x (n + 31) + x n`, the even-indexed and the
multiple-of-3-indexed terms satisfy their own recurrences. -/
theorem lagged_subsequences {R : Type*} [CommRing R] {x : ℕ → R}
    (hx : ∀ n, x (n + 55) = x (n + 31) + x n) (n : ℕ) :
    x (2 * n + 110) = 2 * x (2 * n + 86) - x (2 * n + 62) + x (2 * n) ∧
      x (3 * n + 165) =
        3 * x (3 * n + 141) - 3 * x (3 * n + 117) + x (3 * n + 93) + x (3 * n) := by
  constructor
  · have h1 := hx (2 * n + 55)
    have h2 := hx (2 * n + 31)
    have h3 := hx (2 * n)
    ring_nf at h1 h2 h3 ⊢
    linear_combination h1 - h2 + h3
  · have h1 := hx (3 * n + 110)
    have h2 := hx (3 * n + 86)
    have h3 := hx (3 * n + 62)
    have h4 := hx (3 * n + 55)
    have h5 := hx (3 * n + 31)
    have h6 := hx (3 * n)
    ring_nf at h1 h2 h3 h4 h5 h6 ⊢
    linear_combination h1 - 2 * h2 + h3 + h4 - h5 + h6

end TAOCP.S3_2_2
