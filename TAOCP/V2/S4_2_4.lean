/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.2.4: distribution of floating point numbers

For a base `b > 1`, every real `x` has a fraction part `f` with `1 / b ≤ f < 1` and
`|x| = b ^ e f` for an integer `e` (for `x = 0` the definitions give `f = 1 / b`). The
logarithmic law says that `b f ≤ r` has probability `log_b r` for `1 ≤ r ≤ b`. The file works
with Mathlib's `Real.logb`, `Int.fract` and probability measures on `ℝ`.

The file defines:

* `frac b x`, `expo b x` and `leadDigit b x`, with Eq. (1) in the form
  `b f ≤ r ↔ (log_b x) mod 1 ≤ log_b r` (`mul_frac_le_iff`, `mul_frac_lt_iff`) and the
  characterization of the leading digit (`leadDigit_eq_iff`);
* the probabilities `log_b (1 + 1 / d)` of the leading digits and their sum `1`
  (`sum_logb_one_add_inv`, `sum_logb_ten`), with `0.3 < log₁₀ 2 < 0.3077`;
* `IsLogLaw b μ`, the logarithmic law for a probability measure `μ`, proved equivalent to the
  uniform law of `(log_b x) mod 1` on `[0, 1)` (`isLogLaw_iff`), with the law of `b ^ U` as an
  example (`isLogLaw_rpow`);
* scale invariance: multiplying by any `c ≠ 0` keeps the law (`IsLogLaw.map_mul`), and
  conversely a law with no atom at `0` whose leading fraction keeps its distribution under all
  scalings `c > 0` is the logarithmic law (`isLogLaw_of_scale_invariant`). No continuity is
  assumed: the proof averages over all rotations of the circle with Fubini's theorem;
* products and reciprocals: `U V` follows the law when `U` does and `V` is independent of `U` with
  no atom at `0` (`IsLogLaw.mul`), and so does `1 / U` (`IsLogLaw.inv`);
* the probabilities of `u ≤ (log_b x) mod 1 < v` (`IsLogLaw.prob_mant_Ico`), of
  `r ≤ b f < s` (`IsLogLaw.prob_Ico`) and of a leading digit `d` (`IsLogLaw.prob_leadDigit`);
* the counts of leading digits `1` among `2 ^ n`, `n!` and `F_n` for `1 ≤ n ≤ 100` (30 each),
  and the counts of all nine leading digits of `2 ^ n` for `1 ≤ n ≤ 100`, checked by
  `decide +kernel`;
* the irrationality of `log₁₀ 2` and the fact that every block of digits `a ≥ 1` begins some
  power of `2` (`exists_pow_two_lead`), proved from Dirichlet's approximation theorem for
  `n log₁₀ 2 mod 1`.

Mathlib has no equidistribution theorem for `n θ mod 1` (Weyl), so the statement that the leading
digits of `2 ^ n` follow the logarithmic law in the limit is not proved; the density result above
is what remains. The repeated averages `P_m(n)` of the text, Lemma Q and Theorem F, and the
sums of logarithmically distributed numbers are left out.
-/

namespace TAOCP.S4_2_4

open Real MeasureTheory Set Filter Topology

/-! ### Fraction parts and Eq. (1) -/

/-- The fraction part of `x` in base `b`: the number `f` with `1 / b ≤ f < 1` and
`|x| = b ^ e * f` for an integer `e`. It is `b ^ ((log_b |x|) mod 1 - 1)`. -/
noncomputable def frac (b x : ℝ) : ℝ := b ^ (Int.fract (logb b x) - 1)

/-- The exponent `e` of `x` in base `b`, with `|x| = b ^ e * frac b x`. -/
noncomputable def expo (b x : ℝ) : ℤ := ⌊logb b x⌋ + 1

/-- The leading digit of `x` in base `b`: the integer part of `b * frac b x`. -/
noncomputable def leadDigit (b x : ℝ) : ℕ := ⌊b * frac b x⌋₊

variable {b : ℝ}

/-- `b * f` is `b` to the power `(log_b x) mod 1`, as in the text. -/
theorem mul_frac (hb : 1 < b) (x : ℝ) : b * frac b x = b ^ Int.fract (logb b x) := by
  unfold frac
  rw [rpow_sub (by linarith), rpow_one]
  field_simp

/-- The fraction part lies in `[1 / b, 1)`. -/
theorem frac_mem (hb : 1 < b) (x : ℝ) : frac b x ∈ Ico (1 / b) 1 := by
  have h0 := Int.fract_nonneg (logb b x)
  have h1 := Int.fract_lt_one (logb b x)
  refine ⟨?_, ?_⟩
  · rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hb.le (by linarith)
  · exact rpow_lt_one_of_one_lt_of_neg hb (by linarith)

/-- `|x| = b ^ e * f` with `e = expo b x` and `f = frac b x`, for `x ≠ 0`. -/
theorem zpow_expo_mul_frac (hb : 1 < b) {x : ℝ} (hx : x ≠ 0) :
    b ^ expo b x * frac b x = |x| := by
  have hb0 : 0 < b := by linarith
  rw [expo, frac, ← rpow_intCast, ← rpow_add hb0, Int.cast_add, Int.cast_one,
    Int.fract, ← logb_abs]
  ring_nf
  exact rpow_logb hb0 hb.ne' (abs_pos.2 hx)

/-- The normalized representation is unique: if `|x| = b ^ e * f` with `1 / b ≤ f < 1`, then
`f` is the fraction part and `e` the exponent of `x`. -/
theorem frac_unique (hb : 1 < b) {x f : ℝ} {e : ℤ} (hf : f ∈ Ico (1 / b) 1)
    (hx : |x| = b ^ e * f) : f = frac b x ∧ e = expo b x := by
  have hb0 : 0 < b := by linarith
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf.1
  have hl : logb b x = e + logb b f := by
    rw [← logb_abs, hx, logb_mul (by positivity) hf0.ne', ← rpow_intCast,
      logb_rpow hb0 hb.ne']
  have hl1 : -1 ≤ logb b f := by
    rw [le_logb_iff_rpow_le hb hf0, rpow_neg_one, ← one_div]
    exact hf.1
  have hl2 : logb b f < 0 := logb_neg hb hf0 hf.2
  have hfl : ⌊logb b x⌋ = e - 1 := by
    rw [Int.floor_eq_iff, hl]
    push_cast
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · rw [frac, Int.fract, hfl, hl]
    push_cast
    ring_nf
    rw [rpow_logb hb0 hb.ne' hf0]
  · rw [expo, hfl]
    ring

/-- Eq. (1): `b f` is at most `r` exactly when `(log_b x) mod 1 ≤ log_b r`. -/
theorem mul_frac_le_iff (hb : 1 < b) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    b * frac b x ≤ r ↔ Int.fract (logb b x) ≤ logb b r := by
  rw [mul_frac hb, le_logb_iff_rpow_le hb hr]

/-- Eq. (1), strict form: `b f < r` exactly when `(log_b x) mod 1 < log_b r`; for an integer
`r = d`, this says that the leading digit is less than `d`. -/
theorem mul_frac_lt_iff (hb : 1 < b) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    b * frac b x < r ↔ Int.fract (logb b x) < logb b r := by
  rw [mul_frac hb, lt_logb_iff_rpow_lt hb hr]

/-- The leading digit is `d` exactly when `log_b d ≤ (log_b x) mod 1 < log_b (d + 1)`. -/
theorem leadDigit_eq_iff (hb : 1 < b) (x : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    leadDigit b x = d ↔
      Int.fract (logb b x) ∈ Ico (logb b d) (logb b (d + 1)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hfr := frac_mem hb x
  have hpos : 0 ≤ b * frac b x := by
    have : 0 < 1 / b := by have : 0 < b := by linarith
                           positivity
    nlinarith [hfr.1]
  rw [leadDigit, Nat.floor_eq_iff hpos, mem_Ico, mul_frac hb, logb_le_iff_le_rpow hb hd0,
    lt_logb_iff_rpow_lt hb (by positivity)]

/-! ### The leading-digit probabilities -/

/-- The probabilities `log_b (1 + 1 / d)` of the leading digits `d = 1, ..., b - 1` add up to
`1`. -/
theorem sum_logb_one_add_inv (n : ℕ) (hn : 2 ≤ n) :
    ∑ d ∈ Finset.Ico 1 n, logb n (1 + 1 / (d : ℝ)) = 1 := by
  have h : ∀ d ∈ Finset.Ico 1 n, logb n (1 + 1 / (d : ℝ)) =
      logb n ((d + 1 : ℕ) : ℝ) - logb n (d : ℝ) := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by
      have := (Finset.mem_Ico.1 hd).1
      exact_mod_cast this
    rw [← logb_div (by positivity) hd0.ne']
    congr 1
    push_cast
    field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_Ico_sub (fun d => logb n ((d : ℕ) : ℝ))
    (by omega)]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  simp [logb_self_eq_one hn1]

/-- The decimal case: the nine probabilities `log₁₀ (1 + 1 / d)` add up to `1`. -/
theorem sum_logb_ten : ∑ d ∈ Finset.Ico (1 : ℕ) 10, logb 10 (1 + 1 / (d : ℝ)) = 1 := by
  have h := sum_logb_one_add_inv 10 (by norm_num)
  exact_mod_cast h

/-- The leading digit `1` has probability more than 30 percent: `log₁₀ 2 > 3 / 10`, because
`2 ^ 10 > 10 ^ 3`. -/
theorem logb_ten_two_gt : (3 : ℝ) / 10 < logb 10 2 := by
  have h10 : 0 < log 10 := log_pos (by norm_num)
  rw [logb, lt_div_iff₀ h10]
  have h : log ((10 : ℝ) ^ 3) < log ((2 : ℝ) ^ 10) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith

/-- And less than `4 / 13 = 0.3077...`, because `2 ^ 13 = 8192 < 10 ^ 4`. -/
theorem logb_ten_two_lt : logb 10 2 < (4 : ℝ) / 13 := by
  have h10 : 0 < log 10 := log_pos (by norm_num)
  rw [logb, div_lt_iff₀ h10]
  have h : log ((2 : ℝ) ^ 13) < log ((10 : ℝ) ^ 4) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith

/-! ### Leading digits of `2 ^ n`, `n!` and `F_n` -/

/-- The leading decimal digit of a natural number, computed by repeated division by `10`
(the fuel `k` bounds the number of divisions). -/
def lead10 : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => if n < 10 then n else lead10 k (n / 10)

/-- The count in the text: among `2 ^ n` for `1 ≤ n ≤ 100`, exactly 30 begin with `1`. -/
theorem count_pow_two_lead_one :
    ((Finset.Icc 1 100).filter (fun n => lead10 200 (2 ^ n) = 1)).card = 30 := by
  decide +kernel

/-- The same count, 30, for `n!` with `1 ≤ n ≤ 100`. -/
theorem count_factorial_lead_one :
    ((Finset.Icc 1 100).filter (fun n => lead10 200 n.factorial = 1)).card = 30 := by
  decide +kernel

/-- The same count, 30, for the Fibonacci numbers `F_n` with `1 ≤ n ≤ 100`. -/
theorem count_fib_lead_one :
    ((Finset.Icc 1 100).filter (fun n => lead10 200 (Nat.fib n) = 1)).card = 30 := by
  decide +kernel

/-- The leading digits of `2 ^ n`, `1 ≤ n ≤ 100`: digits `1` to `9` occur
`30, 17, 13, 10, 7, 7, 6, 5, 5` times, against `100 log₁₀ (1 + 1 / d)`, which is about
`30.1, 17.6, 12.5, 9.7, 7.9, 6.7, 5.8, 5.1, 4.6`. -/
theorem counts_pow_two_lead :
    (List.range 9).map (fun d => ((Finset.Icc 1 100).filter
      (fun n => lead10 200 (2 ^ n) = d + 1)).card) = [30, 17, 13, 10, 7, 7, 6, 5, 5] := by
  decide +kernel

/-! ### The logarithmic law as a measure -/

/-- The fractional part of `log_b x`. The leading fraction is `frac b x = b ^ (mant b x - 1)`,
so the law of `frac b x` is the law of `mant b x`. -/
noncomputable def mant (b x : ℝ) : ℝ := Int.fract (logb b x)

theorem measurable_logb (b : ℝ) : Measurable (logb b) := by
  show Measurable (fun x => log x / log b)
  exact measurable_log.div_const _

theorem measurable_mant (b : ℝ) : Measurable (mant b) :=
  measurable_fract.comp (measurable_logb b)

theorem measurable_fract_add (a : ℝ) : Measurable (fun t : ℝ => Int.fract (t + a)) :=
  measurable_fract.comp (measurable_add_const a)

/-- The law of `mant b` when `x` is distributed by `μ`. -/
noncomputable def mantLaw (b : ℝ) (μ : Measure ℝ) : Measure ℝ := μ.map (mant b)

/-- The uniform probability measure on `[0, 1)`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Ico 0 1)

theorem unif_apply {S : Set ℝ} (hS : MeasurableSet S) : unif S = volume (S ∩ Ico 0 1) :=
  Measure.restrict_apply hS

theorem unif_Ico01 : unif (Ico 0 1) = 1 := by
  rw [unif_apply measurableSet_Ico, inter_self, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

instance : IsProbabilityMeasure unif := ⟨by
  rw [unif, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

theorem unif_Iic {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : unif (Iic t) = ENNReal.ofReal t := by
  rw [unif_apply measurableSet_Iic]
  have h1 : Ico 0 t ⊆ Iic t ∩ Ico 0 1 := fun x hx => ⟨hx.2.le, hx.1, hx.2.trans_le ht.2⟩
  have h2 : Iic t ∩ Ico 0 1 ⊆ Icc 0 t := fun x hx => ⟨hx.2.1, hx.1⟩
  apply le_antisymm
  · calc volume (Iic t ∩ Ico 0 1) ≤ volume (Icc 0 t) := measure_mono h2
      _ = ENNReal.ofReal t := by rw [Real.volume_Icc, sub_zero]
  · calc ENNReal.ofReal t = volume (Ico 0 t) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ _ := measure_mono h1

instance (b : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (mantLaw b μ) := by
  unfold mantLaw
  infer_instance

theorem mantLaw_Ico01 (b : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    mantLaw b μ (Ico 0 1) = 1 := by
  rw [mantLaw, Measure.map_apply (measurable_mant b) measurableSet_Ico]
  have : mant b ⁻¹' Ico 0 1 = univ :=
    eq_univ_of_forall fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [this, measure_univ]

/-- The event `b * frac b x ≤ r` is the event `mant b x ≤ log_b r`. -/
theorem setOf_mul_frac_le (hb : 1 < b) {r : ℝ} (hr : 0 < r) :
    {x | b * frac b x ≤ r} = mant b ⁻¹' Iic (logb b r) := by
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_Iic, mant]
  exact mul_frac_le_iff hb x hr

theorem mantLaw_Iic (hb : 1 < b) (ρ : Measure ℝ) (t : ℝ) :
    mantLaw b ρ (Iic t) = ρ {x | b * frac b x ≤ b ^ t} := by
  rw [setOf_mul_frac_le hb (rpow_pos_of_pos (by linarith) t), logb_rpow (by linarith) hb.ne',
    mantLaw, Measure.map_apply (measurable_mant b) measurableSet_Iic]

theorem rpow_mem_Icc (hb : 1 < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : b ^ t ∈ Icc 1 b :=
  ⟨one_le_rpow hb.le ht.1, by simpa using rpow_le_rpow_of_exponent_le hb.le ht.2⟩

/-- Two probability measures that live on `[0, 1)` and agree on every `(-∞, t]` with
`0 ≤ t ≤ 1` are equal. -/
theorem ext_unit {ρ ν : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : ρ (Ico 0 1) = 1) (hν : ν (Ico 0 1) = 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ρ (Iic t) = ν (Iic t)) : ρ = ν := by
  have big : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ], κ (Ico 0 1) = 1 →
      ∀ t : ℝ, 1 < t → κ (Iic t) = 1 := by
    intro κ _ hκ t ht
    refine le_antisymm prob_le_one ?_
    calc (1 : ENNReal) = κ (Ico 0 1) := hκ.symm
      _ ≤ κ (Iic t) := measure_mono fun x hx => (hx.2.trans ht).le
  have small : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ], κ (Ico 0 1) = 1 →
      ∀ t : ℝ, t < 0 → κ (Iic t) = 0 := by
    intro κ _ hκ t ht
    have hc : κ (Ico 0 1)ᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_Ico).2 hκ
    refine measure_mono_null (fun x hx => ?_) hc
    show x ∉ Ico 0 1
    intro hx'
    exact absurd hx'.1 (not_le.2 (lt_of_le_of_lt hx ht))
  refine Measure.ext_of_Iic ρ ν fun t => ?_
  rcases lt_or_ge t 0 with ht | ht
  · rw [small ρ hρ t ht, small ν hν t ht]
  rcases le_or_gt t 1 with ht1 | ht1
  · exact h t ⟨ht, ht1⟩
  · rw [big ρ hρ t ht1, big ν hν t ht1]

/-- A measure `μ` on the reals obeys the logarithmic law in base `b` when the leading fraction
`f = frac b x` satisfies `P(b f ≤ r) = log_b r` for `1 ≤ r ≤ b`. -/
def IsLogLaw (b : ℝ) (μ : Measure ℝ) : Prop :=
  ∀ r ∈ Icc 1 b, μ.real {x | b * frac b x ≤ r} = logb b r

/-- The logarithmic law says exactly that `log_b x` is uniformly distributed modulo `1`. -/
theorem isLogLaw_iff (hb : 1 < b) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsLogLaw b μ ↔ mantLaw b μ = unif := by
  constructor
  · intro h
    apply ext_unit (mantLaw_Ico01 b μ) unif_Ico01
    intro t ht
    have e := h _ (rpow_mem_Icc hb ht)
    rw [logb_rpow (by linarith) hb.ne', measureReal_def] at e
    rw [mantLaw_Iic hb, unif_Iic ht]
    calc _ = ENNReal.ofReal (μ {x | b * frac b x ≤ b ^ t}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal t := by rw [e]
  · intro h r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hl0 : 0 ≤ logb b r := logb_nonneg hb hr.1
    have hl1 : logb b r ≤ 1 := by
      calc logb b r ≤ logb b b := logb_le_logb_of_le hb hr0 hr.2
        _ = 1 := logb_self_eq_one hb
    have e := mantLaw_Iic hb μ (logb b r)
    rw [rpow_logb (by linarith) hb.ne' hr0, h, unif_Iic ⟨hl0, hl1⟩] at e
    rw [measureReal_def, ← e, ENNReal.toReal_ofReal hl0]

/-- A measure with the logarithmic law gives no mass to `0`. -/
theorem IsLogLaw.measure_zero (hb : 1 < b) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : IsLogLaw b μ) : μ {0} = 0 := by
  have h1 := h 1 ⟨le_rfl, hb.le⟩
  rw [logb_one, measureReal_def, ENNReal.toReal_eq_zero_iff] at h1
  refine measure_mono_null ?_ (h1.resolve_right (measure_ne_top _ _))
  intro x hx
  rw [mem_singleton_iff] at hx
  subst hx
  show b * frac b 0 ≤ 1
  simp only [mul_frac hb, logb_zero, Int.fract_zero, rpow_zero, le_refl]

/-- The law of `b ^ U` for `U` uniform on `[0, 1)` obeys the logarithmic law, so the law is
not vacuous. -/
theorem isLogLaw_rpow (hb : 1 < b) : IsLogLaw b (unif.map (fun t => b ^ t)) := by
  have hm : Measurable (fun t : ℝ => b ^ t) := measurable_const.pow measurable_id
  rw [isLogLaw_iff hb, mantLaw, Measure.map_map (measurable_mant b) hm]
  have hae : ∀ᵐ t ∂unif, t ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hae] with t ht
  simp only [Function.comp_apply, mant, id_eq]
  rw [logb_rpow (by linarith) hb.ne', Int.fract_eq_self.2 ht]

/-! ### Invariance under rotation, scaling, products and reciprocals -/

theorem volume_fract_preimage_inter {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ) :
    volume (Int.fract ⁻¹' S ∩ Ico a (a + 1)) = volume (S ∩ Ico 0 1) := by
  have hA : MeasurableSet (Int.fract ⁻¹' S : Set ℝ) := measurable_fract hS
  have hinv : ∀ g : AddSubgroup.zmultiples (1 : ℝ),
      (fun x => g +ᵥ x) ⁻¹' (Int.fract ⁻¹' S) = Int.fract ⁻¹' S := by
    intro g
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
    ext x
    change Int.fract ((g : ℝ) + x) ∈ S ↔ Int.fract x ∈ S
    rw [← hn, zsmul_one, Int.fract_intCast_add]
  have e1 : volume (Int.fract ⁻¹' S ∩ Ico a (a + 1)) =
      volume (Int.fract ⁻¹' S ∩ Ioc a (a + 1)) :=
    by rw [← Measure.restrict_apply' measurableSet_Ico, ← Measure.restrict_apply' measurableSet_Ioc,
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have e2 : volume (Int.fract ⁻¹' S ∩ Ico 0 1) = volume (Int.fract ⁻¹' S ∩ Ioc 0 (0 + 1)) := by
    rw [zero_add]
    rw [← Measure.restrict_apply' measurableSet_Ico, ← Measure.restrict_apply' measurableSet_Ioc,
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have e3 : Int.fract ⁻¹' S ∩ Ico 0 1 = S ∩ Ico 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Int.fract_eq_self.2 h2] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [Int.fract_eq_self.2 h2]
      exact ⟨h1, h2⟩
  rw [e1, ← e3, e2]
  exact (isAddFundamentalDomain_Ioc one_pos a).measure_set_eq
    (isAddFundamentalDomain_Ioc one_pos 0) hA hinv

/-- Rotation by `a` modulo `1` preserves the uniform law. -/
theorem unif_map_rot (a : ℝ) : unif.map (fun t => Int.fract (t + a)) = unif := by
  ext S hS
  rw [Measure.map_apply (measurable_fract_add a) hS, unif_apply ((measurable_fract_add a) hS),
    unif_apply hS, ← volume_fract_preimage_inter hS a,
    ← measure_preimage_add_right volume a (Int.fract ⁻¹' S ∩ Ico a (a + 1))]
  congr 1
  ext t
  simp only [mem_preimage, mem_inter_iff, mem_Ico]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- Reflection `t ↦ -t` modulo `1` preserves the uniform law. -/
theorem unif_map_neg : unif.map (fun t => Int.fract (-t)) = unif := by
  have hm : Measurable (fun t : ℝ => Int.fract (-t)) := measurable_fract.comp measurable_neg
  ext S hS
  rw [Measure.map_apply hm hS, unif_apply (hm hS), unif_apply hS,
    ← volume_fract_preimage_inter hS (-1)]
  have h1 : volume ((fun t : ℝ => Int.fract (-t)) ⁻¹' S ∩ Ico 0 1)
      = volume ((fun t : ℝ => Int.fract (-t)) ⁻¹' S ∩ Ioc 0 1) :=
    by rw [← Measure.restrict_apply' measurableSet_Ico, ← Measure.restrict_apply' measurableSet_Ioc,
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have h2 : (fun t : ℝ => Int.fract (-t)) ⁻¹' S ∩ Ioc 0 1
      = (fun x : ℝ => -1 * x) ⁻¹' (Int.fract ⁻¹' S ∩ Ico (-1) (-1 + 1)) := by
    ext t
    simp only [mem_preimage, mem_inter_iff, mem_Ico, mem_Ioc, neg_one_mul]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [h1, h2, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

/-- Adding an independent variable modulo `1` to a uniform one gives a uniform one. -/
theorem unif_prod_map_add (κ : Measure ℝ) [IsProbabilityMeasure κ] :
    (unif.prod κ).map (fun q => Int.fract (q.1 + q.2)) = unif := by
  have hg : Measurable (fun q : ℝ × ℝ => Int.fract (q.1 + q.2)) :=
    measurable_fract.comp measurable_add
  ext S hS
  rw [Measure.map_apply hg hS, Measure.prod_apply_symm (hg hS)]
  have this : ∀ y, unif ((fun x => (x, y)) ⁻¹' ((fun q : ℝ × ℝ => Int.fract (q.1 + q.2)) ⁻¹' S))
      = unif S := by
    intro y
    show unif ((fun t => Int.fract (t + y)) ⁻¹' S) = unif S
    rw [← Measure.map_apply (measurable_fract_add y) hS, unif_map_rot]
  refine (lintegral_congr this).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

theorem mant_mul {x c : ℝ} (hx : x ≠ 0) (hc : c ≠ 0) :
    mant b (c * x) = Int.fract (mant b x + logb b c) := by
  unfold mant
  rw [logb_mul hc hx]
  exact Int.fract_eq_fract.2 ⟨⌊logb b x⌋, by rw [← Int.self_sub_floor (logb b x)]; ring⟩

/-- Multiplying by `c ≠ 0` rotates the law of `mant b` by `log_b |c|`. -/
theorem mantLaw_map_mul (μ : Measure ℝ) (h0 : μ {0} = 0) {c : ℝ} (hc : c ≠ 0) :
    mantLaw b (μ.map (c * ·)) = (mantLaw b μ).map (fun t => Int.fract (t + logb b c)) := by
  unfold mantLaw
  rw [Measure.map_map (measurable_mant b) (measurable_const_mul c),
    Measure.map_map (measurable_fract_add _) (measurable_mant b)]
  apply Measure.map_congr
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun x (hx : ¬x ≠ 0) => mem_singleton_iff.2 (not_not.1 hx)) h0
  filter_upwards [hne] with x hx
  simp only [Function.comp_apply]
  exact mant_mul hx hc

/-- Scale invariance: if `x` obeys the logarithmic law, so does `c x` for every `c ≠ 0`
(in particular for every `c > 0`). -/
theorem IsLogLaw.map_mul (hb : 1 < b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsLogLaw b μ) {c : ℝ} (hc : c ≠ 0) : IsLogLaw b (μ.map (c * ·)) := by
  have h0 := h.measure_zero hb
  rw [isLogLaw_iff hb] at h ⊢
  rw [mantLaw_map_mul μ h0 hc, h, unif_map_rot]

/-- Uniqueness: a law with no atom at `0` whose leading-fraction distribution does not change
when `x` is multiplied by any `c > 0` is the logarithmic law. No continuity is needed. -/
theorem isLogLaw_of_scale_invariant (hb : 1 < b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0)
    (h : ∀ c > 0, ∀ r ∈ Icc 1 b,
      (μ.map (c * ·)).real {x | b * frac b x ≤ r} = μ.real {x | b * frac b x ≤ r}) :
    IsLogLaw b μ := by
  have rot : ∀ a : ℝ, (mantLaw b μ).map (fun t => Int.fract (t + a)) = mantLaw b μ := by
    intro a
    have hc : (0 : ℝ) < b ^ a := rpow_pos_of_pos (by linarith) a
    have e := mantLaw_map_mul (b := b) μ h0 hc.ne'
    rw [logb_rpow (by linarith) hb.ne'] at e
    rw [← e]
    apply ext_unit (mantLaw_Ico01 b _) (mantLaw_Ico01 b μ)
    intro t ht
    rw [mantLaw_Iic hb, mantLaw_Iic hb]
    have := h _ hc _ (rpow_mem_Icc hb ht)
    rw [measureReal_def, measureReal_def] at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
  rw [isLogLaw_iff hb]
  ext S hS
  have hF : Measurable (fun p : ℝ × ℝ =>
      S.indicator (1 : ℝ → ENNReal) (Int.fract (p.2 + p.1))) :=
    (measurable_one.indicator hS).comp (measurable_fract.comp (measurable_snd.add measurable_fst))
  have inner : ∀ a : ℝ,
      ∫⁻ x, S.indicator (1 : ℝ → ENNReal) (Int.fract (x + a)) ∂(mantLaw b μ) = mantLaw b μ S := by
    intro a
    calc ∫⁻ x, S.indicator (1 : ℝ → ENNReal) (Int.fract (x + a)) ∂(mantLaw b μ)
        = ∫⁻ y, S.indicator (1 : ℝ → ENNReal) y
            ∂((mantLaw b μ).map (fun t => Int.fract (t + a))) :=
          (lintegral_map (measurable_one.indicator hS) (measurable_fract_add a)).symm
      _ = mantLaw b μ S := by rw [lintegral_indicator_one hS, rot a]
  have outer : ∀ x : ℝ,
      ∫⁻ a, S.indicator (1 : ℝ → ENNReal) (Int.fract (x + a)) ∂unif = unif S := by
    intro x
    calc ∫⁻ a, S.indicator (1 : ℝ → ENNReal) (Int.fract (x + a)) ∂unif
        = ∫⁻ a, S.indicator (1 : ℝ → ENNReal) (Int.fract (a + x)) ∂unif := by
          simp_rw [add_comm x]
      _ = ∫⁻ y, S.indicator (1 : ℝ → ENNReal) y ∂(unif.map (fun t => Int.fract (t + x))) :=
          (lintegral_map (measurable_one.indicator hS) (measurable_fract_add x)).symm
      _ = unif S := by rw [lintegral_indicator_one hS, unif_map_rot]
  calc mantLaw b μ S = ∫⁻ _, mantLaw b μ S ∂unif := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ a, ∫⁻ x, S.indicator (1 : ℝ → ENNReal) (Int.fract (x + a)) ∂(mantLaw b μ) ∂unif := by
        simp_rw [inner]
    _ = ∫⁻ x, ∫⁻ a, S.indicator (1 : ℝ → ENNReal) (Int.fract (x + a)) ∂unif ∂(mantLaw b μ) :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ _, unif S ∂(mantLaw b μ) := by simp_rw [outer]
    _ = unif S := by rw [lintegral_const, measure_univ, mul_one]

/-- Products: if `U` obeys the logarithmic law and `V` is independent of `U` with no atom at
`0`, then `U V` obeys the logarithmic law. -/
theorem IsLogLaw.mul (hb : 1 < b) {μ ρ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] (h : IsLogLaw b μ) (hρ : ρ {0} = 0) :
    IsLogLaw b ((μ.prod ρ).map (fun p => p.1 * p.2)) := by
  have hμ0 := h.measure_zero hb
  have hm : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := measurable_fst.mul measurable_snd
  have hg : Measurable (fun q : ℝ × ℝ => Int.fract (q.1 + q.2)) :=
    measurable_fract.comp measurable_add
  rw [isLogLaw_iff hb] at h ⊢
  have hae : ∀ᵐ p ∂(μ.prod ρ), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := ({0} ×ˢ univ) ∪ (univ ×ˢ {0})) ?_ ?_
    · intro p hp
      by_cases h1 : p.1 = 0
      · exact Or.inl ⟨h1, trivial⟩
      · refine Or.inr ⟨trivial, ?_⟩
        by_contra h2
        exact hp ⟨h1, h2⟩
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hμ0, zero_mul]
      · rw [Measure.prod_prod, hρ, mul_zero]
  have e : mantLaw b ((μ.prod ρ).map (fun p => p.1 * p.2))
      = ((mantLaw b μ).prod (ρ.map (logb b))).map (fun q => Int.fract (q.1 + q.2)) := by
    unfold mantLaw
    rw [Measure.map_map (measurable_mant b) hm,
      Measure.map_prod_map μ ρ (measurable_mant b) (measurable_logb b),
      Measure.map_map hg ((measurable_mant b).prodMap (measurable_logb b))]
    apply Measure.map_congr
    filter_upwards [hae] with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
    rw [mul_comm]
    exact mant_mul hp.1 hp.2
  rw [e, h, unif_prod_map_add]

/-- Reciprocals: if `U` obeys the logarithmic law, so does `1 / U`. -/
theorem IsLogLaw.inv (hb : 1 < b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsLogLaw b μ) : IsLogLaw b (μ.map (fun x => x⁻¹)) := by
  have hi : Measurable (fun x : ℝ => x⁻¹) := measurable_inv
  have hn : Measurable (fun t : ℝ => Int.fract (-t)) := measurable_fract.comp measurable_neg
  rw [isLogLaw_iff hb] at h ⊢
  have e : mantLaw b (μ.map (fun x => x⁻¹)) = (mantLaw b μ).map (fun t => Int.fract (-t)) := by
    unfold mantLaw
    rw [Measure.map_map (measurable_mant b) hi, Measure.map_map hn (measurable_mant b)]
    refine Measure.map_congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, mant, logb_inv]
    exact Int.fract_eq_fract.2
      ⟨-⌊logb b x⌋, by rw [← Int.self_sub_floor (logb b x)]; push_cast; ring⟩
  rw [e, h, unif_map_neg]

/-- Under the logarithmic law, `mant b x` falls in `[u, v)` with probability `v - u`. -/
theorem IsLogLaw.prob_mant_Ico (hb : 1 < b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsLogLaw b μ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    μ.real (mant b ⁻¹' Ico u v) = v - u := by
  rw [isLogLaw_iff hb] at h
  have e := map_measureReal_apply (μ := μ) (measurable_mant b)
    (measurableSet_Ico (a := u) (b := v))
  rw [← e]
  change (mantLaw b μ).real (Ico u v) = v - u
  rw [h, measureReal_def, unif_apply measurableSet_Ico, Ico_inter_Ico, sup_eq_left.2 hu,
    inf_eq_left.2 hv, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]

/-- Under the logarithmic law, `r ≤ b f < s` has probability `log_b s - log_b r` when
`1 ≤ r ≤ s ≤ b`. -/
theorem IsLogLaw.prob_Ico (hb : 1 < b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsLogLaw b μ) {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ b) :
    μ.real {x | r ≤ b * frac b x ∧ b * frac b x < s} = logb b s - logb b r := by
  have hr0 : 0 < r := by linarith
  have hset : {x | r ≤ b * frac b x ∧ b * frac b x < s} =
      mant b ⁻¹' Ico (logb b r) (logb b s) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Ico, mant]
    rw [mul_frac hb, logb_le_iff_le_rpow hb hr0, lt_logb_iff_rpow_lt hb (by linarith)]
  have hv : logb b s ≤ 1 := by
    calc logb b s ≤ logb b b := logb_le_logb_of_le hb (by linarith) hs
      _ = 1 := logb_self_eq_one hb
  rw [hset, h.prob_mant_Ico hb (logb_nonneg hb hr) (logb_le_logb_of_le hb hr0 hrs) hv]

/-- Under the logarithmic law the leading digit is `d` with probability `log_b (1 + 1 / d)`. -/
theorem IsLogLaw.prob_leadDigit (hb : 1 < b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsLogLaw b μ) {d : ℕ} (hd : 1 ≤ d) (hdb : (d : ℝ) + 1 ≤ b) :
    μ.real {x | leadDigit b x = d} = logb b (1 + 1 / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hset : {x | leadDigit b x = d} = mant b ⁻¹' Ico (logb b d) (logb b (d + 1)) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mant]
    exact leadDigit_eq_iff hb x hd
  have hv : logb b (d + 1) ≤ 1 := by
    calc logb b (d + 1) ≤ logb b b := logb_le_logb_of_le hb (by positivity) hdb
      _ = 1 := logb_self_eq_one hb
  rw [hset, h.prob_mant_Ico hb (logb_nonneg hb (by exact_mod_cast hd))
    (logb_le_logb_of_le hb hd0 (by linarith)) hv, one_add_div hd0.ne',
    logb_div (by positivity) hd0.ne']

/-- Decimal leading digits: digit `d` has probability `log₁₀ (1 + 1 / d)`. -/
theorem IsLogLaw.prob_leadDigit_ten {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsLogLaw 10 μ) {d : ℕ} (hd : 1 ≤ d) (hd9 : d ≤ 9) :
    μ.real {x | leadDigit 10 x = d} = logb 10 (1 + 1 / d) :=
  h.prob_leadDigit (by norm_num) hd (by exact_mod_cast (by omega : d + 1 ≤ 10))

/-! ### Leading digits of all powers of `2` -/

/-- `log₁₀ 2` is irrational, since `2 ^ q = 10 ^ p` has no solution with `p ≥ 1`. -/
theorem irrational_logb_ten_two : Irrational (logb 10 2) := by
  rintro ⟨q, hq⟩
  have hq0 : (0 : ℝ) < q := by rw [hq]; linarith [logb_ten_two_gt]
  have hn : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hq0)
  have hmul : (q : ℝ) * q.den = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn.le
  rw [hk, hq] at hmul
  push_cast at hmul
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ q.den = 10 ^ k := by
    have h2 : Real.log ((2 : ℝ) ^ q.den) = Real.log ((10 : ℝ) ^ k) := by
      rw [Real.log_pow, Real.log_pow, ← hmul, logb, div_mul_eq_mul_div, div_mul_cancel₀ _ hl.ne']
      ring
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h2
  have hnat : 2 ^ q.den = 10 ^ k := by exact_mod_cast hpow
  have hk1 : k ≠ 0 := by
    rintro rfl
    rw [hk] at hn
    norm_num at hn
  have h5 : 5 ∣ 2 ^ q.den := by
    rw [hnat]
    exact dvd_pow (by norm_num) hk1
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
  omega

/-- Steps of a fixed size `δ` with `0 < |δ| < ε`, taken from any point, reach `[0, ε)`
modulo `1`. -/
theorem exists_fract_add_mul_lt {δ ε : ℝ} (hδ : δ ≠ 0) (hδε : |δ| < ε) (y : ℝ) :
    ∃ t : ℕ, Int.fract (y + t * δ) < ε := by
  have hy0 := Int.fract_nonneg y
  have hy1 := Int.fract_lt_one y
  have hyy := Int.self_sub_floor y
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · rw [abs_of_neg hneg] at hδε
    refine ⟨⌊Int.fract y / -δ⌋₊, ?_⟩
    have h1 := Nat.floor_le (div_nonneg hy0 (by linarith : (0 : ℝ) ≤ -δ))
    have h2 := Nat.lt_floor_add_one (Int.fract y / -δ)
    set t := ⌊Int.fract y / -δ⌋₊
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    rw [le_div_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ (by linarith)] at h2
    have : Int.fract (y + t * δ) = Int.fract y + t * δ := by
      rw [Int.fract_eq_iff]
      exact ⟨by nlinarith, by nlinarith, ⌊y⌋, by linarith⟩
    rw [this]
    nlinarith
  · rw [abs_of_pos hpos] at hδε
    rcases le_or_gt ε 1 with hε | hε
    · refine ⟨⌈(1 - Int.fract y) / δ⌉₊, ?_⟩
      have h1 := Nat.le_ceil ((1 - Int.fract y) / δ)
      have h2 := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ 1 - Int.fract y) hpos.le)
      set t := ⌈(1 - Int.fract y) / δ⌉₊
      rw [div_le_iff₀ hpos] at h1
      have h2' : ((t : ℝ) - 1) * δ < 1 - Int.fract y := by
        rw [← lt_div_iff₀ hpos]
        linarith
      have : Int.fract (y + t * δ) = Int.fract y + t * δ - 1 := by
        rw [Int.fract_eq_iff]
        exact ⟨by nlinarith, by nlinarith, ⌊y⌋ + 1, by push_cast; linarith⟩
      rw [this]
      nlinarith
    · exact ⟨0, by linarith [Int.fract_lt_one (y + ((0 : ℕ) : ℝ) * δ)]⟩

/-- For irrational `θ`, the points `y + n θ` with `n ∈ ℕ` come within any `ε > 0` of an integer
from above. -/
theorem exists_fract_add_nat_mul_lt {θ : ℝ} (hθ : Irrational θ) (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, Int.fract (y + n * θ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le θ (Nat.succ_pos N)
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
  push_cast at hjk
  have hk' : (k' : ℝ) ≠ 0 := by
    have : k' ≠ 0 := by omega
    exact_mod_cast this
  have hδ : (k' : ℝ) * θ - j ≠ 0 := by
    intro h
    apply hθ
    refine ⟨(j : ℚ) / k', ?_⟩
    push_cast
    rw [div_eq_iff hk']
    linear_combination -h
  have hNε : 1 / ((N : ℝ) + 1 + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 hN
    nlinarith
  obtain ⟨t, ht⟩ := exists_fract_add_mul_lt hδ (lt_of_le_of_lt hjk hNε) y
  refine ⟨t * k', ?_⟩
  have : y + ((t * k' : ℕ) : ℝ) * θ = (y + t * ((k' : ℝ) * θ - j)) + ((t * j : ℤ) : ℝ) := by
    push_cast
    ring
  rw [this, Int.fract_add_intCast]
  exact ht

/-- Every positive integer `a` is the leading block of digits of some power of `2`: there are
`m` and `n` with `a 10 ^ m ≤ 2 ^ n < (a + 1) 10 ^ m`. -/
theorem exists_pow_two_lead (a : ℕ) (ha : 1 ≤ a) :
    ∃ m n : ℕ, a * 10 ^ m ≤ 2 ^ n ∧ 2 ^ n < (a + 1) * 10 ^ m := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hθ0 : 0 < logb 10 2 := by linarith [logb_ten_two_gt]
  have huv : logb 10 a < logb 10 (a + 1) := logb_lt_logb (by norm_num) ha0 (by linarith)
  have hu0 : 0 ≤ logb 10 a := logb_nonneg (by norm_num) (by exact_mod_cast ha)
  obtain ⟨N, hN⟩ := exists_nat_gt (logb 10 a / logb 10 2)
  rw [div_lt_iff₀ hθ0] at hN
  obtain ⟨n, hn⟩ := exists_fract_add_nat_mul_lt irrational_logb_ten_two
    (N * logb 10 2 - logb 10 a) (sub_pos.2 huv)
  set x := N * logb 10 2 - logb 10 a + n * logb 10 2 with hx
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ n * logb 10 2 := by positivity
    linarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 hx0)
  have hfl := Int.floor_le x
  have hfr := Int.self_sub_floor x
  rw [hm] at hfl hfr
  push_cast at hfl hfr
  have hA : (m : ℝ) + logb 10 a ≤ ((N + n : ℕ) : ℝ) * logb 10 2 := by push_cast; linarith
  have hB : ((N + n : ℕ) : ℝ) * logb 10 2 < m + logb 10 (a + 1) := by push_cast; linarith
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have e1 : ∀ z : ℝ, Real.log z = logb 10 z * Real.log 10 := fun z => by
    rw [logb, div_mul_cancel₀ _ hl.ne']
  refine ⟨m, N + n, ?_, ?_⟩
  · have key : ((a : ℝ) * 10 ^ m) ≤ (2 : ℝ) ^ (N + n) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul ha0.ne' (by positivity), Real.log_pow, Real.log_pow, e1 a, e1 2]
      nlinarith [mul_le_mul_of_nonneg_right hA hl.le]
    exact_mod_cast key
  · have key : (2 : ℝ) ^ (N + n) < ((a : ℝ) + 1) * 10 ^ m := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, e1 2,
        e1 ((a : ℝ) + 1)]
      nlinarith [mul_lt_mul_of_pos_right hB hl]
    exact_mod_cast key

end TAOCP.S4_2_4
