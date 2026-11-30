/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_9

/-!
# Section 1.2.11: Asymptotic representations

The O-notation of Section 1.2.11.1 is Mathlib's `Asymptotics.IsBigO`. A statement `f n = O (g n)` as `n → ∞` is written `f =O[atTop] g`, and a statement for `z` near `0` is written with the filter `𝓝 0`. The one-way equalities of the book are stated as implications between such statements. Eqs. (12) and (13) are stated for complex `z`, as in the book, and also for real `z`.

Section 1.2.11.1, left out: the factorial power expansions (16) and (17) for a real exponent, and Eq. (15).

Section 1.2.11.2 is stated for the cases that need only integration by parts: Eqs. (1) to (3), the series (4) of the Bernoulli numbers, and the facts (5) to (9) about Bernoulli numbers and polynomials. Stirling's approximation (19) is stated in its leading term only, as `n! ~ √(2 π n) (n/e)^n`. Left out: Euler's general formula (10) with the remainder (11), the bounds (12) and (13), and the expansions (14) to (18) and the full series of (19).

Section 1.2.11.3 has the sums `P(n)`, `Q(n)` and `R(n)` of Eqs. (1) to (3) and the identity (4) that ties `Q` and `R` to `n! e^n / n^n`. Left out: the incomplete gamma function (6) with its series (7) and (8), Eq. (9), the estimates (10) to (18), Theorem A (19) and the analysis of `P(n)` from Eq. (20) on.
-/

open Filter Asymptotics Finset Topology

namespace TAOCP.S1_2_11

/-! ### 1.2.11.1: the O-notation -/

/-- Eq. (1) of Section 1.2.11.1: `H_n = ln n + γ + O(1/n)`. -/
theorem eq1 :
    (fun n : ℕ => (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hne : n ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', hne, if_false] at h1 h2
  have hlog : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    calc Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / n := by field_simp; ring
  have hpos : 0 < 1 / (n : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hpos, abs_le]
  constructor <;> linarith

/-- The sum of the first `n` squares: `1^2 + ... + n^2 = n (n + 1/2) (n + 1) / 3`, as in the display before Eq. (2) of Section 1.2.11.1. -/
theorem sum_squares (n : ℕ) :
    ∑ k ∈ range (n + 1), ((k : ℝ)) ^ 2 = n * (n + 1 / 2) * (n + 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Eq. (2) of Section 1.2.11.1: the sum of the first `n` squares is `O(n^4)`. -/
theorem eq2 :
    (fun n : ℕ => ∑ k ∈ range (n + 1), ((k : ℝ)) ^ 2) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 4) := by
  have h : (fun n : ℕ => ∑ k ∈ range (n + 1), ((k : ℝ)) ^ 2) =
      fun n : ℕ => (n : ℝ) * (n + 1 / 2) * (n + 1) / 3 := funext sum_squares
  rw [h, isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ n) (by positivity : (0:ℝ) ≤ n),
    pow_pos (by linarith : (0:ℝ) < n) 2, pow_pos (by linarith : (0:ℝ) < n) 3]

/-- Eq. (3) of Section 1.2.11.1: the sum of the first `n` squares is `O(n^3)`. -/
theorem eq3 :
    (fun n : ℕ => ∑ k ∈ range (n + 1), ((k : ℝ)) ^ 2) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 3) := by
  have h : (fun n : ℕ => ∑ k ∈ range (n + 1), ((k : ℝ)) ^ 2) =
      fun n : ℕ => (n : ℝ) * (n + 1 / 2) * (n + 1) / 3 := funext sum_squares
  rw [h, isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ n) (by positivity : (0:ℝ) ≤ n),
    pow_pos (by linarith : (0:ℝ) < n) 2, pow_pos (by linarith : (0:ℝ) < n) 3]

/-- Eq. (4) of Section 1.2.11.1: the sum of the first `n` squares is `n^3 / 3 + O(n^2)`. -/
theorem eq4 :
    (fun n : ℕ => ∑ k ∈ range (n + 1), ((k : ℝ)) ^ 2 - (n : ℝ) ^ 3 / 3) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  have h : (fun n : ℕ => ∑ k ∈ range (n + 1), ((k : ℝ)) ^ 2 - (n : ℝ) ^ 3 / 3) =
      fun n : ℕ => (n : ℝ) ^ 2 / 2 + n / 6 := by
    funext n; rw [sum_squares]; ring
  rw [h, isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  nlinarith

/-- A polynomial of degree at most `m` is `O(n^m)`, the fact proved after Eq. (4) of Section 1.2.11.1. -/
theorem poly_isBigO (P : Polynomial ℝ) (m : ℕ) (h : P.natDegree ≤ m) :
    (fun x : ℝ => P.eval x) =O[atTop] (fun x : ℝ => x ^ m) := by
  have := Polynomial.isBigO_atTop_of_degree_le (P := P) (Q := (Polynomial.X : Polynomial ℝ) ^ m)
    (by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_le_natDegree).trans (by exact_mod_cast h))
  simpa using this

section OneWay

variable {f g h : ℕ → ℝ}

/-- Eq. (5) of Section 1.2.11.1: `f(n) = O(f(n))`. -/
theorem eq5 : f =O[atTop] f := isBigO_refl f atTop

/-- Eq. (6) of Section 1.2.11.1: a constant multiple of an `O(f(n))` quantity is again `O(f(n))`. -/
theorem eq6 (c : ℝ) (hg : g =O[atTop] f) : (fun n => c * g n) =O[atTop] f := hg.const_mul_left c

/-- Eq. (7) of Section 1.2.11.1: the sum of two `O(f(n))` quantities is `O(f(n))`. -/
theorem eq7 (hg : g =O[atTop] f) (hh : h =O[atTop] f) : (fun n => g n + h n) =O[atTop] f :=
  hg.add hh

/-- Eq. (8) of Section 1.2.11.1: `O(O(f(n))) = O(f(n))`. -/
theorem eq8 (hg : g =O[atTop] h) (hh : h =O[atTop] f) : g =O[atTop] f := hg.trans hh

/-- Eq. (9) of Section 1.2.11.1: the product of an `O(f(n))` and an `O(g(n))` quantity is `O(f(n) g(n))`. -/
theorem eq9 {f₁ f₂ g₁ g₂ : ℕ → ℝ} (h₁ : g₁ =O[atTop] f₁) (h₂ : g₂ =O[atTop] f₂) :
    (fun n => g₁ n * g₂ n) =O[atTop] (fun n => f₁ n * f₂ n) := h₁.mul h₂

/-- Eq. (10) of Section 1.2.11.1: `O(f(n) g(n)) = f(n) O(g(n))`. Read as a one-way equality: a quantity that is `O(f(n) g(n))` is, for all large `n`, `f(n)` times a quantity that is `O(g(n))`. -/
theorem eq10 (hk : h =O[atTop] (fun n => f n * g n)) :
    ∃ k : ℕ → ℝ, k =O[atTop] g ∧ h =ᶠ[atTop] fun n => f n * k n := by
  obtain ⟨φ, hφ, he⟩ := isBigO_iff_exists_eq_mul.1 hk
  refine ⟨fun n => φ n * g n, ?_, ?_⟩
  · have h1 : φ =O[atTop] (fun _ => (1 : ℝ)) := hφ.isBigO_one ℝ
    simpa using h1.mul (isBigO_refl g atTop)
  · filter_upwards [he] with n hn
    rw [hn]
    simp only [Pi.mul_apply]
    ring

/-- The reverse of Eq. (10) of Section 1.2.11.1, a case of Eq. (9): `f(n) O(g(n))` is `O(f(n) g(n))`. -/
theorem eq10_rev (hg : g =O[atTop] h) : (fun n => f n * g n) =O[atTop] (fun n => f n * h n) :=
  (isBigO_refl f atTop).mul hg

end OneWay

/-- Eq. (11) of Section 1.2.11.1: if the power series `∑ a_k z^k` converges at some `z₀ ≠ 0`, then near `z = 0` its sum is `a_0 + a_1 z + ... + a_m z^m + O(z^(m+1))`. -/
theorem eq11 (a : ℕ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hs : Summable fun k => a k * z₀ ^ k) (m : ℕ) :
    (fun z : ℂ => (∑' k, a k * z ^ k) - ∑ k ∈ range (m + 1), a k * z ^ k) =O[𝓝 0]
      (fun z : ℂ => z ^ (m + 1)) := by
  set p := FormalMultilinearSeries.ofScalars ℂ a with hp
  have hr : ((‖z₀‖₊ : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    have := hs.tendsto_atTop_zero.norm
    simpa [hp, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using this
  have hpos : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (nnNorm_pos.2 hz₀)) hr
  have h := (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt.isBigO_sub_partialSum_pow (m + 1)
  have h2 : (fun y : ℂ => ‖y‖ ^ (m + 1)) =O[𝓝 0] (fun y : ℂ => y ^ (m + 1)) := by
    simp_rw [← norm_pow]
    exact (isBigO_refl _ _).norm_left
  refine (h.trans h2).congr_left fun z => ?_
  simp only [hp, FormalMultilinearSeries.sum, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]

/-- Eq. (12) of Section 1.2.11.1: `e^z = 1 + z + ... + z^m / m! + O(z^(m+1))` for complex `z` near `0`. -/
theorem eq12 (m : ℕ) :
    (fun z : ℂ => Complex.exp z - ∑ k ∈ range (m + 1), z ^ k / (k.factorial : ℂ)) =O[𝓝 0]
      (fun z : ℂ => z ^ (m + 1)) := by
  rw [isBigO_iff]
  refine ⟨((m + 1).succ : ℝ) * (((m + 1).factorial : ℝ) * (m + 1 : ℕ))⁻¹, ?_⟩
  have : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    simpa using hz
  filter_upwards [this] with z hz
  have := Complex.exp_bound hz (Nat.succ_pos m)
  rw [norm_pow]
  calc _ ≤ ‖z‖ ^ (m + 1) * (((m + 1).succ : ℝ) * (((m + 1).factorial : ℝ) * (m + 1 : ℕ))⁻¹) :=
        this
    _ = _ := by ring

/-- Eq. (12) of Section 1.2.11.1 for real `z` near `0`. -/
theorem eq12_real (m : ℕ) :
    (fun z : ℝ => Real.exp z - ∑ k ∈ range (m + 1), z ^ k / (k.factorial : ℝ)) =O[𝓝 0]
      (fun z : ℝ => z ^ (m + 1)) := by
  rw [isBigO_iff]
  refine ⟨((m + 1).succ : ℝ) / (((m + 1).factorial : ℝ) * (m + 1)), ?_⟩
  have : ∀ᶠ z : ℝ in 𝓝 0, |z| ≤ 1 := by
    have := Metric.closedBall_mem_nhds (0 : ℝ) one_pos
    filter_upwards [this] with z hz
    simpa using hz
  filter_upwards [this] with z hz
  have := Real.exp_bound hz (Nat.succ_pos m)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc _ ≤ |z| ^ (m + 1) * (((m + 1).succ : ℝ) / (((m + 1).factorial : ℝ) * (m + 1))) := by
        simpa using this
    _ = _ := by ring

/-- Eq. (13) of Section 1.2.11.1: `ln(1 + z) = z - z^2 / 2 + ... + (-1)^(m+1) z^m / m + O(z^(m+1))` for complex `z` near `0`, with the principal logarithm. The term of index `i` in the sum is `(-1)^i z^(i+1) / (i+1)`. -/
theorem eq13 (m : ℕ) :
    (fun z : ℂ => Complex.log (1 + z) - ∑ i ∈ range m, (-1 : ℂ) ^ i * z ^ (i + 1) / (i + 1)) =O[𝓝 0]
      (fun z : ℂ => z ^ (m + 1)) := by
  rw [isBigO_iff]
  refine ⟨2, ?_⟩
  have : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ 1 / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    simpa using hz
  filter_upwards [this] with z hz
  have hz1 : ‖z‖ < 1 := by linarith
  have key := Complex.norm_log_sub_logTaylor_le m hz1
  have hT : Complex.logTaylor (m + 1) z = ∑ i ∈ range m, (-1 : ℂ) ^ i * z ^ (i + 1) / (i + 1) := by
    rw [Complex.logTaylor, sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [hT] at key
  have hb : ‖z‖ ^ (m + 1) * (1 - ‖z‖)⁻¹ / ((m : ℝ) + 1) ≤ 2 * ‖z‖ ^ (m + 1) := by
    have h0 : 0 ≤ ‖z‖ ^ (m + 1) := by positivity
    have h1 : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h2 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc ‖z‖ ^ (m + 1) * (1 - ‖z‖)⁻¹ / ((m : ℝ) + 1) ≤ ‖z‖ ^ (m + 1) * (1 - ‖z‖)⁻¹ :=
          div_le_self (by positivity) h2
      _ ≤ ‖z‖ ^ (m + 1) * 2 := mul_le_mul_of_nonneg_left h1 h0
      _ = 2 * ‖z‖ ^ (m + 1) := by ring
  rw [norm_pow]
  exact key.trans hb

/-- Eq. (14) of Section 1.2.11.1: `(1 + z)^α = 1 + α z + ... + C(α, m) z^m + O(z^(m+1))` for real `α` and real `z` near `0`. -/
theorem eq14 (α : ℝ) (m : ℕ) :
    (fun z : ℝ => (1 + z) ^ α - ∑ k ∈ range (m + 1), Ring.choose α k * z ^ k) =O[𝓝 0]
      (fun z : ℝ => z ^ (m + 1)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasFPowerSeriesAt.isBigO_sub_partialSum_pow
    (m + 1)
  have h2 : (fun y : ℝ => ‖y‖ ^ (m + 1)) =O[𝓝 0] (fun y : ℝ => y ^ (m + 1)) := by
    simp_rw [← norm_pow]
    exact (isBigO_refl _ _).norm_left
  refine (h.trans h2).congr_left fun z => ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum, binomialSeries_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- Eq. (13) of Section 1.2.11.1 for real `z` near `0`. -/
theorem eq13_real (m : ℕ) :
    (fun z : ℝ => Real.log (1 + z) - ∑ i ∈ range m, (-1 : ℝ) ^ i * z ^ (i + 1) / (i + 1)) =O[𝓝 0]
      (fun z : ℝ => z ^ (m + 1)) := by
  rw [isBigO_iff]
  refine ⟨2, ?_⟩
  have : ∀ᶠ z : ℝ in 𝓝 0, |z| ≤ 1 / 2 := by
    have := Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [this] with z hz
    simpa using hz
  filter_upwards [this] with z hz
  have hz1 : |-z| < 1 := by rw [abs_neg]; linarith
  have key := Real.abs_log_sub_add_sum_range_le hz1 m
  rw [abs_neg] at key
  have hs : ∑ i ∈ range m, (-z) ^ (i + 1) / ((i : ℝ) + 1) =
      -∑ i ∈ range m, (-1 : ℝ) ^ i * z ^ (i + 1) / (i + 1) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_pow z (i + 1), pow_succ (-1 : ℝ) i]
    ring
  rw [sub_neg_eq_add, hs] at key
  have hb : |z| ^ (m + 1) / (1 - |z|) ≤ 2 * |z| ^ (m + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |z| ^ (m + 1) := by positivity
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc |Real.log (1 + z) - ∑ i ∈ range m, (-1 : ℝ) ^ i * z ^ (i + 1) / (i + 1)|
      = |-∑ i ∈ range m, (-1 : ℝ) ^ i * z ^ (i + 1) / (i + 1) + Real.log (1 + z)| := by
        rw [sub_eq_neg_add]
    _ ≤ _ := key.trans hb

/-- Eq. (18) of Section 1.2.11.1: `n^(1/n) = 1 + ln n / n + O((ln n / n)^2)`. -/
theorem eq18 :
    (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ)) - 1 - Real.log n / n) =O[atTop]
      (fun n : ℕ => (Real.log n / n) ^ 2) := by
  have ht : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h12 := (eq12_real 1).comp_tendsto ht
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / (n : ℝ)) = Real.exp (Real.log n / n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_def_of_pos this]
    congr 1
    ring
  have h12' : (fun n : ℕ => Real.exp (Real.log n / n) - 1 - Real.log n / n) =O[atTop]
      (fun n : ℕ => (Real.log n / n) ^ 2) := by
    refine h12.congr_left (fun n => ?_)
    simp [Finset.sum_range_succ]
    ring
  exact h12'.congr' (hev.mono fun n hn => by dsimp only; rw [hn]) EventuallyEq.rfl

/-- Eq. (19) of Section 1.2.11.1: `n (n^(1/n) - 1) = ln n + O((ln n)^2 / n)`. -/
theorem eq19 :
    (fun n : ℕ => (n : ℝ) * ((n : ℝ) ^ (1 / (n : ℝ)) - 1) - Real.log n) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ 2 / n) := by
  have h := (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul eq18
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp

/-- Eq. (20) of Section 1.2.11.1: `g(n) = Ω(f(n))` means that `|g(n)| ≥ L |f(n)|` for some `L > 0` and all large `n`. -/
def IsOmega (g f : ℕ → ℝ) : Prop := ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, L * ‖f n‖ ≤ ‖g n‖

/-- Exercise 13 of Section 1.2.11.1 as a statement: `g(n) = Ω(f(n))` if and only if `f(n) = O(g(n))`. -/
theorem isOmega_iff (g f : ℕ → ℝ) : IsOmega g f ↔ f =O[atTop] g := by
  constructor
  · rintro ⟨L, hL, h⟩
    rw [isBigO_iff]
    refine ⟨1 / L, ?_⟩
    filter_upwards [h] with n hn
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL]
    linarith
  · intro h
    obtain ⟨c, hc, hw⟩ := h.exists_pos
    refine ⟨1 / c, by positivity, ?_⟩
    filter_upwards [hw.bound] with n hn
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc]
    linarith

/-- Eq. (21) of Section 1.2.11.1: `g(n) = Θ(f(n))` holds exactly when `g(n) = O(f(n))` and `g(n) = Ω(f(n))`. -/
theorem eq21 (g f : ℕ → ℝ) : g =Θ[atTop] f ↔ g =O[atTop] f ∧ IsOmega g f := by
  rw [isOmega_iff]
  exact ⟨fun h => ⟨h.isBigO, h.isBigO_symm⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ### 1.2.11.2: Euler's summation formula -/

/-- Eq. (1) of Section 1.2.11.2: the fractional part `{x}` is `x - ⌊x⌋`. -/
theorem fract_eq (x : ℝ) : Int.fract x = x - ⌊x⌋ := rfl

/-- On an open interval `(k, k + 1)`, the fractional part of `x` is `x - k`. -/
theorem fract_eq_sub_nat (k : ℕ) {x : ℝ} (h : x ∈ Set.uIoo (k : ℝ) ((k : ℝ) + 1)) :
    Int.fract x = x - k := by
  rw [Set.uIoo_of_le (by linarith)] at h
  have : ⌊x⌋ = (k : ℤ) := Int.floor_eq_iff.2 ⟨by simpa using h.1.le, by simpa using h.2⟩
  rw [fract_eq, this]
  simp

/-- Eq. (2) of Section 1.2.11.2: integration by parts over `[k, k+1]`. -/
theorem eq2_euler (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (k : ℕ) :
    ∫ x in (k : ℝ)..(k : ℝ) + 1, (Int.fract x - 1 / 2) * deriv f x =
      (f ((k : ℝ) + 1) + f k) / 2 - ∫ x in (k : ℝ)..(k : ℝ) + 1, f x := by
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hc : Continuous f := hf.continuous
  have h1 : ∫ x in (k : ℝ)..(k : ℝ) + 1, (Int.fract x - 1 / 2) * deriv f x =
      ∫ x in (k : ℝ)..(k : ℝ) + 1, (x - k - 1 / 2) * deriv f x := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    simp only [fract_eq_sub_nat k hx]
  rw [h1]
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (k : ℝ)) (b := (k : ℝ) + 1)
    (u := fun x => x - k - 1 / 2) (u' := fun _ => (1 : ℝ)) (v := f) (v' := deriv f)
    (fun x _ => ((hasDerivAt_id x).sub_const _).sub_const _)
    (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
    (by simp) (hd.intervalIntegrable _ _)
  rw [this]
  simp only [one_mul]
  ring

/-- Eq. (3) of Section 1.2.11.2: Euler's formula with the first correction term,
`∑_{1 ≤ k < n} f(k) = ∫_1^n f - (f(n) - f(1)) / 2 + ∫_1^n B_1({x}) f'(x) dx`, where `B_1(y) = y - 1/2`. -/
theorem eq3_euler (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, f k =
      (∫ x in (1 : ℝ)..n, f x) - (f n - f 1) / 2 +
        ∫ x in (1 : ℝ)..n, (Int.fract x - 1 / 2) * deriv f x := by
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hc : Continuous f := hf.continuous
  have hi : ∀ k : ℕ, IntervalIntegrable (fun x => (Int.fract x - 1 / 2) * deriv f x) MeasureTheory.volume
      (k : ℝ) ((k : ℝ) + 1) := by
    intro k
    have : IntervalIntegrable (fun x => (x - k - 1 / 2) * deriv f x) MeasureTheory.volume
        (k : ℝ) ((k : ℝ) + 1) :=
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) _ _)
    refine this.congr_uIoo ?_
    intro x hx
    simp only [fract_eq_sub_nat k hx]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    have hint : ∀ a b : ℕ, 1 ≤ a → a ≤ b → IntervalIntegrable
        (fun x => (Int.fract x - 1 / 2) * deriv f x) MeasureTheory.volume (a : ℝ) (b : ℝ) := by
      intro a b ha hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hb ihb =>
        have := (ihb).trans (hi b)
        push_cast
        exact this
    have e1 := intervalIntegral.integral_add_adjacent_intervals (f := f) (a := (1 : ℝ)) (b := n)
      (c := (n : ℝ) + 1) (μ := MeasureTheory.volume) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    have e2 := intervalIntegral.integral_add_adjacent_intervals
      (f := fun x => (Int.fract x - 1 / 2) * deriv f x) (a := (1 : ℝ)) (b := n)
      (c := (n : ℝ) + 1) (by simpa using hint 1 n le_rfl hn) (hi n)
    have e3 := eq2_euler f hf n
    push_cast
    linarith

/-! Bernoulli numbers and polynomials, Eqs. (4) to (9) of Section 1.2.11.2. -/

/-- Eq. (4) of Section 1.2.11.2: `z / (e^z - 1) = ∑ B_k z^k / k!`. Stated without division: the series of `B_k / k!` times `e^z - 1` is `z`. This is Eq. (29) of Section 1.2.9. -/
theorem eq4_bernoulli :
    TAOCP.egf (fun k => (_root_.bernoulli k : ℚ)) * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
  TAOCP.S1_2_9.eq29

/-- Eq. (5) of Section 1.2.11.2: the first Bernoulli numbers. -/
theorem eq5_bernoulli :
    _root_.bernoulli 0 = 1 ∧ _root_.bernoulli 1 = -1 / 2 ∧ _root_.bernoulli 2 = 1 / 6 ∧
      _root_.bernoulli 3 = 0 ∧ _root_.bernoulli 4 = -1 / 30 := by
  refine ⟨bernoulli_zero, bernoulli_one, ?_, ?_, ?_⟩
  · rw [bernoulli_two]; norm_num
  · exact bernoulli_eq_zero_of_odd (by decide) (by decide)
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

/-- Eq. (6) of Section 1.2.11.2: the Bernoulli numbers with odd index above 1 vanish. -/
theorem eq6_bernoulli (n : ℕ) (h : Odd n) (hn : 1 < n) : _root_.bernoulli n = 0 :=
  bernoulli_eq_zero_of_odd h hn

/-- Eq. (7) of Section 1.2.11.2: `∑_k C(n, k) B_k = B_n + [n = 1]`. -/
theorem eq7_bernoulli (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * _root_.bernoulli k =
      _root_.bernoulli n + if n = 1 then 1 else 0 := by
  rw [Finset.sum_range_succ, sum_bernoulli]
  simp
  ring

/-- Eq. (8) of Section 1.2.11.2: the Bernoulli polynomial `B_m(x) = ∑_k C(m, k) B_k x^(m-k)`. The exponent `m - k` has `k ≤ m` on the range of the sum, so it does not truncate. -/
theorem eq8_bernoulli (m : ℕ) (x : ℚ) :
    (Polynomial.bernoulli m).eval x =
      ∑ k ∈ range (m + 1), (m.choose k : ℚ) * _root_.bernoulli k * x ^ (m - k) := by
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_monomial]
  ring

/-- Eq. (9) of Section 1.2.11.2: `B_(m+1)'(x) = (m + 1) B_m(x)`. -/
theorem eq9_bernoulli (m : ℕ) :
    Polynomial.derivative (Polynomial.bernoulli (m + 1)) = (m + 1) * Polynomial.bernoulli m :=
  Polynomial.derivative_bernoulli_add_one m

/-- The remark after Eq. (8) of Section 1.2.11.2: for `m ≥ 2`, `B_m(1) = B_m = B_m(0)`. -/
theorem bernoulli_poly_zero_one (m : ℕ) (hm : 2 ≤ m) :
    (Polynomial.bernoulli m).eval 1 = _root_.bernoulli m ∧
      (Polynomial.bernoulli m).eval 0 = _root_.bernoulli m := by
  refine ⟨?_, Polynomial.bernoulli_eval_zero m⟩
  rw [Polynomial.bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one (by omega)]

/-- Eq. (19) of Section 1.2.11.2, leading term only (Stirling's approximation): `n! ~ √(2 π n) (n/e)^n`, that is, the ratio tends to `1`. -/
theorem eq19_stirling :
    (fun n : ℕ => (n.factorial : ℝ)) ~[atTop]
      fun n : ℕ => Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
  refine Stirling.factorial_isEquivalent_stirling.congr_right ?_
  filter_upwards with n
  rw [mul_right_comm 2 (n : ℝ) Real.pi]

/-! ### 1.2.11.3: some asymptotic calculations -/

/-- Eq. (1) of Section 1.2.11.3: `P(n) = ∑_(k=0)^n (n-k)^k (n-k)! / n!`. The subtraction `n - k` has `k ≤ n` on the range of the sum, so it does not truncate. -/
noncomputable def P (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), ((n - k : ℕ) : ℝ) ^ k * ((n - k).factorial : ℝ) / (n.factorial : ℝ)

/-- Eq. (2) of Section 1.2.11.3: `Q(n) = ∑_(k=1)^n n! / ((n-k)! n^k)`. The quotient `n! / (n-k)!` is `n.descFactorial k`, which is exact. -/
noncomputable def Q (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (n.descFactorial k : ℝ) / (n : ℝ) ^ k

/-- Eq. (3) of Section 1.2.11.3: `R(n) = ∑_(k ≥ 0) n! n^k / (n+k)!`. -/
noncomputable def R (n : ℕ) : ℝ := ∑' k : ℕ, (n.factorial : ℝ) * (n : ℝ) ^ k / ((n + k).factorial : ℝ)

/-- A check of Eq. (1) of Section 1.2.11.3: `P(2) = 3/2`. -/
theorem P_two : P 2 = 3 / 2 := by
  norm_num [P, Finset.sum_range_succ, Nat.factorial]

/-- A check of Eq. (2) of Section 1.2.11.3: `Q(2) = 3/2`. -/
theorem Q_two : Q 2 = 3 / 2 := by
  have : Icc 1 2 = {1, 2} := by decide
  rw [Q, this]
  norm_num [Nat.descFactorial]

/-- Eq. (4) of Section 1.2.11.3: `Q(n) + R(n) = n! e^n / n^n`, for `n ≥ 1`. -/
theorem eq4_QR (n : ℕ) (hn : 1 ≤ n) :
    Q n + R n = (n.factorial : ℝ) * Real.exp n / (n : ℝ) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnn : (n : ℝ) ^ n ≠ 0 := by positivity
  set a : ℕ → ℝ := fun j => (n : ℝ) ^ j / (j.factorial : ℝ) with ha
  have hexp : HasSum a (Real.exp n) := by
    have := NormedSpace.expSeries_div_hasSum_exp (n : ℝ)
    simpa [Real.exp_eq_exp_ℝ, ha] using this
  -- the tail
  have htail : HasSum (fun k => a (k + n)) (Real.exp n - ∑ j ∈ range n, a j) :=
    (hasSum_nat_add_iff' n).2 hexp
  have hR : R n = (n.factorial : ℝ) / (n : ℝ) ^ n * (Real.exp n - ∑ j ∈ range n, a j) := by
    rw [R, ← htail.tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [ha]
    rw [show k + n = n + k by ring, pow_add]
    field_simp
  -- the head
  have hQ : Q n = (n.factorial : ℝ) / (n : ℝ) ^ n * ∑ j ∈ range n, a j := by
    rw [Q, Finset.mul_sum]
    have hIcc : Icc 1 n = Ico 1 (n + 1) := rfl
    rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_range_reflect]
    apply Finset.sum_congr (by simp)
    intro j hj
    rw [Finset.mem_range] at hj
    have hk : 1 ≤ n - 1 - j + 1 := by omega
    have e1 : 1 + (n - 1 - j) = n - j := by omega
    simp only [ha, e1]
    have hle : n - j ≤ n := Nat.sub_le n j
    have hfac := Nat.factorial_mul_descFactorial hle
    have hfac' : (n.descFactorial (n - j) : ℝ) = (n.factorial : ℝ) / ((n - (n - j)).factorial : ℝ) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (by rw [mul_comm]; exact hfac : n.descFactorial (n - j) * (n - (n - j)).factorial = n.factorial)
    have e2 : n - (n - j) = j := by omega
    rw [hfac', e2]
    have : (n : ℝ) ^ n = (n : ℝ) ^ (n - j) * (n : ℝ) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    field_simp
  rw [hQ, hR]
  field_simp
  ring

end TAOCP.S1_2_11
