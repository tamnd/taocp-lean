/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.7: manipulation of power series

The section treats a power series as the list of its first `n` coefficients and gives rules that
compute each output coefficient from the inputs seen so far. This file states those rules as
functions on lists and proves them against Mathlib's `PowerSeries`.

* `coeffs n φ` is the list `[φ₀, …, φₙ₋₁]`, and `online step n` runs a rule that produces one
  coefficient per step; `online_eq` says such a rule is correct when each step is.
* Multiplication by the convolution (2): `mulL`, with `mulL_eq` and `mulL_coeffs`.
* Division by a series with `V₀ ≠ 0` by the recurrence (3): `divL`, with `divL_eq` and
  `divL_coeffs` against `U * V⁻¹` in `K⟦X⟧`.
* Powers by Euler's rule (9), which comes from `W' V = α W V'`: `powNext` and `powL`.
  `coeff_succ_of_ode` derives (9) from the differential equation, and `powL_eq` proves the rule
  for every solution with `W₀ = 1`. The equation holds for natural powers (`ode_pow`), for
  `q`th roots of `V^p` (`ode_of_pow_eq`) and for their inverses (`ode_of_pow_mul_pow_eq_one`),
  which gives `powL_natPow`, `powL_root`, `powL_root_inv` and `powL_neg_one`. With `α = -1` the
  rule is the division rule with `U = 1` (`powL_neg_one_eq_divL`).
* Reversion, the example `z = t - t²`: the series `catRev` with Catalan coefficients solves it
  (`catRev_sub_sq`, `subst_catRev`), is the only solution with `t(0) = 0` (`eq_catRev`), is
  Mathlib's compositional inverse (`catRev_eq_substInv`), and satisfies Lagrange's formula (12)
  (`lagrange_catRev`); `coeff_five_catRev` is the value `W₅ = 14`, and
  `coeff_reversion_sub_sq` is the case `m = 2` of exercise 7.

Left out: the algorithms in the book's step-by-step form (Algorithm L for reversion, Algorithm T
and Algorithm N), their operation counts, Lagrange's formula for a general series (only the
example is proved), Horner's rule for composition, fast composition, and Schröder's functional
equations. Exponents `α` that are not rational are not treated.
-/

open Finset PowerSeries

namespace TAOCP.S4_7

section Lists

variable {K : Type*} [CommRing K]

/-- The first `n` coefficients `[φ₀, …, φₙ₋₁]` of a power series. -/
noncomputable def coeffs (n : ℕ) (φ : K⟦X⟧) : List K := (List.range n).map fun i => coeff i φ

@[simp]
theorem length_coeffs (n : ℕ) (φ : K⟦X⟧) : (coeffs n φ).length = n := by
  simp [coeffs]

theorem coeffs_succ (n : ℕ) (φ : K⟦X⟧) : coeffs (n + 1) φ = coeffs n φ ++ [coeff n φ] := by
  simp [coeffs, List.range_succ]

theorem getD_coeffs {n k : ℕ} (φ : K⟦X⟧) (h : k < n) : (coeffs n φ).getD k 0 = coeff k φ := by
  simp [coeffs, List.getD_eq_getElem?_getD, h]

/-- Two power series agree in their first `n` coefficients exactly when their lists `coeffs n`
are equal. -/
theorem coeffs_eq_iff {n : ℕ} {φ ψ : K⟦X⟧} :
    coeffs n φ = coeffs n ψ ↔ ∀ k < n, coeff k φ = coeff k ψ := by
  simp [coeffs, List.map_inj_left]

/-- An online rule: `step w` computes the next coefficient from the list `w` of the coefficients
found so far, and `online step n` is the list of the first `n` outputs. -/
def online (step : List K → K) : ℕ → List K
  | 0 => []
  | n + 1 => online step n ++ [step (online step n)]

/-- An online rule produces the coefficients of `W` as soon as each step, applied to the correct
earlier coefficients, gives the next one. -/
theorem online_eq {step : List K → K} {W : K⟦X⟧} {n : ℕ}
    (h : ∀ m < n, step (coeffs m W) = coeff m W) : online step n = coeffs n W := by
  induction n with
  | zero => rfl
  | succ n ih => rw [online, ih (fun m hm => h m (by omega)), h n (by omega), coeffs_succ]

/-! ### Multiplication, Eq. (2) -/

/-- The first `n` coefficients of a product by the convolution rule (2):
`Wₖ = U₀ Vₖ + U₁ Vₖ₋₁ + ⋯ + Uₖ V₀`. -/
def mulL (n : ℕ) (u v : List K) : List K :=
  (List.range n).map fun k => ∑ j ∈ range (k + 1), u.getD j 0 * v.getD (k - j) 0

/-- The convolution rule gives the coefficients of the product in `K⟦X⟧`. Only the first `n`
entries of `u` and `v` are read. -/
theorem mulL_eq {n : ℕ} {u v : List K} {U V : K⟦X⟧} (hu : ∀ k < n, u.getD k 0 = coeff k U)
    (hv : ∀ k < n, v.getD k 0 = coeff k V) : mulL n u v = coeffs n (U * V) := by
  unfold mulL coeffs
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i U * coeff j V)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hu j (by omega), hv (k - j) (by omega)]

theorem mulL_coeffs (n : ℕ) (U V : K⟦X⟧) : mulL n (coeffs n U) (coeffs n V) = coeffs n (U * V) :=
  mulL_eq (fun _ hk => getD_coeffs U hk) (fun _ hk => getD_coeffs V hk)

end Lists

/-! ### Division, Eq. (3) -/

section Division

variable {K : Type*} [Field K]

/-- One step of the division rule (3): with `w = [W₀, …, Wₙ₋₁]`, the next coefficient is
`Wₙ = (Uₙ - W₀ Vₙ - W₁ Vₙ₋₁ - ⋯ - Wₙ₋₁ V₁) / V₀`. -/
def divNext (u v w : List K) : K :=
  (u.getD w.length 0 - ∑ k ∈ range w.length, w.getD k 0 * v.getD (w.length - k) 0) / v.getD 0 0

/-- The first `n` coefficients of `U / V` by the online rule (3). -/
def divL (n : ℕ) (u v : List K) : List K := online (divNext u v) n

/-- The division rule (3) gives the coefficients of `U * V⁻¹` in `K⟦X⟧` when `V₀ ≠ 0`. The rule is
online: only the first `n` entries of `u` and `v` are read. -/
theorem divL_eq {n : ℕ} {u v : List K} {U V : K⟦X⟧} (hV : constantCoeff V ≠ 0)
    (hu : ∀ k < n, u.getD k 0 = coeff k U) (hv : ∀ k < n, v.getD k 0 = coeff k V) :
    divL n u v = coeffs n (U * V⁻¹) := by
  refine online_eq fun m hm => ?_
  set W := U * V⁻¹
  have hU : U = W * V := by
    simp only [W, mul_assoc, PowerSeries.inv_mul_cancel _ hV, mul_one]
  have e : coeff m U = ∑ k ∈ range m, coeff k W * coeff (m - k) V + coeff m W * coeff 0 V := by
    rw [hU, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i W * coeff j V), Finset.sum_range_succ, Nat.sub_self]
  have h0 : coeff 0 V ≠ 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
  unfold divNext
  rw [length_coeffs, hu m hm, hv 0 (by omega), e]
  have s : ∑ k ∈ range m, (coeffs m W).getD k 0 * v.getD (m - k) 0 =
      ∑ k ∈ range m, coeff k W * coeff (m - k) V :=
    Finset.sum_congr rfl fun k hk => by
      rw [getD_coeffs W (Finset.mem_range.1 hk), hv (m - k) (by omega)]
  rw [s]
  field_simp
  ring

theorem divL_coeffs (n : ℕ) (U V : K⟦X⟧) (hV : constantCoeff V ≠ 0) :
    divL n (coeffs n U) (coeffs n V) = coeffs n (U * V⁻¹) :=
  divL_eq hV (fun _ hk => getD_coeffs U hk) (fun _ hk => getD_coeffs V hk)

end Division

/-! ### Powers by Euler's rule, Eq. (9) -/

section Euler

variable {K : Type*} [Field K] [CharZero K]

/-- One step of Euler's rule (9) for `W = V^α` when `V₀ = 1`. The first coefficient is `W₀ = 1`.
With `w = [W₀, …, Wₘ]` the next coefficient is
`Wₘ₊₁ = ∑_{k=1}^{m+1} ((α + 1) k / (m + 1) - 1) Vₖ Wₘ₊₁₋ₖ`; the pair `p` of the sum below is
`(m + 1 - k, k - 1)`. -/
def powNext (α : K) (v w : List K) : K :=
  match w.length with
  | 0 => 1
  | m + 1 => ∑ p ∈ antidiagonal m,
      ((α + 1) * (p.2 + 1) / (m + 1) - 1) * v.getD (p.2 + 1) 0 * w.getD p.1 0

/-- The first `n` coefficients of `V^α` by Euler's online rule (9). -/
def powL (α : K) (n : ℕ) (v : List K) : List K := online (powNext α v) n

/-- Equating the coefficients of `z^m` in Eq. (7), `W' V = α W V'`, gives rule (9) for
`Wₘ₊₁`. -/
theorem coeff_succ_of_ode {α : K} {V W : K⟦X⟧} (hV : constantCoeff V = 1)
    (h : d⁄dX W * V = C α * W * d⁄dX V) (m : ℕ) :
    coeff (m + 1) W = ∑ p ∈ antidiagonal m,
      ((α + 1) * (p.2 + 1) / (m + 1) - 1) * coeff (p.2 + 1) V * coeff p.1 W := by
  have e := congrArg (coeff m) h
  rw [coeff_mul, mul_assoc, coeff_C_mul, coeff_mul] at e
  simp only [coeff_derivative] at e
  have hV0 : coeff 0 V = 1 := by rwa [coeff_zero_eq_constantCoeff_apply]
  have h1 := Finset.Nat.sum_antidiagonal_succ (n := m)
    (f := fun p => (p.1 : K) * coeff p.1 W * coeff p.2 V)
  have h2 := Finset.Nat.sum_antidiagonal_succ' (n := m)
    (f := fun p => (p.1 : K) * coeff p.1 W * coeff p.2 V)
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, hV0, mul_one]
    at h1 h2
  have shift : ∑ p ∈ antidiagonal m, coeff (p.1 + 1) W * ((p.1 : K) + 1) * coeff p.2 V =
      (m + 1) * coeff (m + 1) W +
        ∑ p ∈ antidiagonal m, (p.1 : K) * coeff p.1 W * coeff (p.2 + 1) V := by
    rw [← h2, h1]
    exact Finset.sum_congr rfl fun p _ => by ring
  have t : ∀ p ∈ antidiagonal m, (m + 1 : K) *
      (((α + 1) * (p.2 + 1) / (m + 1) - 1) * coeff (p.2 + 1) V * coeff p.1 W) =
      α * (coeff p.1 W * (coeff (p.2 + 1) V * ((p.2 : K) + 1))) -
        (p.1 : K) * coeff p.1 W * coeff (p.2 + 1) V := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hm : (m : K) = p.1 + p.2 := by exact_mod_cast hp.symm
    have hne : (p.1 : K) + p.2 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p.1 + p.2)
    rw [hm]
    field_simp
    ring
  have hm : (m + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  refine mul_left_cancel₀ hm ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl t, Finset.sum_sub_distrib, ← Finset.mul_sum, ← e,
    shift]
  ring

/-- Euler's rule computes the coefficients of every `W` with `W₀ = 1` that satisfies Eq. (7),
`W' V = α W V'`, when `V₀ = 1`. The rule is online: only the first `n` entries of `v` are read. -/
theorem powL_eq {α : K} {n : ℕ} {v : List K} {V W : K⟦X⟧} (hV : constantCoeff V = 1)
    (hW : constantCoeff W = 1) (h : d⁄dX W * V = C α * W * d⁄dX V)
    (hv : ∀ k < n, v.getD k 0 = coeff k V) : powL α n v = coeffs n W := by
  refine online_eq fun m hm => ?_
  unfold powNext
  rw [length_coeffs]
  cases m with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hW.symm
  | succ m =>
    simp only
    rw [coeff_succ_of_ode hV h m]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hv _ (by omega), getD_coeffs W (by omega)]

omit [CharZero K] in
/-- Eq. (7) for a natural power: `(V^m)' V = m V^m V'`. -/
theorem ode_pow (V : K⟦X⟧) (m : ℕ) : d⁄dX (V ^ m) * V = C (m : K) * V ^ m * d⁄dX V := by
  rw [derivative_pow, map_natCast]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Eq. (7) for a rational power `α = p / q`: if `W^q = V^p` then `W' V = (p / q) W V'`. -/
theorem ode_of_pow_eq {p q : ℕ} (hq : q ≠ 0) {V W : K⟦X⟧} (hV : constantCoeff V = 1)
    (h : W ^ q = V ^ p) : d⁄dX W * V = C ((p : K) / q) * W * d⁄dX V := by
  have d := congrArg (d⁄dX) h
  rw [derivative_pow, derivative_pow] at d
  have hV0 : V ≠ 0 := fun h0 => by simp [h0] at hV
  have hVp : V ^ p ≠ 0 := pow_ne_zero _ hV0
  have key : V ^ p * ((q : K⟦X⟧) * (d⁄dX W * V)) = V ^ p * ((p : K⟦X⟧) * (W * d⁄dX V)) := by
    have l : V ^ p * ((q : K⟦X⟧) * (d⁄dX W * V)) =
        ((q : K⟦X⟧) * W ^ (q - 1) * d⁄dX W) * (W * V) := by
      rw [← h]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    rw [l, d]
    rcases p with _ | p
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have k2 := mul_left_cancel₀ hVp key
  have hq' : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq
  have e : d⁄dX W * V = C ((q : K)⁻¹) * (C (q : K) * (d⁄dX W * V)) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq', map_one, one_mul]
  rw [e, map_natCast, k2, ← map_natCast (C (R := K)), div_eq_mul_inv, map_mul]
  ring

/-- Eq. (7) for a negative rational power `α = -p / q`: if `W^q V^p = 1` then
`W' V = (-p / q) W V'`. -/
theorem ode_of_pow_mul_pow_eq_one {p q : ℕ} (hq : q ≠ 0) {V W : K⟦X⟧}
    (h : W ^ q * V ^ p = 1) : d⁄dX W * V = C (-(p : K) / q) * W * d⁄dX V := by
  have d := congrArg (d⁄dX) h
  rw [Derivation.leibniz, derivative_pow, derivative_pow, Derivation.map_one_eq_zero] at d
  simp only [smul_eq_mul] at d
  have key : (q : K⟦X⟧) * (d⁄dX W * V) + (p : K⟦X⟧) * (W * d⁄dX V) = 0 := by
    have l : (q : K⟦X⟧) * (d⁄dX W * V) + (p : K⟦X⟧) * (W * d⁄dX V) =
        (W ^ q * (↑p * V ^ (p - 1) * d⁄dX V) + V ^ p * (↑q * W ^ (q - 1) * d⁄dX W)) * (W * V) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
      rcases p with _ | p
      · simp only [pow_zero, mul_one] at h
        simp only [Nat.add_sub_cancel, pow_succ] at h ⊢
        push_cast
        linear_combination (-(↑q + 1)) * (d⁄dX W * V) * h
      · simp only [Nat.add_sub_cancel, pow_succ] at h ⊢
        push_cast
        linear_combination (-(↑q + 1) * (d⁄dX W * V) - (↑p + 1) * (W * d⁄dX V)) * h
    rw [l, d, zero_mul]
  have hq' : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq
  have e : d⁄dX W * V = C ((q : K)⁻¹) * (C (q : K) * (d⁄dX W * V)) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq', map_one, one_mul]
  rw [e, map_natCast, eq_neg_of_add_eq_zero_left key, ← map_natCast (C (R := K)),
    div_eq_mul_inv, map_mul, map_neg]
  ring

/-- Euler's rule with `α = m` gives the coefficients of `V^m`. -/
theorem powL_natPow (m n : ℕ) {V : K⟦X⟧} (hV : constantCoeff V = 1) :
    powL (m : K) n (coeffs n V) = coeffs n (V ^ m) :=
  powL_eq hV (by simp [hV]) (ode_pow V m) fun _ hk => getD_coeffs V hk

/-- Euler's rule with `α = p / q` gives the coefficients of the `q`th root of `V^p` with constant
term `1`. -/
theorem powL_root {p q : ℕ} (hq : q ≠ 0) (n : ℕ) {V W : K⟦X⟧} (hV : constantCoeff V = 1)
    (hW : constantCoeff W = 1) (h : W ^ q = V ^ p) :
    powL ((p : K) / q) n (coeffs n V) = coeffs n W :=
  powL_eq hV hW (ode_of_pow_eq hq hV h) fun _ hk => getD_coeffs V hk

/-- Euler's rule with `α = -p / q` gives the coefficients of the `W` with `W₀ = 1` and
`W^q V^p = 1`. -/
theorem powL_root_inv {p q : ℕ} (hq : q ≠ 0) (n : ℕ) {V W : K⟦X⟧} (hV : constantCoeff V = 1)
    (hW : constantCoeff W = 1) (h : W ^ q * V ^ p = 1) :
    powL (-(p : K) / q) n (coeffs n V) = coeffs n W :=
  powL_eq hV hW (ode_of_pow_mul_pow_eq_one hq h) fun _ hk => getD_coeffs V hk

/-- Euler's rule with `α = -1` gives the coefficients of `1 / V`. -/
theorem powL_neg_one (n : ℕ) {V : K⟦X⟧} (hV : constantCoeff V = 1) :
    powL (-1 : K) n (coeffs n V) = coeffs n V⁻¹ := by
  have := powL_root_inv (p := 1) (q := 1) one_ne_zero n hV (W := V⁻¹)
    (by simp [constantCoeff_inv, hV]) (by rw [pow_one, pow_one]; exact PowerSeries.inv_mul_cancel V (by simp [hV]))
  simpa using this

/-- With `α = -1` rule (9) is the case `U(z) = 1` of the division rule (3). -/
theorem powL_neg_one_eq_divL (n : ℕ) {V : K⟦X⟧} (hV : constantCoeff V = 1) :
    powL (-1 : K) n (coeffs n V) = divL n [1] (coeffs n V) := by
  rw [powL_neg_one n hV, divL_eq (U := 1) (by simp [hV]) (fun k _ => ?_)
    (fun _ hk => getD_coeffs V hk), one_mul]
  cases k <;> simp [coeff_one]

end Euler

/-! ### Reversion of `z = t - t²` -/

section Reversion

variable (K : Type*) [CommRing K]

/-- The series `t = z + z² + 2z³ + 5z⁴ + 14z⁵ + ⋯ = ∑ catalan(n) z^(n+1)`, from Mathlib's
`catalanSeries`. -/
noncomputable def catRev : K⟦X⟧ := X * map (Nat.castRingHom K) catalanSeries

variable {K}

@[simp]
theorem coeff_catRev_succ (n : ℕ) : coeff (n + 1) (catRev K) = catalan n := by
  simp [catRev, coeff_succ_X_mul]

@[simp]
theorem constantCoeff_catRev : constantCoeff (catRev K) = 0 := by
  simp [catRev]

/-- The series `catRev` solves `z = t - t²` for `t`. -/
theorem catRev_sub_sq : catRev K - catRev K ^ 2 = X := by
  have h := congrArg (map (Nat.castRingHom K)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  unfold catRev
  linear_combination (-X) * h

/-- In terms of composition: `V(W(z)) = z` for `V(t) = t - t²` and `W = catRev`. -/
theorem subst_catRev : (X - X ^ 2 : K⟦X⟧).subst (catRev K) = X := by
  have ha : HasSubst (catRev K) := HasSubst.of_constantCoeff_zero' constantCoeff_catRev
  rw [subst_sub ha, subst_pow ha, subst_X ha, catRev_sub_sq]

/-- The solution of `z = t - t²` with `t(0) = 0` is unique. -/
theorem eq_catRev [IsDomain K] {W : K⟦X⟧} (h0 : constantCoeff W = 0) (h : W - W ^ 2 = X) :
    W = catRev K := by
  have e : (W - catRev K) * (1 - W - catRev K) = 0 := by
    linear_combination h - catRev_sub_sq (K := K)
  have hne : (1 - W - catRev K) ≠ 0 := fun h1 => by
    have := congrArg constantCoeff h1
    simp [h0] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hne)

/-- `catRev` is Mathlib's compositional inverse `substInvOfIsUnit` of `t - t²`. -/
theorem catRev_eq_substInv [IsDomain K] (hu : IsUnit (coeff 1 (X - X ^ 2 : K⟦X⟧))) :
    (X - X ^ 2 : K⟦X⟧).substInvOfIsUnit hu = catRev K :=
  (eq_substInvOfIsUnit_of_subst_eq_X _ (by simp) hu
    (HasSubst.of_constantCoeff_zero' constantCoeff_catRev) subst_catRev).symm

/-- Lagrange's formula (12) for `z = t - t²`, where `1 + V₂ t + ⋯ = 1 - t`:
`Wₙ₊₁ = [tⁿ] (1 - t)^(-(n+1)) / (n + 1)`. -/
theorem lagrange_catRev (n : ℕ) :
    coeff (n + 1) (catRev ℚ) = 1 / (n + 1 : ℚ) * coeff n (((1 - X : ℚ⟦X⟧) ^ (n + 1))⁻¹) := by
  have e : ((1 - X : ℚ⟦X⟧) ^ (n + 1))⁻¹ = mk fun k => (Nat.choose (n + k) n : ℚ) := by
    rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    exact mk_add_choose_mul_one_sub_pow_eq_one ℚ n
  rw [e, coeff_mk, coeff_catRev_succ, ← Nat.two_mul, ← Nat.centralBinom_eq_two_mul_choose,
    ← succ_mul_catalan_eq_centralBinom]
  push_cast
  field_simp

/-- The worked example: `W₅ = C(8,4) / 5 = 14`. -/
theorem coeff_five_catRev : coeff 5 (catRev ℚ) = 14 := by
  have h4 : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; rfl
  rw [coeff_catRev_succ, h4]
  norm_num

/-- The case `m = 2` of exercise 7: the reversion of `z = t - t²` has
`Wⱼ₊₁ = C(2j, j) / (j + 1)`. -/
theorem coeff_reversion_sub_sq {W : ℚ⟦X⟧} (h0 : constantCoeff W = 0) (h : W - W ^ 2 = X)
    (j : ℕ) : coeff (j + 1) W = (Nat.choose (2 * j) j : ℚ) / (j + 1 : ℕ) := by
  rw [eq_catRev h0 h, coeff_catRev_succ, eq_div_iff (by positivity),
    ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]
  push_cast
  ring

end Reversion

end TAOCP.S4_7
