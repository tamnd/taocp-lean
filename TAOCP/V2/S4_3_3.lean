/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.3.3: how fast can we multiply?

This file proves the identity behind Karatsuba's method, defines the recursive multiplication that
follows from it on natural numbers, proves that the recursion computes the product, and proves the
cost recurrence and the closed bound for the number of digit operations in a stated cost model.

* The identity `u v = (2^(2n) + 2^n) U₁ V₁ + 2^n (U₁ - U₀)(V₀ - V₁) + (2^n + 1) U₀ V₀` over `ℤ`
  (and over any commutative ring, with `s` in place of `2^n`).
* `kmulK k u v`: multiplication of numbers below `2^(2^k)`, by three recursive products of numbers
  below `2^(2^(k-1))`. The signs are handled on `ℕ` through the absolute differences. It is proved
  equal to `u * v` for all `u` and `v`. `kmul u v` chooses `k` from the bit lengths.
* The cost model: a product of two one-bit numbers costs `1`, and the work of splitting, the two
  subtractions, the shifts and the additions at the level that halves `2^(k+1)` bits costs
  `8 * 2^k` digit operations. Then `T (2n) = 3 T n + 8 n` for `n = 2^k`, and `T (2^k) + 8 * 2^k =
  9 * 3^k` exactly, so `T (2^k) ≤ 9 * 3^k`. The cost of every product of numbers of at most `2^k`
  bits is at most `T (2^k)`, and for arbitrary inputs of `m` bits the cost is at most
  `27 * m ^ (log₂ 3)`.
* Toom-Cook with `r = 2`: the five values of the product polynomial at `0, 1, 2, 3, 4` determine its
  coefficients by the difference tableau, and the product is the value of the polynomial at the
  radix power.
* The sequences `q_k` and `r_k` of Algorithm T, and the recurrence `q_k = 3 q_(k-1) - 1` of the
  modular method with the six moduli exponents.

Left out: Algorithm T itself as a stack machine, the modular method beyond the coprimality of its
moduli and the solution of its recurrence, and the Fourier transform methods except exercise 9.
-/

namespace TAOCP.S4_3_3

/-! ### The identity -/

/-- Karatsuba's identity in any commutative ring, with `s` standing for the radix power. -/
theorem karatsuba_ring {R : Type*} [CommRing R] (s U1 U0 V1 V0 : R) :
    (s * U1 + U0) * (s * V1 + V0) =
      (s ^ 2 + s) * (U1 * V1) + s * ((U1 - U0) * (V0 - V1)) + (s + 1) * (U0 * V0) := by
  ring

/-- Equation (2) of the section over `ℤ`: the product of `2^n U₁ + U₀` and `2^n V₁ + V₀` from the
three products `U₁ V₁`, `(U₁ - U₀)(V₀ - V₁)` and `U₀ V₀`. -/
theorem karatsuba_identity (n : ℕ) (U1 U0 V1 V0 : ℤ) :
    (2 ^ n * U1 + U0) * (2 ^ n * V1 + V0) =
      (2 ^ (2 * n) + 2 ^ n) * (U1 * V1) + 2 ^ n * ((U1 - U0) * (V0 - V1)) +
        (2 ^ n + 1) * (U0 * V0) := by
  ring

/-! ### The recursive multiplication -/

/-- The distance of two naturals, the absolute value of their difference. -/
def absDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

theorem absDiff_lt {a b s : ℕ} (ha : a < s) (hb : b < s) : absDiff a b < s := by
  unfold absDiff
  split_ifs <;> omega

/-- The middle term `U₁ V₀ + U₀ V₁`, from the two outer products `A = U₁ V₁`, `B = U₀ V₀` and the
product `P` of the absolute differences: it is `A + B + P` when `(U₁ - U₀)(V₀ - V₁) ≥ 0` and
`A + B - P` otherwise. The subtraction cannot truncate: in that case `A + B = U₁ V₀ + U₀ V₁ + P`. -/
def middle (U1 U0 V1 V0 A B P : ℕ) : ℕ :=
  if (U0 ≤ U1 ↔ V1 ≤ V0) then A + B + P else A + B - P

theorem middle_eq (U1 U0 V1 V0 : ℕ) :
    middle U1 U0 V1 V0 (U1 * V1) (U0 * V0) (absDiff U1 U0 * absDiff V0 V1) =
      U1 * V0 + U0 * V1 := by
  unfold middle
  by_cases h1 : U0 ≤ U1 <;> by_cases h2 : V1 ≤ V0
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
    have e1 : absDiff (U0 + a) U0 = a := by unfold absDiff; split_ifs <;> omega
    have e2 : absDiff (V1 + b) V1 = b := by unfold absDiff; split_ifs <;> omega
    rw [e1, e2, if_pos (by simp)]
    ring
  · push_neg at h2
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2.le
    have e1 : absDiff (U0 + a) U0 = a := by unfold absDiff; split_ifs <;> omega
    have e2 : absDiff V0 (V0 + b) = b := by unfold absDiff; split_ifs <;> omega
    rw [e1, e2, if_neg (by simp; omega)]
    have : (U0 + a) * (V0 + b) + U0 * V0 = (U0 + a) * V0 + U0 * (V0 + b) + a * b := by ring
    rw [this, Nat.add_sub_cancel]
  · push_neg at h1
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1.le
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
    have e1 : absDiff U1 (U1 + a) = a := by unfold absDiff; split_ifs <;> omega
    have e2 : absDiff (V1 + b) V1 = b := by unfold absDiff; split_ifs <;> omega
    rw [e1, e2, if_neg (by simp; omega)]
    have : U1 * V1 + (U1 + a) * (V1 + b) = U1 * (V1 + b) + (U1 + a) * V1 + a * b := by ring
    rw [this, Nat.add_sub_cancel]
  · push_neg at h1 h2
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1.le
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2.le
    have e1 : absDiff U1 (U1 + a) = a := by unfold absDiff; split_ifs <;> omega
    have e2 : absDiff V0 (V0 + b) = b := by unfold absDiff; split_ifs <;> omega
    rw [e1, e2, if_pos (by simp; omega)]
    ring

/-- One level of the recursion, given the radix power `s` and the three recursive products. -/
def combine (s U1 U0 V1 V0 A B P : ℕ) : ℕ :=
  s * s * A + s * middle U1 U0 V1 V0 A B P + B

/-- Karatsuba multiplication of numbers below `2 ^ 2 ^ k`: for `k = 0` the built-in product of
one-bit numbers, and otherwise three recursive products of numbers below `2 ^ 2 ^ (k - 1)`, the
halves being taken at the radix power `s = 2 ^ 2 ^ (k - 1)`. -/
def kmulK : ℕ → ℕ → ℕ → ℕ
  | 0, u, v => u * v
  | k + 1, u, v =>
    let s := 2 ^ 2 ^ k
    combine s (u / s) (u % s) (v / s) (v % s)
      (kmulK k (u / s) (v / s)) (kmulK k (u % s) (v % s))
      (kmulK k (absDiff (u / s) (u % s)) (absDiff (v % s) (v / s)))

theorem combine_eq (s U1 U0 V1 V0 : ℕ) :
    combine s U1 U0 V1 V0 (U1 * V1) (U0 * V0) (absDiff U1 U0 * absDiff V0 V1) =
      (s * U1 + U0) * (s * V1 + V0) := by
  unfold combine
  rw [middle_eq]
  ring

/-- The recursion computes the product. No size hypothesis is needed. -/
theorem kmulK_eq (k : ℕ) : ∀ u v : ℕ, kmulK k u v = u * v := by
  induction k with
  | zero => intro u v; rfl
  | succ k ih =>
    intro u v
    simp only [kmulK, ih]
    rw [combine_eq, Nat.div_add_mod, Nat.div_add_mod]

/-- The bit length at which the recursion starts: the least `k` with both bit lengths at most
`2 ^ k`. -/
def klevel (u v : ℕ) : ℕ := Nat.clog 2 (max u.size v.size)

theorem lt_pow_klevel_left (u v : ℕ) : u < 2 ^ 2 ^ klevel u v := by
  have h1 : u < 2 ^ u.size := Nat.lt_size_self u
  have h2 : u.size ≤ 2 ^ klevel u v :=
    (le_max_left _ _).trans (Nat.le_pow_clog (by norm_num) _)
  exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) h2)

theorem lt_pow_klevel_right (u v : ℕ) : v < 2 ^ 2 ^ klevel u v := by
  have h1 : v < 2 ^ v.size := Nat.lt_size_self v
  have h2 : v.size ≤ 2 ^ klevel u v :=
    (le_max_right _ _).trans (Nat.le_pow_clog (by norm_num) _)
  exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) h2)

/-- Karatsuba multiplication of two arbitrary naturals. -/
def kmul (u v : ℕ) : ℕ := kmulK (klevel u v) u v

/-- Karatsuba multiplication is multiplication. -/
theorem kmul_eq (u v : ℕ) : kmul u v = u * v := kmulK_eq _ u v

/-! ### The cost -/

/-- The cost of `kmulK` in the model of the module docstring: a one-bit product costs `1`, and each
level adds `8 * 2 ^ k` for the splitting, subtraction, shifting and addition work. -/
def kcostK : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, u, v =>
    let s := 2 ^ 2 ^ k
    kcostK k (u / s) (v / s) + kcostK k (u % s) (v % s) +
      kcostK k (absDiff (u / s) (u % s)) (absDiff (v % s) (v / s)) + 8 * 2 ^ k

/-- The cost bound in the model: `T 0 = 1` and `T (k + 1) = 3 T k + 8 * 2 ^ k`, which is the
relation `T (2n) = 3 T (n) + c n` of the section with `n = 2 ^ k` and `c = 8`. -/
def costBound : ℕ → ℕ
  | 0 => 1
  | k + 1 => 3 * costBound k + 8 * 2 ^ k

/-- The cost recurrence (3) of the section, in the cost model. -/
theorem costBound_succ (k : ℕ) : costBound (k + 1) = 3 * costBound k + 8 * 2 ^ k := rfl

/-- The closed form `T (2^k) = 9 * 3 ^ k - 8 * 2 ^ k`, written without subtraction. -/
theorem costBound_closed (k : ℕ) : costBound k + 8 * 2 ^ k = 9 * 3 ^ k := by
  induction k with
  | zero => simp [costBound]
  | succ k ih =>
    simp only [costBound, pow_succ]
    omega

/-- The bound `T (2^k) ≤ 9 * 3^k`. -/
theorem costBound_le (k : ℕ) : costBound k ≤ 9 * 3 ^ k := by
  have := costBound_closed k
  omega

theorem pow_two_pow_succ (k : ℕ) : 2 ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by
  rw [pow_succ, pow_mul, sq]

/-- Numbers below `2 ^ 2 ^ k` cost at most `costBound k`. -/
theorem kcostK_le (k : ℕ) :
    ∀ u v : ℕ, u < 2 ^ 2 ^ k → v < 2 ^ 2 ^ k → kcostK k u v ≤ costBound k := by
  induction k with
  | zero => intro u v _ _; simp [kcostK, costBound]
  | succ k ih =>
    intro u v hu hv
    rw [pow_two_pow_succ] at hu hv
    have hs : 0 < 2 ^ 2 ^ k := by positivity
    have a1 : u / 2 ^ 2 ^ k < 2 ^ 2 ^ k := Nat.div_lt_of_lt_mul hu
    have a2 : v / 2 ^ 2 ^ k < 2 ^ 2 ^ k := Nat.div_lt_of_lt_mul hv
    have b1 : u % 2 ^ 2 ^ k < 2 ^ 2 ^ k := Nat.mod_lt _ hs
    have b2 : v % 2 ^ 2 ^ k < 2 ^ 2 ^ k := Nat.mod_lt _ hs
    have h1 := ih _ _ a1 a2
    have h2 := ih _ _ b1 b2
    have h3 := ih _ _ (absDiff_lt a1 b1) (absDiff_lt b2 a2)
    simp only [kcostK, costBound]
    omega

/-- The cost of `kmul` on arbitrary inputs, in the same model. -/
def kcost (u v : ℕ) : ℕ := kcostK (klevel u v) u v

theorem kcost_le (u v : ℕ) : kcost u v ≤ 9 * 3 ^ klevel u v :=
  (kcostK_le _ u v (lt_pow_klevel_left u v) (lt_pow_klevel_right u v)).trans (costBound_le _)

/-- For `m ≥ 1`, `3 ^ ⌈lg m⌉ ≤ 3 m ^ (lg 3)`. -/
theorem three_pow_clog_le (m : ℕ) (hm : 1 ≤ m) :
    (3 : ℝ) ^ Nat.clog 2 m ≤ 3 * (m : ℝ) ^ Real.logb 2 3 := by
  have hl : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases hk : Nat.clog 2 m with _ | j
  · have := Real.one_le_rpow hm' hl
    simp only [pow_zero]
    linarith
  · have hm2 : 1 < m := by
      by_contra hcon
      have : m = 1 := by omega
      subst this
      simp at hk
    have hlt : 2 ^ j < m := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (x := m) hm2
      rw [hk] at this
      simpa using this
    have h3 : (3 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ Real.logb 2 3 := by
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    have h4 : ((2 : ℝ) ^ j) ^ Real.logb 2 3 ≤ (m : ℝ) ^ Real.logb 2 3 := by
      apply Real.rpow_le_rpow (by positivity) _ hl
      exact_mod_cast hlt.le
    rw [pow_succ, h3]
    nlinarith

/-- The cost of `kmul u v` is at most `27 m ^ (lg 3)`, where `m` is the larger bit length (or `1`
if both are `0`). This is the bound (5) of the section, in the cost model. -/
theorem kcost_le_rpow (u v : ℕ) :
    (kcost u v : ℝ) ≤ 27 * ((max 1 (max u.size v.size) : ℕ) : ℝ) ^ Real.logb 2 3 := by
  have hk : klevel u v = Nat.clog 2 (max 1 (max u.size v.size)) := by
    unfold klevel
    rcases Nat.eq_zero_or_pos (max u.size v.size) with h | h
    · rw [h]; simp
    · rw [show max 1 (max u.size v.size) = max u.size v.size from max_eq_right (by omega)]
  have h1 : (kcost u v : ℝ) ≤ 9 * 3 ^ klevel u v := by exact_mod_cast kcost_le u v
  have h2 := three_pow_clog_le (max 1 (max u.size v.size)) (le_max_left _ _)
  rw [hk] at h1
  nlinarith

/-! ### Toom-Cook with `r = 2` -/

/-- Evaluation and interpolation for `r = 2`. The product of the polynomials `U₂ x² + U₁ x + U₀`
and `V₂ x² + V₁ x + V₀` has the values `w j` at `j = 0, 1, 2, 3, 4`. The Newton coefficients `a_k`
(the difference tableau (16)) of the values, and the conversion (18) of Newton form to powers of
`x`, give the five coefficients of the product, and the product at every point `s` is the sum of
the coefficients times powers of `s`. Over `ℚ`, because the tableau divides by `2`, `6` and `24`. -/
theorem toom3_interpolation (U0 U1 U2 V0 V1 V2 s : ℚ) :
    let w : ℚ → ℚ := fun x => (U2 * x ^ 2 + U1 * x + U0) * (V2 * x ^ 2 + V1 * x + V0)
    let a0 := w 0
    let a1 := w 1 - w 0
    let a2 := (w 2 - 2 * w 1 + w 0) / 2
    let a3 := (w 3 - 3 * w 2 + 3 * w 1 - w 0) / 6
    let a4 := (w 4 - 4 * w 3 + 6 * w 2 - 4 * w 1 + w 0) / 24
    (U2 * s ^ 2 + U1 * s + U0) * (V2 * s ^ 2 + V1 * s + V0) =
      a4 * s ^ 4 + (a3 - 6 * a4) * s ^ 3 + (a2 - 3 * a3 + 11 * a4) * s ^ 2 +
        (a1 - a2 + 2 * a3 - 6 * a4) * s + a0 := by
  intro w a0 a1 a2 a3 a4
  simp only [w, a0, a1, a2, a3, a4]
  ring

/-- The Newton form: the polynomial is `a₀ + a₁ x + a₂ x (x-1) + a₃ x (x-1)(x-2) +
a₄ x (x-1)(x-2)(x-3)`, with the `a_k` of the tableau. -/
theorem toom3_newton (U0 U1 U2 V0 V1 V2 s : ℚ) :
    let w : ℚ → ℚ := fun x => (U2 * x ^ 2 + U1 * x + U0) * (V2 * x ^ 2 + V1 * x + V0)
    (U2 * s ^ 2 + U1 * s + U0) * (V2 * s ^ 2 + V1 * s + V0) =
      w 0 + (w 1 - w 0) * s + (w 2 - 2 * w 1 + w 0) / 2 * (s * (s - 1)) +
        (w 3 - 3 * w 2 + 3 * w 1 - w 0) / 6 * (s * (s - 1) * (s - 2)) +
        (w 4 - 4 * w 3 + 6 * w 2 - 4 * w 1 + w 0) / 24 * (s * (s - 1) * (s - 2) * (s - 3)) := by
  intro w
  simp only [w]
  ring

/-- The worked example of the section: `1234 = 4 · 16² + 13 · 16 + 2` and `2341 = 9 · 16² + 2 · 16
+ 5`, the product polynomial is `36 x⁴ + 125 x³ + 64 x² + 69 x + 10`, and its value at `16` is
`2888794`. -/
theorem toom3_example :
    (4 * 16 ^ 2 + 13 * 16 + 2 : ℕ) = 1234 ∧ (9 * 16 ^ 2 + 2 * 16 + 5 : ℕ) = 2341 ∧
    (∀ x : ℤ, (4 * x ^ 2 + 13 * x + 2) * (9 * x ^ 2 + 2 * x + 5) =
      36 * x ^ 4 + 125 * x ^ 3 + 64 * x ^ 2 + 69 * x + 10) ∧
    (36 * 16 ^ 4 + 125 * 16 ^ 3 + 64 * 16 ^ 2 + 69 * 16 + 10 : ℕ) = 2888794 ∧
    1234 * 2341 = 2888794 := by
  refine ⟨by norm_num, by norm_num, fun x => by ring, by norm_num, by norm_num⟩

/-! ### The tables of Algorithm T -/

/-- `Q_k` of Algorithm T: `Q_0 = Q_1 = 4` and `Q_(k+1) = Q_k + ⌊√Q_k⌋` for `k ≥ 1`. -/
def tQ : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | k + 2 => tQ (k + 1) + Nat.sqrt (tQ (k + 1))

/-- `R_k = ⌊√Q_k⌋`. -/
def tR (k : ℕ) : ℕ := Nat.sqrt (tQ k)

/-- `q_k = 2 ^ Q_k`, the number of bits in a piece. -/
def tq (k : ℕ) : ℕ := 2 ^ tQ k

/-- `r_k = 2 ^ R_k`, the value of `r`. -/
def tr (k : ℕ) : ℕ := 2 ^ tR k

theorem four_le_tQ (k : ℕ) : 4 ≤ tQ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [tQ]
    | 1, _ => simp [tQ]
    | k + 2, ih => have := ih (k + 1) (by omega); simp only [tQ]; omega

theorem tQ_succ_le (k : ℕ) : tQ (k + 1) ≤ tQ k + tR k := by
  cases k with
  | zero => simp [tQ, tR]
  | succ k => simp only [tQ, tR]; exact le_rfl

theorem tQ_mono (k : ℕ) : tQ k ≤ tQ (k + 1) := by
  cases k with
  | zero => simp [tQ]
  | succ k => simp only [tQ]; omega

theorem tR_mono (k : ℕ) : tR k ≤ tR (k + 1) := Nat.sqrt_le_sqrt (tQ_mono k)

theorem two_le_tR (k : ℕ) : 2 ≤ tR k := by
  have := four_le_tQ k
  exact Nat.le_sqrt.2 (by omega)

/-- Exercise 2: after `Q ← Q + R`, the value `⌊√Q⌋` is `R` or `R + 1`. -/
theorem sqrt_step (Q : ℕ) :
    Nat.sqrt (Q + Nat.sqrt Q) = Nat.sqrt Q ∨ Nat.sqrt (Q + Nat.sqrt Q) = Nat.sqrt Q + 1 := by
  have h1 : Nat.sqrt Q ≤ Nat.sqrt (Q + Nat.sqrt Q) := Nat.sqrt_le_sqrt (by omega)
  have h2 : Nat.sqrt (Q + Nat.sqrt Q) ≤ Nat.sqrt Q + 1 := by
    apply Nat.lt_succ_iff.1
    apply Nat.sqrt_lt'.2
    have := Nat.lt_succ_sqrt' Q
    nlinarith
  omega

/-- The rule of step T1: `R` increases exactly when `(R + 1)² ≤ Q + R`. -/
theorem sqrt_step_rule (Q : ℕ) :
    Nat.sqrt (Q + Nat.sqrt Q) =
      if (Nat.sqrt Q + 1) ^ 2 ≤ Q + Nat.sqrt Q then Nat.sqrt Q + 1 else Nat.sqrt Q := by
  split_ifs with h
  · exact (Nat.le_antisymm ((sqrt_step Q).elim (fun h => by omega) (fun h => by omega))
      (Nat.le_sqrt'.2 h))
  · rcases sqrt_step Q with h' | h'
    · exact h'
    · exfalso
      apply h
      have := Nat.sqrt_le' (Q + Nat.sqrt Q)
      rw [h'] at this
      exact this

theorem power_lemma : ∀ t : ℕ, 1 + (t + 4) * 2 ^ (t + 3) ≤ 2 ^ ((t + 3) * (t + 2)) := by
  intro t
  induction t with
  | zero => norm_num
  | succ t ih =>
    have e : (t + 1 + 3) * (t + 1 + 2) = (t + 3) * (t + 2) + 2 * (t + 3) := by ring
    have hx : 8 ≤ 2 ^ (t + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ ((t + 3) * (t + 2) + 2 * (t + 3)) =
        2 ^ ((t + 3) * (t + 2)) * (2 ^ (t + 3) * 2 ^ (t + 3)) := by
      rw [pow_add, two_mul, pow_add]
    have e4 : 2 ^ (t + 1 + 3) = 2 * 2 ^ (t + 3) := by
      rw [show t + 1 + 3 = (t + 3) + 1 by ring, pow_succ]; ring
    rw [e, e3, e4]
    have := Nat.mul_le_mul_right (2 ^ (t + 3) * 2 ^ (t + 3)) ih
    generalize 2 ^ (t + 3) = X at hx this ⊢
    have hXX : 8 * X ≤ X * X := Nat.mul_le_mul_right X hx
    have h1 : (t + 4) * (8 * X) ≤ (t + 4) * (X * X) := Nat.mul_le_mul_left _ hXX
    have h2 : (t + 4) * (X * X) * 1 ≤ (t + 4) * (X * X) * X := by
      apply Nat.mul_le_mul_left; omega
    nlinarith [Nat.zero_le t, hx, h1, h2]

/-- With `R * R ≤ a + R`, `2 ≤ R` and `4 ≤ a`: `1 + (R + 1) 2 ^ R ≤ 2 ^ a`. -/
theorem key_ineq (R a : ℕ) (hR : 2 ≤ R) (ha : 4 ≤ a) (h : R * R ≤ a + R) :
    1 + (R + 1) * 2 ^ R ≤ 2 ^ a := by
  rcases Nat.eq_or_lt_of_le hR with h2 | h3
  · subst h2
    calc 1 + (2 + 1) * 2 ^ 2 = 13 := by norm_num
      _ ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  · obtain ⟨t, rfl⟩ : ∃ t, R = t + 3 := ⟨R - 3, by omega⟩
    have := power_lemma t
    have h' : (t + 3) * (t + 2) ≤ a := by nlinarith
    calc 1 + (t + 3 + 1) * 2 ^ (t + 3) = 1 + (t + 4) * 2 ^ (t + 3) := by ring_nf
      _ ≤ 2 ^ ((t + 3) * (t + 2)) := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h'

/-- Exercise 3: `2 ^ (q_k + 1) (2 r_k) ^ (r_k) ≤ 2 ^ (q_(k-1) + q_k)`, indexed so that `k + 1`
stands for `k`. -/
theorem tq_ineq (k : ℕ) :
    2 ^ (tq (k + 1) + 1) * (2 * tr (k + 1)) ^ tr (k + 1) ≤ 2 ^ (tq k + tq (k + 1)) := by
  have hQ := four_le_tQ k
  have hR2 := two_le_tR (k + 1)
  have hRR : tR (k + 1) * tR (k + 1) ≤ tQ k + tR k := by
    have h1 := Nat.sqrt_le (tQ (k + 1))
    have h2 := tQ_succ_le k
    have h3 : tR (k + 1) = Nat.sqrt (tQ (k + 1)) := rfl
    rw [← h3] at h1
    omega
  have hc : tR k ≤ tR (k + 1) := tR_mono k
  have key := key_ineq (tR (k + 1)) (tQ k) hR2 hQ (by omega)
  have e : (2 * tr (k + 1)) ^ tr (k + 1) = 2 ^ ((tR (k + 1) + 1) * tr (k + 1)) := by
    unfold tr
    rw [← pow_succ', ← pow_mul]
  rw [e, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have : 1 + (tR (k + 1) + 1) * 2 ^ tR (k + 1) ≤ tq k := by
    unfold tq; exact key
  have h4 : tr (k + 1) = 2 ^ tR (k + 1) := rfl
  rw [h4]
  omega

/-! ### The six moduli of the modular method -/

/-- The recurrence (22) of the modular method: `q_0 = 1` and `q_(k+1) = 3 q_k - 1`. The
subtraction does not truncate, since `q_k ≥ 1`. -/
def qmod : ℕ → ℕ
  | 0 => 1
  | k + 1 => 3 * qmod k - 1

theorem qmod_pos (k : ℕ) : 1 ≤ qmod k := by
  induction k with
  | zero => simp [qmod]
  | succ k ih => simp only [qmod]; omega

/-- The closed form `q_k = (3 ^ k + 1) / 2`, written as `2 q_k = 3 ^ k + 1`. -/
theorem qmod_closed (k : ℕ) : 2 * qmod k = 3 ^ k + 1 := by
  induction k with
  | zero => simp [qmod]
  | succ k ih =>
    have := qmod_pos k
    simp only [qmod, pow_succ]
    omega

theorem coprime_of_small (x y : ℕ) (hxy : x < y) (hle : y ≤ x + 8)
    (h : ∀ g, 2 ≤ g → g ≤ 8 → g ∣ x → g ∣ y → False) : Nat.Coprime x y := by
  by_contra hne
  have hg : Nat.gcd x y ∣ y - x := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hpos : 0 < y - x := by omega
  have hle' : Nat.gcd x y ≤ y - x := Nat.le_of_dvd hpos hg
  have h0 : Nat.gcd x y ≠ 0 := by
    intro h0
    rw [Nat.gcd_eq_zero_iff] at h0
    omega
  exact h _ (by unfold Nat.Coprime at hne; omega) (by omega) (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _)

/-- The six numbers `6q - 1, 6q + 1, 6q + 2, 6q + 3, 6q + 5, 6q + 7` are relatively prime in pairs
whenever `q ≥ 1` and `q` is not `3` modulo `5`. The subtraction `6 q - 1` does not truncate. -/
theorem six_pairwise_coprime (q : ℕ) (hq : 1 ≤ q) (h5 : q % 5 ≠ 3) :
    List.Pairwise Nat.Coprime [6 * q - 1, 6 * q + 1, 6 * q + 2, 6 * q + 3, 6 * q + 5, 6 * q + 7] := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have e : 6 * (q + 1) - 1 = 6 * q + 5 := by omega
  rw [e]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ h => h.elim, List.Pairwise.nil⟩
  all_goals
    refine coprime_of_small _ _ ?_ ?_ ?_
    · omega
    · omega
    · intro g h2 h8
      interval_cases g <;> omega

/-- Exercise 6: for `q = q_k`, the six numbers of (24) are relatively prime in pairs. -/
theorem six_pairwise_coprime_qmod (k : ℕ) :
    List.Pairwise Nat.Coprime
      [6 * qmod k - 1, 6 * qmod k + 1, 6 * qmod k + 2, 6 * qmod k + 3, 6 * qmod k + 5,
        6 * qmod k + 7] := by
  apply six_pairwise_coprime _ (qmod_pos k)
  intro h
  have h2 := qmod_closed k
  have h5 : 5 ∣ 3 ^ k := by omega
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5)
  omega

/-! ### The exponent of the modular method (exercise 7) -/

/-- The bit lengths `p_k = 18 q_k + 8 = 3 ^ (k + 2) + 17` of the numbers multiplied at level `k` of
the modular method. -/
def modP (k : ℕ) : ℕ := 3 ^ (k + 2) + 17

theorem modP_eq (k : ℕ) : modP k = 18 * qmod k + 8 := by
  have := qmod_closed k
  unfold modP
  rw [pow_add]
  omega

theorem modP_le (k : ℕ) : modP k ≤ 26 * 3 ^ k := by
  unfold modP
  have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_add]
  omega

theorem logb_modP_le (k : ℕ) : Real.logb 2 (modP k) ≤ 2 * k + 6 := by
  have h : (modP k : ℝ) ≤ 2 ^ ((2 * k + 6 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have : modP k ≤ 2 ^ (2 * k + 6) := by
      unfold modP
      have h1 : 3 ^ (k + 2) ≤ 4 ^ (k + 2) := Nat.pow_le_pow_left (by norm_num) _
      have h2 : 4 ^ (k + 2) * 4 = 2 ^ (2 * k + 6) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring
      have h3 : 16 ≤ 4 ^ (k + 2) := by
        calc 16 ≤ 4 ^ 2 := by norm_num
          _ ≤ 4 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact_mod_cast this
  have hp : (0 : ℝ) < modP k := by unfold modP; positivity
  have := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hp).2 h
  push_cast at this
  linarith

/-- Exercise 7, the abstract form of (25): if the time `T` is nondecreasing and the time for
`p_k`-bit numbers obeys `t_k ≤ 6 t_(k-1) + c p_k lg p_k`, then `T (n) = O (n ^ (log₃ 6))`. -/
theorem modular_bound (c : ℝ) (hc : 0 ≤ c) (T : ℕ → ℝ) (hmono : Monotone T)
    (hT0 : 0 ≤ T (modP 0))
    (hrec : ∀ k, T (modP (k + 1)) ≤ 6 * T (modP k) + c * modP (k + 1) * Real.logb 2 (modP (k + 1))) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → T n ≤ C * (n : ℝ) ^ Real.logb 3 6 := by
  set γ : ℝ := 104 * c with hγ
  set A : ℝ := T (modP 0) + 3 * γ with hA
  have hγ0 : 0 ≤ γ := by positivity
  have hA0 : 0 ≤ A := by positivity
  have main : ∀ k : ℕ, T (modP k) ≤ A * 6 ^ k - γ * 3 ^ k * (k + 3) := by
    intro k
    induction k with
    | zero => simp [hA]; linarith
    | succ k ih =>
      have h1 := hrec k
      have hp : (modP (k + 1) : ℝ) ≤ 26 * 3 ^ (k + 1) := by exact_mod_cast modP_le (k + 1)
      have hl := logb_modP_le (k + 1)
      have hl0 : 0 ≤ Real.logb 2 (modP (k + 1)) :=
        Real.logb_nonneg (by norm_num) (by
          have h1 : 1 ≤ modP (k + 1) :=
            Nat.le_trans (by norm_num : 1 ≤ 17) (Nat.le_add_left 17 _)
          exact_mod_cast h1)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h3 : (0 : ℝ) ≤ 3 ^ k := by positivity
      have e1 : c * modP (k + 1) * Real.logb 2 (modP (k + 1)) ≤
          c * (26 * 3 ^ (k + 1)) * (2 * ((k + 1 : ℕ) : ℝ) + 6) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hp hc) (by exact_mod_cast hl) hl0 (by positivity)
      push_cast at e1 ⊢
      have e2 : c * (26 * 3 ^ (k + 1)) * (2 * ((k : ℝ) + 1) + 6) ≤ γ * 3 ^ (k + 1) * (k + 2) := by
        rw [hγ, pow_succ]
        nlinarith [mul_nonneg hc (mul_nonneg h3 hk0), mul_nonneg hc h3]
      rw [pow_succ, pow_succ] at *
      nlinarith
  have hn : ∀ k : ℕ, T (modP k) ≤ A * 6 ^ k := by
    intro k
    have : 0 ≤ γ * 3 ^ k * (k + 3) := by positivity
    linarith [main k]
  refine ⟨A, fun n hn1 => ?_⟩
  have hex : ∃ k, n ≤ modP k := ⟨n, by
    unfold modP
    have : n < 3 ^ n := Nat.lt_pow_self (by norm_num)
    have : 3 ^ n ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩
  classical
  let k := Nat.find hex
  have hk : n ≤ modP k := Nat.find_spec hex
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hl : 0 ≤ Real.logb 3 6 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ Real.logb 3 6 := Real.one_le_rpow hnr hl
  have hT : T n ≤ A * 6 ^ k := (hmono hk).trans (hn k)
  rcases hk0 : k with _ | j
  · rw [hk0] at hT
    simp only [pow_zero, mul_one] at hT
    nlinarith
  · have hlt : modP j < n := by
      have := Nat.find_min hex (m := j) (by omega)
      omega
    have h3 : 3 ^ (j + 1) ≤ n := by
      have : 3 ^ (j + 1) ≤ modP j := by
        have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show j + 1 ≤ j + 2 by omega)
        unfold modP; omega
      omega
    have h6 : (6 : ℝ) ^ (j + 1) = ((3 : ℝ) ^ (j + 1)) ^ Real.logb 3 6 := by
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    have h7 : ((3 : ℝ) ^ (j + 1)) ^ Real.logb 3 6 ≤ (n : ℝ) ^ Real.logb 3 6 := by
      apply Real.rpow_le_rpow (by positivity) _ hl
      exact_mod_cast h3
    rw [hk0] at hT
    rw [h6] at hT
    nlinarith

/-! ### The Fourier transform with another root (exercise 9) -/

/-- Exercise 9: replacing `ω` by `ω ^ q` in the transform gives the transform at the index
`(q s) mod K`, for every integer `q` (the power `ω ^ q` is a power in the group of units of `ℂ`). -/
theorem dft_power (K : ℕ) (hK : 0 < K) (ω : ℂ) (hω : ω ^ K = 1) (u : ℕ → ℂ) (q : ℤ) (s : ℕ) :
    ∑ j ∈ Finset.range K, (ω ^ q) ^ (s * j) * u j =
      ∑ j ∈ Finset.range K, ω ^ ((q * s) % (K : ℤ) * j) * u j := by
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp [zero_pow hK.ne'] at hω
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [← zpow_natCast, ← zpow_mul]
  have e : q * ((s * j : ℕ) : ℤ) =
      ((q * s) % (K : ℤ)) * j + (K : ℤ) * (((q * s) / (K : ℤ)) * j) := by
    push_cast
    have := Int.emod_add_mul_ediv (q * s) K
    calc q * (s * j) = (q * s) * j := by ring
      _ = ((q * s) % (K : ℤ) + K * ((q * s) / (K : ℤ))) * j := by rw [this]
      _ = _ := by ring
  rw [e, zpow_add₀ hω0, zpow_mul ω (K : ℤ), zpow_natCast, hω, one_zpow, mul_one, zpow_mul]

end TAOCP.S4_3_3
