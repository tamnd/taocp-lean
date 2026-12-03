/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.1: positional number systems

A digit list is a list with the least significant digit first. For a radix `β` in a commutative
ring `R` and a map `φ` from the digits to `R`, `eval φ β L` is the value
`φ a₀ + β (φ a₁ + β (φ a₂ + ...))`. With natural digits it is Mathlib's `Nat.ofDigits`
(`eval_natCast`). A list is in normal form (`NoTrail`) when its leading digit, the last entry,
is not zero.

Two general facts carry the section.

* `eval_injective`: if `β ≠ 0` in a domain, `0` is a digit, and no two digits are congruent
  modulo `β`, then two lists in normal form with the same value are equal.
* `exists_eval_of_step`: if every nonzero `z` either has a representation, or splits as
  `z = d + β w` with a digit `d` and a `w` of smaller measure, then every element has a
  representation in normal form.

From these the file proves the existence and uniqueness of the representation of

* every natural number in radix `b ≥ 2` with digits `0 ≤ d < b` (`radix_existsUnique`, from
  Mathlib's `Nat.digits`),
* every integer in the negative radix `-b` for `b ≥ 2` with digits `0 ≤ d < b`
  (`negRadix_existsUnique`), and in particular in radix `-2` (`negabinary_existsUnique`),
* every integer in balanced ternary, radix `3` with digits `-1, 0, 1`
  (`balancedTernary_existsUnique`),
* every Gaussian integer in radix `i - 1` with digits `0, 1` (`penney_existsUnique`).

For balanced ternary the negative of a number is obtained by negating the digits
(`balanced_neg`), and the sign of a number in normal form is the sign of its leading digit
(`balanced_pos_iff`).

The relation (5) between radix `b` and radix `b ^ k` is `sum_group_pow` for a finite number of
digits; the version with a radix point and infinitely many digits is exercise 8.

A mixed-radix number (9) with radices `b₀, b₁, ...` and no radix point is `mixedVal`, equal to
`∑ a_k b₀ ⋯ b_(k-1)` (`mixedVal_eq_sum`). Every `x < b₀ ⋯ b_(n-1)` has exactly one
representation with `n` digits `0 ≤ a_k < b_k` (`mixedVal_lt`, `mixedVal_exists`,
`mixedVal_unique`). The factorial number system (10) is the case `b_k = k + 2`
(`factorial_exists`).

Fractions in radix `b` are Mathlib's `Real.ofDigits` and `Real.digits`: every `x` in `[0, 1)` is
the value of its digit sequence (`frac_expansion`), and the sequence of digits all equal to
`b - 1` has the value `1` (`frac_all_last`), so expansions of fractions need not be unique. The
balanced ternary fraction `0.1 1̄ 1 1̄ ...` is `1 / 4` (`balanced_quarter`).

The functions `reversing` and `revolving` give the values of the representations of
exercises 27 and 28.

Left out: the history, the complement notations, the radix point conventions of MIX, the
quater-imaginary carry rule, and the twindragon set.
-/

namespace TAOCP.S4_1

open Finset

/-! ### Digit lists -/

/-- A digit list is in normal form when its last entry, the leading digit, is not `0`. The empty
list, the representation of zero, is in normal form. -/
def NoTrail {ι : Type*} [Zero ι] (L : List ι) : Prop :=
  ∀ h : L ≠ [], L.getLast h ≠ 0

theorem noTrail_nil {ι : Type*} [Zero ι] : NoTrail ([] : List ι) :=
  fun h => (h rfl).elim

theorem NoTrail.tail {ι : Type*} [Zero ι] {d : ι} {L : List ι} (h : NoTrail (d :: L)) :
    NoTrail L := by
  intro hL
  have := h (List.cons_ne_nil d L)
  rwa [List.getLast_cons hL] at this

theorem noTrail_cons {ι : Type*} [Zero ι] {d : ι} {L : List ι} (hL : NoTrail L)
    (hd : L = [] → d ≠ 0) : NoTrail (d :: L) := by
  intro _
  by_cases h : L = []
  · subst h
    simpa using hd rfl
  · rw [List.getLast_cons h]
    exact hL h

/-- Normal form says that the last entry, if there is one, is not `0`. -/
theorem noTrail_iff {ι : Type*} [Zero ι] (L : List ι) :
    NoTrail L ↔ ∀ x ∈ L.getLast?, x ≠ 0 := by
  constructor
  · intro h x hx
    obtain ⟨hne, rfl⟩ := List.mem_getLast?_eq_getLast hx
    exact h hne
  · intro h hne
    exact h _ (List.getLast_mem_getLast? hne)

instance {ι : Type*} [Zero ι] [DecidableEq ι] (L : List ι) : Decidable (NoTrail L) :=
  decidable_of_iff _ (noTrail_iff L).symm

/-- The value of the digit list `L` in radix `β`, where the digit `d` stands for `φ d`. -/
def eval {ι R : Type*} [CommRing R] (φ : ι → R) (β : R) : List ι → R
  | [] => 0
  | d :: L => φ d + β * eval φ β L

@[simp] theorem eval_nil {ι R : Type*} [CommRing R] (φ : ι → R) (β : R) :
    eval φ β [] = 0 := rfl

@[simp] theorem eval_cons {ι R : Type*} [CommRing R] (φ : ι → R) (β : R) (d : ι) (L : List ι) :
    eval φ β (d :: L) = φ d + β * eval φ β L := rfl

/-- The value of a concatenation. -/
theorem eval_append {ι R : Type*} [CommRing R] (φ : ι → R) (β : R) :
    ∀ L₁ L₂ : List ι, eval φ β (L₁ ++ L₂) = eval φ β L₁ + β ^ L₁.length * eval φ β L₂
  | [], L₂ => by simp
  | d :: L, L₂ => by
    simp only [List.cons_append, eval_cons, List.length_cons, pow_succ, eval_append φ β L L₂]
    ring

/-- With natural digits, `eval` is Mathlib's `Nat.ofDigits`. -/
theorem eval_natCast {R : Type*} [CommRing R] (β : R) :
    ∀ L : List ℕ, eval (fun d : ℕ => (d : R)) β L = Nat.ofDigits β L
  | [] => rfl
  | d :: L => by simp [Nat.ofDigits, eval_natCast β L]

/-! ### Uniqueness and existence in general -/

/-- A list in normal form with value `0` is empty, when `0` is the only digit divisible by
`β`. -/
theorem eq_nil_of_eval_eq_zero {ι R : Type*} [Zero ι] [CommRing R] [IsDomain R]
    (φ : ι → R) (β : R) (D : Set ι) (hβ : β ≠ 0) (hφ : φ 0 = 0) (h0 : (0 : ι) ∈ D)
    (hD : ∀ d ∈ D, ∀ d' ∈ D, β ∣ φ d - φ d' → d = d') :
    ∀ L : List ι, (∀ d ∈ L, d ∈ D) → NoTrail L → eval φ β L = 0 → L = []
  | [], _, _, _ => rfl
  | d :: L, hL, hn, h => by
    exfalso
    simp only [eval_cons] at h
    have hd : d = 0 := hD d (hL d (by simp)) 0 h0 ⟨-eval φ β L, by rw [hφ]; linear_combination h⟩
    subst hd
    have hv : eval φ β L = 0 := by
      have : β * eval φ β L = 0 := by rw [hφ] at h; simpa using h
      exact (mul_eq_zero.mp this).resolve_left hβ
    have hL' := eq_nil_of_eval_eq_zero φ β D hβ hφ h0 hD L
      (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hn.tail hv
    subst hL'
    exact hn (by simp) rfl

/-- Uniqueness: in a domain, with `β ≠ 0`, `0` a digit, and no two digits congruent modulo `β`,
two lists in normal form with the same value are equal. -/
theorem eval_injective {ι R : Type*} [Zero ι] [CommRing R] [IsDomain R]
    (φ : ι → R) (β : R) (D : Set ι) (hβ : β ≠ 0) (hφ : φ 0 = 0) (h0 : (0 : ι) ∈ D)
    (hD : ∀ d ∈ D, ∀ d' ∈ D, β ∣ φ d - φ d' → d = d') :
    ∀ L₁ L₂ : List ι, (∀ d ∈ L₁, d ∈ D) → (∀ d ∈ L₂, d ∈ D) → NoTrail L₁ → NoTrail L₂ →
      eval φ β L₁ = eval φ β L₂ → L₁ = L₂
  | [], L₂, _, h2, _, n2, h =>
    (eq_nil_of_eval_eq_zero φ β D hβ hφ h0 hD L₂ h2 n2 h.symm).symm
  | d :: L, [], h1, _, n1, _, h => eq_nil_of_eval_eq_zero φ β D hβ hφ h0 hD (d :: L) h1 n1 h
  | d :: L, d' :: L', h1, h2, n1, n2, h => by
    simp only [eval_cons] at h
    have hd : d = d' := hD d (h1 d (by simp)) d' (h2 d' (by simp))
      ⟨eval φ β L' - eval φ β L, by linear_combination h⟩
    subst hd
    have hv : eval φ β L = eval φ β L' := mul_left_cancel₀ hβ (by linear_combination h)
    rw [eval_injective φ β D hβ hφ h0 hD L L' (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) n1.tail n2.tail hv]

/-- Existence: if every nonzero `z` either has a representation or splits as `z = φ d + β w`
with a digit `d` and `μ w < μ z`, then every element has a representation in normal form. -/
theorem exists_eval_of_step {ι R : Type*} [Zero ι] [CommRing R]
    (φ : ι → R) (β : R) (D : Set ι) (hφ : φ 0 = 0) (μ : R → ℕ)
    (hstep : ∀ z ≠ 0, (∃ L : List ι, (∀ d ∈ L, d ∈ D) ∧ NoTrail L ∧ eval φ β L = z) ∨
      ∃ d ∈ D, ∃ w, z = φ d + β * w ∧ μ w < μ z) :
    ∀ z, ∃ L : List ι, (∀ d ∈ L, d ∈ D) ∧ NoTrail L ∧ eval φ β L = z := by
  intro z
  induction hz : μ z using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  by_cases h : z = 0
  · exact ⟨[], by simp, noTrail_nil, by simp [h]⟩
  rcases hstep z h with hL | ⟨d, hd, w, rfl, hw⟩
  · exact hL
  obtain ⟨L, hLD, hLn, hLv⟩ := ih (μ w) (hz ▸ hw) w rfl
  refine ⟨d :: L, ?_, noTrail_cons hLn ?_, by simp [hLv]⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [hd, hLD x hx]
  · rintro rfl hd0
    subst hd0
    apply h
    simp [← hLv, hφ]

/-- Existence and uniqueness together. -/
theorem existsUnique_eval {ι R : Type*} [Zero ι] [CommRing R] [IsDomain R]
    (φ : ι → R) (β : R) (D : Set ι) (hβ : β ≠ 0) (hφ : φ 0 = 0) (h0 : (0 : ι) ∈ D)
    (hD : ∀ d ∈ D, ∀ d' ∈ D, β ∣ φ d - φ d' → d = d') (μ : R → ℕ)
    (hstep : ∀ z ≠ 0, (∃ L : List ι, (∀ d ∈ L, d ∈ D) ∧ NoTrail L ∧ eval φ β L = z) ∨
      ∃ d ∈ D, ∃ w, z = φ d + β * w ∧ μ w < μ z) (z : R) :
    ∃! L : List ι, (∀ d ∈ L, d ∈ D) ∧ NoTrail L ∧ eval φ β L = z := by
  obtain ⟨L, h1, h2, h3⟩ := exists_eval_of_step φ β D hφ μ hstep z
  refine ⟨L, ⟨h1, h2, h3⟩, ?_⟩
  rintro L' ⟨h1', h2', h3'⟩
  exact eval_injective φ β D hβ hφ h0 hD L' L h1' h1 h2' h2 (h3'.trans h3.symm)

/-! ### Radix `b` -/

/-- Every natural number has exactly one representation in radix `b ≥ 2` with digits below `b`
and no leading zero. This is Mathlib's `Nat.digits`. -/
theorem radix_existsUnique (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    ∃! L : List ℕ, (∀ d ∈ L, d < b) ∧ NoTrail L ∧ Nat.ofDigits b L = n := by
  refine ⟨Nat.digits b n, ⟨fun d hd => Nat.digits_lt_base hb hd,
    fun h => Nat.getLast_digit_ne_zero b (Nat.digits_ne_nil_iff_ne_zero.mp h),
    Nat.ofDigits_digits b n⟩, ?_⟩
  rintro L ⟨h1, h2, h3⟩
  rw [← h3, Nat.digits_ofDigits b hb L h1 h2]

/-- Eq. (5) for finitely many digits: grouping the digits of radix `b` in blocks of `k` gives the
digits of radix `b ^ k`. -/
theorem sum_group_pow {R : Type*} [CommSemiring R] (b : R) (k : ℕ) (a : ℕ → R) :
    ∀ n : ℕ, ∑ j ∈ range (k * n), a j * b ^ j =
      ∑ i ∈ range n, (∑ r ∈ range k, a (k * i + r) * b ^ r) * (b ^ k) ^ i
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_group_pow b k a n, sum_range_succ, sum_mul]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [pow_add, ← pow_mul]
    ring

/-! ### Negative radix -/

/-- The measure used for the negative radix: `2 z` for `z ≥ 0` and `-2 z + 1` for `z < 0`. -/
def negMeasure (z : ℤ) : ℕ := if 0 ≤ z then (2 * z).toNat else (-2 * z + 1).toNat

theorem negRadix_step (b : ℕ) (hb : 2 ≤ b) (z : ℤ) (hz : z ≠ 0) :
    ∃ d ∈ {d : ℕ | d < b}, ∃ w : ℤ, z = (d : ℤ) + -(b : ℤ) * w ∧ negMeasure w < negMeasure z := by
  have hb0 : (0 : ℤ) < b := by omega
  have hb2 : (2 : ℤ) ≤ b := by omega
  have e : z % b + b * (z / b) = z := Int.emod_add_mul_ediv z b
  have d0 : 0 ≤ z % b := Int.emod_nonneg z hb0.ne'
  have d1 : z % b < b := Int.emod_lt_of_pos z hb0
  refine ⟨(z % b).toNat, ?_, -(z / b), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    omega
  · rw [Int.toNat_of_nonneg d0]
    linarith
  · generalize z % b = d at *
    generalize z / b = q at *
    unfold negMeasure
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hq : q < 0 := by nlinarith
      have hq' : z ≤ q := by nlinarith
      split_ifs <;> omega
    · have hq : 0 ≤ q := by nlinarith
      have hq' : 2 * q ≤ z := by nlinarith
      split_ifs <;> omega

/-- Every integer has exactly one representation in radix `-b`, for `b ≥ 2`, with digits
`0 ≤ d < b` and no leading zero. -/
theorem negRadix_existsUnique (b : ℕ) (hb : 2 ≤ b) (n : ℤ) :
    ∃! L : List ℕ, (∀ d ∈ L, d < b) ∧ NoTrail L ∧ Nat.ofDigits (-(b : ℤ)) L = n := by
  have hβ : (-(b : ℤ)) ≠ 0 := by omega
  have key := existsUnique_eval (fun d : ℕ => (d : ℤ)) (-(b : ℤ)) {d | d < b} hβ (by simp)
    (by simp only [Set.mem_setOf_eq]; omega) ?_ negMeasure (fun z hz => Or.inr (negRadix_step b hb z hz)) n
  · simpa only [eval_natCast, Set.mem_setOf_eq] using key
  · intro d hd d' hd' h
    simp only [Set.mem_setOf_eq] at hd hd'
    have h' : (b : ℤ) ∣ (d : ℤ) - d' := (neg_dvd).mp h
    have : (d : ℤ) - d' = 0 := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; omega)
    omega

/-- The negabinary system: every integer has exactly one representation in radix `-2` with
digits `0` and `1`. -/
theorem negabinary_existsUnique (n : ℤ) :
    ∃! L : List ℕ, (∀ d ∈ L, d < 2) ∧ NoTrail L ∧ Nat.ofDigits (-2 : ℤ) L = n := by
  simpa using negRadix_existsUnique 2 le_rfl n

/-! ### Balanced ternary -/

/-- The trits: `-1`, `0` and `1`. -/
def trits : Set ℤ := {-1, 0, 1}

theorem mem_trits {d : ℤ} : d ∈ trits ↔ -1 ≤ d ∧ d ≤ 1 := by
  simp only [trits, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Every integer has exactly one representation in balanced ternary with no leading zero. -/
theorem balancedTernary_existsUnique (n : ℤ) :
    ∃! L : List ℤ, (∀ d ∈ L, d ∈ trits) ∧ NoTrail L ∧ eval id 3 L = n := by
  refine existsUnique_eval id 3 trits (by norm_num) rfl (mem_trits.2 (by norm_num)) ?_
    Int.natAbs ?_ n
  · intro d hd d' hd' h
    rw [mem_trits] at hd hd'
    simp only [id] at h
    omega
  · intro z hz
    refine Or.inr ⟨(z + 1) % 3 - 1, mem_trits.2 (by omega), (z - ((z + 1) % 3 - 1)) / 3, ?_, ?_⟩
    · simp only [id]
      omega
    · omega

/-- Negating each trit negates the number. -/
theorem balanced_neg : ∀ L : List ℤ, eval id 3 (L.map (fun d => -d)) = -eval id 3 L
  | [] => by simp
  | d :: L => by
    simp only [List.map_cons, eval_cons, id, balanced_neg L]
    ring

/-- A number with `n` trits lies between `-(3 ^ n - 1) / 2` and `(3 ^ n - 1) / 2`. -/
theorem balanced_abs_le : ∀ L : List ℤ, (∀ d ∈ L, d ∈ trits) →
    2 * |eval id 3 L| ≤ 3 ^ L.length - 1
  | [], _ => by simp
  | d :: L, h => by
    have hd := mem_trits.1 (h d (by simp))
    have ih := balanced_abs_le L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h1 : |d| ≤ 1 := abs_le.2 ⟨by linarith [hd.1], hd.2⟩
    have h2 : |id d + 3 * eval id 3 L| ≤ |d| + 3 * |eval id 3 L| := by
      calc |id d + 3 * eval id 3 L| ≤ |id d| + |3 * eval id 3 L| := abs_add_le _ _
        _ = |d| + 3 * |eval id 3 L| := by rw [abs_mul]; norm_num
    simp only [eval_cons, List.length_cons, pow_succ]
    linarith

/-- The sign of a balanced ternary number in normal form is the sign of its leading trit. -/
theorem balanced_pos_iff (L : List ℤ) (hL : ∀ d ∈ L, d ∈ trits) (hn : NoTrail L)
    (hne : L ≠ []) : 0 < eval id 3 L ↔ 0 < L.getLast hne := by
  have hsplit := List.dropLast_append_getLast hne
  have hdt : L.getLast hne ∈ trits := hL _ (List.getLast_mem hne)
  have hd0 : L.getLast hne ≠ 0 := hn hne
  have hbound := balanced_abs_le L.dropLast
    (fun x hx => hL x (List.mem_of_mem_dropLast hx))
  have hv : eval id 3 L = eval id 3 L.dropLast + 3 ^ L.dropLast.length * L.getLast hne := by
    conv_lhs => rw [← hsplit]
    rw [eval_append]
    simp
  rw [hv]
  generalize L.getLast hne = d at *
  generalize eval id 3 L.dropLast = E at *
  generalize (3 : ℤ) ^ L.dropLast.length = P at *
  have h1 := le_abs_self E
  have h2 := neg_abs_le E
  rw [mem_trits] at hdt
  rcases (show d = 1 ∨ d = -1 by omega) with rfl | rfl
  · simp only [mul_one]
    constructor <;> intro _ <;> linarith
  · simp only [mul_neg, mul_one]
    constructor <;> intro h <;> linarith

/-! ### Radix `i - 1` -/

/-- Every Gaussian integer has exactly one representation in radix `i - 1` with digits `0` and
`1` and no leading zero. -/
theorem penney_existsUnique (z : GaussianInt) :
    ∃! L : List ℕ, (∀ d ∈ L, d ≤ 1) ∧ NoTrail L ∧ Nat.ofDigits (⟨-1, 1⟩ : GaussianInt) L = z := by
  have key := existsUnique_eval (fun d : ℕ => (d : GaussianInt)) ⟨-1, 1⟩ {d | d ≤ 1}
    (by simp [Zsqrtd.ext_iff]) (by simp) (by simp) ?_
    (fun w => (w.re ^ 2 + w.im ^ 2).toNat) ?_ z
  · simpa only [eval_natCast, Set.mem_setOf_eq] using key
  · intro d hd d' hd' ⟨c, hc⟩
    simp only [Set.mem_setOf_eq] at hd hd'
    rw [Zsqrtd.ext_iff] at hc
    simp at hc
    omega
  · rintro ⟨a, b⟩ hz
    by_cases hex : (a + b) % 2 = 1 ∧ (a + 1) ^ 2 + b ^ 2 ≤ 2
    · left
      have ha : -2 ≤ a ∧ a ≤ 0 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
      have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      interval_cases a <;> interval_cases b <;> simp at hex
      · exact ⟨[1, 1, 0, 1, 0, 1, 1, 1], by simp, fun _ => one_ne_zero,
        by rw [Zsqrtd.ext_iff]; norm_num [Nat.ofDigits]⟩
      · exact ⟨[1, 1, 1, 1, 1], by simp, fun _ => one_ne_zero,
        by rw [Zsqrtd.ext_iff]; norm_num [Nat.ofDigits]⟩
      · exact ⟨[1, 0, 1, 1, 1], by simp, fun _ => one_ne_zero,
        by rw [Zsqrtd.ext_iff]; norm_num [Nat.ofDigits]⟩
      · exact ⟨[1, 1, 1], by simp, fun _ => one_ne_zero,
        by rw [Zsqrtd.ext_iff]; norm_num [Nat.ofDigits]⟩
      · exact ⟨[1, 1], by simp, fun _ => one_ne_zero,
        by rw [Zsqrtd.ext_iff]; norm_num [Nat.ofDigits]⟩
    · right
      obtain ⟨p, hp⟩ : ∃ p, b - (a - (a + b) % 2) = 2 * p := ⟨(b - (a - (a + b) % 2)) / 2, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, -(a - (a + b) % 2) - b = 2 * q :=
        ⟨(-(a - (a + b) % 2) - b) / 2, by omega⟩
      refine ⟨((a + b) % 2).toNat, ?_, ⟨p, q⟩, ?_, ?_⟩
      · simp only [Set.mem_setOf_eq]
        omega
      · rw [Zsqrtd.ext_iff]
        simp
        omega
      · simp only
        have hz' : a ≠ 0 ∨ b ≠ 0 := by
          by_contra hc
          push_neg at hc
          apply hz
          rw [hc.1, hc.2]
          rfl
        have h4 : 4 * (p ^ 2 + q ^ 2) = 2 * ((a - (a + b) % 2) ^ 2 + b ^ 2) := by
          have e1 : 2 * p = b - (a - (a + b) % 2) := hp.symm
          have e2 : 2 * q = -(a - (a + b) % 2) - b := hq.symm
          linear_combination (2 * p + (b - (a - (a + b) % 2))) * e1 +
            (2 * q + (-(a - (a + b) % 2) - b)) * e2
        have hlt : p ^ 2 + q ^ 2 < a ^ 2 + b ^ 2 := by
          rcases Int.emod_two_eq_zero_or_one (a + b) with h0 | h1
          · rw [h0] at h4
            have : 0 < a ^ 2 + b ^ 2 := by
              rcases hz' with h | h
              · nlinarith [mul_self_pos.2 h, sq_nonneg b]
              · nlinarith [mul_self_pos.2 h, sq_nonneg a]
            nlinarith
          · rw [h1] at h4
            have : ¬ ((a + 1) ^ 2 + b ^ 2 ≤ 2) := fun h => hex ⟨h1, h⟩
            nlinarith
        exact (Int.toNat_lt_toNat (by nlinarith [sq_nonneg p, sq_nonneg q])).2 hlt

/-! ### Mixed radix -/

/-- The mixed-radix number with digits `a 0, ..., a (n - 1)` and radices `b 0, b 1, ...`, Eq. (9)
with no radix point: `a 0 + b 0 * (a 1 + b 1 * (a 2 + ...))`. -/
def mixedVal : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
  | _, _, 0 => 0
  | b, a, n + 1 => a 0 + b 0 * mixedVal (fun k => b (k + 1)) (fun k => a (k + 1)) n

/-- The sum form of Eq. (9): `a_k` has weight `b₀ b₁ ⋯ b_(k-1)`. -/
theorem mixedVal_eq_sum : ∀ (b a : ℕ → ℕ) (n : ℕ),
    mixedVal b a n = ∑ k ∈ range n, a k * ∏ j ∈ range k, b j
  | _, _, 0 => by simp [mixedVal]
  | b, a, n + 1 => by
    rw [mixedVal, mixedVal_eq_sum _ _ n, sum_range_succ', mul_sum]
    simp only [prod_range_succ', prod_range_zero, mul_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring

/-- A mixed-radix number with `n` digits is below `b₀ b₁ ⋯ b_(n-1)`. -/
theorem mixedVal_lt : ∀ (b a : ℕ → ℕ) (n : ℕ), (∀ k < n, a k < b k) →
    mixedVal b a n < ∏ k ∈ range n, b k
  | _, _, 0, _ => by simp [mixedVal]
  | b, a, n + 1, h => by
    have ih := mixedVal_lt (fun k => b (k + 1)) (fun k => a (k + 1)) n
      (fun k hk => h (k + 1) (by omega))
    have h0 := h 0 (by omega)
    rw [mixedVal, prod_range_succ']
    generalize mixedVal (fun k => b (k + 1)) (fun k => a (k + 1)) n = m at *
    generalize ∏ k ∈ range n, b (k + 1) = P at *
    nlinarith [Nat.mul_le_mul_left (b 0) (Nat.succ_le_of_lt ih)]

/-- Every `x < b₀ b₁ ⋯ b_(n-1)` is a mixed-radix number with `n` digits `0 ≤ a_k < b_k`. -/
theorem mixedVal_exists : ∀ (b : ℕ → ℕ) (n x : ℕ), x < ∏ k ∈ range n, b k →
    ∃ a : ℕ → ℕ, (∀ k < n, a k < b k) ∧ mixedVal b a n = x
  | _, 0, x, hx => ⟨fun _ => 0, by simp, by simp [mixedVal] at hx ⊢; omega⟩
  | b, n + 1, x, hx => by
    rw [prod_range_succ'] at hx
    have hb0 : 0 < b 0 := by
      rcases Nat.eq_zero_or_pos (b 0) with h | h
      · rw [h, mul_zero] at hx; omega
      · exact h
    obtain ⟨a', ha', hv⟩ := mixedVal_exists (fun k => b (k + 1)) n (x / b 0)
      ((Nat.div_lt_iff_lt_mul hb0).2 hx)
    refine ⟨fun k => match k with | 0 => x % b 0 | k + 1 => a' k, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => exact Nat.mod_lt _ hb0
      | succ k => exact ha' k (by omega)
    · show x % b 0 + b 0 * mixedVal (fun k => b (k + 1)) a' n = x
      rw [hv]
      exact Nat.mod_add_div x (b 0)

/-- The digits of a mixed-radix number are unique. -/
theorem mixedVal_unique : ∀ (b a a' : ℕ → ℕ) (n : ℕ), (∀ k < n, a k < b k) →
    (∀ k < n, a' k < b k) → mixedVal b a n = mixedVal b a' n → ∀ k < n, a k = a' k
  | _, _, _, 0, _, _, _ => fun k hk => absurd hk (Nat.not_lt_zero k)
  | b, a, a', n + 1, h, h', he => by
    rw [mixedVal, mixedVal] at he
    have h0 := h 0 (by omega)
    have h0' := h' 0 (by omega)
    have hb0 : 0 < b 0 := by omega
    have e0 : a 0 = a' 0 := by
      have := congrArg (· % b 0) he
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h0'] at this
      exact this
    have e1 : mixedVal (fun k => b (k + 1)) (fun k => a (k + 1)) n =
        mixedVal (fun k => b (k + 1)) (fun k => a' (k + 1)) n := by
      rw [e0] at he
      exact Nat.eq_of_mul_eq_mul_left hb0 (Nat.add_left_cancel he)
    have ih := mixedVal_unique (fun k => b (k + 1)) (fun k => a (k + 1)) (fun k => a' (k + 1)) n
      (fun k hk => h (k + 1) (by omega)) (fun k hk => h' (k + 1) (by omega)) e1
    intro k hk
    cases k with
    | zero => exact e0
    | succ k => exact ih k (by omega)

/-- The products of the radices `2, 3, 4, ...` of the factorial number system are factorials. -/
theorem prod_range_add_two (k : ℕ) : ∏ j ∈ range k, (j + 2) = (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ (k + 1)]
    ring

/-- The factorial number system (10): every `x < (n + 1)!` is `∑ c_k (k + 1)!` over `k < n` with
`0 ≤ c_k ≤ k + 1`, and the digits are unique. -/
theorem factorial_exists (n x : ℕ) (hx : x < (n + 1).factorial) :
    ∃ c : ℕ → ℕ, (∀ k < n, c k ≤ k + 1) ∧ x = ∑ k ∈ range n, c k * (k + 1).factorial := by
  rw [← prod_range_add_two] at hx
  obtain ⟨c, hc, hv⟩ := mixedVal_exists (fun k => k + 2) n x hx
  refine ⟨c, fun k hk => Nat.lt_succ_iff.1 (hc k hk), ?_⟩
  rw [← hv, mixedVal_eq_sum]
  simp only [prod_range_add_two]

/-! ### Fractions -/

/-- Every `x` in `[0, 1)` is the value `0.d₀ d₁ d₂ ...` of its radix-`b` digits. -/
theorem frac_expansion (b : ℕ) [NeZero b] (hb : 1 < b) (x : ℝ) (hx : x ∈ Set.Ico 0 1) :
    Real.ofDigits (Real.digits x b) = x :=
  Real.ofDigits_digits hb hx

/-- The fraction `0.(b-1)(b-1)(b-1)...` is `1`, so fractions can have two expansions. -/
theorem frac_all_last (b : ℕ) (hb : 1 < b) :
    Real.ofDigits (fun _ => (⟨b - 1, Nat.sub_one_lt_of_lt hb⟩ : Fin b)) = 1 :=
  Real.ofDigits_const_last_eq_one' hb

/-- The balanced ternary fraction `0.1 1̄ 1 1̄ ...` is `1 / 4`. -/
theorem balanced_quarter : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (1 / 3) ^ (k + 1)) (1 / 4) := by
  have h : |(-1 / 3 : ℝ)| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have := (hasSum_geometric_of_abs_lt_one h).mul_left (1 / 3)
  convert this using 1
  · funext k
    rw [show (-1 / 3 : ℝ) = -1 * (1 / 3) by norm_num, mul_pow, pow_succ]
    ring
  · norm_num

/-! ### Reversing and revolving binary representations -/

/-- The value `2 ^ e₀ - 2 ^ e₁ + 2 ^ e₂ - ⋯` of an exponent list, as in exercise 27. -/
def reversing : List ℕ → ℤ
  | [] => 0
  | e :: es => 2 ^ e - reversing es

/-- The value `(1 + i) ^ e₀ + i (1 + i) ^ e₁ - (1 + i) ^ e₂ - ⋯` of an exponent list, as in
exercise 28. -/
def revolving : List ℕ → GaussianInt
  | [] => 0
  | e :: es => (⟨1, 1⟩ : GaussianInt) ^ e + ⟨0, 1⟩ * revolving es

end TAOCP.S4_1
