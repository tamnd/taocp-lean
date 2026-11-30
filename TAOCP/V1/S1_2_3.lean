/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Abel
import TAOCP.Notation.Iverson

/-!
# Section 1.2.3: Sums and products

The book writes a sum over all integers that satisfy a relation. In Lean most statements here take the finite set of those integers, as a `Finset`, and use `Finset.sum`. A relation with a free variable is written as a `Finset.filter`. The book also allows infinite sums. They are left out, and so is the care that they need. `eq5_book` and `eq17_all` use `finsum` to state a rule with a sum over all integers, as the book does.

* Eqs. (4) to (12) are the four rules for sums: (a) the distributive law, Eq. (4); (b) the change of variable, Eqs. (5) and (6); (c) the interchange of the order, Eqs. (7) to (10); (d) the manipulation of the domain, Eqs. (11) and (12).
* `example1` is Example 1, the split into even and odd indices. Eqs. (13), (14) and (15) are the identities of Examples 2, 3 and 4: the sum of `a_i a_j` over `j ≤ i`, the geometric progression and the arithmetic progression.
* Eqs. (16) to (19) are the bracket notation, the sum written with it, the bracket proof of rule (b) and the Kronecker delta. Eq. (21) is the identity of the brackets that gives Eq. (9).
* Eq. (20) is the product notation. Rules (b), (c) and (d) hold for products too.
-/
namespace TAOCP.S1_2_3

open Finset

/-- Eq. (4) of Section 1.2.3, rule (a): the distributive law for a product of two sums. -/
theorem eq4 {R : Type*} [NonUnitalNonAssocSemiring R] (s t : Finset ℤ) (a b : ℤ → R) :
    (∑ i ∈ s, a i) * (∑ j ∈ t, b j) = ∑ i ∈ s, ∑ j ∈ t, a i * b j :=
  Finset.sum_mul_sum s t a b

/-- Eq. (5) of Section 1.2.3, rule (b): change of variable. If `p` maps the finite set `t` one to one onto `s`, then the sum of `a` over `s` is the sum of `a ∘ p` over `t`. The book takes for `t` the set of all `j` with `p j` in `s`; `eq5_book` states that form. -/
theorem eq5 {M : Type*} [AddCommMonoid M] (s t : Finset ℤ) (p : ℤ → ℤ)
    (hp : Set.BijOn p (t : Set ℤ) (s : Set ℤ)) (a : ℤ → M) :
    ∑ i ∈ s, a i = ∑ j ∈ t, a (p j) := by
  symm
  refine Finset.sum_nbij p (fun j hj => ?_) hp.injOn (fun i hi => ?_) (fun j _ => rfl)
  · exact_mod_cast hp.mapsTo (by exact_mod_cast hj)
  · exact_mod_cast hp.surjOn (by exact_mod_cast hi)

/-- Eq. (5) of Section 1.2.3 with the book's condition on `p`: for each `i` in `s` there is exactly one integer `j` with `p j = i`. Then the sum of `a` over `s` is the sum of `a (p j)` over all integers `j` with `p j` in `s`. That set is finite, and the sum over it is a `finsum`. -/
theorem eq5_book {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (p : ℤ → ℤ)
    (hp : ∀ i ∈ s, ∃! j, p j = i) (a : ℤ → M) :
    ∑ i ∈ s, a i = ∑ᶠ j ∈ p ⁻¹' (s : Set ℤ), a (p j) := by
  rw [← finsum_mem_coe_finset]
  symm
  refine finsum_mem_eq_of_bijOn p ⟨fun j hj => hj, fun j1 h1 j2 _ h => ?_, fun i hi => ?_⟩
    (fun j _ => rfl)
  · obtain ⟨j, -, hj⟩ := hp (p j1) h1
    exact (hj j1 rfl).trans (hj j2 h.symm).symm
  · obtain ⟨j, hj, -⟩ := hp i hi
    exact ⟨j, by rw [Set.mem_preimage, hj]; exact hi, hj⟩

/-- Eq. (6) of Section 1.2.3: the shift of the index by one. The sum of `a j` for `1 ≤ j ≤ n` is the sum of `a (j - 1)` for `2 ≤ j ≤ n + 1`. -/
theorem eq6 {M : Type*} [AddCommMonoid M] (n : ℤ) (a : ℤ → M) :
    ∑ j ∈ Finset.Icc 1 n, a j = ∑ j ∈ Finset.Icc 2 (n + 1), a (j - 1) := by
  apply eq5
  refine ⟨fun j hj => ?_, fun j hj k hk h => ?_, fun i hi => ?_⟩
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hj ⊢; omega
  · simp only at h; omega
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hi
    exact ⟨i + 1, by simp only [Finset.coe_Icc, Set.mem_Icc]; omega, by simp⟩

/-- Eq. (7) of Section 1.2.3, rule (c): the order of a double sum can be interchanged. -/
theorem eq7 {M : Type*} [AddCommMonoid M] (s t : Finset ℤ) (a : ℤ → ℤ → M) :
    ∑ i ∈ s, ∑ j ∈ t, a i j = ∑ j ∈ t, ∑ i ∈ s, a i j :=
  Finset.sum_comm

/-- Eq. (8) of Section 1.2.3: the sum of a sum of two sequences. -/
theorem eq8 {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (b c : ℤ → M) :
    ∑ i ∈ s, (b i + c i) = ∑ i ∈ s, b i + ∑ i ∈ s, c i :=
  Finset.sum_add_distrib

/-- Eq. (9) of Section 1.2.3: the interchange when the range of `j` depends on `i`. The relation `S i j` is `j ∈ t i`. The new range of `j` is the set of those `j` for which some `i` in `s` has `S i j`, and the inner sum is over the `i` in `s` with `S i j`. -/
theorem eq9 {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (t : ℤ → Finset ℤ) (a : ℤ → ℤ → M) :
    ∑ i ∈ s, ∑ j ∈ t i, a i j =
      ∑ j ∈ s.biUnion t, ∑ i ∈ s.filter (fun i => j ∈ t i), a i j := by
  apply Finset.sum_comm'
  intro i j
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨hi, hj⟩; exact ⟨⟨hi, hj⟩, i, hi, hj⟩
  · rintro ⟨⟨hi, hj⟩, _⟩; exact ⟨hi, hj⟩

/-- Eq. (10) of Section 1.2.3: the triangle `1 ≤ j ≤ i ≤ n` summed in the two orders. The indices are natural numbers, since they are at least 1. -/
theorem eq10 {M : Type*} [AddCommMonoid M] (n : ℕ) (a : ℕ → ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, a i j =
      ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc j n, a i j := by
  apply Finset.sum_comm'
  intro i j
  simp only [Finset.mem_Icc]
  omega

/-- Eq. (11) of Section 1.2.3, rule (d): the sums over two sets add up to the sum over the union and the sum over the intersection. -/
theorem eq11 {M : Type*} [AddCommMonoid M] (s t : Finset ℤ) (a : ℤ → M) :
    ∑ j ∈ s, a j + ∑ j ∈ t, a j = ∑ j ∈ s ∪ t, a j + ∑ j ∈ s ∩ t, a j :=
  Finset.sum_union_inter.symm

/-- Eq. (12) of Section 1.2.3: for `1 ≤ m ≤ n`, the term `a m` is counted twice in the two sums. -/
theorem eq12 {M : Type*} [AddCommMonoid M] (m n : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ n) (a : ℤ → M) :
    ∑ j ∈ Finset.Icc 1 m, a j + ∑ j ∈ Finset.Icc m n, a j = ∑ j ∈ Finset.Icc 1 n, a j + a m := by
  have e := eq11 (Finset.Icc 1 m) (Finset.Icc m n) a
  have hu : Finset.Icc 1 m ∪ Finset.Icc m n = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hi : Finset.Icc 1 m ∩ Finset.Icc m n = {m} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hu, hi, Finset.sum_singleton] at e
  exact e

/-- Example 1 of Section 1.2.3: a sum over `0 ≤ j ≤ n` splits into the even and the odd indices. The even ones are `2j` with `0 ≤ j ≤ n / 2`, and the odd ones are `2j + 1` with `0 ≤ j < n / 2`. Here `n / 2 + 1` and `(n + 1) / 2` use the division of ℕ, which rounds down on purpose: for the real quotient, `j ≤ n / 2` means `j < ⌊n / 2⌋ + 1`, and `j < n / 2` means `j < ⌈n / 2⌉ = ⌊(n + 1) / 2⌋`. -/
theorem example1 {M : Type*} [AddCommMonoid M] (n : ℕ) (a : ℕ → M) :
    ∑ j ∈ Finset.range (n + 1), a j =
      ∑ j ∈ Finset.range (n / 2 + 1), a (2 * j) +
        ∑ j ∈ Finset.range ((n + 1) / 2), a (2 * j + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp [Finset.sum_range_succ]
    | n + 2 =>
      rw [show (n + 2) / 2 + 1 = (n / 2 + 1) + 1 by omega,
        show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, show n + 2 + 1 = n + 1 + 1 + 1 by omega]
      rw [Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ _ (n + 1), ih n (by omega),
        Finset.sum_range_succ _ (n / 2 + 1), Finset.sum_range_succ _ ((n + 1) / 2)]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show 2 * ((k + k) / 2 + 1) = k + k + 1 + 1 by omega,
          show 2 * ((k + k + 1) / 2) + 1 = k + k + 1 by omega]
        abel
      · rw [show 2 * ((2 * k + 1) / 2 + 1) = 2 * k + 1 + 1 by omega,
          show 2 * ((2 * k + 1 + 1) / 2) + 1 = 2 * k + 1 + 1 + 1 by omega]
        abel

/-- Eq. (13) of Section 1.2.3 (Example 2), without the division: twice the sum of `a_i a_j` over `0 ≤ j ≤ i ≤ n` is the square of the sum plus the sum of the squares. -/
theorem eq13 {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) :
    2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), a i * a j =
      (∑ i ∈ Finset.range (n + 1), a i) ^ 2 + ∑ i ∈ Finset.range (n + 1), a i ^ 2 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ (fun i => a i) (n + 1),
      Finset.sum_range_succ (fun i => a i ^ 2) (n + 1), Finset.sum_range_succ (fun j => a (n + 1) * a j)
      (n + 1), ← Finset.mul_sum]
    linear_combination ih

/-- Eq. (13) of Section 1.2.3 (Example 2) in a field of characteristic zero, with the factor `1/2`. -/
theorem eq13_div {K : Type*} [Field K] [CharZero K] (n : ℕ) (a : ℕ → K) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), a i * a j =
      ((∑ i ∈ Finset.range (n + 1), a i) ^ 2 + ∑ i ∈ Finset.range (n + 1), a i ^ 2) / 2 := by
  rw [← eq13, mul_div_cancel_left₀ _ (by norm_num : (2 : K) ≠ 0)]

/-- Eq. (14) of Section 1.2.3 (Example 3): the geometric progression, for `x ≠ 1` and `n ≥ 0`. -/
theorem eq14 {K : Type*} [Field K] (a x : K) (hx : x ≠ 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), a * x ^ j = a * ((1 - x ^ (n + 1)) / (1 - x)) := by
  rw [← Finset.mul_sum, geom_sum_eq hx, mul_eq_mul_left_iff]
  left
  rw [show 1 - x = -(x - 1) by ring, show 1 - x ^ (n + 1) = -(x ^ (n + 1) - 1) by ring,
    neg_div_neg_eq]

/-- Eq. (15) of Section 1.2.3 (Example 4): the arithmetic progression, for `n ≥ 0`. -/
theorem eq15 {K : Type*} [Field K] [CharZero K] (a b : K) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (a + b * j) = a * (n + 1) + b * n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Eq. (16) of Section 1.2.3: the bracket `[P]` is 1 when `P` holds and 0 when it does not. The bracket is `TAOCP.iverson`. -/
theorem eq16 {R : Type*} [Zero R] [One R] (P : Prop) [Decidable P] :
    (TAOCP.iverson P : R) = if P then 1 else 0 :=
  rfl

/-- Eq. (17) of Section 1.2.3, inside a finite set: the sum over the `j` in `s` with `R j` is the sum over `s` of the terms times the bracket of the relation. The book's right side is over all integers; `eq17_all` states that form. -/
theorem eq17 {M : Type*} [NonAssocSemiring M] (s : Finset ℤ) (R : ℤ → Prop) [DecidablePred R]
    (a : ℤ → M) :
    ∑ j ∈ s.filter R, a j = ∑ j ∈ s, a j * TAOCP.iverson (R j) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R j <;> simp [TAOCP.iverson, h]

/-- Eq. (17) of Section 1.2.3 with the right side over all integers, as in the book. If `s` is the finite set of the `j` with `R j`, then the sum over `s` is the sum over all integers of `a j [R j]`. -/
theorem eq17_all {M : Type*} [NonAssocSemiring M] (s : Finset ℤ) (R : ℤ → Prop)
    [DecidablePred R] (hs : ∀ j, j ∈ s ↔ R j) (a : ℤ → M) :
    ∑ j ∈ s, a j = ∑ᶠ j : ℤ, a j * TAOCP.iverson (R j) := by
  have hsub : Function.support (fun j => a j * (TAOCP.iverson (R j) : M)) ⊆ (s : Set ℤ) := by
    intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.mem_coe, hs]
    by_contra h
    exact hj (by simp [TAOCP.iverson, h])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [TAOCP.iverson, (hs j).1 hj]

/-- Eq. (18) of Section 1.2.3, for a finite set `t` of indices `j`, each with `p j` in `s`: the sum of `a (p j)` over `t` is the sum over `i` in `s` of `a i` times the sum of the brackets `[i = p j]` over `t`. No condition on `p` is needed. When `t` is the set of all `j` with `p j` in `s` and `p` takes each value in `s` once, the inner sum is 1, and this gives Eq. (5). -/
theorem eq18 {M : Type*} [NonAssocSemiring M] (s t : Finset ℤ) (p : ℤ → ℤ)
    (hp : ∀ j ∈ t, p j ∈ s) (a : ℤ → M) :
    ∑ j ∈ t, a (p j) = ∑ i ∈ s, a i * ∑ j ∈ t, TAOCP.iverson (i = p j) := by
  rw [← Finset.sum_fiberwise_of_maps_to' hp a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p j = i
  · simp [TAOCP.iverson, h]
  · simp [TAOCP.iverson, h, Ne.symm h]

/-- Eq. (19) of Section 1.2.3: the Kronecker delta `δ_ij` is the bracket `[i = j]`. The statement gives its main use: a sum against it picks out one term. -/
theorem eq19 {M : Type*} [NonAssocSemiring M] (s : Finset ℤ) (a : ℤ → M) (i : ℤ) :
    ∑ j ∈ s, a j * TAOCP.iverson (i = j) = if i ∈ s then a i else 0 := by
  have : ∀ j, a j * (TAOCP.iverson (i = j) : M) = if i = j then a j else 0 := by
    intro j
    by_cases h : i = j <;> simp [TAOCP.iverson, h]
  simp only [this]
  rw [Finset.sum_ite_eq]

/-- Eq. (20) of Section 1.2.3: a product with no index has the value 1. -/
theorem eq20 {M : Type*} [CommMonoid M] (a : ℤ → M) : ∏ j ∈ (∅ : Finset ℤ), a j = 1 :=
  Finset.prod_empty

/-- Rule (b) of Section 1.2.3 for products, as in Eq. (5): if `p` maps the finite set `t` one to one onto `s`, the product of `a` over `s` is the product of `a ∘ p` over `t`. -/
theorem eq5_prod {M : Type*} [CommMonoid M] (s t : Finset ℤ) (p : ℤ → ℤ)
    (hp : Set.BijOn p (t : Set ℤ) (s : Set ℤ)) (a : ℤ → M) :
    ∏ i ∈ s, a i = ∏ j ∈ t, a (p j) := by
  symm
  refine Finset.prod_nbij p (fun j hj => ?_) hp.injOn (fun i hi => ?_) (fun j _ => rfl)
  · exact_mod_cast hp.mapsTo (by exact_mod_cast hj)
  · exact_mod_cast hp.surjOn (by exact_mod_cast hi)

/-- Rule (c) of Section 1.2.3 for products, as in Eq. (7): the order of a double product can be interchanged. -/
theorem eq7_prod {M : Type*} [CommMonoid M] (s t : Finset ℤ) (a : ℤ → ℤ → M) :
    ∏ i ∈ s, ∏ j ∈ t, a i j = ∏ j ∈ t, ∏ i ∈ s, a i j :=
  Finset.prod_comm

/-- Rule (d) of Section 1.2.3 for products, as in Eq. (11): the products over two sets multiply to the product over the union times the product over the intersection. -/
theorem eq11_prod {M : Type*} [CommMonoid M] (s t : Finset ℤ) (a : ℤ → M) :
    (∏ j ∈ s, a j) * ∏ j ∈ t, a j = (∏ j ∈ s ∪ t, a j) * ∏ j ∈ s ∩ t, a j :=
  Finset.prod_union_inter.symm

/-- Eq. (21) of Section 1.2.3: the identity of brackets that gives Eq. (9). With `S' j` the statement that some `i` has `R i` and `S i j`, we have `[R i][S i j] = [S' j][R i and S i j]`. -/
theorem eq21 {M : Type*} [MulZeroOneClass M] (R : ℤ → Prop) (S : ℤ → ℤ → Prop)
    [DecidablePred R] [∀ i j, Decidable (S i j)] [∀ j, Decidable (∃ i, R i ∧ S i j)]
    (i j : ℤ) :
    (TAOCP.iverson (R i) : M) * TAOCP.iverson (S i j) = TAOCP.iverson (∃ i, R i ∧ S i j) * TAOCP.iverson (R i ∧ S i j) := by
  by_cases h1 : R i <;> by_cases h2 : S i j
  · have : ∃ i, R i ∧ S i j := ⟨i, h1, h2⟩
    simp [TAOCP.iverson, h1, h2, this]
  · simp [TAOCP.iverson, h1, h2]
  · simp [TAOCP.iverson, h1, h2]
  · simp [TAOCP.iverson, h1, h2]

end TAOCP.S1_2_3
