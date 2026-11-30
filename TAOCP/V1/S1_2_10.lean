/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_9

/-!
# Section 1.2.10: analysis of an algorithm

Algorithm M finds the maximum of `X[1], ..., X[n]`. The quantity to study is `A`, the number of times step M4 changes the current maximum. This file models the scan of Algorithm M on a list, counts the permutations by the value of `A` (Eq. (1), (4), (5), (9)), builds the generating function `G_n` as a polynomial (Eq. (6) to (8)), and gets the mean and variance of `A` from it (Eq. (10) to (16), Theorem A). The coin tossing and uniform examples of the end of the section are stated with the same tools.

The model of Algorithm M takes the list in the order of examination: its head is `X[n]`, then `X[n-1]`, and so on down to `X[1]`. The step counts of the table (M1 once, M2 `n` times, M3 and M5 `n - 1` times) are not stated: they follow the control flow, and only `A` carries information.

Left out: the cumulants of Eq. (23) and the contour of Chebyshev's inequality remarks.
-/

open Finset Polynomial TAOCP

namespace TAOCP.S1_2_10

/-! ### Algorithm M on a list -/

/-- The scan of steps M2 to M5. `chgAux m l` is the number of times M4 runs when the current maximum is `m` and the entries still to be examined are `l`. -/
def chgAux (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => if y ≤ m then chgAux m ys else chgAux y ys + 1

/-- The value `A` of Algorithm M on the examined list `X[n], X[n-1], ..., X[1]`. The head is the initial maximum of step M1. -/
def changes : List ℕ → ℕ
  | [] => 0
  | y :: ys => chgAux y ys

/-- Algorithm M: the final current maximum and the number of changes, when the scan starts with maximum `m` on the list `l`. -/
def runM (m : ℕ) : List ℕ → ℕ × ℕ
  | [] => (m, 0)
  | y :: ys => if y ≤ m then runM m ys else ((runM y ys).1, (runM y ys).2 + 1)

/-- Algorithm M computes the maximum of the entries and counts the changes with `chgAux`. -/
theorem runM_eq (l : List ℕ) : ∀ m : ℕ, runM m l = (l.foldl max m, chgAux m l) := by
  induction l with
  | nil => intro m; simp [runM, chgAux]
  | cons y ys ih =>
    intro m
    by_cases h : y ≤ m
    · simp [runM, chgAux, h, ih, max_eq_left h]
    · have h' : m ≤ y := le_of_not_ge h
      simp [runM, chgAux, h, ih, max_eq_right h']

/-- The change count never exceeds the number of entries still to be examined. -/
theorem chgAux_le (l : List ℕ) : ∀ m : ℕ, chgAux m l ≤ l.length := by
  induction l with
  | nil => intro m; simp [chgAux]
  | cons y ys ih =>
    intro m
    unfold chgAux
    split_ifs
    · exact Nat.le_succ_of_le (ih m)
    · simpa using ih y

/-- The maximum value of `A` is `n - 1`: for a list with `n ≥ 1` entries, `A + 1 ≤ n`. -/
theorem changes_lt (y : ℕ) (ys : List ℕ) : changes (y :: ys) < (y :: ys).length := by
  have := chgAux_le ys y
  simpa [changes] using Nat.lt_succ_of_le this

/-- The minimum value of `A` is zero: it happens exactly when the first entry examined, `X[n]`, is a maximum. -/
theorem chgAux_eq_zero_iff (l : List ℕ) : ∀ m : ℕ, chgAux m l = 0 ↔ ∀ y ∈ l, y ≤ m := by
  induction l with
  | nil => intro m; simp [chgAux]
  | cons y ys ih =>
    intro m
    unfold chgAux
    by_cases h : y ≤ m
    · simp [h, ih m]
    · simp [h]

/-- The case `A = n - 1` of the maximum: if the entries examined are strictly increasing, every entry causes a change. -/
theorem chgAux_of_pairwise (l : List ℕ) :
    ∀ m : ℕ, List.Pairwise (· < ·) (m :: l) → chgAux m l = l.length := by
  induction l with
  | nil => intro m _; simp [chgAux]
  | cons y ys ih =>
    intro m h
    rw [List.pairwise_cons] at h
    have hy : m < y := h.1 y (by simp)
    unfold chgAux
    rw [if_neg (not_le.2 hy), ih y (by
      exact h.2)]
    simp

/-- The minimum value of `A` is zero: `A = 0` exactly when `X[n]` is a maximum of all the entries. -/
theorem changes_eq_zero_iff (x : ℕ) (xs : List ℕ) : changes (x :: xs) = 0 ↔ ∀ y ∈ xs, y ≤ x :=
  chgAux_eq_zero_iff xs x

/-- The maximum value of `A` is `n - 1`: it is reached when `X[1] > X[2] > ... > X[n]`, that is, when the examined list is strictly increasing. -/
theorem changes_of_pairwise (x : ℕ) (xs : List ℕ) (h : List.Pairwise (· < ·) (x :: xs)) :
    changes (x :: xs) + 1 = (x :: xs).length := by
  simp [changes, chgAux_of_pairwise xs x h]

/-! ### Counting the permutations by the value of `A` -/

/-- Inserting an entry that is smaller than all the others, in any position other than the front, does not change the scan. -/
theorem chgAux_insert (t : ℕ) (ys : List ℕ) :
    ∀ m : ℕ, t ≤ m → (∀ z ∈ ys, t ≤ z) →
      ∀ p ∈ List.permutations'Aux t ys, chgAux m p = chgAux m ys := by
  induction ys with
  | nil =>
    intro m hm _ p hp
    simp only [List.permutations'Aux, List.mem_singleton] at hp
    subst hp
    simp [chgAux, hm]
  | cons y ys ih =>
    intro m hm hz p hp
    rw [List.permutations'Aux, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · simp [chgAux, hm]
    · have hty : t ≤ y := hz y (by simp)
      have hz' : ∀ z ∈ ys, t ≤ z := fun z hz2 => hz z (by simp [hz2])
      simp only [chgAux]
      split_ifs
      · exact ih m hm hz' q hq
      · rw [ih y hty hz' q hq]

/-- Putting a new smallest entry `t` into a list with `n ≥ 1` entries gives `n + 1` lists. At the front it adds one change. In the other `n` places it adds none. -/
theorem map_changes_insert (t y : ℕ) (ys : List ℕ) (h : ∀ z ∈ y :: ys, t < z) :
    (List.permutations'Aux t (y :: ys)).map changes =
      (changes (y :: ys) + 1) :: List.replicate (ys.length + 1) (changes (y :: ys)) := by
  rw [List.permutations'Aux, List.map_cons, List.map_map]
  have h1 : changes (t :: y :: ys) = changes (y :: ys) + 1 := by
    have : ¬ y ≤ t := not_le.2 (h y (by simp))
    simp [changes, chgAux, this]
  have h2 : List.map (changes ∘ List.cons y) (List.permutations'Aux t ys) =
      List.replicate (ys.length + 1) (changes (y :: ys)) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [List.length_permutations'Aux], ?_⟩
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    have hty : t ≤ y := (h y (by simp)).le
    have hz' : ∀ z ∈ ys, t ≤ z := fun z hz2 => (h z (by simp [hz2])).le
    simp only [Function.comp, changes]
    exact chgAux_insert t ys y hty hz' q hq
  rw [h1, h2]

/-- The number of permutations of the list `l` for which `A = k`. -/
def N (l : List ℕ) (k : ℕ) : ℕ := ((l.permutations').map changes).count k

theorem count_insert (t : ℕ) (p : List ℕ) (hp : p ≠ []) (h : ∀ z ∈ p, t < z) (k : ℕ) :
    ((List.permutations'Aux t p).map changes).count k =
      (if changes p + 1 = k then 1 else 0) + (if changes p = k then p.length else 0) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons y ys =>
    rw [map_changes_insert t y ys h, List.count_cons, List.count_replicate]
    simp only [beq_iff_eq, List.length_cons]
    split_ifs <;> omega

theorem sum_ite_count (L : List (List ℕ)) (g : List ℕ → ℕ) (k c : ℕ) :
    (L.map fun p => if g p = k then c else 0).sum = c * (L.map g).count k := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    split_ifs <;> ring

theorem N_cons_aux (t : ℕ) (ts : List ℕ) (hne : ts ≠ []) (h : ∀ z ∈ ts, t < z) (k : ℕ) :
    N (t :: ts) k = (ts.permutations'.map fun p =>
      (if changes p + 1 = k then 1 else 0) + (if changes p = k then ts.length else 0)).sum := by
  simp only [N, List.permutations', List.map_flatMap, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hperm := List.mem_permutations'.1 hp
  have hlen := hperm.length_eq
  have hp0 : p ≠ [] := by
    intro h0
    rw [h0] at hlen
    exact hne (List.length_eq_zero_iff.1 hlen.symm)
  have hp1 : ∀ z ∈ p, t < z := fun z hz => h z (hperm.mem_iff.1 hz)
  simp only [Function.comp]
  rw [count_insert t p hp0 hp1 k, hlen]

/-- Eq. (4) of Section 1.2.10, counting form, for the case `A = k + 1`. Putting the new smallest entry in front of a list with `n ≥ 1` entries gives `P_(n+1, k+1) = P_(n, k) + n P_(n, k+1)`. -/
theorem N_cons_succ (t : ℕ) (ts : List ℕ) (hne : ts ≠ []) (h : ∀ z ∈ ts, t < z) (k : ℕ) :
    N (t :: ts) (k + 1) = N ts k + ts.length * N ts (k + 1) := by
  rw [N_cons_aux t ts hne h, List.sum_map_add]
  simp only [Nat.add_right_cancel_iff]
  rw [sum_ite_count _ changes k 1, sum_ite_count _ changes (k + 1) ts.length]
  simp [N]

/-- Eq. (4) of Section 1.2.10, counting form, for the case `A = 0`: `P_(n+1, 0) = n P_(n, 0)`. -/
theorem N_cons_zero (t : ℕ) (ts : List ℕ) (hne : ts ≠ []) (h : ∀ z ∈ ts, t < z) :
    N (t :: ts) 0 = ts.length * N ts 0 := by
  rw [N_cons_aux t ts hne h, List.sum_map_add]
  rw [sum_ite_count _ changes 0 ts.length]
  simp [N]

/-- The count `N` is a Stirling number of the first kind. -/
theorem N_eq_stirling (n : ℕ) :
    ∀ l : List ℕ, l.length = n + 1 → List.Pairwise (· < ·) l →
      ∀ k, N l k = Nat.stirlingFirst (n + 1) (k + 1) := by
  induction n with
  | zero =>
    intro l hl _ k
    match l, hl with
    | [t], _ =>
      rcases k with _ | k
      · simp [N, List.permutations', List.permutations'Aux, changes, chgAux, Nat.stirlingFirst]
      · have : Nat.stirlingFirst 1 (k + 1 + 1) = 0 := Nat.stirlingFirst_eq_zero_of_lt (by omega)
        simp [N, List.permutations', List.permutations'Aux, changes, chgAux, this]
  | succ n ih =>
    intro l hl hp k
    match l, hl, hp with
    | t :: ts, hl, hp =>
      rw [List.pairwise_cons] at hp
      have hlen : ts.length = n + 1 := by simpa using hl
      have hne : ts ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen
      rcases k with _ | k
      · rw [N_cons_zero t ts hne hp.1, ih ts hlen hp.2 0, hlen,
          Nat.stirlingFirst_succ_succ (n + 1) 0, Nat.stirlingFirst_succ_zero]
        simp
      · rw [N_cons_succ t ts hne hp.1, ih ts hlen hp.2 k, ih ts hlen hp.2 (k + 1), hlen,
          Nat.stirlingFirst_succ_succ (n + 1) (k + 1)]
        ring

/-- The number of permutations of `{0, ..., n-1}` is `n!`. -/
theorem length_permutations'_range (n : ℕ) : (List.range n).permutations'.length = n.factorial := by
  rw [← (List.permutations_perm_permutations' (List.range n)).length_eq, List.length_permutations]
  simp

/-- Eq. (1) of Section 1.2.10: the probability `p_(nk)` that `A = k`, when each of the `n!` permutations of `n` distinct values is equally likely. It is the number of permutations with `A = k` divided by `n!`. The permutations are those of `0, ..., n - 1`, as lists in the order of examination. -/
def prob (n k : ℕ) : ℚ := (N (List.range n) k : ℚ) / n.factorial

/-- Eq. (9) of Section 1.2.10: `p_(nk) = [n, k+1] / n!` for `n ≥ 1`, with the Stirling numbers of the first kind. -/
theorem eq9 (n k : ℕ) (hn : 1 ≤ n) : prob n k = (stirling1 n (k + 1) : ℚ) / n.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold prob
  rw [N_eq_stirling m (List.range (m + 1)) (by simp) List.pairwise_lt_range k]
  rfl

/-- Eq. (5) of Section 1.2.10: `p_(1k)` is `1` for `k = 0` and `0` otherwise. -/
theorem eq5 (k : ℕ) : prob 1 k = if k = 0 then 1 else 0 := by
  rw [eq9 1 k le_rfl]
  rcases k with _ | k
  · simp [stirling1, Nat.stirlingFirst]
  · have : Nat.stirlingFirst 1 (k + 1 + 1) = 0 := Nat.stirlingFirst_eq_zero_of_lt (by omega)
    simp [stirling1, this]

/-- Eq. (4) of Section 1.2.10, for `A = k + 1`: `p_(n+1, k+1) = p_(n, k) / (n+1) + n p_(n, k+1) / (n+1)`, for `n ≥ 1`. -/
theorem eq4_succ (n k : ℕ) (hn : 1 ≤ n) :
    prob (n + 1) (k + 1) =
      (1 / ((n : ℚ) + 1)) * prob n k + ((n : ℚ) / ((n : ℚ) + 1)) * prob n (k + 1) := by
  rw [eq9 (n + 1) (k + 1) (by omega), eq9 n k hn, eq9 n (k + 1) hn]
  simp only [stirling1, Nat.stirlingFirst_succ_succ, Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Eq. (4) of Section 1.2.10, for `A = 0`: `p_(n+1, 0) = n p_(n, 0) / (n+1)`, for `n ≥ 1`. -/
theorem eq4_zero (n : ℕ) (hn : 1 ≤ n) :
    prob (n + 1) 0 = ((n : ℚ) / ((n : ℚ) + 1)) * prob n 0 := by
  rw [eq9 (n + 1) 0 (by omega), eq9 n 0 hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [stirling1, Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (m : ℚ) + 1 ≠ 0 := by positivity
  have h3 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The example of Section 1.2.10 for `n = 3`: `p_30 = 1/3`, `p_31 = 1/2`, `p_32 = 1/6`, and the mean is `5/6`. -/
theorem example_three :
    prob 3 0 = 1 / 3 ∧ prob 3 1 = 1 / 2 ∧ prob 3 2 = 1 / 6 ∧
      (0 * prob 3 0 + 1 * prob 3 1 + 2 * prob 3 2 = 5 / 6) := by
  have h0 := eq9 3 0 (by omega)
  have h1 := eq9 3 1 (by omega)
  have h2 := eq9 3 2 (by omega)
  have s0 : stirling1 3 1 = 2 := by decide
  have s1 : stirling1 3 2 = 3 := by decide
  have s2 : stirling1 3 3 = 1 := by decide
  rw [s0] at h0
  rw [s1] at h1
  rw [s2] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; norm_num [Nat.factorial]
  · rw [h1]; norm_num [Nat.factorial]
  · rw [h2]; norm_num [Nat.factorial]
  · rw [h0, h1, h2]; norm_num [Nat.factorial]

/-! ### Mean and variance from a generating function -/

/-- Eq. (12) of Section 1.2.10: the mean of the distribution with generating function `G` is `G'(1)`. -/
noncomputable def mean (G : ℚ[X]) : ℚ := (derivative G).eval 1

/-- Eq. (13) of Section 1.2.10: the variance is `G''(1) + G'(1) - G'(1)^2`. -/
noncomputable def var (G : ℚ[X]) : ℚ := (derivative (derivative G)).eval 1 + mean G - mean G ^ 2

/-- Eq. (10) of Section 1.2.10, first part: `G'(1)` is the sum of `k p_k`, where `p_k` is the coefficient of `z^k`. -/
theorem eq10_mean (G : ℚ[X]) : mean G = G.sum (fun k a => (k : ℚ) * a) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : mean (p + q) = mean p + mean q := by simp [mean]
    rw [this, hp, hq, Polynomial.sum_add_index p q _ (by simp) (by intros; ring)]
  | monomial n a =>
    unfold Polynomial.sum
    by_cases ha : a = 0
    · simp [ha, mean]
    · rw [support_monomial n ha]
      simp [mean, derivative_monomial] <;> ring

theorem second_moment (G : ℚ[X]) :
    (derivative (derivative G)).eval 1 + mean G = G.sum (fun k a => (k : ℚ) ^ 2 * a) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (derivative (derivative (p + q))).eval 1 + mean (p + q) =
        ((derivative (derivative p)).eval 1 + mean p) + ((derivative (derivative q)).eval 1 + mean q) := by
      simp [mean]; ring
    rw [this, hp, hq, Polynomial.sum_add_index p q _ (by simp) (by intros; ring)]
  | monomial n a =>
    rcases n with _ | n
    · simp [mean, Polynomial.sum_monomial_index]
    · unfold Polynomial.sum
      by_cases ha : a = 0
      · simp [ha, mean]
      · rw [support_monomial (n + 1) ha]
        simp [mean, derivative_monomial] <;> ring

/-- Eq. (10) of Section 1.2.10, second part, together with Eq. (13): the variance is `sum k^2 p_k - mean^2`. -/
theorem eq13 (G : ℚ[X]) :
    var G = G.sum (fun k a => (k : ℚ) ^ 2 * a) - mean G ^ 2 := by
  rw [var, ← second_moment] <;> ring

/-- Theorem A of Section 1.2.10, mean part: the mean of a product of generating functions with `G(1) = H(1) = 1` is the sum of the means. -/
theorem theoremA_mean (G H : ℚ[X]) (hG : G.eval 1 = 1) (hH : H.eval 1 = 1) :
    mean (G * H) = mean G + mean H := by
  simp [mean, derivative_mul, hG, hH] <;> ring

/-- Theorem A of Section 1.2.10, variance part, Eq. (15): the variance of a product is the sum of the variances. -/
theorem theoremA_var (G H : ℚ[X]) (hG : G.eval 1 = 1) (hH : H.eval 1 = 1) :
    var (G * H) = var G + var H := by
  have hm := theoremA_mean G H hG hH
  simp only [var, hm]
  simp [mean, derivative_mul, hG, hH] <;> ring

/-! ### The generating function of Algorithm M -/

/-- Eq. (6) of Section 1.2.10: the generating function `G_n(z) = sum p_(nk) z^k`. The sum stops at `n - 1` because `A ≤ n - 1`. -/
noncomputable def pgf (n : ℕ) : ℚ[X] := ∑ k ∈ range n, C (prob n k) * X ^ k

theorem prob_eq_zero (n k : ℕ) (hn : 1 ≤ n) (h : n ≤ k) : prob n k = 0 := by
  have : stirling1 n (k + 1) = 0 := Nat.stirlingFirst_eq_zero_of_lt (by omega)
  rw [eq9 n k hn, this]
  simp

theorem coeff_pgf (n k : ℕ) (hn : 1 ≤ n) : (pgf n).coeff k = prob n k := by
  rw [pgf, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases h : k < n
  · simp [h]
  · simp [h, prob_eq_zero n k hn (by omega)]

/-- The factor `Q_n(z) = (z + n - 1) / n` of Eq. (7) of Section 1.2.10, written with `n` replaced by `n + 1`. -/
noncomputable def Q (n : ℕ) : ℚ[X] := C (1 / ((n : ℚ) + 1)) * (X + C (n : ℚ))

/-- Eq. (7) of Section 1.2.10: `G_(n+1)(z) = (z + n) / (n + 1) * G_n(z)` for `n ≥ 1`. -/
theorem eq7 (n : ℕ) (hn : 1 ≤ n) : pgf (n + 1) = pgf n * Q n := by
  have hq : pgf n * Q n = C (1 / ((n : ℚ) + 1)) * (X * pgf n) + C (n / ((n : ℚ) + 1)) * pgf n := by
    simp only [Q, C_mul, div_eq_mul_inv, one_mul]
    ring
  rw [hq]
  ext k
  rw [coeff_pgf (n + 1) k (by omega)]
  rcases k with _ | k
  · rw [eq4_zero n hn]
    simp [coeff_pgf n 0 hn]
  · rw [eq4_succ n k hn]
    simp [coeff_pgf n _ hn, coeff_X_mul] <;> ring

theorem pgf_one : pgf 1 = 1 := by
  simp [pgf, eq5]

theorem eval_Q (n : ℕ) : (Q n).eval 1 = 1 := by
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  simp [Q]
  field_simp
  ring

/-- Eq. (11) of Section 1.2.10: `G_n(1) = 1`, the probabilities add up to one. -/
theorem eq11 (n : ℕ) (hn : 1 ≤ n) : (pgf n).eval 1 = 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [pgf_one]
  | succ n hn ih => rw [eq7 n hn, eval_mul, ih, eval_Q, one_mul]

theorem mean_Q (n : ℕ) : mean (Q n) = 1 / ((n : ℚ) + 1) := by
  simp [mean, Q]

theorem var_Q (n : ℕ) : var (Q n) = 1 / ((n : ℚ) + 1) - (1 / ((n : ℚ) + 1)) ^ 2 := by
  simp [var, mean, Q]

/-- Eq. (14) of Section 1.2.10: the mean of `A` is `H_n - 1`. -/
theorem eq14 (n : ℕ) (hn : 1 ≤ n) : mean (pgf n) = harmonic n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [pgf_one, mean]
  | succ n hn ih =>
    rw [eq7 n hn, theoremA_mean _ _ (eq11 n hn) (eval_Q n), ih, mean_Q, harmonic_succ]
    push_cast
    ring

/-- Eq. (16) of Section 1.2.10: the variance of `A` is `H_n - H_n^(2)`. -/
theorem eq16_var (n : ℕ) (hn : 1 ≤ n) : var (pgf n) = harmonic n - harmonicPow 2 n := by
  induction n, hn using Nat.le_induction with
  | base => simp [pgf_one, var, mean, harmonicPow]
  | succ n hn ih =>
    rw [eq7 n hn, theoremA_var _ _ (eq11 n hn) (eval_Q n), ih, var_Q, harmonic_succ,
      harmonicPow_succ]
    push_cast
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-! ### The coin-tossing and uniform examples -/

/-- Eq. (18) of Section 1.2.10: the generating function of the number of heads in `n` tosses. -/
noncomputable def coin (p : ℚ) (n : ℕ) : ℚ[X] := (C (1 - p) + C p * X) ^ n

theorem eval_coin (p : ℚ) (n : ℕ) : (coin p n).eval 1 = 1 := by
  simp [coin]

/-- Eq. (19) of Section 1.2.10: the mean and variance of the number of heads are `p n` and `p (1 - p) n`. -/
theorem eq19 (p : ℚ) (n : ℕ) :
    mean (coin p n) = p * n ∧ var (coin p n) = p * (1 - p) * n := by
  induction n with
  | zero => simp [coin, mean, var]
  | succ n ih =>
    have hc : coin p (n + 1) = coin p n * (C (1 - p) + C p * X) := by simp [coin, pow_succ]
    have h1 : (C (1 - p) + C p * X : ℚ[X]).eval 1 = 1 := by simp
    have hm := theoremA_mean _ _ (eval_coin p n) h1
    have hv := theoremA_var (coin p n) _ (eval_coin p n) h1
    rw [hc]
    have e1 : mean (C (1 - p) + C p * X : ℚ[X]) = p := by simp [mean]
    have e2 : var (C (1 - p) + C p * X : ℚ[X]) = p * (1 - p) := by simp [var, mean]; ring
    refine ⟨?_, ?_⟩
    · rw [hm, e1, ih.1]; push_cast; ring
    · rw [hv, e2, ih.2]; push_cast; ring

/-- Eq. (20) of Section 1.2.10: the generating function of a value that is equally likely to be `1, ..., n`. -/
noncomputable def unif (n : ℕ) : ℚ[X] := ∑ k ∈ range n, C (1 / (n : ℚ)) * X ^ (k + 1)

theorem sum_range_succ_mul (n : ℕ) : ∑ k ∈ range n, ((k : ℚ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_second (n : ℕ) :
    ∑ k ∈ range n, ((k : ℚ) + 1) * k = (n - 1) * n * (n + 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem eval_d1 (c : ℚ) (m : ℕ) : (derivative (C c * X ^ m)).eval 1 = c * m := by
  simp only [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]

theorem eval_d2 (c : ℚ) (m : ℕ) :
    (derivative (derivative (C c * X ^ m))).eval 1 = c * m * ((m - 1 : ℕ) : ℚ) := by
  simp only [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]

/-- Eq. (22) of Section 1.2.10, mean and second derivative: `G'(1) = (n+1)/2` and `G''(1) = (n+1)(n-1)/3`. -/
theorem eq22_derivs (n : ℕ) (hn : 1 ≤ n) :
    (derivative (unif n)).eval 1 = ((n : ℚ) + 1) / 2 ∧
      (derivative (derivative (unif n))).eval 1 = ((n : ℚ) + 1) * (n - 1) / 3 := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  constructor
  · have hu : (derivative (unif n)).eval 1 = ∑ k ∈ range n, (1 / (n : ℚ)) * ((k + 1 : ℕ) : ℚ) := by
      simp only [unif, map_sum, eval_finsetSum, eval_d1]
    rw [hu]
    push_cast
    rw [← Finset.mul_sum, sum_range_succ_mul]
    field_simp
  · have hu : (derivative (derivative (unif n))).eval 1 =
        ∑ k ∈ range n, (1 / (n : ℚ)) * ((k + 1 : ℕ) : ℚ) * ((k + 1 - 1 : ℕ) : ℚ) := by
      simp only [unif, map_sum, eval_finsetSum, eval_d2]
    rw [hu]
    have : ∑ k ∈ range n, (1 / (n : ℚ)) * ((k + 1 : ℕ) : ℚ) * ((k + 1 - 1 : ℕ) : ℚ) =
        (1 / (n : ℚ)) * ∑ k ∈ range n, ((k : ℚ) + 1) * k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp [mul_assoc]
    rw [this, sum_range_second]
    field_simp

/-- Eq. (22) of Section 1.2.10: the mean `(n+1)/2` and the variance `(n+1)(n-1)/12` of the uniform distribution. -/
theorem eq22 (n : ℕ) (hn : 1 ≤ n) :
    mean (unif n) = ((n : ℚ) + 1) / 2 ∧ var (unif n) = ((n : ℚ) + 1) * (n - 1) / 12 := by
  obtain ⟨h1, h2⟩ := eq22_derivs n hn
  refine ⟨h1, ?_⟩
  rw [var, h2]
  unfold mean
  rw [h1]
  ring

end TAOCP.S1_2_10
