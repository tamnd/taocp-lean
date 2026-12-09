/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_2

/-!
# Section 5.4.3: The cascade merge

The section sorts on `T = P + 1` tapes by passes in which a `P`-way merge, a `(P-1)`-way merge, and so on down to a one-way merge (a copy) are done in turn. This file models the run counts of the tapes, not the records.

Part one defines the perfect cascade distributions (`cdist P n i`, the number of runs on tape `i` at level `n`, with the input tapes numbered from `0`). Level `0` is one run on tape `0`, and level `n + 1` is obtained by the cascade rule: tape `i` receives the old counts of tapes `0, ..., P - 1 - i` (equation (1) of the book). The file proves that the counts decrease along the tapes (`cdist_anti`), the shifted form of the rule behind equation (4) (`cdist_pred`, `cdist_last`), the number of runs on the first tape of the next level is the total of this level (`cdist_succ_zero`), the total of the next level (`ctotal_succ`), the matrix form of exercise 6 (`Qmat_pow_row`), and the tables of levels for `T = 3, 4, 5, 6` tapes, checked by `decide +kernel` (kernel evaluation, no extra axiom).

Part two proves the exact relation between the total number of runs and the level. The perfect distribution of level `n` holds `a_{n+1}` runs, where `a_n` is the count on the first tape. The sequence `a_n` satisfies a linear recurrence of order `P` with constant coefficients, proved exactly for `P = 2, 3, 4, 5, 6` (`P = 2` is the Fibonacci recurrence, and the growth ratio of `T = 3` in Table 1 is its root).

Part three is the identity of exercise 5 for every `P` (`conv`), the statement that each pass of the cascade merge processes all the runs (`pass_total`), the amount saved when the one-way merges are suppressed (exercise 7, `saved_eq`), the numbers `950` and `25` of the example, and the remark that for three tapes the cascade distributions are the polyphase distributions of Section 5.4.2 (`cdist_two_eq_dist`).

Left out: Algorithm C with Ferguson's distribution of the dummy runs, the generating functions of equations (8) to (14) with the Chebyshev polynomials, the asymptotic tables, and the exercises that ask for tables, comparisons of numeric tables, or the optimum property of exercise 4.
-/

namespace TAOCP.S5_4_3

open Finset

/-! ### Perfect cascade distributions -/

/-- The perfect cascade distribution of level `n` on `P` input tapes: `cdist P n i` is the number
of runs on tape `i`, the tapes being numbered `0, 1, ...`. Level `0` is a single run on tape `0`.
For `i < P` the level `n + 1` gives tape `i` the sum of the old counts of the tapes `0, ..., P - 1 - i`.
The subtraction `P - i` is exact because `i < P`. Beyond the last tape the count is `0`. -/
def cdist (P : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, i => if i < P then ∑ j ∈ range (P - i), cdist P n j else 0

/-- The run counts of level `n` on the `P` input tapes, as a list. -/
def clev (P n : ℕ) : List ℕ := (List.range P).map (cdist P n)

/-- The number of runs on the `P` input tapes at level `n`. -/
def ctotal (P n : ℕ) : ℕ := ∑ i ∈ range P, cdist P n i

lemma cdist_eq_zero {P : ℕ} (hP : 0 < P) (n : ℕ) {i : ℕ} (hi : P ≤ i) : cdist P n i = 0 := by
  cases n with
  | zero => simp [cdist]; omega
  | succ n => simp [cdist]; omega

lemma cdist_succ_of_lt {P n i : ℕ} (hi : i < P) :
    cdist P (n + 1) i = ∑ j ∈ range (P - i), cdist P n j := by
  simp [cdist, hi]

/-- Level `n + 1` as a sum over all tapes with a `0`-`1` matrix (the matrix `Q` of exercise 6).
The filter `i + j < P` is the set `range (P - i)`. -/
lemma cdist_succ_eq_sum_ite {P n i : ℕ} (hi : i < P) :
    cdist P (n + 1) i = ∑ j ∈ range P, if i + j < P then cdist P n j else 0 := by
  rw [cdist_succ_of_lt hi, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- The counts never increase along the tapes. -/
theorem cdist_anti {P : ℕ} (hP : 0 < P) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    cdist P n j ≤ cdist P n i := by
  cases n with
  | zero =>
    simp only [cdist]
    split_ifs <;> omega
  | succ n =>
    by_cases hj : j < P
    · rw [cdist_succ_of_lt hj, cdist_succ_of_lt (by omega)]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    · rw [cdist_eq_zero hP _ (by omega)]
      exact Nat.zero_le _

/-- The first tape of level `n + 1` holds the total of level `n`. -/
theorem cdist_succ_zero {P : ℕ} (hP : 0 < P) (n : ℕ) : cdist P (n + 1) 0 = ctotal P n := by
  rw [cdist_succ_of_lt hP, Nat.sub_zero]
  rfl

/-- The last input tape of level `n + 1` holds the first-tape count of level `n`
(the relation `e_{n+1} = a_n` of the book). -/
theorem cdist_last {P : ℕ} (hP : 0 < P) (n : ℕ) : cdist P (n + 1) (P - 1) = cdist P n 0 := by
  rw [cdist_succ_of_lt (by omega)]
  have : P - (P - 1) = 1 := by omega
  rw [this]
  simp

/-- The shifted form of the rule, behind equation (4): each tape of level `n + 1` is the previous
tape minus the old count of tape `P - i`, written as an addition. The subtractions `i - 1` and
`P - i` are exact because `1 ≤ i < P`. -/
theorem cdist_pred {P n i : ℕ} (hi1 : 1 ≤ i) (hi : i < P) :
    cdist P (n + 1) i + cdist P n (P - i) = cdist P (n + 1) (i - 1) := by
  rw [cdist_succ_of_lt hi, cdist_succ_of_lt (by omega : i - 1 < P)]
  have : P - (i - 1) = (P - i) + 1 := by omega
  rw [this, Finset.sum_range_succ]

/-- The total of level `n + 1` is `P c_0 + (P - 1) c_1 + ... + c_{P-1}` for the counts of level `n`.
The subtraction `P - j` is exact because `j < P`. -/
theorem ctotal_succ (P n : ℕ) :
    ctotal P (n + 1) = ∑ j ∈ range P, (P - j) * cdist P n j := by
  unfold ctotal
  calc ∑ i ∈ range P, cdist P (n + 1) i
      = ∑ i ∈ range P, ∑ j ∈ range P, if i + j < P then cdist P n j else 0 :=
        Finset.sum_congr rfl fun i hi => cdist_succ_eq_sum_ite (Finset.mem_range.1 hi)
    _ = ∑ j ∈ range P, ∑ i ∈ range P, if i + j < P then cdist P n j else 0 := Finset.sum_comm
    _ = ∑ j ∈ range P, (P - j) * cdist P n j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (range P).filter (fun i => i + j < P) = range (P - j) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      rw [this, Finset.card_range]

/-! ### The matrix of exercise 6 -/

/-- The matrix `Q` with `Q i j = 1` when `i + j < P` and `0` otherwise. For `P = 5` its rows are
`11111`, `11110`, `11100`, `11000`, `10000`. -/
def Qmat (P : ℕ) : Matrix (Fin P) (Fin P) ℕ := Matrix.of fun i j => if (i : ℕ) + j < P then 1 else 0

/-- The first row of `Q^n` is the perfect distribution of level `n`. -/
theorem Qmat_pow_row {P : ℕ} (hP : 0 < P) (n : ℕ) (i : Fin P) :
    (Qmat P ^ n) ⟨0, hP⟩ i = cdist P n i := by
  induction n generalizing i with
  | zero =>
    by_cases h : (i : ℕ) = 0
    · have : (⟨0, hP⟩ : Fin P) = i := Fin.ext h.symm
      simp [cdist, h, this]
    · have : (⟨0, hP⟩ : Fin P) ≠ i := fun e => h (by rw [← e])
      simp [cdist, h, this]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, cdist_succ_eq_sum_ite i.2,
      ← Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) + j < P then cdist P n j else 0) P]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j]
    simp only [Qmat, Matrix.of_apply, Nat.add_comm (j : ℕ) i]
    split_ifs <;> simp

theorem Qmat_transpose (P : ℕ) : Matrix.transpose (Qmat P) = Qmat P := by
  ext i j
  simp [Qmat, Nat.add_comm]

theorem Qmat_pow_symm (P m : ℕ) (i j : Fin P) : (Qmat P ^ m) i j = (Qmat P ^ m) j i := by
  have hT : Matrix.transpose (Qmat P ^ m) = Qmat P ^ m := by rw [Matrix.transpose_pow, Qmat_transpose]
  exact (congrFun (congrFun hT i) j).symm

/-- The matrix of exercise 6 for six tapes. -/
theorem Qmat_five : Qmat 5 = !![1, 1, 1, 1, 1; 1, 1, 1, 1, 0; 1, 1, 1, 0, 0; 1, 1, 0, 0, 0;
    1, 0, 0, 0, 0] := by
  decide +kernel

/-! ### Tables of the levels -/

/-- Three tapes (`P = 2`), levels `0` to `5`. -/
example : (List.range 6).map (clev 2) =
    [[1, 0], [1, 1], [2, 1], [3, 2], [5, 3], [8, 5]] := by decide +kernel

/-- Four tapes (`P = 3`), levels `0` to `5`. -/
example : (List.range 6).map (clev 3) =
    [[1, 0, 0], [1, 1, 1], [3, 2, 1], [6, 5, 3], [14, 11, 6], [31, 25, 14]] := by decide +kernel

/-- Five tapes (`P = 4`), levels `0` to `5`. -/
example : (List.range 6).map (clev 4) =
    [[1, 0, 0, 0], [1, 1, 1, 1], [4, 3, 2, 1], [10, 9, 7, 4], [30, 26, 19, 10],
      [85, 75, 56, 30]] := by decide +kernel

/-- Six tapes (`P = 5`): the table of levels of the book. -/
example : (List.range 6).map (clev 5) =
    [[1, 0, 0, 0, 0], [1, 1, 1, 1, 1], [5, 4, 3, 2, 1], [15, 14, 12, 9, 5], [55, 50, 41, 29, 15],
      [190, 175, 146, 105, 55]] := by decide +kernel

/-- The totals of the levels of the six-tape table: `1, 5, 15, 55, 190, 671`. -/
example : (List.range 6).map (ctotal 5) = [1, 5, 15, 55, 190, 671] := by decide +kernel

/-! ### The total number of runs and the level -/

/-- The perfect distribution of level `n` has `a_{n+1}` runs, where `a_n` is the first-tape count.
For six tapes and level `4` this is the `190` runs of the example. -/
example : ctotal 5 4 = 190 ∧ cdist 5 5 0 = 190 := by decide +kernel

/-- Exact recurrence for three tapes: the Fibonacci rule `a_{n+2} = a_{n+1} + a_n`. -/
theorem rec2 (n : ℕ) : cdist 2 (n + 2) 0 = cdist 2 (n + 1) 0 + cdist 2 n 0 := by
  have h : cdist 2 (n + 2) 0 = ctotal 2 (n + 1) := cdist_succ_zero (P := 2) (by omega) (n + 1)
  have h' : ctotal 2 (n + 1) = cdist 2 (n + 1) 0 + cdist 2 (n + 1) 1 := by
    simp [ctotal, Finset.sum_range_succ]
  have h1 : cdist 2 (n + 1) 1 = cdist 2 n 0 := cdist_last (P := 2) (by omega) n
  omega

private lemma step3 (n : ℕ) : cdist 3 (n + 1) 0 = cdist 3 n 0 + cdist 3 n 1 + cdist 3 n 2 ∧
    cdist 3 (n + 1) 1 = cdist 3 n 0 + cdist 3 n 1 ∧ cdist 3 (n + 1) 2 = cdist 3 n 0 := by
  simp [cdist, Finset.sum_range_succ]

private lemma step4 (n : ℕ) :
    cdist 4 (n + 1) 0 = cdist 4 n 0 + cdist 4 n 1 + cdist 4 n 2 + cdist 4 n 3 ∧
    cdist 4 (n + 1) 1 = cdist 4 n 0 + cdist 4 n 1 + cdist 4 n 2 ∧
    cdist 4 (n + 1) 2 = cdist 4 n 0 + cdist 4 n 1 ∧ cdist 4 (n + 1) 3 = cdist 4 n 0 := by
  simp [cdist, Finset.sum_range_succ]

private lemma step5 (n : ℕ) :
    cdist 5 (n + 1) 0 = cdist 5 n 0 + cdist 5 n 1 + cdist 5 n 2 + cdist 5 n 3 + cdist 5 n 4 ∧
    cdist 5 (n + 1) 1 = cdist 5 n 0 + cdist 5 n 1 + cdist 5 n 2 + cdist 5 n 3 ∧
    cdist 5 (n + 1) 2 = cdist 5 n 0 + cdist 5 n 1 + cdist 5 n 2 ∧
    cdist 5 (n + 1) 3 = cdist 5 n 0 + cdist 5 n 1 ∧ cdist 5 (n + 1) 4 = cdist 5 n 0 := by
  simp [cdist, Finset.sum_range_succ]

private lemma step6 (n : ℕ) :
    cdist 6 (n + 1) 0 = cdist 6 n 0 + cdist 6 n 1 + cdist 6 n 2 + cdist 6 n 3 + cdist 6 n 4
      + cdist 6 n 5 ∧
    cdist 6 (n + 1) 1 = cdist 6 n 0 + cdist 6 n 1 + cdist 6 n 2 + cdist 6 n 3 + cdist 6 n 4 ∧
    cdist 6 (n + 1) 2 = cdist 6 n 0 + cdist 6 n 1 + cdist 6 n 2 + cdist 6 n 3 ∧
    cdist 6 (n + 1) 3 = cdist 6 n 0 + cdist 6 n 1 + cdist 6 n 2 ∧
    cdist 6 (n + 1) 4 = cdist 6 n 0 + cdist 6 n 1 ∧ cdist 6 (n + 1) 5 = cdist 6 n 0 := by
  simp [cdist, Finset.sum_range_succ]

/-- Four tapes (`P = 3`): `a_{n+3} + a_n = 2 a_{n+2} + a_{n+1}`. The growth ratio `2.2469796` of
Table 1 is the root of `x^3 = 2 x^2 + x - 1`. -/
theorem rec3 (n : ℕ) :
    cdist 3 (n + 3) 0 + cdist 3 n 0 = 2 * cdist 3 (n + 2) 0 + cdist 3 (n + 1) 0 := by
  have h0 := step3 n
  have h1 := step3 (n + 1)
  have h2 := step3 (n + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2
  linarith

/-- Five tapes (`P = 4`): `a_{n+4} + a_{n+1} + a_n = 2 a_{n+3} + 3 a_{n+2}`. -/
theorem rec4 (n : ℕ) :
    cdist 4 (n + 4) 0 + cdist 4 (n + 1) 0 + cdist 4 n 0
      = 2 * cdist 4 (n + 3) 0 + 3 * cdist 4 (n + 2) 0 := by
  have h0 := step4 n
  have h1 := step4 (n + 1)
  have h2 := step4 (n + 2)
  have h3 := step4 (n + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3
  linarith

/-- Six tapes (`P = 5`): `a_{n+5} + 4 a_{n+2} + a_{n+1} = 3 a_{n+4} + 3 a_{n+3} + a_n`. -/
theorem rec5 (n : ℕ) :
    cdist 5 (n + 5) 0 + 4 * cdist 5 (n + 2) 0 + cdist 5 (n + 1) 0
      = 3 * cdist 5 (n + 4) 0 + 3 * cdist 5 (n + 3) 0 + cdist 5 n 0 := by
  have h0 := step5 n
  have h1 := step5 (n + 1)
  have h2 := step5 (n + 2)
  have h3 := step5 (n + 3)
  have h4 := step5 (n + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4
  linarith

/-- Seven tapes (`P = 6`):
`a_{n+6} + 4 a_{n+3} + 5 a_{n+2} = 3 a_{n+5} + 6 a_{n+4} + a_{n+1} + a_n`. -/
theorem rec6 (n : ℕ) :
    cdist 6 (n + 6) 0 + 4 * cdist 6 (n + 3) 0 + 5 * cdist 6 (n + 2) 0
      = 3 * cdist 6 (n + 5) 0 + 6 * cdist 6 (n + 4) 0 + cdist 6 (n + 1) 0 + cdist 6 n 0 := by
  have h0 := step6 n
  have h1 := step6 (n + 1)
  have h2 := step6 (n + 2)
  have h3 := step6 (n + 3)
  have h4 := step6 (n + 4)
  have h5 := step6 (n + 5)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  linarith

/-- For three tapes the first-tape counts are Fibonacci numbers: `a_n = F_{n+1}`. The growth ratio
of Table 1 for three tapes is the golden ratio. -/
theorem cdist_two_zero (n : ℕ) : cdist 2 n 0 = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more n ih1 ih2 =>
    rw [rec2, ih1, ih2, Nat.fib_add_two (n := n + 1)]
    ring

/-- For three tapes the cascade distributions are the polyphase distributions of Section 5.4.2:
the same rule gives the same counts at every level and on every tape. -/
theorem cdist_two_eq_dist (n i : ℕ) : cdist 2 n i = TAOCP.S5_4_2.dist 2 n i := by
  induction n generalizing i with
  | zero => simp [cdist, TAOCP.S5_4_2.dist]
  | succ n ih =>
    by_cases hi : i < 2
    · rw [cdist_succ_of_lt hi, TAOCP.S5_4_2.dist_succ_of_lt hi]
      interval_cases i
      · simp [Finset.sum_range_succ, ih]
      · simp [ih, TAOCP.S5_4_2.dist_eq_zero (P := 2) (by omega) n (i := 2) le_rfl]
    · simp [cdist, TAOCP.S5_4_2.dist, hi]

/-! ### Passes and the amount saved -/

/-- Exercise 5 for every `P`: `∑_i c_i(k) c_i(n - k) = a_n` for `0 ≤ k ≤ n`. The subtraction
`n - k` is exact because `k ≤ n`. -/
theorem conv {P : ℕ} (hP : 0 < P) {k n : ℕ} (h : k ≤ n) :
    ∑ i ∈ range P, cdist P k i * cdist P (n - k) i = cdist P n 0 := by
  have e : (Qmat P ^ n) ⟨0, hP⟩ ⟨0, hP⟩ = cdist P n 0 := Qmat_pow_row hP n ⟨0, hP⟩
  have h2 : (Qmat P ^ n) ⟨0, hP⟩ ⟨0, hP⟩ = ∑ i : Fin P, cdist P k i * cdist P (n - k) i := by
    have hn : n = k + (n - k) := by omega
    conv_lhs => rw [hn, pow_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Qmat_pow_row hP k i, Qmat_pow_symm P (n - k) i ⟨0, hP⟩, Qmat_pow_row hP (n - k) i]
  rw [← e, h2, Fin.sum_univ_eq_sum_range (fun i => cdist P k i * cdist P (n - k) i) P]

/-- Every pass of the cascade merge processes all the runs. In a sort that starts from the perfect
distribution of level `L`, after `q` passes (`q ≤ L`) the tape `i` holds `c_i(L - q)` runs of
relative length `c_i(q + 1)` (the answer to exercise 5 of the book). The total length on the
`P` tapes is `a_{L+1}`, the number of initial runs, whatever `q` is. -/
theorem pass_total {P : ℕ} (hP : 0 < P) {L q : ℕ} (h : q ≤ L) :
    ∑ i ∈ range P, cdist P (L - q) i * cdist P (q + 1) i = cdist P (L + 1) 0 := by
  have := conv hP (k := q + 1) (n := L + 1) (by omega)
  have e : L + 1 - (q + 1) = L - q := by omega
  rw [e] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

/-- The one-way merges of a cascade sort that starts from the perfect distribution of level `L`
(that is, from `a_{L+1}` initial runs). The pass number `q` runs from level `L + 1 - q` to level
`L - q`. Its last merge is a one-way merge that copies `c_{P-1}(L - q)` runs, and each of them has
relative length `a_q`. The total of the copied lengths is what suppressing the copies saves. The
subtraction `L - q` is exact because `q ≤ L`. -/
def saved (P L : ℕ) : ℕ := ∑ q ∈ Finset.Ico 1 (L + 1), cdist P q 0 * cdist P (L - q) (P - 1)

/-- Exercise 7: for `P ≥ 2` the saving is `∑_{q=1}^{L-1} a_q a_{L-1-q}`. The subtraction
`L - 1 - q` is exact because `q < L` in the range of the sum. -/
theorem saved_eq {P : ℕ} (hP : 2 ≤ P) (L : ℕ) :
    saved P L = ∑ q ∈ Finset.Ico 1 L, cdist P q 0 * cdist P (L - 1 - q) 0 := by
  unfold saved
  cases L with
  | zero => simp
  | succ m =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have h0 : cdist P (m + 1 - (m + 1)) (P - 1) = 0 := by
      simp only [Nat.sub_self, cdist]
      have : P - 1 ≠ 0 := by omega
      simp [this]
    rw [h0, Nat.mul_zero, Nat.add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_Ico.1 hq
    obtain ⟨d, hd⟩ : ∃ d, m + 1 - q = d + 1 := ⟨m - q, by omega⟩
    rw [hd, cdist_last (by omega)]
    congr 2
    omega

/-- The example of the book for six tapes and `190` initial runs (level `4`): `5` passes over
`190` runs, `950` runs processed in all, and `25` of them only copied. -/
example : (4 + 1) * cdist 5 5 0 = 950 ∧ saved 5 4 = 25 := by decide +kernel

end TAOCP.S5_4_3
