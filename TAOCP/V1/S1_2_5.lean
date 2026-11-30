/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Section 1.2.5: permutations and factorials

This file states the lists of permutations (1) and (3), the counts of permutations and of partial permutations, the factorial equations (4) to (6), Stirling's approximation (7) as an asymptotic statement, the multiplicity of a prime in `n!` (Eq. (8)), the termial function (Eqs. (9) and (10)), the Gamma function relations (Eqs. (13) to (16)) and the factorial powers (Eqs. (18) to (21)). The falling and rising powers are `fallingPow` and `risingPow` of `TAOCP.Notation`.
-/

open Filter Topology Asymptotics

namespace TAOCP.S1_2_5

open TAOCP

/-! ### Counting permutations -/

/-- Eq. (1) of Section 1.2.5: the six permutations of `a b c`, as the rearrangements of the list `[a, b, c]`. -/
theorem eq1 : ['a', 'b', 'c'].permutations.toFinset =
    {['a', 'b', 'c'], ['a', 'c', 'b'], ['b', 'a', 'c'], ['b', 'c', 'a'], ['c', 'a', 'b'],
      ['c', 'b', 'a']} := by
  rw [List.toFinset_eq_of_perm _ _ (List.permutations_perm_permutations' _)]
  decide

/-- Eq. (3) of Section 1.2.5: the six permutations of `1 2 3`, as the rearrangements of the list `[1, 2, 3]`. -/
theorem eq3 : ([1, 2, 3] : List ℕ).permutations.toFinset =
    {[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]} := by
  rw [List.toFinset_eq_of_perm _ _ (List.permutations_perm_permutations' _)]
  decide

/-- Eq. (2) of Section 1.2.5: the number of ways to choose `k` of `n` objects and arrange them in a row is the falling power `n (n-1) ... (n-k+1)`. The arrangements are the injections of `Fin k` into `Fin n`. -/
theorem eq2 (n k : ℕ) : (Fintype.card (Fin k ↪ Fin n) : ℤ) = fallingPow (n : ℤ) k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, fallingPow_natCast]

/-- The number of permutations of `n` objects is `n!`. -/
theorem card_perm (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  simp [Fintype.card_perm]

/-- The number of permutations of `n + 1` objects is `n + 1` times the number for `n` objects. This is the recurrence behind both construction methods of the section. -/
theorem card_perm_succ (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin (n + 1))) = (n + 1) * Fintype.card (Equiv.Perm (Fin n)) := by
  simp [Fintype.card_perm, Nat.factorial_succ]

/-! ### Factorials -/

/-- Eq. (4) of Section 1.2.5: `n! = 1 · 2 ... n`. -/
theorem eq4 (n : ℕ) : (n.factorial : ℕ) = ∏ k ∈ Finset.Icc 1 n, k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ← ih, Nat.factorial_succ, mul_comm]

/-- Eq. (5) of Section 1.2.5: `0! = 1`. -/
theorem eq5 : (0 : ℕ).factorial = 1 := rfl

/-- Eq. (6) of Section 1.2.5: `n! = (n-1)! n` for `n ≥ 1`. The subtraction `n - 1` does not truncate because `n ≥ 1`. -/
theorem eq6 (n : ℕ) (hn : 1 ≤ n) : n.factorial = (n - 1).factorial * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Nat.factorial_succ, mul_comm]

/-- The first few factorial values listed in the section. -/
theorem small_values :
    (0 : ℕ).factorial = 1 ∧ (1 : ℕ).factorial = 1 ∧ (2 : ℕ).factorial = 2 ∧
      (3 : ℕ).factorial = 6 ∧ (4 : ℕ).factorial = 24 ∧ (5 : ℕ).factorial = 120 := by
  decide

/-- `10! = 3628800`. -/
theorem factorial_ten : (10 : ℕ).factorial = 3628800 := by decide

/-! ### Stirling's approximation -/

/-- Eq. (7) of Section 1.2.5: Stirling's approximation, as an asymptotic equivalence. The ratio of `n!` to `√(2πn) (n/e)^n` tends to 1. -/
theorem eq7 :
    (fun n : ℕ => (n.factorial : ℝ)) ~[atTop]
      fun n : ℕ => Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
  have h := Stirling.factorial_isEquivalent_stirling
  refine h.congr_right ?_
  filter_upwards with n
  rw [mul_right_comm]

/-! ### The multiplicity of a prime in `n!` -/

/-- Eq. (8) of Section 1.2.5 (Legendre): the exponent of a prime `p` in `n!` is the sum of `⌊n / p^k⌋` over `k ≥ 1`. The sum stops at any bound `b` above `log_p n`, because the later terms are zero. -/
theorem eq8 (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p n < b) :
    (n.factorial).factorization p = ∑ k ∈ Finset.Ico 1 b, ⌊(n : ℝ) / (p : ℝ) ^ k⌋ := by
  rw [Nat.factorization_factorial hp hb, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h := Nat.floor_div_eq_div (K := ℝ) n (p ^ k)
  push_cast at h
  rw [← Int.natCast_floor_eq_floor (a := (n : ℝ) / (p : ℝ) ^ k) (by positivity), h]

/-- Eq. (8) of Section 1.2.5 with the `p`-adic valuation. Division on `ℕ` rounds down, so `n / p ^ k` is the book's `⌊n / p^k⌋`. The sum stops at `k = n`, since `p^k > n` for larger `k`. -/
theorem eq8_padic (p n : ℕ) (hp : p.Prime) :
    padicValNat p n.factorial = ∑ k ∈ Finset.Ico 1 (n + 1), n / p ^ k := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_le_self p n) (Nat.lt_succ_self n))

/-- The example after Eq. (8): the exponent of `3` in `1000!` is `498`. -/
theorem eq8_example : padicValNat 3 (1000 : ℕ).factorial = 498 := by
  have hp : Nat.Prime 3 := by norm_num
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, Nat.factorization_factorial hp (b := 8) (by
    have : Nat.log 3 1000 = 6 := by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num
    omega)]
  decide

/-- The remark after Eq. (8): each term of the sum is the previous term divided by `p`, rounded down. Division on `ℕ` rounds down, so `n / p ^ k` is the book's `⌊n / p^k⌋`. -/
theorem eq8_step (n p k : ℕ) : n / p ^ (k + 1) = n / p ^ k / p := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-! ### The termial function -/

/-- The termial `n? = 1 + 2 + ... + n`, Eq. (9). -/
def termial (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, k

/-- The generalized termial of Eq. (10), `x? = x (x + 1) / 2`, for a real `x`. -/
noncomputable def termialReal (x : ℝ) : ℝ := x * (x + 1) / 2

/-- Eq. (10) of Section 1.2.5: for a natural number, the sum in Eq. (9) is `n (n + 1) / 2`. -/
theorem eq10 (n : ℕ) : (termial n : ℝ) = termialReal n := by
  unfold termial termialReal
  have : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, k = ∑ k ∈ Finset.range (n + 1), k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (n + 1)]
  have h2 : 2 * ∑ k ∈ Finset.range (n + 1), k = (n + 1) * n := by
    have := Finset.sum_range_id_mul_two (n + 1)
    simpa [mul_comm] using this
  rw [this]
  have : (2 : ℝ) * ((∑ k ∈ Finset.range (n + 1), k : ℕ) : ℝ) = (n + 1) * n := by exact_mod_cast h2
  push_cast at this ⊢
  linarith

/-- The value after Eq. (10): `(1/2)? = 3/8`. -/
theorem termial_half : termialReal (1 / 2) = 3 / 8 := by
  unfold termialReal; norm_num

/-! ### The Gamma function -/

/-- Eq. (14) of Section 1.2.5, first part: `n! = Γ(n + 1)`. -/
theorem eq14_factorial (n : ℕ) : (n.factorial : ℝ) = Real.Gamma ((n : ℝ) + 1) :=
  (Real.Gamma_nat_eq_factorial n).symm

/-- Eq. (14) of Section 1.2.5, second part: `Γ(x + 1) = x Γ(x)` for `x ≠ 0`. At `x = 0` Mathlib gives `Γ(0) = 0`, and the identity fails there. -/
theorem eq14 (x : ℝ) (hx : x ≠ 0) : Real.Gamma (x + 1) = x * Real.Gamma x :=
  Real.Gamma_add_one hx

/-- The value `(1/2)! = √π / 2`. -/
theorem half_factorial : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-- Eq. (15) of Section 1.2.5: `Γ(x)` is the limit of `m^x m! / (x (x+1) ... (x+m))`. The book takes `Γ(x)` to be infinite when `x` is `0` or a negative integer. Mathlib gives `Γ(x) = 0` there, and the terms of the sequence are `0` as well, so the statement holds for every real `x` but says nothing at those points. -/
theorem eq15 (x : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ x * (m.factorial : ℝ) / ∏ j ∈ Finset.range (m + 1), (x + j))
      atTop (𝓝 (Real.Gamma x)) :=
  Real.GammaSeq_tendsto_Gamma x

/-- Eq. (13) of Section 1.2.5: `x!` is the limit of `m^x m! / ((x+1)(x+2) ... (x+m))`, for every real `x` that is not a negative integer. Here `x!` is `Γ(x + 1)`. -/
theorem eq13 (x : ℝ) (hx : ∀ m : ℕ, x ≠ -((m : ℝ) + 1)) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ x * (m.factorial : ℝ) / ∏ j ∈ Finset.range m, (x + 1 + j))
      atTop (𝓝 (Real.Gamma (x + 1))) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [zero_add, Real.rpow_zero, one_mul, Real.Gamma_one]
    refine tendsto_const_nhds.congr (fun m => ?_)
    have : ∏ j ∈ Finset.range m, ((1 : ℝ) + j) = m.factorial := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      push_cast
      exact Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    rw [this, div_self (by positivity)]
  rw [Real.Gamma_add_one hx0]
  have h := (eq15 x).const_mul x
  refine h.congr (fun m => ?_)
  rw [Finset.prod_range_succ']
  have hne : ∏ j ∈ Finset.range m, (x + ((j + 1 : ℕ) : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro j _ h
    apply hx j
    push_cast at h
    linarith
  simp only [Nat.cast_zero, add_zero]
  have : ∏ j ∈ Finset.range m, (x + ((j + 1 : ℕ) : ℝ)) = ∏ j ∈ Finset.range m, (x + 1 + j) := by
    apply Finset.prod_congr rfl; intro j _; push_cast; ring
  rw [this] at hne ⊢
  field_simp

/-- Eq. (16) of Section 1.2.5: `(-z)! Γ(z) = π / sin(π z)`, that is `Γ(1 - z) Γ(z) = π / sin(π z)`, for real `z`. The book asks that `z` is not an integer. At an integer both sides are `0` in Lean, because Mathlib sets `Γ` to `0` at its poles and `π / 0 = 0`, so the statement carries no content there. -/
theorem eq16 (z : ℝ) : Real.Gamma (1 - z) * Real.Gamma z = Real.pi / Real.sin (Real.pi * z) := by
  rw [mul_comm]; exact Real.Gamma_mul_Gamma_one_sub z

/-! ### Factorial powers -/

/-- Eq. (18) of Section 1.2.5: `x^{k falling} = ∏_{0 ≤ j < k} (x - j)`. -/
theorem eq18 (x : ℝ) (k : ℕ) : fallingPow x k = ∏ j ∈ Finset.range k, (x - j) := by
  unfold fallingPow
  exact descPochhammer_eval_eq_prod_range k x

/-- Eq. (19) of Section 1.2.5: `x^{k rising} = ∏_{0 ≤ j < k} (x + j)`. -/
theorem eq19 (x : ℝ) (k : ℕ) : risingPow x k = ∏ j ∈ Finset.range k, (x + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [risingPow_succ, ih, Finset.prod_range_succ]

/-- Eq. (20) of Section 1.2.5, first part: `x^{k rising} = (x + k - 1)^{k falling}`. -/
theorem eq20_left (x : ℝ) (k : ℕ) : risingPow x k = fallingPow (x + k - 1) k := by
  rw [fallingPow_eq_risingPow]
  ring_nf

/-- Eq. (20) of Section 1.2.5, second part: `x^{k rising} = (-1)^k (-x)^{k falling}`. -/
theorem eq20_right (x : ℝ) (k : ℕ) : risingPow x k = (-1) ^ k * fallingPow (-x) k := by
  rw [← risingPow_neg, neg_neg]

/-- Eq. (21) of Section 1.2.5, first part: `x^{k falling} = x! / (x - k)!`, written with the Gamma function. The point `x - k + 1` must not be a pole. -/
theorem eq21_falling (x : ℝ) (k : ℕ) (hx : ∀ m : ℕ, x - k + 1 ≠ -m) :
    fallingPow x k = Real.Gamma (x + 1) / Real.Gamma (x - k + 1) := by
  rw [fallingPow_eq_risingPow, risingPow_eq_Gamma_div _ hx]
  ring_nf

/-- Eq. (21) of Section 1.2.5, second part: `x^{k rising} = Γ(x + k) / Γ(x)`. The point `x` must not be a pole. -/
theorem eq21_rising (x : ℝ) (k : ℕ) (hx : ∀ m : ℕ, x ≠ -m) :
    risingPow x k = Real.Gamma (x + k) / Real.Gamma x :=
  risingPow_eq_Gamma_div x hx k

end TAOCP.S1_2_5
