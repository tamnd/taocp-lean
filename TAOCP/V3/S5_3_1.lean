/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.3.1: Minimum-comparison sorting

Comparison trees, the information-theoretic lower bound, binary insertion and merge insertion.

A comparison tree on `n` records (`CTree`) has internal nodes `i : j` that compare two records and
leaves that carry a label. The inputs are the permutations of `Fin n`. A tree `Sorts` when the
leaves reached by two different inputs are different, so that the leaf determines the order.

What is proved:

* `CTree.Sorts.factorial_le_two_pow_height` and `CTree.Sorts.clog_factorial_le_height`: a tree that
  sorts `n` records has at least `n!` leaves, hence height at least `⌈lg n!⌉`.
* `CTree.Sorts.total_cost_ge`: the average bound in the form `(q + 1) n! ≤ 2^q + ∑ cost`, for every
  `q`, where the sum runs over all inputs.
* `binaryInsertion_eq_sum` and `binaryInsertion_add_pow`: the worst case `B(n) = ∑ ⌈lg k⌉` of
  binary insertion has the closed form `B(n) + 2^⌈lg n⌉ = n ⌈lg n⌉ + 1`.
* `F`, the comparison count of merge insertion, from its recurrence; `tSeq_eq` and `wSeq_eq` for
  the numbers `t_k` and `w_k`; `F_eq_sum` for `F(n) = ∑ ⌈lg (3 k / 4)⌉`; `F_succ_eq_iff` and
  `F_closed` for the closed form.
* For extended binary trees (`BTree`): the external path length bound `epl_ge`, the balanced tree
  `bal` that attains it (`epl_bal`), and the characterisation of minimal trees (`minimal_iff`).

What is left out: the lower bounds on the number of comparisons that are sharper than `⌈lg n!⌉`
(for example the exact value for 12 records), and the proof that merge insertion is a correct sorting method;
only its comparison count is defined here.
-/

open Finset

namespace TAOCP.S5_3_1

/-- A comparison tree on `n` records. An internal node `i : j` compares record `i` with record `j`;
the left subtree is taken when `K_i < K_j`, the right subtree otherwise. A leaf carries a label. -/
inductive CTree (n : ℕ) (α : Type*) where
  | leaf (a : α) : CTree n α
  | node (i j : Fin n) (l r : CTree n α) : CTree n α

namespace CTree

variable {n : ℕ} {α : Type*}

/-- The height: the largest number of comparisons on a path. -/
def height : CTree n α → ℕ
  | leaf _ => 0
  | node _ _ l r => max l.height r.height + 1

/-- The number of external nodes. -/
def leaves : CTree n α → ℕ
  | leaf _ => 1
  | node _ _ l r => l.leaves + r.leaves

/-- The input is a permutation `σ`: the key of record `i` has rank `σ i`. The leaf that the
input reaches. -/
def eval (σ : Equiv.Perm (Fin n)) : CTree n α → α
  | leaf a => a
  | node i j l r => if σ i < σ j then l.eval σ else r.eval σ

/-- The outcomes of the comparisons on the path of the input `σ`, `true` for `<`. -/
def trace (σ : Equiv.Perm (Fin n)) : CTree n α → List Bool
  | leaf _ => []
  | node i j l r => if σ i < σ j then true :: l.trace σ else false :: r.trace σ

/-- The number of comparisons made on the input `σ`. -/
def cost (σ : Equiv.Perm (Fin n)) (t : CTree n α) : ℕ := (t.trace σ).length

/-- A tree with leaves labelled by permutations sorts `n` elements when, for each input `σ`, the
label `π` of the leaf reached lists the records in increasing order of key: `σ (π 0) < σ (π 1) < ⋯`. -/
def Sorts (t : CTree n (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), StrictMono fun k => σ (t.eval σ k)

/-- Two inputs with the same sequence of comparison outcomes reach the same leaf. -/
theorem eval_eq_of_trace_eq (t : CTree n α) {σ τ : Equiv.Perm (Fin n)}
    (h : t.trace σ = t.trace τ) : t.eval σ = t.eval τ := by
  induction t with
  | leaf a => rfl
  | node i j l r ihl ihr =>
    simp only [trace, eval] at h ⊢
    by_cases h1 : σ i < σ j <;> by_cases h2 : τ i < τ j <;> simp [h1, h2] at h ⊢ <;>
      first | exact ihl h | exact ihr h

/-- A sorting tree reaches different leaves for different inputs. -/
theorem Sorts.eval_injective {t : CTree n (Equiv.Perm (Fin n))} (ht : t.Sorts) :
    Function.Injective t.eval := by
  intro σ τ h
  have h : t.eval σ = t.eval τ := h
  have h1 := ht σ
  have h2 := ht τ
  rw [h] at h1
  have hr : ∀ ρ : Equiv.Perm (Fin n), Set.range (fun k => ρ (t.eval τ k)) = Set.univ := fun ρ =>
    (ρ.surjective.comp (t.eval τ).surjective).range_eq
  have h3 : (fun k => σ (t.eval τ k)) = fun k => τ (t.eval τ k) :=
    (StrictMono.range_inj_of_wellFoundedLT h1 h2).1 (by rw [hr σ, hr τ])
  refine Equiv.ext fun x => ?_
  obtain ⟨k, rfl⟩ := (t.eval τ).surjective x
  exact congrFun h3 k

end CTree

namespace CTree

variable {n : ℕ} {α : Type*}

/-- At most `2 ^ height` inputs can be told apart by the leaves of a tree. -/
theorem card_le_two_pow_height (t : CTree n α) (X : Finset (Equiv.Perm (Fin n)))
    (h : Set.InjOn t.trace X) : X.card ≤ 2 ^ t.height := by
  induction t generalizing X with
  | leaf a =>
    simp only [height, pow_zero]
    refine Finset.card_le_one.2 fun σ hσ τ hτ => h hσ hτ rfl
  | node i j l r ihl ihr =>
    have hsplit := Finset.card_filter_add_card_filter_not (s := X) (fun σ => σ i < σ j)
    have h1 : (X.filter fun σ => σ i < σ j).card ≤ 2 ^ l.height := by
      refine ihl _ ?_
      intro σ hσ τ hτ he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hσ hτ
      refine h hσ.1 hτ.1 ?_
      simp [trace, hσ.2, hτ.2, he]
    have h2 : (X.filter fun σ => ¬ σ i < σ j).card ≤ 2 ^ r.height := by
      refine ihr _ ?_
      intro σ hσ τ hτ he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hσ hτ
      refine h hσ.1 hτ.1 ?_
      simp [trace, hσ.2, hτ.2, he]
    have h3 : 2 ^ l.height ≤ 2 ^ max l.height r.height := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : 2 ^ r.height ≤ 2 ^ max l.height r.height := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [height, pow_succ]
    omega

/-- Kraft's inequality for the inputs of a set on which the leaf reached determines the input. -/
theorem sum_half_pow_cost_le (t : CTree n α) (X : Finset (Equiv.Perm (Fin n)))
    (h : Set.InjOn t.trace X) : ∑ σ ∈ X, (1 / 2 : ℚ) ^ t.cost σ ≤ 1 := by
  induction t generalizing X with
  | leaf a =>
    have : X.card ≤ 1 := Finset.card_le_one.2 fun σ hσ τ hτ => h hσ hτ rfl
    simp only [cost, trace, List.length_nil, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  | node i j l r ihl ihr =>
    rw [← Finset.sum_filter_add_sum_filter_not X (fun σ => σ i < σ j)]
    have h1 : (X.filter fun σ => σ i < σ j).sum (fun σ => (1 / 2 : ℚ) ^ (node i j l r).cost σ) =
        (1 / 2) * (X.filter fun σ => σ i < σ j).sum (fun σ => (1 / 2 : ℚ) ^ l.cost σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have := (Finset.mem_filter.1 hσ).2
      simp [cost, trace, this, pow_succ]
      ring
    have h2 : (X.filter fun σ => ¬ σ i < σ j).sum (fun σ => (1 / 2 : ℚ) ^ (node i j l r).cost σ) =
        (1 / 2) * (X.filter fun σ => ¬ σ i < σ j).sum (fun σ => (1 / 2 : ℚ) ^ r.cost σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have := (Finset.mem_filter.1 hσ).2
      simp [cost, trace, this, pow_succ]
      ring
    have h3 := ihl (X.filter fun σ => σ i < σ j) (by
      intro σ hσ τ hτ he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hσ hτ
      refine h hσ.1 hτ.1 ?_
      simp [trace, hσ.2, hτ.2, he])
    have h4 := ihr (X.filter fun σ => ¬ σ i < σ j) (by
      intro σ hσ τ hτ he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hσ hτ
      refine h hσ.1 hτ.1 ?_
      simp [trace, hσ.2, hτ.2, he])
    rw [h1, h2]
    linarith

/-- The pointwise inequality behind the bound on the external path length. -/
theorem le_cost_add_pow (q : ℕ) (d : ℕ) : (q : ℚ) + 1 ≤ d + 2 ^ q * (1 / 2 : ℚ) ^ d := by
  rcases lt_trichotomy d q with hdq | rfl | hdq
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hdq
    have h1 : (2 : ℚ) ^ (d + e + 1) * (1 / 2 : ℚ) ^ d = 2 ^ (e + 1) := by
      calc (2 : ℚ) ^ (d + e + 1) * (1 / 2 : ℚ) ^ d
          = (2 ^ d * (1 / 2) ^ d) * 2 ^ (e + 1) := by ring
        _ = 2 ^ (e + 1) := by rw [← mul_pow]; norm_num
    have h2 : ((e + 1 : ℕ) : ℚ) + 1 ≤ 2 ^ (e + 1) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e + 1))
    rw [h1]
    push_cast at h2 ⊢
    linarith
  · have : (2 : ℚ) ^ d * (1 / 2 : ℚ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    rw [this]
  · have h1 : (q : ℚ) + 1 ≤ d := by exact_mod_cast hdq
    have h2 : (0 : ℚ) ≤ 2 ^ q * (1 / 2 : ℚ) ^ d := by positivity
    linarith

/-- Over a set `X` of inputs with distinct traces, `(q + 1) |X| ≤ ∑ (cost + 2^q (1/2)^cost)`, in the rationals. -/
theorem sum_cost_add_ge (t : CTree n α) (X : Finset (Equiv.Perm (Fin n)))
    (h : Set.InjOn t.trace X) (q : ℕ) :
    ((q : ℚ) + 1) * X.card ≤ ∑ σ ∈ X, ((t.cost σ : ℚ) + 2 ^ q * (1 / 2 : ℚ) ^ t.cost σ) := by
  induction t generalizing X q with
  | leaf a =>
    have : X.card ≤ 1 := Finset.card_le_one.2 fun σ hσ τ hτ => h hσ hτ rfl
    simp only [cost, trace, List.length_nil, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.cast_zero, zero_add, Finset.sum_const]
    have hq : ((q : ℚ) + 1) ≤ 2 ^ q := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := q))
    have hc : (0 : ℚ) ≤ X.card := by positivity
    nlinarith
  | node i j l r ihl ihr =>
    have hA : ∀ σ ∈ X.filter (fun σ => σ i < σ j), (node i j l r).cost σ = l.cost σ + 1 := by
      intro σ hσ
      have := (Finset.mem_filter.1 hσ).2
      simp [cost, trace, this]
    have hB : ∀ σ ∈ X.filter (fun σ => ¬ σ i < σ j), (node i j l r).cost σ = r.cost σ + 1 := by
      intro σ hσ
      have := (Finset.mem_filter.1 hσ).2
      simp [cost, trace, this]
    have hinjA : Set.InjOn l.trace ↑(X.filter fun σ => σ i < σ j) := by
      intro σ hσ τ hτ he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hσ hτ
      refine h hσ.1 hτ.1 ?_
      simp [trace, hσ.2, hτ.2, he]
    have hinjB : Set.InjOn r.trace ↑(X.filter fun σ => ¬ σ i < σ j) := by
      intro σ hσ τ hτ he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hσ hτ
      refine h hσ.1 hτ.1 ?_
      simp [trace, hσ.2, hτ.2, he]
    have hcard := Finset.card_filter_add_card_filter_not (s := X) (fun σ => σ i < σ j)
    cases q with
    | zero =>
      have e1 : ((0 : ℕ) : ℚ) + 1 = 1 := by simp
      rw [e1, one_mul]
      have : ∀ σ ∈ X, (1 : ℚ) ≤ ((node i j l r).cost σ : ℚ) + 2 ^ 0 * (1 / 2 : ℚ) ^ (node i j l r).cost σ := by
        intro σ _
        have : 1 ≤ (node i j l r).cost σ := by
          simp only [cost, trace]
          split_ifs <;> simp
        have h' : (1 : ℚ) ≤ ((node i j l r).cost σ : ℚ) := by exact_mod_cast this
        have : (0 : ℚ) ≤ 2 ^ 0 * (1 / 2 : ℚ) ^ (node i j l r).cost σ := by positivity
        linarith
      have := Finset.sum_le_sum this
      simpa using this
    | succ p =>
      rw [← Finset.sum_filter_add_sum_filter_not X (fun σ => σ i < σ j)]
      have hl := ihl (X.filter fun σ => σ i < σ j) hinjA p
      have hr := ihr (X.filter fun σ => ¬ σ i < σ j) hinjB p
      have e1 : ∑ σ ∈ X.filter (fun σ => σ i < σ j),
          (((node i j l r).cost σ : ℚ) + 2 ^ (p + 1) * (1 / 2 : ℚ) ^ (node i j l r).cost σ) =
          ∑ σ ∈ X.filter (fun σ => σ i < σ j), (1 + ((l.cost σ : ℚ) + 2 ^ p * (1 / 2 : ℚ) ^ l.cost σ)) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [hA σ hσ]
        push_cast
        rw [pow_succ, pow_succ]
        ring
      have e2 : ∑ σ ∈ X.filter (fun σ => ¬ σ i < σ j),
          (((node i j l r).cost σ : ℚ) + 2 ^ (p + 1) * (1 / 2 : ℚ) ^ (node i j l r).cost σ) =
          ∑ σ ∈ X.filter (fun σ => ¬ σ i < σ j), (1 + ((r.cost σ : ℚ) + 2 ^ p * (1 / 2 : ℚ) ^ r.cost σ)) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [hB σ hσ]
        push_cast
        rw [pow_succ, pow_succ]
        ring
      rw [e1, e2]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hl hr ⊢
      have hc : ((X.filter fun σ => σ i < σ j).card : ℚ) + (X.filter fun σ => ¬ σ i < σ j).card = X.card := by
        exact_mod_cast hcard
      rw [← hc]
      push_cast
      nlinarith

end CTree

/-- The information-theoretic lower bound: a tree that sorts `n` elements has at least `n!` leaves
below the root level `height`, so `n! ≤ 2 ^ height`. -/
theorem CTree.Sorts.factorial_le_two_pow_height {n : ℕ} {t : CTree n (Equiv.Perm (Fin n))}
    (ht : t.Sorts) : n.factorial ≤ 2 ^ t.height := by
  have h := CTree.card_le_two_pow_height t Finset.univ (by
    intro σ _ τ _ he
    exact ht.eval_injective (CTree.eval_eq_of_trace_eq t he))
  simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h

/-- The lower bound `⌈lg n!⌉ ≤ height` on the worst-case number of comparisons, with the ceiling
of the base 2 logarithm written as `Nat.clog 2`. -/
theorem CTree.Sorts.clog_factorial_le_height {n : ℕ} {t : CTree n (Equiv.Perm (Fin n))}
    (ht : t.Sorts) : Nat.clog 2 n.factorial ≤ t.height :=
  Nat.clog_le_of_le_pow ht.factorial_le_two_pow_height

/-- The bound on the average: the total number of comparisons over all `n!` inputs is at least
`(q + 1) n! - 2 ^ q` for every `q`, in the form without subtraction. Taking `q = ⌈lg n!⌉` gives
the best bound. -/
theorem CTree.Sorts.total_cost_ge {n : ℕ} {t : CTree n (Equiv.Perm (Fin n))}
    (ht : t.Sorts) (q : ℕ) :
    (q + 1) * n.factorial ≤ 2 ^ q + ∑ σ : Equiv.Perm (Fin n), t.cost σ := by
  have hinj : Set.InjOn t.trace (Finset.univ : Finset (Equiv.Perm (Fin n))) := by
    intro σ _ τ _ he
    exact ht.eval_injective (CTree.eval_eq_of_trace_eq t he)
  have h1 := CTree.sum_cost_add_ge t Finset.univ hinj q
  have h2 := CTree.sum_half_pow_cost_le t Finset.univ hinj
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  have h3 : (2 : ℚ) ^ q * ∑ σ : Equiv.Perm (Fin n), (1 / 2 : ℚ) ^ t.cost σ ≤ 2 ^ q := by
    have : (0 : ℚ) ≤ 2 ^ q := by positivity
    nlinarith
  have : (((q + 1) * n.factorial : ℕ) : ℚ) ≤ ((2 ^ q + ∑ σ : Equiv.Perm (Fin n), t.cost σ : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast this

/-! ### Binary insertion -/

/-- The worst-case number of comparisons of a binary search among `p` possible places: compare with
the middle record, and the larger of the two remaining parts is the worse case. -/
def searchCost : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | (p + 2) => max (searchCost ((p + 2) / 2)) (searchCost ((p + 3) / 2)) + 1
decreasing_by all_goals omega

/-- Binary search among `p` places takes `⌈lg p⌉` comparisons in the worst case. -/
theorem searchCost_eq (p : ℕ) : searchCost p = Nat.clog 2 p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    match p, ih with
    | 0, _ => simp [searchCost]
    | 1, _ => simp [searchCost]
    | (p + 2), ih =>
      rw [searchCost, ih ((p + 2) / 2) (by omega), ih ((p + 3) / 2) (by omega),
        max_eq_right (Nat.clog_mono_right 2 (by omega)),
        Nat.clog_of_two_le (by norm_num) (by omega : 2 ≤ p + 2)]
      congr 2

/-- The worst-case number of comparisons of binary insertion on `n` records: the record number
`k + 1` is placed among the `k + 1` places left by the `k` records already sorted. -/
def binaryInsertion (n : ℕ) : ℕ := ∑ k ∈ range n, searchCost (k + 1)

/-- `B(n) = ∑_{k=1}^n ⌈lg k⌉`. -/
theorem binaryInsertion_eq_sum (n : ℕ) :
    binaryInsertion n = ∑ k ∈ range n, Nat.clog 2 (k + 1) := by
  simp [binaryInsertion, searchCost_eq]

/-- The closed form `B(n) = n ⌈lg n⌉ - 2^⌈lg n⌉ + 1`, written without subtraction. -/
theorem binaryInsertion_add_pow (n : ℕ) :
    binaryInsertion n + 2 ^ Nat.clog 2 n = n * Nat.clog 2 n + 1 := by
  rw [binaryInsertion_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn := Nat.le_pow_clog (b := 2) (by norm_num) n
    by_cases h : n + 1 ≤ 2 ^ Nat.clog 2 n
    · have hc : Nat.clog 2 (n + 1) = Nat.clog 2 n :=
        le_antisymm (Nat.clog_le_of_le_pow h) (Nat.clog_mono_right 2 (by omega))
      rw [hc]
      nlinarith
    · have hn' : n = 2 ^ Nat.clog 2 n := by omega
      have hc : Nat.clog 2 (n + 1) = Nat.clog 2 n + 1 := by
        apply le_antisymm
        · apply Nat.clog_le_of_le_pow
          have := Nat.one_le_two_pow (n := Nat.clog 2 n)
          rw [pow_succ]
          omega
        · exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)
      rw [hc, pow_succ]
      nlinarith

/-! ### Merge insertion -/

/-- The sequence `t_k` of the order in which merge insertion inserts the small elements:
`t_0 = 1` and `t_k + t_(k-1) = 2^k`. The subtraction cannot truncate, because `t_(k-1) < 2^k`
(see `tSeq_eq`). -/
def tSeq : ℕ → ℕ
  | 0 => 1
  | (k + 1) => 2 ^ (k + 1) - tSeq k

/-- The closed form `t_k = (2^(k+1) + (-1)^k) / 3`, written as `⌊(2^(k+1) + 1) / 3⌋`, which has the
same value (the numerator is divisible by 3 when `k` is even, and `2^(k+1) + 1` leaves remainder 2
when `k` is odd). -/
theorem tSeq_eq (k : ℕ) : tSeq k = (2 ^ (k + 1) + 1) / 3 := by
  induction k with
  | zero => simp [tSeq]
  | succ k ih =>
    rw [tSeq, ih, pow_succ 2 (k + 1)]
    omega

/-- The partial sums `w_k = t_0 + ⋯ + t_(k-1)`. -/
def wSeq (k : ℕ) : ℕ := ∑ j ∈ range k, tSeq j

/-- Equation (16): `w_k = ⌊2^(k+1) / 3⌋`. -/
theorem wSeq_eq (k : ℕ) : wSeq k = 2 ^ (k + 1) / 3 := by
  induction k with
  | zero => simp [wSeq]
  | succ k ih =>
    have e : wSeq (k + 1) = wSeq k + tSeq k := by simp [wSeq, Finset.sum_range_succ]
    have e2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have e3 := tSeq_eq k
    have hm : ¬ 3 ∣ 2 ^ (k + 1) := fun h => by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      omega
    rw [e, ih, e3, e2]
    generalize 2 ^ (k + 1) = P at hm ⊢
    have hm3 : P % 3 = 1 ∨ P % 3 = 2 := by omega
    rcases hm3 with h3 | h3 <;> omega
/-- Every natural number is at most some `t_k`. -/
theorem exists_le_tSeq (i : ℕ) : ∃ k, i ≤ tSeq k := by
  refine ⟨i + 1, ?_⟩
  rw [tSeq_eq, pow_succ 2 (i + 1), pow_succ 2 i]
  have := Nat.lt_two_pow_self (n := i)
  omega

/-- The number of comparisons used to insert `b_i` into the main chain: the least `k` with
`i ≤ t_k`. -/
noncomputable def insertCost (i : ℕ) : ℕ := Nat.find (exists_le_tSeq i)

/-- Inserting element `i` of the chain needs at most `k` comparisons exactly when `i ≤ t_k`, which is `⌊3 i / 2⌋ ≤ 2^k` (the division is a floor on naturals). -/
theorem le_tSeq_iff (i k : ℕ) : i ≤ tSeq k ↔ 3 * i / 2 ≤ 2 ^ k := by
  rw [tSeq_eq, pow_succ]
  omega

/-- The number of comparisons for inserting the `i`-th element is `⌈lg ⌊3 i / 2⌋⌉` (the division is a floor on naturals). -/
theorem insertCost_eq (i : ℕ) : insertCost i = Nat.clog 2 (3 * i / 2) := by
  apply le_antisymm
  · exact Nat.find_min' _ ((le_tSeq_iff _ _).2 (Nat.le_pow_clog (by norm_num) _))
  · exact Nat.clog_le_of_le_pow ((le_tSeq_iff _ _).1 (Nat.find_spec (exists_le_tSeq i)))

/-- The cost `G(m)` of inserting `b_1, …, b_m` into the main chain, group by group: `b_1` is free
and `b_i` costs `k` comparisons when `t_(k-1) < i ≤ t_k`. -/
noncomputable def G (m : ℕ) : ℕ := ∑ i ∈ range m, insertCost (i + 1)

/-- The number `F(n)` of comparisons of merge insertion on `n` records, by the recurrence of the
book: `⌊n/2⌋` pairwise comparisons, merge insertion on the `⌊n/2⌋` larger elements, and the
insertions of the others. -/
noncomputable def F : ℕ → ℕ
  | 0 => 0
  | (n + 1) => (n + 1) / 2 + F ((n + 1) / 2) + G ((n + 2) / 2)
decreasing_by omega

/-- The recurrence of `F` in the form used for rewriting, with `n + 1` records. -/
theorem F_succ (n : ℕ) : F (n + 1) = (n + 1) / 2 + F ((n + 1) / 2) + G ((n + 2) / 2) := by
  rw [F]

/-- The term `⌈lg (3k/4)⌉` of Hadian's formula, as `⌈lg ⌈3k/4⌉⌉`; the two are equal because
`x ≤ 2^c` for a rational `x` is the same as `⌈x⌉ ≤ 2^c`. -/
def hadian (k : ℕ) : ℕ := Nat.clog 2 ((3 * k + 3) / 4)

/-- `⌈lg (3 k / 4)⌉ ≤ c` holds exactly when `3 k ≤ 2^(c + 2)`. -/
theorem hadian_le_iff (k c : ℕ) : hadian k ≤ c ↔ 3 * k ≤ 2 ^ (c + 2) := by
  rw [hadian, Nat.clog_le_iff_le_pow (by norm_num), pow_add]
  omega

/-- Doubling the argument raises `⌈lg (3 k / 4)⌉` by one, for `k ≥ 1`. -/
theorem hadian_double (j : ℕ) (hj : 1 ≤ j) : hadian (2 * j) = hadian j + 1 := by
  apply le_antisymm
  · rw [hadian_le_iff]
    have := (hadian_le_iff j (hadian j)).1 le_rfl
    rw [pow_succ 2 (hadian j + 2)]
    omega
  · have h1 : ¬ hadian (2 * j) ≤ 0 := by
      rw [hadian_le_iff]; simp; omega
    obtain ⟨c, hc⟩ : ∃ c, hadian (2 * j) = c + 1 := ⟨hadian (2 * j) - 1, by omega⟩
    rw [hc]
    have := (hadian_le_iff (2 * j) (c + 1)).1 (by omega)
    have e : 2 ^ (c + 1 + 2) = 2 * 2 ^ (c + 2) := by ring
    have h2 : hadian j ≤ c := by
      rw [hadian_le_iff]
      omega
    omega

/-- At an odd argument, `⌈lg (3 k / 4)⌉` equals the insertion cost `⌈lg ⌊3 (j + 1) / 2⌋⌉` (the division is a floor on naturals). -/
theorem hadian_odd (j : ℕ) : hadian (2 * j + 1) = Nat.clog 2 (3 * (j + 1) / 2) := by
  unfold hadian
  congr 1
  omega

/-- `F(n) = ∑_{k=1}^n ⌈lg (3k/4)⌉`, equation (19). -/
theorem F_eq_sum (n : ℕ) : F n = ∑ k ∈ range n, hadian (k + 1) := by
  have key : ∀ n, ∑ k ∈ range n, hadian (k + 1) =
      n / 2 + ∑ k ∈ range (n / 2), hadian (k + 1) + G ((n + 1) / 2) := by
    intro n
    induction n with
    | zero => simp [G]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · have e1 : (2 * j + 1) / 2 = j := by omega
        have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have e4 : (2 * j) / 2 = j := by omega
        simp only [e1, e2, e4] at ih ⊢
        have e5 : G (j + 1) = G j + insertCost (j + 1) := by simp [G, Finset.sum_range_succ]
        rw [hadian_odd, e5, insertCost_eq]
        omega
      · have e1 : (2 * j + 1) / 2 = j := by omega
        have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have e3 : (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
        simp only [e1, e2, e3] at ih ⊢
        have e6 := hadian_double (j + 1) (by omega)
        have e5 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
        rw [e5] at e6
        rw [Finset.sum_range_succ _ j, e6]
        omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [F]
    | (n + 1), ih =>
      rw [F_succ, ih ((n + 1) / 2) (by omega), key (n + 1)]

/-- Equation (18): `F(n) - F(n-1) = ⌈lg (3n/4)⌉`. -/
theorem F_succ_eq (n : ℕ) : F (n + 1) = F n + hadian (n + 1) := by
  rw [F_eq_sum, F_eq_sum, Finset.sum_range_succ]

/-- Equation (17): `F(n) - F(n-1) = k` if and only if `w_k < n ≤ w_(k+1)`, for `n ≥ 1`
(here `n + 1` stands for `n`, so that no subtraction is needed). -/
theorem F_succ_eq_iff (n k : ℕ) :
    F (n + 1) = F n + k ↔ wSeq k < n + 1 ∧ n + 1 ≤ wSeq (k + 1) := by
  rw [F_succ_eq, Nat.add_left_cancel_iff, wSeq_eq, wSeq_eq]
  constructor
  · intro h
    rw [← h]
    have h1 := (hadian_le_iff (n + 1) (hadian (n + 1))).1 le_rfl
    constructor
    · rcases Nat.eq_zero_or_pos (hadian (n + 1)) with h0 | hpos
      · rw [h0]; omega
      · obtain ⟨c, hc⟩ : ∃ c, hadian (n + 1) = c + 1 := ⟨hadian (n + 1) - 1, by omega⟩
        have h2 : ¬ hadian (n + 1) ≤ c := by omega
        rw [hadian_le_iff] at h2
        rw [hc, pow_succ 2 (c + 1)]
        have : 2 ^ (c + 2) = 2 ^ (c + 1 + 1) := rfl
        omega
    · rw [show hadian (n + 1) + 1 + 1 = hadian (n + 1) + 2 from rfl]; omega
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · rw [hadian_le_iff]
      rw [show k + 1 + 1 = k + 2 from rfl] at h2
      omega
    · by_contra hlt
      have := (hadian_le_iff (n + 1) (k - 1)).1 (by omega)
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; omega
      · obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at this
        have e : c + 2 = c + 1 + 1 := rfl
        rw [e] at this
        omega


/-! ### The closed form of `F` -/

/-- The residues of `2^(j + 2)` modulo 3 and of `j` modulo 2 are tied: the pair is `(1, 0)` or `(2, 1)`. -/
theorem two_pow_add_two_mod (j : ℕ) :
    (2 ^ (j + 2) % 3 = 1 ∧ j % 2 = 0) ∨ (2 ^ (j + 2) % 3 = 2 ∧ j % 2 = 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ 2 (j + 2)]
    omega

/-- `⌈lg (3 k / 4)⌉` does not decrease as `k` grows. -/
theorem hadian_mono (k : ℕ) : hadian k ≤ hadian (k + 1) :=
  Nat.clog_mono_right 2 (by omega)

/-- Exercise 5.3.1-14: a closed form for `F(n)`. With `j = ⌈lg (3n/4)⌉`, it is
`F(n) = n j + ⌊j/2⌋ + 1 - ⌊2^(j+2) / 3⌋`, written here without subtraction. -/
theorem F_closed (n : ℕ) (hn : 1 ≤ n) :
    F n + 2 ^ (hadian n + 2) / 3 = n * hadian n + hadian n / 2 + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : hadian 1 = 0 := by
      simp [hadian]
    have h2 : F 1 = 0 := by
      rw [F_succ]
      simp [F, G, insertCost_eq]
    rw [h1, h2]
    norm_num
  | succ n hn ih =>
    have h1 := F_succ_eq n
    have hP := (hadian_le_iff n (hadian n)).1 le_rfl
    have hlo := hadian_mono n
    have hup : hadian (n + 1) ≤ hadian n + 1 := by
      rw [hadian_le_iff, pow_succ 2 (hadian n + 2)]
      have : 4 ≤ 2 ^ (hadian n + 2) := by
        rw [pow_add]; have := Nat.one_le_two_pow (n := hadian n); omega
      omega
    have hmul : (n + 1) * hadian n = n * hadian n + hadian n := by ring
    have hmul' : (n + 1) * (hadian n + 1) = n * hadian n + n + hadian n + 1 := by ring
    rcases (by omega : hadian (n + 1) = hadian n ∨ hadian (n + 1) = hadian n + 1) with h | h
    · rw [h1, h, hmul]
      omega
    · have hnot : ¬ hadian (n + 1) ≤ hadian n := by omega
      rw [hadian_le_iff] at hnot
      rw [h1, h, hmul', pow_succ 2 (hadian n + 2)]
      have := two_pow_add_two_mod (hadian n)
      generalize n * hadian n = m at *
      omega


/-! ### Extended binary trees -/

/-- An extended binary tree: every internal node has two subtrees, and the external nodes are
the leaves. -/
inductive BTree where
  | leaf : BTree
  | node (l r : BTree) : BTree

namespace BTree

/-- The levels of the external nodes, in left to right order. -/
def depths : BTree → List ℕ
  | leaf => [0]
  | node l r => (l.depths ++ r.depths).map (· + 1)

/-- The number of external nodes. -/
def leaves : BTree → ℕ
  | leaf => 1
  | node l r => l.leaves + r.leaves

/-- The height: the largest level of an external node. -/
def height : BTree → ℕ
  | leaf => 0
  | node l r => max l.height r.height + 1

/-- The external path length: the sum of the levels of the external nodes. -/
def epl (t : BTree) : ℕ := t.depths.sum

/-- The list of levels has one entry for each external node. -/
theorem length_depths (t : BTree) : t.depths.length = t.leaves := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp [depths, leaves, ihl, ihr]

/-- The external path length of a node adds the two subtrees and one for each external node below. -/
theorem epl_node (l r : BTree) : (node l r).epl = l.epl + r.epl + l.leaves + r.leaves := by
  simp only [epl, depths, List.sum_map_add, List.sum_append, List.map_const', List.sum_replicate,
    List.length_append, List.map_id', length_depths, smul_eq_mul, mul_one]
  omega

/-- Every tree has at least one external node. -/
theorem leaves_pos (t : BTree) : 1 ≤ t.leaves := by
  induction t with
  | leaf => simp [leaves]
  | node l r ihl ihr => simp only [leaves]; omega

/-- The Kraft equality: the weights `2 ^ (-level)` of the external nodes sum to 1. -/
theorem sum_half_pow_depths (t : BTree) : (t.depths.map fun d => (1 / 2 : ℚ) ^ d).sum = 1 := by
  induction t with
  | leaf => simp [depths]
  | node l r ihl ihr =>
    simp only [depths, List.map_map, List.map_append, List.sum_append]
    have : ((fun d : ℕ => (1 / 2 : ℚ) ^ d) ∘ (· + 1)) = fun d => (1 / 2 : ℚ) * (1 / 2) ^ d := by
      ext d; simp [pow_succ]
    rw [this]
    have e : ∀ L : List ℕ, (L.map fun d => (1 / 2 : ℚ) * (1 / 2) ^ d).sum =
        (1 / 2) * (L.map fun d => (1 / 2 : ℚ) ^ d).sum := fun L => by
      rw [List.sum_map_mul_left]
    rw [e, e, ihl, ihr]; norm_num


end BTree

/-- For every list of levels, `(q + 1) * length ≤ sum + 2^q * (Kraft sum)`. -/
theorem list_ineq (q : ℕ) : ∀ L : List ℕ,
    ((q : ℚ) + 1) * L.length ≤ (L.sum : ℚ) + 2 ^ q * (L.map fun d => (1 / 2 : ℚ) ^ d).sum
  | [] => by simp
  | d :: L => by
    have h1 := CTree.le_cost_add_pow q d
    have h2 := list_ineq q L
    simp only [List.length_cons, List.sum_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- If the bound of `list_ineq` is an equality, every level `d` in the list gives equality in the pointwise inequality. -/
theorem list_eq (q : ℕ) : ∀ L : List ℕ,
    ((q : ℚ) + 1) * L.length = (L.sum : ℚ) + 2 ^ q * (L.map fun d => (1 / 2 : ℚ) ^ d).sum →
    ∀ d ∈ L, (q : ℚ) + 1 = d + 2 ^ q * (1 / 2 : ℚ) ^ d
  | [] => by simp
  | d :: L => by
    intro h e hd
    have h1 := CTree.le_cost_add_pow q d
    have h2 := list_ineq q L
    simp only [List.length_cons, List.sum_cons, List.map_cons, Nat.cast_add, Nat.cast_one] at h
    rcases List.mem_cons.1 hd with rfl | hd
    · nlinarith
    · have h3 : ((q : ℚ) + 1) * L.length = (L.sum : ℚ) + 2 ^ q * (L.map fun d => (1 / 2 : ℚ) ^ d).sum := by
        nlinarith
      exact list_eq q L h3 e hd

/-- Equality in the pointwise inequality `q + 1 ≤ d + 2^q (1/2)^d` forces `d = q` or `d + 1 = q`. -/
theorem eq_of_cost_eq (q d : ℕ) (h : (q : ℚ) + 1 = d + 2 ^ q * (1 / 2 : ℚ) ^ d) :
    d = q ∨ d + 1 = q := by
  rcases lt_trichotomy d q with hdq | rfl | hdq
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hdq
    have h1 : (2 : ℚ) ^ (d + e + 1) * (1 / 2 : ℚ) ^ d = 2 ^ (e + 1) := by
      rw [pow_add, one_div, inv_pow]
      field_simp
      ring
    rw [h1] at h
    by_cases he : e = 0
    · subst he; right; rfl
    · exfalso
      have h2 : e < 2 ^ e := Nat.lt_two_pow_self
      have h3 : (e : ℚ) + 1 ≤ 2 ^ e := by exact_mod_cast h2
      have h4 : (1 : ℚ) ≤ e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 he
      rw [pow_succ] at h
      push_cast at h
      nlinarith
  · left; rfl
  · exfalso
    have h1 : (q : ℚ) + 1 ≤ d := by exact_mod_cast hdq
    have h2 : (0 : ℚ) < 2 ^ q * (1 / 2 : ℚ) ^ d := by positivity
    linarith

namespace BTree

/-- The lower bound `(q + 1) N - 2^q` on the external path length of a tree with `N` external
nodes, for every `q`, in the form without subtraction. -/
theorem epl_ge (t : BTree) (q : ℕ) : (q + 1) * t.leaves ≤ t.epl + 2 ^ q := by
  have h := list_ineq q t.depths
  rw [sum_half_pow_depths, length_depths] at h
  have : (((q + 1) * t.leaves : ℕ) : ℚ) ≤ ((t.epl + 2 ^ q : ℕ) : ℚ) := by
    push_cast
    unfold epl
    linarith
  exact_mod_cast this

/-- If the bound is attained for `q`, every external node is on level `q` or `q - 1`. -/
theorem depth_of_eq (t : BTree) (q : ℕ) (h : (q + 1) * t.leaves = t.epl + 2 ^ q) :
    ∀ d ∈ t.depths, d = q ∨ d + 1 = q := by
  have h1 : ((q : ℚ) + 1) * t.depths.length =
      (t.depths.sum : ℚ) + 2 ^ q * (t.depths.map fun d => (1 / 2 : ℚ) ^ d).sum := by
    rw [sum_half_pow_depths, length_depths]
    have : (((q + 1) * t.leaves : ℕ) : ℚ) = ((t.epl + 2 ^ q : ℕ) : ℚ) := by rw [h]
    push_cast at this
    unfold epl at this
    linarith
  intro d hd
  exact eq_of_cost_eq q d (list_eq q _ h1 d hd)

/-- A tree with the external nodes spread as evenly as possible. -/
def bal : ℕ → BTree
  | 0 => leaf
  | 1 => leaf
  | (N + 2) => node (bal ((N + 3) / 2)) (bal ((N + 2) / 2))
decreasing_by all_goals omega

/-- The balanced tree has the requested number of external nodes. -/
theorem leaves_bal (N : ℕ) (hN : 1 ≤ N) : (bal N).leaves = N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N, ih, hN with
    | 1, _, _ => simp [bal, leaves]
    | (N + 2), ih, _ =>
      rw [bal, leaves, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      omega

/-- The balanced tree attains the bound with `q = ⌈lg N⌉`. -/
theorem epl_bal (N : ℕ) (hN : 1 ≤ N) :
    (bal N).epl + 2 ^ Nat.clog 2 N = (Nat.clog 2 N + 1) * N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N, ih, hN with
    | 1, _, _ => simp [bal, epl, depths]
    | (M + 2), ih, _ =>
      have ha := ih ((M + 3) / 2) (by omega) (by omega)
      have hb := ih ((M + 2) / 2) (by omega) (by omega)
      have hl1 := leaves_bal ((M + 3) / 2) (by omega)
      have hl2 := leaves_bal ((M + 2) / 2) (by omega)
      rw [bal, epl_node, hl1, hl2]
      have hq : Nat.clog 2 (M + 2) = Nat.clog 2 ((M + 3) / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega : 2 ≤ M + 2)]
        congr 2
      obtain ⟨q, hqdef⟩ : ∃ q, q = Nat.clog 2 ((M + 3) / 2) := ⟨_, rfl⟩
      rw [← hqdef] at hq ha
      have hcb : Nat.clog 2 ((M + 2) / 2) ≤ q := hqdef ▸ Nat.clog_mono_right 2 (by omega)
      have hab : (M + 3) / 2 + (M + 2) / 2 = M + 2 := by omega
      generalize (bal ((M + 3) / 2)).epl = ea at ha ⊢
      generalize (bal ((M + 2) / 2)).epl = eb at hb ⊢
      have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
      rw [hq, hpow]
      have hmul := congrArg (fun x => (q + 1) * x) hab
      simp only [mul_add] at hmul
      by_cases hcb' : Nat.clog 2 ((M + 2) / 2) = q
      · rw [hcb'] at hb
        nlinarith
      · have hq1 : 1 ≤ q := by omega
        obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
        have hbr : (M + 2) / 2 ≤ 2 ^ r :=
          (Nat.clog_le_iff_le_pow (by norm_num)).1 (by omega)
        have hM : 2 ^ q < M + 2 :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (by omega : q < Nat.clog 2 (M + 2))
        have hb2 : (M + 2) / 2 = 2 ^ r := by
          rw [hr, pow_succ] at hM; omega
        have hcb2 : Nat.clog 2 ((M + 2) / 2) = r := by
          rw [hb2]; exact Nat.clog_pow 2 r (by norm_num)
        rw [hcb2] at hb
        have ha2 : (M + 3) / 2 = 2 ^ r + 1 := by
          rw [hr, pow_succ] at hM; omega
        rw [hb2] at hb hab hmul ⊢
        rw [ha2] at ha hab hmul ⊢
        have hM2 : M + 2 = 2 * 2 ^ r + 1 := by omega
        rw [hr] at ha ⊢
        rw [pow_succ] at ha ⊢
        rw [hM2]
        nlinarith [ha, hb]

end BTree


namespace BTree

/-- If all levels are `l` or `l + 1`, the counts of the two levels determine the length, the sum
and the Kraft sum of the list of levels. -/
theorem two_levels (l : ℕ) : ∀ L : List ℕ, (∀ d ∈ L, d = l ∨ d = l + 1) →
    L.length = L.count l + L.count (l + 1) ∧ L.sum = l * L.length + L.count (l + 1) ∧
    (L.map fun d => (1 / 2 : ℚ) ^ d).sum * 2 ^ (l + 1) = 2 * L.count l + L.count (l + 1)
  | [] => by simp
  | d :: L => by
    intro h
    obtain ⟨h1, h2, h3⟩ := two_levels l L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have e1 : (1 / 2 : ℚ) ^ l * 2 ^ (l + 1) = 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have e2 : (1 / 2 : ℚ) ^ (l + 1) * 2 ^ (l + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rcases h d List.mem_cons_self with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · simp [h1]; omega
      · simp [h2, h1]; ring
      · simp only [List.map_cons, List.sum_cons]
        rw [add_mul, e1, h3]
        simp
        ring
    · refine ⟨?_, ?_, ?_⟩
      · simp [h1]; omega
      · simp [h2, h1]; ring
      · simp only [List.map_cons, List.sum_cons]
        rw [add_mul, e2, h3]
        simp
        ring

/-- A tree of minimal external path length has its external nodes on levels `⌈lg N⌉` and
`⌈lg N⌉ - 1`. -/
theorem depth_of_minimal (t : BTree) (hmin : ∀ s : BTree, s.leaves = t.leaves → t.epl ≤ s.epl) :
    ∀ d ∈ t.depths, d = Nat.clog 2 t.leaves ∨ d + 1 = Nat.clog 2 t.leaves := by
  have hN := t.leaves_pos
  have h1 := epl_bal t.leaves hN
  have h2 := hmin (bal t.leaves) (leaves_bal _ hN)
  have h3 := t.epl_ge (Nat.clog 2 t.leaves)
  exact depth_of_eq t _ (by omega)

/-- Exercise 5.3.1-20: a tree has minimal external path length if and only if all its external
nodes are on two consecutive levels. -/
theorem minimal_iff (t : BTree) :
    (∀ s : BTree, s.leaves = t.leaves → t.epl ≤ s.epl) ↔
      ∃ l, ∀ d ∈ t.depths, d = l ∨ d = l + 1 := by
  constructor
  · intro hmin
    refine ⟨Nat.clog 2 t.leaves - 1, fun d hd => ?_⟩
    rcases depth_of_minimal t hmin d hd with h | h <;> omega
  · rintro ⟨l, hl⟩ s hs
    obtain ⟨e1, e2, e3⟩ := two_levels l t.depths hl
    rw [sum_half_pow_depths, one_mul] at e3
    have e3' : 2 ^ (l + 1) = 2 * t.depths.count l + t.depths.count (l + 1) := by
      have : ((2 ^ (l + 1) : ℕ) : ℚ) = ((2 * t.depths.count l + t.depths.count (l + 1) : ℕ) : ℚ) := by
        push_cast; exact e3
      exact_mod_cast this
    rw [length_depths] at e1 e2
    have key : (l + 1 + 1) * t.leaves = t.epl + 2 ^ (l + 1) := by
      unfold epl
      rw [e2, e3']
      nlinarith
    have := s.epl_ge (l + 1)
    rw [hs] at this
    omega

/-- Exercise 5.3.1-25: a tree with `7! = 5040` external nodes and minimal external path length has
`1888` external nodes on level 13 and `3152` on level 12. -/
theorem levels_of_7 (t : BTree) (hN : t.leaves = 5040)
    (hmin : ∀ s : BTree, s.leaves = t.leaves → t.epl ≤ s.epl) :
    t.depths.count 13 = 1888 ∧ t.depths.count 12 = 3152 := by
  have hc : Nat.clog 2 t.leaves = 13 := by
    rw [hN]
    exact le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num))
  have hd := depth_of_minimal t hmin
  rw [hc] at hd
  have hl : ∀ d ∈ t.depths, d = 12 ∨ d = 12 + 1 := by
    intro d hd'
    rcases hd d hd' with h | h <;> omega
  obtain ⟨e1, e2, e3⟩ := two_levels 12 t.depths hl
  rw [sum_half_pow_depths, one_mul] at e3
  have e3' : 2 ^ (12 + 1) = 2 * t.depths.count 12 + t.depths.count (12 + 1) := by
    have : ((2 ^ (12 + 1) : ℕ) : ℚ) =
        ((2 * t.depths.count 12 + t.depths.count (12 + 1) : ℕ) : ℚ) := by
      push_cast; exact e3
    exact_mod_cast this
  rw [length_depths, hN] at e1
  norm_num at e1 e3'
  omega
/-- The condition of Exercise 5.3.1-21 at every internal node `x`: with `t(x)` the number of
external nodes below `x` and `l(x)` its left child, `|t(x) - 2 t(l(x))| ≤ 2^⌈lg t(x)⌉ - t(x)`.
The statement is in `ℤ`, so that no subtraction truncates. -/
def Cond21 : BTree → Prop
  | leaf => True
  | node l r =>
    |((l.leaves + r.leaves : ℕ) : ℤ) - 2 * l.leaves| ≤
        2 ^ Nat.clog 2 (l.leaves + r.leaves) - ((l.leaves + r.leaves : ℕ) : ℤ) ∧
      Cond21 l ∧ Cond21 r

/-- A tree of height `h` has at most `2^h` external nodes. -/
theorem leaves_le_two_pow_height (t : BTree) : t.leaves ≤ 2 ^ t.height := by
  induction t with
  | leaf => simp [leaves, height]
  | node l r ihl ihr =>
    have h3 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, height, pow_succ]
    omega

/-- Under `Cond21`, the height is at most `⌈lg N⌉` for `N` external nodes. -/
theorem height_le_clog (t : BTree) (h : Cond21 t) : t.height ≤ Nat.clog 2 t.leaves := by
  induction t with
  | leaf => simp [height]
  | node l r ihl ihr =>
    obtain ⟨hc, hl, hr⟩ := h
    have ihl := ihl hl
    have ihr := ihr hr
    have hl1 := l.leaves_pos
    have hr1 := r.leaves_pos
    rw [abs_le] at hc
    have hN : Nat.clog 2 (l.leaves + r.leaves) ≠ 0 := by
      have := Nat.clog_pos (b := 2) (n := l.leaves + r.leaves) (by norm_num) (by omega)
      omega
    obtain ⟨c, hc'⟩ : ∃ c, Nat.clog 2 (l.leaves + r.leaves) = c + 1 :=
      ⟨Nat.clog 2 (l.leaves + r.leaves) - 1, by omega⟩
    rw [hc', pow_succ] at hc
    have h1 : l.leaves ≤ 2 ^ c := by
      have : (l.leaves : ℤ) ≤ 2 ^ c := by push_cast at hc; omega
      exact_mod_cast this
    have h2 : r.leaves ≤ 2 ^ c := by
      have : (r.leaves : ℤ) ≤ 2 ^ c := by push_cast at hc; omega
      exact_mod_cast this
    have h3 := Nat.clog_le_of_le_pow (b := 2) h1
    have h4 := Nat.clog_le_of_le_pow (b := 2) h2
    simp only [height, leaves]
    rw [hc']
    omega

/-- Exercise 5.3.1-21: the tree has minimal height among trees with the same number of external
nodes whenever the condition `Cond21` holds. -/
theorem height_minimal_of_cond (t : BTree) (h : Cond21 t) :
    ∀ s : BTree, s.leaves = t.leaves → t.height ≤ s.height := by
  intro s hs
  have h1 := height_le_clog t h
  have h2 := Nat.clog_le_of_le_pow (leaves_le_two_pow_height s)
  rw [hs] at h2
  omega

end BTree

end TAOCP.S5_3_1
