/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.1.1: Inversions

A permutation of `{1, ..., n}` is an element `σ` of `Equiv.Perm (Fin n)`, with the places and the values numbered from `0`. So `σ i` is the entry `a_(i+1)` of the book minus one. An inversion is a pair of places `i < k` with `σ i > σ k`. The inversion table `b` is indexed by the values: `invTable σ j` is the number of entries to the left of the value `j` that are larger than `j`, as in the book.

Mathlib has no inversions of a permutation. This file proves the facts of the section about them: the inversion table lies in the box of Eq. (3) and determines the permutation (`invTableEquiv`), the number of inversions is the sum of the table (`inv_eq_sum_invTable`), the inverse permutation has as many inversions as the permutation (`inv_symm`, Rothe's observation), the generating function is the product of Eq. (8) (`genFun_eq_prod`, in `ℕ[X]`), and the mean is `n (n - 1) / 4` (Eq. (12), `mean_inv`).

Partial forms: Eq. (8) is stated in the product form `(1 + ... + z^(n-1)) ... (1 + z) (1)` only, not as a quotient of products of `1 - z^k`. The variance of Eq. (13) is not stated.

Left out: the index, MacMahon's theorem and Eqs. (9), (10), (14) to (17).
-/

open Finset Polynomial

namespace TAOCP.S5_1_1

variable {n : ℕ}

/-- The inversions of `σ`, as pairs of places `(i, k)` with `i < k` and `σ i > σ k`. -/
def inversions (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

/-- The number of inversions of `σ`. -/
def inv (σ : Equiv.Perm (Fin n)) : ℕ := #(inversions σ)

/-- The inversion table `b` of `σ`: `invTable σ j` is the number of places `i` to the left of the place of the value `j` that hold a value larger than `j`. -/
def invTable (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  #(univ.filter fun i => i < σ.symm j ∧ j < σ i)

/-- The table `c` of the exercises: `invTableFst σ j` is the number of places `i` to the right of the place of the value `j` that hold a value smaller than `j`. -/
def invTableFst (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  #(univ.filter fun i => σ.symm j < i ∧ σ i < j)

/-- The table `B` of the exercises: `invTablePos σ j = b_(σ j)`, indexed by the places. -/
def invTablePos (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ := invTable σ (σ j)

/-- The table `C` of the exercises: `invTableFstPos σ j = c_(σ j)`, indexed by the places. -/
def invTableFstPos (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ := invTableFst σ (σ j)

/-- The set of the inversions of `σ` as pairs of values `(x, y)` with `x > y` and `x` to the left of `y`. -/
def invPairs (σ : Equiv.Perm (Fin n)) : Set (Fin n × Fin n) :=
  {p | p.2 < p.1 ∧ σ.symm p.1 < σ.symm p.2}

/-- The set of the non-inversions of `σ` as pairs of values `(x, y)` with `x > y` and `x` to the right of `y`. -/
def nonInvPairs (σ : Equiv.Perm (Fin n)) : Set (Fin n × Fin n) :=
  {p | p.2 < p.1 ∧ σ.symm p.2 < σ.symm p.1}

/-! ### The inversion table -/

/-- The table counts the free places before the place of `j`: those not taken by the smaller values. -/
theorem invTable_eq (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    invTable σ j = #(univ.filter fun x => x < σ.symm j ∧ ∀ v, v < j → σ.symm v ≠ x) := by
  unfold invTable
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv hx => ?_⟩
    have : σ x = v := by rw [← hx]; simp
    rw [this] at h2
    exact lt_asymm hv h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases lt_trichotomy j (σ x) with h | h | h
    · exact h
    · exfalso
      have : x = σ.symm j := by rw [h]; simp
      exact absurd this (ne_of_lt h1)
    · exact (h2 _ h (by simp)).elim

/-- Eq. (3) of Section 5.1.1: `b_j ≤ n - 1 - j` for the places numbered from `0`. -/
theorem invTable_le (σ : Equiv.Perm (Fin n)) (j : Fin n) : invTable σ j ≤ n - 1 - j := by
  unfold invTable
  rw [← Fin.card_Ioi]
  refine card_le_card_of_injOn σ ?_ σ.injective.injOn
  intro i hi
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hi
  simpa using hi.2

/-- The table lies in the box of Eq. (3): `b_j < n - j`. -/
theorem invTable_lt (σ : Equiv.Perm (Fin n)) (j : Fin n) : invTable σ j < n - j := by
  have := invTable_le σ j
  have := j.2
  omega

/-- The inversion table determines the permutation. -/
theorem invTable_injective :
    Function.Injective (fun σ : Equiv.Perm (Fin n) => invTable σ) := by
  intro σ σ' h
  have key : ∀ j, σ.symm j = σ'.symm j := by
    intro j
    induction j using (wellFounded_lt (α := Fin n)).induction with
    | _ j ih =>
      have hS : ∀ x, (∀ v, v < j → σ.symm v ≠ x) ↔ (∀ v, v < j → σ'.symm v ≠ x) := by
        intro x
        refine forall_congr' fun v => forall_congr' fun hv => ?_
        rw [ih v hv]
      have hj : invTable σ j = invTable σ' j := congrFun h j
      rw [invTable_eq, invTable_eq] at hj
      have hm : ∀ τ : Equiv.Perm (Fin n), ∀ v, v < j → τ.symm v ≠ τ.symm j := fun τ v hv hx =>
        absurd (τ.symm.injective hx) (ne_of_lt hv)
      have hcount : ∀ a b : Fin n, a < b → (∀ v, v < j → σ.symm v ≠ a) →
          #(univ.filter fun x => x < a ∧ ∀ v, v < j → σ.symm v ≠ x) <
          #(univ.filter fun x => x < b ∧ ∀ v, v < j → σ.symm v ≠ x) := by
        intro a b hab ha
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · exact ⟨a, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hab, ha⟩, by simp⟩
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          exact ⟨lt_trans hx.1 hab, hx.2⟩
      have hj' : #(univ.filter fun x => x < σ.symm j ∧ ∀ v, v < j → σ.symm v ≠ x) =
          #(univ.filter fun x => x < σ'.symm j ∧ ∀ v, v < j → σ.symm v ≠ x) := by
        rw [hj]
        congr 1
        ext x
        simp only [mem_filter, mem_univ, true_and, hS x]
      rcases lt_trichotomy (σ.symm j) (σ'.symm j) with hlt | heq | hgt
      · have := hcount _ _ hlt (hm σ)
        omega
      · exact heq
      · have := hcount _ _ hgt (fun v hv => by rw [ih v hv]; exact hm σ' v hv)
        omega
  refine Equiv.ext fun j => ?_
  have := key (σ j)
  rw [Equiv.symm_apply_apply] at this
  have h2 := congrArg σ' this
  simpa using h2.symm

/-- The table of `σ` as an element of the box `∏ j, Fin (n - j)` of Eq. (3). -/
def invTableFin (σ : Equiv.Perm (Fin n)) : ∀ j : Fin n, Fin (n - j) :=
  fun j => ⟨invTable σ j, invTable_lt σ j⟩

theorem invTableFin_injective : Function.Injective (invTableFin (n := n)) := by
  intro σ σ' h
  apply invTable_injective
  funext j
  exact congrArg (fun f => (f j : ℕ)) h

/-- The product `∏ (n - j)` over the places is `n!`, for any function of the factor. -/
theorem prod_fin_sub {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∏ j : Fin n, g (n - j) = ∏ j ∈ range n, g (j + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => g (n - j)) n,
    ← prod_range_reflect (fun j => g (j + 1)) n]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  congr 1
  omega

theorem card_box : Fintype.card (∀ j : Fin n, Fin (n - j)) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [prod_fin_sub (fun m => m), prod_range_add_one_eq_factorial]

/-- The main fact of the section: the inversion table is a bijection from the permutations of `n` things to the box `∏ j, Fin (n - j)`, which has `n!` points. -/
theorem invTableFin_bijective : Function.Bijective (invTableFin (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨invTableFin_injective, ?_⟩
  rw [card_box, Fintype.card_perm, Fintype.card_fin]

/-- The inversion table as an equivalence. Eq. (3) and the remark after it: every table in the box comes from exactly one permutation. -/
noncomputable def invTableEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ (∀ j : Fin n, Fin (n - j)) :=
  Equiv.ofBijective invTableFin invTableFin_bijective

/-! ### The number of inversions -/

/-- The number of inversions is the sum of the inversion table. -/
theorem inv_eq_sum_invTable (σ : Equiv.Perm (Fin n)) : inv σ = ∑ j, invTable σ j := by
  unfold inv inversions
  rw [card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => σ p.2) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  unfold invTable
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have : p.2 = σ.symm j := by rw [← h3]; simp
    exact ⟨this ▸ h1, h3 ▸ h2⟩
  · intro p hp q hq hpq
    simp only [mem_filter, mem_univ, true_and] at hp hq
    have h1 : p.2 = σ.symm j := by rw [← hp.2]; simp
    have h2 : q.2 = σ.symm j := by rw [← hq.2]; simp
    exact Prod.ext hpq (h1.trans h2.symm)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    refine ⟨(i, σ.symm j), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨⟨hi.1, by simpa using hi.2⟩, by simp⟩

/-- Rothe's observation: the inverse permutation has as many inversions as the permutation. -/
theorem inv_symm (σ : Equiv.Perm (Fin n)) : inv σ.symm = inv σ := by
  unfold inv inversions
  refine card_nbij' (fun p => (σ.symm p.2, σ.symm p.1)) (fun p => (σ p.2, σ p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
    simpa using ⟨hp.2, hp.1⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
    simpa using ⟨hp.2, hp.1⟩
  · intro p _
    simp
  · intro p _
    simp

/-! ### The generating function and the mean -/

/-- A sum over all permutations is a sum over the box of the tables. -/
theorem sum_perm_eq_sum_box {M : Type*} [AddCommMonoid M]
    (f : (∀ j : Fin n, Fin (n - j)) → M) :
    ∑ σ : Equiv.Perm (Fin n), f (invTableFin σ) = ∑ b, f b :=
  Equiv.sum_comp (invTableEquiv n) f

/-- Eq. (8) of Section 5.1.1, in the product form: the generating function `G_n(z) = ∑ z^(inv σ)` of the number of inversions is `(1 + z + ... + z^(n-1)) ... (1 + z) (1)`. The product is over `j` from `0` to `n - 1`, with the factor `1 + z + ... + z^j`. -/
theorem genFun_eq_prod (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (X : ℕ[X]) ^ inv σ =
      ∏ j ∈ range n, ∑ i ∈ range (j + 1), (X : ℕ[X]) ^ i := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), (X : ℕ[X]) ^ inv σ =
      ∏ j : Fin n, (X : ℕ[X]) ^ ((invTableFin σ j : Fin (n - j)) : ℕ) := by
    intro σ
    rw [inv_eq_sum_invTable, ← prod_pow_eq_pow_sum]
    rfl
  simp_rw [h1]
  rw [sum_perm_eq_sum_box (fun b => ∏ j : Fin n, (X : ℕ[X]) ^ ((b j : Fin (n - j)) : ℕ))]
  have h2 := prod_univ_sum (fun j : Fin n => (univ : Finset (Fin (n - j))))
    (fun j (i : Fin (n - j)) => (X : ℕ[X]) ^ (i : ℕ))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ j : Fin n, ∑ i : Fin (n - j), (X : ℕ[X]) ^ (i : ℕ) =
      ∑ i ∈ range (n - j), (X : ℕ[X]) ^ i :=
    fun j => Fin.sum_univ_eq_sum_range (fun i => (X : ℕ[X]) ^ i) (n - j)
  simp_rw [h3]
  exact prod_fin_sub (fun m => ∑ i ∈ range m, (X : ℕ[X]) ^ i)

/-- Four times the sum of the numbers of inversions over all permutations is `n!` times `n (n - 1)`. The subtraction `n - 1` is harmless: for `n = 0` the product has the factor `n = 0`. -/
theorem four_mul_sum_inv (n : ℕ) :
    4 * ∑ σ : Equiv.Perm (Fin n), inv σ = n.factorial * (n * (n - 1)) := by
  have hS : ∑ σ : Equiv.Perm (Fin n), inv σ = ∑ b : (∀ j : Fin n, Fin (n - j)), ∑ j, (b j : ℕ) := by
    simp_rw [inv_eq_sum_invTable]
    exact sum_perm_eq_sum_box (fun b => ∑ j, (b j : ℕ))
  have hR : ∑ b : (∀ j : Fin n, Fin (n - j)), ∑ j, (b j : ℕ) =
      ∑ b : (∀ j : Fin n, Fin (n - j)), ∑ j, (Fin.rev (b j) : ℕ) :=
    (Equiv.sum_comp (Equiv.piCongrRight fun j : Fin n => (Fin.revPerm : Equiv.Perm (Fin (n - j))))
      (fun b => ∑ j, (b j : ℕ))).symm
  have h2 : 2 * ∑ b : (∀ j : Fin n, Fin (n - j)), ∑ j, (b j : ℕ) =
      ∑ b : (∀ j : Fin n, Fin (n - j)), ∑ j : Fin n, (n - 1 - (j : ℕ)) := by
    rw [two_mul]
    nth_rewrite 1 [hR]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := (b j).2
    rw [Fin.val_rev]
    omega
  have hT : (∑ j : Fin n, (n - 1 - (j : ℕ))) * 2 = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => n - 1 - j) n, sum_range_reflect (fun j => j) n]
    exact sum_range_id_mul_two n
  rw [show 4 * ∑ σ : Equiv.Perm (Fin n), inv σ = 2 * (2 * ∑ σ : Equiv.Perm (Fin n), inv σ) by ring,
    hS, h2, sum_const, card_univ, card_box, smul_eq_mul, ← hT]
  ring

/-- Eq. (12) of Section 5.1.1: the mean number of inversions of a random permutation of `n` things is `n (n - 1) / 4`. -/
theorem mean_inv (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (inv σ : ℚ)) / n.factorial = n * (n - 1) / 4 := by
  have h := four_mul_sum_inv n
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hf (by norm_num)]
  rcases n with _ | m
  · simp [inv, inversions]
  · simp only [Nat.add_sub_cancel] at h
    have := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at this ⊢
    have e : ((m : ℚ) + 1 - 1) = m := by ring
    rw [e]
    linarith

end TAOCP.S5_1_1
