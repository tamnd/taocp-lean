/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 6.5: Retrieval on secondary keys

Records have binary secondary keys, and a basic query asks for given values in some columns and leaves the others free. The file has six parts.

The first part counts queries. A record is a map `ι → Bool` and a query a map `ι → Option Bool`, with `none` for a free column. There are `3 ^ m` queries (`card_query`), `C(m, t) 2 ^ t` of them with `t` specified columns (`card_query_nspec`), `2 ^ m` inclusive ones (`card_inclusive`), and every record satisfies `2 ^ m` of them (`card_query_sat`). A query with `t` specified columns matches `2 ^ (m - t)` records (`card_sat_mul`). The entries of the inverted lists, one for each record and attribute it has, are counted by `inverted_total`.

The second part is combinatorial hashing. A hash `h` sends each record to a list, a query must read `locs h q` lists, and `avgLocs h t` is the mean `L(t)` over the queries with `t` specified columns. For a composite function the count is a product (`locs_composite`) and the mean is the convolution of exercise 6 (`avgLocs_composite`). A table of patterns that partitions the records (`IsPartition`) gives a hash `tableHash`, whose counts come from the compatible rows (`locs_tableHash`, `avgLocs_tableHash`). Rivest's table (13) and Brouwer's table (15) are checked by `decide +kernel`, with the means `8, 5, 3, 1.75, 1` of (14) (`rivest13_means`).

The third part is Steiner systems (`IsSteiner`): two blocks share at most one point, each point lies in `(v - 1) / (k - 1)` blocks (`IsSteiner.degree`), there are `v (v - 1) / (k (k - 1))` blocks (`IsSteiner.card_blocks`), and a triple system needs `v mod 6 = 1` or `3` (`IsSteiner.mod_six`, condition (17)). The systems (16) and (18) are checked, with the Pfeffernuesse example of the balanced filing scheme. The lines of `F ^ n` for a finite field `F` form a Steiner system with blocks of size `|F|` (`lines_steiner`).

The fourth part is the partial-match search in a perfectly balanced k-d tree: the count of visited nodes in terms of the free levels (`pmVisits_perfect`), the recurrence over one cycle of `k` levels (`kd_recurrence`), its closed form (`kd_closed`) and the bound `V = O(N ^ (1 - t / k))` (`kd_bound`).

The fifth part is the superimposed codes of Table 2 and false drops (`FalseDrop`), and the sixth part holds the construction of exercise 1 (`lumPerm`, with the example of the exercise as `lum_example`) and the small designs of exercises 2, 7, 10, 11, 12 and 18.

Left out: the inverted files and multilists as data structures, beyond the count of their entries, the probabilities (11) of false drops, Harrison's substring method, quadtrees, post-office trees and the other multidimensional search trees, and the timing of the k-d tree beyond the perfectly balanced case.
-/

open Finset

set_option linter.unusedSectionVars false

namespace TAOCP.S6_5

/-! ### Basic queries on binary attributes -/

section Queries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A record with binary attributes indexed by `ι`. -/
abbrev Record (ι : Type*) := ι → Bool

/-- A basic query: `some b` asks for the value `b` in a column, and `none` is a `*`, a column left free. -/
abbrev Query (ι : Type*) := ι → Option Bool

/-- A record satisfies a basic query when it has the asked value in every specified column. -/
def Sat (q : Query ι) (x : Record ι) : Prop := ∀ i b, q i = some b → x i = b

instance (q : Query ι) (x : Record ι) : Decidable (Sat q x) := by
  unfold Sat; infer_instance

/-- The specified columns of a query. -/
def specified (q : Query ι) : Finset ι := univ.filter (fun i => q i ≠ none)

/-- The number of specified columns of a query. -/
def nspec (q : Query ι) : ℕ := (specified q).card

/-- There are `3 ^ m` basic queries on `m` columns. -/
theorem card_query : Fintype.card (Query ι) = 3 ^ Fintype.card ι := by
  simp

/-- The queries whose specified columns are a given set `S` form a box with two values on `S` and one value elsewhere. -/
theorem filter_specified_eq (S : Finset ι) :
    univ.filter (fun q : Query ι => specified q = S) =
      Fintype.piFinset (fun i => if i ∈ S then ({some false, some true} : Finset (Option Bool))
        else {none}) := by
  ext q
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, specified, Finset.ext_iff]
  constructor
  · intro h i
    have := h i
    by_cases hi : i ∈ S <;> rcases hq : q i with _ | b <;> simp_all
  · intro h i
    have := h i
    by_cases hi : i ∈ S <;> rcases hq : q i with _ | b <;> simp_all

/-- There are `2 ^ |S|` queries whose specified columns are exactly `S`. -/
theorem card_specified_eq (S : Finset ι) :
    (univ.filter (fun q : Query ι => specified q = S)).card = 2 ^ S.card := by
  rw [filter_specified_eq, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ S then ({some false, some true} : Finset (Option Bool)) else {none}).card
      = if i ∈ S then 2 else 1 := by
    intro i
    split_ifs <;> rfl
  simp only [this]
  rw [Finset.prod_ite_mem, univ_inter, prod_const]

/-- The number of basic queries with exactly `t` of the `m` columns specified is `C(m, t) 2 ^ t`, the number `s` of exercise 6. -/
theorem card_query_nspec (t : ℕ) :
    (univ.filter (fun q : Query ι => nspec q = t)).card = (Fintype.card ι).choose t * 2 ^ t := by
  rw [card_eq_sum_card_fiberwise (f := specified) (t := powersetCard t univ)]
  · rw [← card_univ, ← card_powersetCard, card_eq_sum_ones, sum_mul, one_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [mem_powersetCard] at hS
    rw [← hS.2, ← card_specified_eq S, filter_filter]
    congr 1
    refine filter_congr fun q _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [nspec, h], h⟩
  · intro q hq
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, (mem_filter.1 (mem_coe.1 hq)).2⟩

/-- A query with `t` specified columns matches `2 ^ (m - t)` records; the statement is the product form `#matches * 2 ^ t = 2 ^ m`. -/
theorem card_sat_mul (q : Query ι) :
    (univ.filter (Sat q)).card * 2 ^ nspec q = 2 ^ Fintype.card ι := by
  have hbox : univ.filter (Sat q) = Fintype.piFinset (fun i => match q i with
      | none => (univ : Finset Bool)
      | some b => {b}) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Sat]
    constructor
    · intro h i
      rcases hq : q i with _ | b
      · simp
      · simp [h i b hq]
    · intro h i b hb
      have := h i
      rw [hb] at this
      simpa using this
  rw [hbox, Fintype.card_piFinset, nspec, specified, card_filter, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib, ← card_univ, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  rcases q i with _ | b <;> simp

/-- Every record satisfies exactly `2 ^ m` basic queries: in each column the query either asks for the value of the record or leaves the column free. -/
theorem card_query_sat (x : Record ι) :
    (univ.filter (fun q : Query ι => Sat q x)).card = 2 ^ Fintype.card ι := by
  have hbox : univ.filter (fun q : Query ι => Sat q x) =
      Fintype.piFinset (fun i => ({none, some (x i)} : Finset (Option Bool))) := by
    ext q
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h i
      rcases hq : q i with _ | b
      · simp
      · simp [h i b hq]
    · intro h i b hb
      rcases h i with h | h <;> rw [h] at hb <;> simp_all
  rw [hbox, Fintype.card_piFinset, ← card_univ, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  simp

/-- An inclusive query asks only for `1`s, so there are `2 ^ m` of them, one for each set of columns. -/
theorem card_inclusive :
    (univ.filter (fun q : Query ι => ∀ i, q i ≠ some false)).card = 2 ^ Fintype.card ι := by
  have hbox : univ.filter (fun q : Query ι => ∀ i, q i ≠ some false) =
      Fintype.piFinset (fun _ => ({none, some true} : Finset (Option Bool))) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_insert, mem_singleton]
    refine forall_congr' fun i => ?_
    rcases q i with _ | _ | _ <;> simp
  rw [hbox, Fintype.card_piFinset, prod_const, card_univ]
  rfl

end Queries

/-! ### Inverted files -/

section Inverted

/-- The inverted lists of a file hold, for each attribute, the records that have it. Their total length, and so the number of link fields of a multilist file, is the sum over the records of their numbers of attributes. -/
theorem inverted_total {ρ A : Type*} [DecidableEq A] (R : Finset ρ) (As : Finset A)
    (attrs : ρ → Finset A) :
    ∑ a ∈ As, (R.filter (fun r => a ∈ attrs r)).card = ∑ r ∈ R, (attrs r ∩ As).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_comm]

end Inverted

/-! ### Combinatorial hashing -/

section Hashing

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The number of lists that a query must look at, when the record `x` is kept in the list `h x`: the number of lists that hold a record satisfying the query. -/
def locs (h : Record ι → α) (q : Query ι) : ℕ := ((univ.filter (Sat q)).image h).card

/-- The sum of `locs h q` over the queries `q` with `t` specified columns. -/
def totalLocs (h : Record ι → α) (t : ℕ) : ℕ :=
  ∑ q ∈ univ.filter (fun q : Query ι => nspec q = t), locs h q

/-- The mean number `L(t)` of lists per query with `t` specified columns, of exercise 6: the total divided by the `C(m, t) 2 ^ t` queries. -/
def avgLocs (h : Record ι → α) (t : ℕ) : ℚ :=
  totalLocs h t / ((Fintype.card ι).choose t * 2 ^ t)

/-- The total is the mean times the number of queries, also when there are no queries. -/
theorem totalLocs_eq_avg (h : Record ι → α) (t : ℕ) :
    (totalLocs h t : ℚ) = avgLocs h t * ((Fintype.card ι).choose t * 2 ^ t) := by
  by_cases hc : ((Fintype.card ι).choose t * 2 ^ t : ℚ) = 0
  · have h0 : (univ.filter (fun q : Query ι => nspec q = t)).card = 0 := by
      rw [card_query_nspec]
      exact_mod_cast hc
    rw [card_eq_zero] at h0
    rw [totalLocs, h0, sum_empty, Nat.cast_zero, hc, mul_zero]
  · rw [avgLocs, div_mul_cancel₀ _ hc]

/-- The composite hash of exercise 6: the columns `ι` go through `h₁` and the columns `κ` through `h₂`, and the list is the pair of the two lists. -/
def composite (h₁ : Record ι → α) (h₂ : Record κ → β) (x : Record (ι ⊕ κ)) : α × β :=
  (h₁ (x ∘ Sum.inl), h₂ (x ∘ Sum.inr))

theorem sat_sum (q : Query (ι ⊕ κ)) (x : Record (ι ⊕ κ)) :
    Sat q x ↔ Sat (q ∘ Sum.inl) (x ∘ Sum.inl) ∧ Sat (q ∘ Sum.inr) (x ∘ Sum.inr) := by
  simp only [Sat, Sum.forall, Function.comp_apply]

theorem nspec_sum (q : Query (ι ⊕ κ)) : nspec q = nspec (q ∘ Sum.inl) + nspec (q ∘ Sum.inr) := by
  simp only [nspec, specified, card_filter]
  rw [Fintype.sum_sum_type]
  rfl

/-- A query on the composite looks at `l₁ l₂` lists, the product of the counts of its two parts. -/
theorem locs_composite (h₁ : Record ι → α) (h₂ : Record κ → β) (q : Query (ι ⊕ κ)) :
    locs (composite h₁ h₂) q = locs h₁ (q ∘ Sum.inl) * locs h₂ (q ∘ Sum.inr) := by
  rw [locs, locs, locs, ← card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, composite, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    rw [sat_sum] at hx
    exact ⟨⟨_, hx.1, rfl⟩, ⟨_, hx.2, rfl⟩⟩
  · rintro ⟨⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩
    refine ⟨Sum.elim y z, ?_, ?_, ?_⟩
    · rw [sat_sum, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨hy, hz⟩
    · rw [Sum.elim_comp_inl]
    · rw [Sum.elim_comp_inr]

/-- The total for the composite is the convolution of the two totals. -/
theorem totalLocs_composite (h₁ : Record ι → α) (h₂ : Record κ → β) (t : ℕ) :
    totalLocs (composite h₁ h₂) t =
      ∑ p ∈ antidiagonal t, totalLocs h₁ p.1 * totalLocs h₂ p.2 := by
  unfold totalLocs
  simp only [locs_composite]
  rw [sum_filter, ← (Equiv.sumArrowEquivProdArrow ι κ (Option Bool)).symm.sum_comp]
  have e1 : ∀ p : Query ι × Query κ,
      (Equiv.sumArrowEquivProdArrow ι κ (Option Bool)).symm p ∘ Sum.inl = p.1 := fun _ => rfl
  have e2 : ∀ p : Query ι × Query κ,
      (Equiv.sumArrowEquivProdArrow ι κ (Option Bool)).symm p ∘ Sum.inr = p.2 := fun _ => rfl
  simp only [nspec_sum, e1, e2]
  simp only [sum_mul_sum]
  rw [← sum_filter (fun p : Query ι × Query κ => nspec p.1 + nspec p.2 = t)
    (fun p => locs h₁ p.1 * locs h₂ p.2)]
  rw [← sum_fiberwise_of_maps_to (g := fun p : Query ι × Query κ => (nspec p.1, nspec p.2))
    (t := antidiagonal t)]
  · refine sum_congr rfl fun a ha => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at ha
    rw [← sum_product' (f := fun x y => locs h₁ x * locs h₂ y)]
    refine sum_congr ?_ fun _ _ => rfl
    ext ⟨q₁, q₂⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2, ha], h1, h2⟩
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp [HasAntidiagonal.mem_antidiagonal, hp]

/-- Exercise 6: the mean for the composite function is `L(t) = Σ_j C(m₁, j) C(m₂, t - j) L₁(j) L₂(t - j) / C(m₁ + m₂, t)`, with the sum over the pairs `(j, t - j)` of the antidiagonal. -/
theorem avgLocs_composite (h₁ : Record ι → α) (h₂ : Record κ → β) (t : ℕ) :
    avgLocs (composite h₁ h₂) t =
      (∑ p ∈ antidiagonal t, ((Fintype.card ι).choose p.1 * (Fintype.card κ).choose p.2 : ℚ) *
        avgLocs h₁ p.1 * avgLocs h₂ p.2) / (Fintype.card ι + Fintype.card κ).choose t := by
  have h2 : (2 : ℚ) ^ t ≠ 0 := pow_ne_zero _ two_ne_zero
  have key : ((∑ p ∈ antidiagonal t, totalLocs h₁ p.1 * totalLocs h₂ p.2 : ℕ) : ℚ) =
      (∑ p ∈ antidiagonal t, ((Fintype.card ι).choose p.1 * (Fintype.card κ).choose p.2 : ℚ) *
        avgLocs h₁ p.1 * avgLocs h₂ p.2) * 2 ^ t := by
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [totalLocs_eq_avg, totalLocs_eq_avg, ← hp, pow_add]
    ring
  rw [avgLocs, totalLocs_composite, Fintype.card_sum, key, mul_div_mul_right _ _ h2]

end Hashing

/-! ### Hashing by a table of patterns -/

section Table

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ} {α : Type*} [DecidableEq α]

/-- Two basic queries are compatible when no column asks for `0` in one and `1` in the other. -/
def Compat (p q : Query ι) : Prop := ∀ i b c, p i = some b → q i = some c → b = c

instance (p q : Query ι) : Decidable (Compat p q) := by
  unfold Compat; infer_instance

/-- Two queries have a common record exactly when they are compatible. -/
theorem exists_sat_iff_compat (p q : Query ι) : (∃ x, Sat p x ∧ Sat q x) ↔ Compat p q := by
  constructor
  · rintro ⟨x, hp, hq⟩ i b c hb hc
    rw [← hp i b hb, ← hq i c hc]
  · intro h
    refine ⟨fun i => match p i, q i with
      | some b, _ => b
      | none, some c => c
      | none, none => false, ?_, ?_⟩
    · intro i b hb
      simp only [hb]
    · intro i c hc
      rcases hp : p i with _ | b
      · simp only [hp, hc]
      · simp only [hp, hc]
        exact h i b c hp hc

/-- A table of `R` patterns is a partition of the records when every record satisfies exactly one row. Tables (13) and (15) are partitions; an ABD of exercise 18 is a partition with more conditions. -/
def IsPartition (D : Fin R → Query ι) : Prop :=
  ∀ x : Record ι, (univ.filter (fun r => Sat (D r) x)).card = 1

instance (D : Fin R → Query ι) : Decidable (IsPartition D) := by
  unfold IsPartition; infer_instance

/-- The first row of the table that a record satisfies. -/
def rowOf (D : Fin R → Query ι) (x : Record ι) : Option (Fin R) :=
  (List.finRange R).find? (fun r => decide (Sat (D r) x))

/-- The hash of a table: the record goes to the list `loc r` of its row `r`. -/
def tableHash (D : Fin R → Query ι) (loc : Fin R → α) (x : Record ι) : Option α :=
  (rowOf D x).map loc

theorem rowOf_spec {D : Fin R → Query ι} (hD : IsPartition D) (x : Record ι) :
    ∃ r, rowOf D x = some r ∧ Sat (D r) x ∧ ∀ r', Sat (D r') x → r' = r := by
  obtain ⟨r, hr⟩ := card_eq_one.1 (hD x)
  have hr' : Sat (D r) x := by
    have : r ∈ univ.filter (fun r => Sat (D r) x) := by rw [hr]; exact mem_singleton_self r
    simpa using this
  have huniq : ∀ r', Sat (D r') x → r' = r := by
    intro r' h'
    have : r' ∈ univ.filter (fun r => Sat (D r) x) := by simpa using h'
    rw [hr] at this
    simpa using this
  refine ⟨r, ?_, hr', huniq⟩
  have hsome : ((List.finRange R).find? (fun r => decide (Sat (D r) x))).isSome := by
    rw [List.find?_isSome]
    exact ⟨r, List.mem_finRange r, by simpa using hr'⟩
  obtain ⟨r₀, h₀⟩ := Option.isSome_iff_exists.1 hsome
  have hs := List.find?_some h₀
  simp only [decide_eq_true_eq] at hs
  rw [rowOf, h₀, huniq r₀ hs]

/-- The number of lists that a query looks at under a table hash is the number of distinct lists of the rows compatible with the query. -/
def tableLocs (D : Fin R → Query ι) (loc : Fin R → α) (q : Query ι) : ℕ :=
  ((univ.filter (fun r => Compat (D r) q)).image loc).card

theorem locs_tableHash {D : Fin R → Query ι} (hD : IsPartition D) (loc : Fin R → α)
    (q : Query ι) : locs (tableHash D loc) q = tableLocs D loc q := by
  rw [locs, tableLocs, ← card_image_of_injective _ (Option.some_injective α), image_image]
  congr 1
  ext o
  simp only [mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hrx, -⟩ := rowOf_spec hD x
    exact ⟨r, (exists_sat_iff_compat _ _).1 ⟨x, hrx, hx⟩, by simp [tableHash, hr]⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨x, hrx, hx⟩ := (exists_sat_iff_compat _ _).2 hr
    obtain ⟨r', hr', -, huniq⟩ := rowOf_spec hD x
    refine ⟨x, hx, ?_⟩
    simp [tableHash, hr', huniq r hrx]

/-- The total of a table hash, computed from the rows. -/
def tableTotal (D : Fin R → Query ι) (loc : Fin R → α) (t : ℕ) : ℕ :=
  ∑ q ∈ univ.filter (fun q : Query ι => nspec q = t), tableLocs D loc q

theorem totalLocs_tableHash {D : Fin R → Query ι} (hD : IsPartition D) (loc : Fin R → α)
    (t : ℕ) : totalLocs (tableHash D loc) t = tableTotal D loc t :=
  sum_congr rfl fun q _ => locs_tableHash hD loc q

/-- The mean of a table hash, as a quotient of two counts. -/
theorem avgLocs_tableHash {D : Fin R → Query ι} (hD : IsPartition D) (loc : Fin R → α)
    (t : ℕ) : avgLocs (tableHash D loc) t =
      tableTotal D loc t / ((Fintype.card ι).choose t * 2 ^ t) := by
  rw [avgLocs, totalLocs_tableHash hD]

end Table

/-! ### The tables (13) and (15) -/

section Tables

/-- A pattern digit `0`. -/
abbrev b0 : Option Bool := some false
/-- A pattern digit `1`. -/
abbrev b1 : Option Bool := some true
/-- A pattern digit `*`. -/
abbrev bx : Option Bool := none

/-- Rivest's table (13): eight patterns on four bits, row `r` going to location `r`. -/
def rivest13 : Fin 8 → Query (Fin 4) :=
  ![![bx, b0, b0, b1], ![b0, bx, b0, b0], ![b1, b0, bx, b0], ![b1, b1, b0, bx],
    ![bx, b1, b1, b0], ![b1, bx, b1, b1], ![b0, b1, bx, b1], ![b0, b0, b1, bx]]

/-- Every record of four bits satisfies exactly one row of (13). -/
theorem rivest13_partition : IsPartition rivest13 := by decide +kernel

/-- The query `0***` goes to the locations `0, 1, 4, 6, 7`. -/
theorem rivest13_example :
    (univ.filter (fun r => Compat (rivest13 r) ![b0, bx, bx, bx])) = {0, 1, 4, 6, 7} := by
  decide +kernel

/-- Every query with three `*`s goes to exactly five locations, and every query with two `*`s to exactly three. -/
theorem rivest13_uniform : ∀ q : Query (Fin 4),
    (nspec q = 1 → tableLocs rivest13 id q = 5) ∧ (nspec q = 2 → tableLocs rivest13 id q = 3) := by
  decide +kernel

/-- The totals of (13) for `t = 0, ..., 4` specified bits: `8`, `8 · 5`, `24 · 3`, `8 · 1 + 24 · 2` and `16 · 1`. -/
theorem rivest13_totals :
    tableTotal rivest13 id 0 = 8 ∧ tableTotal rivest13 id 1 = 40 ∧ tableTotal rivest13 id 2 = 72 ∧
      tableTotal rivest13 id 3 = 56 ∧ tableTotal rivest13 id 4 = 16 := by
  decide +kernel

/-- Table (14): the mean number of locations for `4, 3, 2, 1, 0` unspecified bits is `8, 5, 3, 1.75, 1`. -/
theorem rivest13_means :
    avgLocs (tableHash rivest13 id) 0 = 8 ∧ avgLocs (tableHash rivest13 id) 1 = 5 ∧
      avgLocs (tableHash rivest13 id) 2 = 3 ∧ avgLocs (tableHash rivest13 id) 3 = 7 / 4 ∧
      avgLocs (tableHash rivest13 id) 4 = 1 := by
  simp only [avgLocs_tableHash rivest13_partition, rivest13_totals, Fintype.card_fin]
  norm_num [Nat.choose]

/-- Brouwer's table (15): thirty-two patterns on eight bits, read column by column. -/
def brouwer15 : Fin 32 → Query (Fin 8) :=
  ![![b0, bx, b0, b0, b0, bx, b0, bx], ![b1, bx, b0, b0, b0, bx, b0, bx],
    ![b0, bx, b0, b1, b0, bx, b0, bx], ![b1, bx, b0, b1, b0, bx, b0, bx],
    ![b0, bx, b1, b0, bx, b1, bx, b0], ![b1, bx, b1, b0, bx, b1, bx, b0],
    ![b0, bx, b1, b1, bx, b1, bx, b0], ![b1, bx, b1, b1, bx, b1, bx, b0],
    ![b0, b1, bx, b0, bx, bx, b1, b1], ![b1, b1, bx, b0, bx, bx, b1, b1],
    ![b0, b1, bx, b1, bx, bx, b1, b1], ![b1, b1, bx, b1, bx, bx, b1, b1],
    ![b0, bx, b1, bx, b0, b0, b0, bx], ![b1, bx, b1, bx, b0, b0, b0, bx],
    ![b0, bx, b0, bx, b1, b1, bx, b0], ![b1, bx, b0, bx, b1, b1, bx, b0],
    ![b0, b0, bx, b1, b1, bx, bx, b1], ![b1, b0, bx, b1, b1, bx, bx, b1],
    ![b0, b0, bx, b0, bx, b0, b1, bx], ![b1, b0, bx, b0, bx, b0, b1, bx],
    ![bx, b0, b1, bx, b0, b1, bx, b1], ![bx, b1, b0, bx, b1, b0, bx, b0],
    ![bx, b0, b0, bx, b0, b1, b1, bx], ![bx, b1, b1, bx, b1, b0, b0, bx],
    ![bx, b1, b1, bx, bx, b1, b0, b1], ![bx, b1, b1, bx, bx, b0, b1, b0],
    ![bx, b1, b0, bx, b0, bx, b1, b0], ![bx, b1, b0, bx, b1, bx, b0, b1],
    ![bx, b0, bx, b1, b0, b0, b1, bx], ![bx, b0, bx, b0, b1, b0, b0, bx],
    ![bx, b0, bx, b0, b1, b1, bx, b1], ![bx, b0, bx, b1, b1, b0, bx, b0]]

/-- Every byte belongs to exactly one of the thirty-two classes of (15). -/
theorem brouwer15_partition : IsPartition brouwer15 := by decide +kernel

/-- Each row of (15) has three `*`s, that is five specified bits. -/
theorem brouwer15_rows : ∀ r, nspec (brouwer15 r) = 5 := by decide +kernel

/-- Each column of (15) has twelve `*`s. -/
theorem brouwer15_columns : ∀ i, (univ.filter (fun r => brouwer15 r i = none)).card = 12 := by
  decide +kernel

end Tables

/-! ### Steiner systems and balanced filing schemes -/

section Steiner

variable {α : Type*} [DecidableEq α]

/-- The blocks `B` on the points `V` form a Steiner system with blocks of size `k` when each block is a `k`-subset of `V` and each pair of distinct points of `V` lies in exactly one block. A Steiner triple system is the case `k = 3`. -/
def IsSteiner (V : Finset α) (B : Finset (Finset α)) (k : ℕ) : Prop :=
  (∀ b ∈ B, b ⊆ V ∧ b.card = k) ∧
    ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = 1

instance (V : Finset α) (B : Finset (Finset α)) (k : ℕ) : Decidable (IsSteiner V B k) := by
  unfold IsSteiner; infer_instance

variable {V : Finset α} {B : Finset (Finset α)} {k : ℕ}

/-- In a Steiner system two distinct blocks share at most one point. -/
theorem IsSteiner.card_inter_le (h : IsSteiner V B k) {b b' : Finset α} (hb : b ∈ B)
    (hb' : b' ∈ B) (hne : b ≠ b') : (b ∩ b').card ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hlt
  rw [mem_inter] at hx hy
  have hV := (h.1 b hb).1
  have h1 := h.2 x (hV hx.1) y (hV hy.1) hxy
  have h2 : ({b, b'} : Finset (Finset α)) ⊆ B.filter (fun c => x ∈ c ∧ y ∈ c) := by
    intro c hc
    rw [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact mem_filter.2 ⟨hb, hx.1, hy.1⟩
    · exact mem_filter.2 ⟨hb', hx.2, hy.2⟩
  have := card_le_card h2
  rw [card_pair hne, h1] at this
  omega

/-- The blocks through a point `x` cover the other points once each: `r_x (k - 1) + 1 = v`, where `r_x` is the number of blocks through `x`. When `k = 0` there are no blocks through `x`, so the truncation of `k - 1` changes nothing. -/
theorem IsSteiner.degree (h : IsSteiner V B k) {x : α} (hx : x ∈ V) :
    (B.filter (fun b => x ∈ b)).card * (k - 1) + 1 = V.card := by
  have hcover : V.erase x = (B.filter (fun b => x ∈ b)).biUnion (fun b => b.erase x) := by
    ext y
    simp only [mem_erase, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨hyx, hy⟩
      have h1 := h.2 x hx y hy (Ne.symm hyx)
      obtain ⟨b, hb⟩ := card_pos.1 (by rw [h1]; exact one_pos)
      rw [mem_filter] at hb
      exact ⟨b, ⟨hb.1, hb.2.1⟩, hyx, hb.2.2⟩
    · rintro ⟨b, ⟨hb, -⟩, hyx, hyb⟩
      exact ⟨hyx, (h.1 b hb).1 hyb⟩
  have hdisj : ((B.filter (fun b => x ∈ b) : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint
      (fun b => b.erase x) := by
    intro b hb b' hb' hne
    rw [mem_coe, mem_filter] at hb hb'
    rw [Function.onFun, disjoint_left]
    intro y hy hy'
    rw [mem_erase] at hy hy'
    have := h.card_inter_le hb.1 hb'.1 hne
    have h2 : ({x, y} : Finset α) ⊆ b ∩ b' := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.2 ⟨hb.2, hb'.2⟩
      · exact mem_inter.2 ⟨hy.2, hy'.2⟩
    have := card_le_card h2
    rw [card_pair (Ne.symm hy.1)] at this
    omega
  rw [← card_erase_add_one hx, hcover, card_biUnion hdisj]
  congr 1
  rw [card_eq_sum_ones, sum_mul, one_mul]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_filter] at hb
  rw [card_erase_of_mem hb.2, (h.1 b hb.1).2]

/-- The number of blocks: `b k (k - 1) = v (v - 1)` for blocks of size `k ≥ 2`. Both subtractions are exact: `k ≥ 2`, and `v - 1` is only truncated when `v = 0`, where both sides are `0`. -/
theorem IsSteiner.card_blocks (h : IsSteiner V B k) (hk : 2 ≤ k) :
    B.card * (k * (k - 1)) = V.card * (V.card - 1) := by
  rcases V.eq_empty_or_nonempty with hV | ⟨x₀, hx₀⟩
  · have : B = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro b hb
      have := h.1 b hb
      rw [hV, subset_empty] at this
      rw [this.1, card_empty] at this
      omega
    simp [this, hV]
  · obtain ⟨r, hr0⟩ : ∃ r, (B.filter (fun b => x₀ ∈ b)).card = r := ⟨_, rfl⟩
    have hr := h.degree hx₀
    rw [hr0] at hr
    have hall : ∀ x ∈ V, (B.filter (fun b => x ∈ b)).card = r := by
      intro x hx
      have := h.degree hx
      have hk1 : 0 < k - 1 := by omega
      exact Nat.eq_of_mul_eq_mul_right hk1 (Nat.add_right_cancel (this.trans hr.symm))
    have hsum := sum_card_inter hall
    have hsum' : ∑ b ∈ B, (V ∩ b).card = B.card * k := by
      rw [card_eq_sum_ones, sum_mul, one_mul]
      refine sum_congr rfl fun b hb => ?_
      rw [inter_eq_right.2 (h.1 b hb).1, (h.1 b hb).2]
    rw [hsum'] at hsum
    rw [← mul_assoc, hsum, mul_assoc, ← hr, Nat.add_sub_cancel]

/-- Condition (17): a Steiner triple system on `v ≥ 1` points needs `v mod 6 = 1` or `3`. -/
theorem IsSteiner.mod_six (h : IsSteiner V B 3) (hV : V.Nonempty) :
    V.card % 6 = 1 ∨ V.card % 6 = 3 := by
  obtain ⟨x, hx⟩ := hV
  have hr := h.degree hx
  have hb := h.card_blocks (by norm_num)
  set r := (B.filter (fun b => x ∈ b)).card
  have hv : V.card = 2 * r + 1 := by simpa [mul_comm] using hr.symm
  rw [hv] at hb
  have h3 : 3 ∣ r * (2 * r + 1) := ⟨B.card, by
    have : (2 * r + 1) * (2 * r + 1 - 1) = 2 * (r * (2 * r + 1)) := by
      rw [Nat.add_sub_cancel]; ring
    rw [this] at hb
    omega⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with ⟨c, hc⟩ | ⟨c, hc⟩ <;> omega

/-- In a Steiner triple system every point lies in `(v - 1) / 2` triples and there are `v (v - 1) / 6` triples; the statement is the product form. -/
theorem IsSteiner.triple_counts (h : IsSteiner V B 3) :
    (∀ x ∈ V, 2 * (B.filter (fun b => x ∈ b)).card + 1 = V.card) ∧
      6 * B.card = V.card * (V.card - 1) := by
  refine ⟨fun x hx => by have := h.degree hx; simpa [mul_comm] using this, ?_⟩
  have := h.card_blocks (by norm_num)
  simpa [mul_comm] using this

/-- The Steiner triple system (16) on seven objects: the translates of `{1, 2, 4}` modulo `7`. -/
def fano : Finset (Finset (Fin 7)) :=
  {{1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}, {0, 1, 3}}

theorem fano_steiner : IsSteiner univ fano 3 := by decide +kernel

/-- The seven triples of (16) are the translates of the first one. -/
theorem fano_translates : fano = univ.image (fun k : Fin 7 => ({1, 2, 4} : Finset (Fin 7)).image (· + k)) := by
  decide +kernel

/-- The first block of (18). -/
def base18 : Finset (Fin 31) := {0, 4, 16, 21, 22, 24}

/-- The thirty differences `a_i - a_j` of the first block of (18) are distinct modulo `31`, so they are all the nonzero residues. -/
theorem base18_differences :
    ((base18 ×ˢ base18).filter (fun p => p.1 ≠ p.2)).card = 30 ∧
      (((base18 ×ˢ base18).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)) =
        univ.erase 0 := by
  decide +kernel

/-- The design (18): the thirty-one translates of the first block modulo `31`. -/
def design18 : Finset (Finset (Fin 31)) := univ.image (fun k : Fin 31 => base18.image (· + k))

theorem design18_card : design18.card = 31 := by decide +kernel

/-- Every pair of the thirty-one objects lies in exactly one sextuple of (18). -/
theorem design18_steiner : IsSteiner univ design18 6 := by decide +kernel

/-- The record Pfeffernuesse of Table 1, as its seventeen attributes among the columns `0` to `30` (the last column is the special ingredients). -/
def pfeffernuesse : Finset (Fin 31) := {0, 1, 2, 5, 7, 8, 10, 13, 14, 15, 18, 21, 22, 25, 26, 28, 30}

/-- Pfeffernuesse has seventeen attributes, so it lies in `C(17, 2) = 136` of the `C(31, 2) = 465` lists of pairs. -/
theorem pfeffernuesse_pairs : pfeffernuesse.card = 17 ∧ (pfeffernuesse.powersetCard 2).card = 136 ∧
    ((univ : Finset (Fin 31)).powersetCard 2).card = 465 := by
  decide +kernel

/-- With the sextuples of (18), Pfeffernuesse has two or more attributes in 29 of the 31 blocks; the two other blocks are `{19, 23, 4, 9, 10, 12}` and `{13, 17, 29, 3, 4, 6}`. -/
theorem pfeffernuesse_blocks :
    (design18.filter (fun b => 2 ≤ (pfeffernuesse ∩ b).card)).card = 29 ∧
      design18.filter (fun b => (pfeffernuesse ∩ b).card < 2) =
        {{19, 23, 4, 9, 10, 12}, {13, 17, 29, 3, 4, 6}} := by
  decide +kernel

/-- The lists of a block `T` in a balanced filing scheme are the subsets of `T` with two or more members: a record goes to the list `R ∩ T` of each block that holds two or more of its attributes. A block of six attributes has `57` lists, and a triple has `4`. -/
theorem lists_per_block :
    ((univ : Finset (Fin 6)).powerset.filter (fun L => 2 ≤ L.card)).card = 57 ∧
      ((univ : Finset (Fin 3)).powerset.filter (fun L => 2 ≤ L.card)).card = 4 := by
  decide +kernel

/-- The answer to an inclusive query on two attributes `a, b` of a sextuple is the union of the `16` lists that contain both. -/
theorem lists_per_pair :
    ((univ : Finset (Fin 6)).powerset.filter (fun L => ({0, 1} : Finset (Fin 6)) ⊆ L)).card = 16 := by
  decide +kernel

/-- A record goes to at most one list of each block, so it lies in at most as many lists as there are blocks. -/
theorem card_lists_le (R : Finset α) :
    (B.filter (fun T => 2 ≤ (R ∩ T).card)).card ≤ B.card :=
  card_filter_le _ _

end Steiner

/-! ### Affine lines: Steiner systems on `q ^ n` points -/

section Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- The line through `x` and `y` in `F ^ n`: the points `x + c (y - x)` for `c ∈ F`. -/
def line (x y : Fin n → F) : Finset (Fin n → F) := univ.image (fun c : F => x + c • (y - x))

/-- All the lines of `F ^ n`. -/
def lines : Finset (Finset (Fin n → F)) :=
  (univ.filter (fun p : (Fin n → F) × (Fin n → F) => p.1 ≠ p.2)).image (fun p => line p.1 p.2)

theorem card_line {x y : Fin n → F} (hxy : x ≠ y) : (line x y).card = Fintype.card F := by
  rw [line, card_image_of_injective, card_univ]
  intro c c' hcc
  have hd : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have : (c - c') • (y - x) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 (add_left_cancel hcc)
  rcases smul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hd

theorem left_mem_line (x y : Fin n → F) : x ∈ line x y :=
  mem_image.2 ⟨0, mem_univ _, by simp⟩

theorem right_mem_line (x y : Fin n → F) : y ∈ line x y :=
  mem_image.2 ⟨1, mem_univ _, by simp⟩

/-- Two distinct points of a line determine it. -/
theorem line_eq_of_mem {a b x y : Fin n → F} (hx : x ∈ line a b) (hy : y ∈ line a b)
    (hxy : x ≠ y) : line a b = line x y := by
  obtain ⟨c₁, -, rfl⟩ := mem_image.1 hx
  obtain ⟨c₂, -, rfl⟩ := mem_image.1 hy
  have hc : c₂ - c₁ ≠ 0 := by
    intro h
    apply hxy
    rw [sub_eq_zero.1 h]
  ext z
  simp only [line, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(c - c₁) / (c₂ - c₁), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  · rintro ⟨c, rfl⟩
    refine ⟨c₁ + c * (c₂ - c₁), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- The lines of `F ^ n` form a Steiner system with blocks of size `q = |F|` on `q ^ n` points. -/
theorem lines_steiner : IsSteiner (univ : Finset (Fin n → F)) lines (Fintype.card F) := by
  refine ⟨fun b hb => ?_, fun x _ y _ hxy => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    exact ⟨subset_univ _, card_line (mem_filter.1 hp).2⟩
  · rw [card_eq_one]
    refine ⟨line x y, ?_⟩
    ext b
    simp only [mem_filter, mem_singleton, lines, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hxb, hyb⟩
      exact line_eq_of_mem hxb hyb hxy
    · rintro rfl
      exact ⟨⟨(x, y), hxy, rfl⟩, left_mem_line x y, right_mem_line x y⟩

/-- A Steiner system can be carried along a bijection of the points. -/
theorem IsSteiner.map {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    {B : Finset (Finset α)} {k : ℕ} (h : IsSteiner univ B k) (e : α ≃ β) :
    IsSteiner univ (B.map ⟨fun b => b.map e.toEmbedding, map_injective _⟩) k := by
  refine ⟨fun b hb => ?_, fun x _ y _ hxy => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_map.1 hb
    exact ⟨subset_univ _, by simp [(h.1 c hc).2]⟩
  · have h1 := h.2 (e.symm x) (mem_univ _) (e.symm y) (mem_univ _) (by simpa using hxy)
    rw [← h1, filter_map, card_map]
    congr 1
    refine filter_congr fun b _ => ?_
    simp [mem_map_equiv]

end Affine

/-! ### Partial-match queries in a perfectly balanced k-d tree -/

section KDTree

/-- A binary tree shape, for a k-d tree whose keys are left out. -/
inductive KTree
  | nil
  | node (l r : KTree)

/-- The perfectly balanced tree with `h` levels of nodes and `2 ^ h - 1` nodes. -/
def KTree.perfect : ℕ → KTree
  | 0 => .nil
  | h + 1 => .node (perfect h) (perfect h)

/-- The number of nodes. -/
def KTree.size : KTree → ℕ
  | .nil => 0
  | .node l r => l.size + r.size + 1

theorem KTree.size_perfect (h : ℕ) : (KTree.perfect h).size + 1 = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [perfect, size, pow_succ]; omega

/-- The nodes visited by a partial-match search. A node on level `ℓ` compares the coordinate of that level. If the query specifies it (`spec ℓ`), the search goes to one subtree, chosen by `go` from the path of the node; otherwise it goes to both. The count does not depend on the comparisons, which `go` stands for. -/
def pmVisits (spec : ℕ → Bool) (go : List Bool → Bool) : List Bool → KTree → ℕ
  | _, .nil => 0
  | p, .node l r => 1 +
      if spec p.length then
        (if go p then pmVisits spec go (true :: p) r else pmVisits spec go (false :: p) l)
      else pmVisits spec go (false :: p) l + pmVisits spec go (true :: p) r

/-- The number of free levels among `ℓ, ℓ + 1, ..., ℓ + j - 1`. -/
def freeLevels (spec : ℕ → Bool) (ℓ j : ℕ) : ℕ :=
  ((Finset.range j).filter (fun i => spec (ℓ + i) = false)).card

theorem freeLevels_zero (spec : ℕ → Bool) (ℓ : ℕ) : freeLevels spec ℓ 0 = 0 := by
  simp [freeLevels]

theorem freeLevels_succ (spec : ℕ → Bool) (ℓ j : ℕ) :
    freeLevels spec ℓ (j + 1) = (if spec ℓ then 0 else 1) + freeLevels spec (ℓ + 1) j := by
  simp only [freeLevels, card_filter, sum_range_succ']
  rw [add_comm]
  congr 1
  · rw [add_zero]
    cases spec ℓ <;> rfl
  · refine sum_congr rfl fun i _ => ?_
    rw [show ℓ + (i + 1) = ℓ + 1 + i by ring]

/-- In a perfectly balanced tree the search visits `2 ^ f(j)` nodes on depth `j`, where `f(j)` is the number of free levels above, and so `Σ_j 2 ^ f(j)` nodes in all. -/
theorem pmVisits_perfect (spec : ℕ → Bool) (go : List Bool → Bool) (h : ℕ) (p : List Bool) :
    pmVisits spec go p (KTree.perfect h) =
      ∑ j ∈ Finset.range h, 2 ^ freeLevels spec p.length j := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    rw [KTree.perfect, pmVisits, sum_range_succ']
    simp only [freeLevels_succ, List.length_cons, ih, freeLevels_zero, pow_zero]
    rw [add_comm]
    congr 1
    by_cases hs : spec p.length = true
    · rw [if_pos hs, if_pos hs]
      simp only [zero_add]
      split_ifs <;> rfl
    · rw [if_neg hs, if_neg hs]
      simp only [pow_add, pow_one]
      rw [← two_mul, mul_sum]

/-- A k-d tree with `k` coordinates compares coordinate `ℓ mod k` on level `ℓ`, so a query that specifies the set `S` of coordinates makes the levels with `ℓ mod k ∈ S` specified. -/
def kdSpec (k : ℕ) (S : Finset ℕ) (ℓ : ℕ) : Bool := decide (ℓ % k ∈ S)

/-- The nodes visited in the first cycle of `k` levels. -/
def cycleVisits (k : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ Finset.range k, 2 ^ freeLevels (kdSpec k S) 0 j

/-- The number of free coordinates. -/
def nfree (k : ℕ) (S : Finset ℕ) : ℕ := ((Finset.range k).filter (fun i => i ∉ S)).card

theorem freeLevels_add (spec : ℕ → Bool) (ℓ a b : ℕ) :
    freeLevels spec ℓ (a + b) = freeLevels spec ℓ a + freeLevels spec (ℓ + a) b := by
  simp only [freeLevels, card_filter, sum_range_add, add_assoc]

theorem freeLevels_kd_shift (k : ℕ) (S : Finset ℕ) (ℓ b : ℕ) :
    freeLevels (kdSpec k S) (ℓ + k) b = freeLevels (kdSpec k S) ℓ b := by
  simp only [freeLevels, kdSpec]
  congr 1
  refine filter_congr fun i _ => ?_
  rw [show ℓ + k + i = ℓ + i + k * 1 by ring, Nat.add_mul_mod_self_left]

theorem freeLevels_kd_cycle (k : ℕ) (S : Finset ℕ) :
    freeLevels (kdSpec k S) 0 k = nfree k S := by
  simp only [freeLevels, kdSpec, nfree, zero_add]
  congr 1
  refine filter_congr fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.mod_eq_of_lt hi]
  simp

/-- The recurrence of a partial-match search in a perfectly balanced k-d tree with `d` full cycles of `k` levels: `V(d + 1) = W + 2 ^ u V(d)`, where `W` is the count of the first cycle and `u = k - t` is the number of free coordinates. -/
theorem kd_recurrence (k : ℕ) (S : Finset ℕ) (go : List Bool → Bool) (d : ℕ) :
    pmVisits (kdSpec k S) go [] (KTree.perfect (k * (d + 1))) =
      cycleVisits k S + 2 ^ nfree k S * pmVisits (kdSpec k S) go [] (KTree.perfect (k * d)) := by
  simp only [pmVisits_perfect, List.length_nil, cycleVisits]
  rw [show k * (d + 1) = k + k * d by ring, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [freeLevels_add, freeLevels_kd_shift, freeLevels_kd_cycle, pow_add]

/-- The closed form of the recurrence: `(2 ^ u - 1) V(d) = W (2 ^ (u d) - 1)`, written without subtraction. -/
theorem kd_closed (k : ℕ) (S : Finset ℕ) (go : List Bool → Bool) (d : ℕ) :
    2 ^ nfree k S * pmVisits (kdSpec k S) go [] (KTree.perfect (k * d)) + cycleVisits k S =
      pmVisits (kdSpec k S) go [] (KTree.perfect (k * d)) +
        cycleVisits k S * 2 ^ (nfree k S * d) := by
  induction d with
  | zero => simp [KTree.perfect, pmVisits]
  | succ d ih =>
    rw [kd_recurrence]
    zify at ih ⊢
    linear_combination (2 : ℤ) ^ nfree k S * ih

/-- Bentley's bound: when `u ≥ 1` coordinates are free, a partial-match search in the perfectly balanced k-d tree with `N = 2 ^ (k d) - 1` nodes visits at most `W 2 ^ (u d)` nodes, so `V ^ k ≤ W ^ k (N + 1) ^ u`, that is `V = O(N ^ (1 - t / k))`. -/
theorem kd_bound (k : ℕ) (S : Finset ℕ) (go : List Bool → Bool) (d : ℕ) (hu : 1 ≤ nfree k S) :
    pmVisits (kdSpec k S) go [] (KTree.perfect (k * d)) ≤ cycleVisits k S * 2 ^ (nfree k S * d) ∧
      pmVisits (kdSpec k S) go [] (KTree.perfect (k * d)) ^ k ≤
        cycleVisits k S ^ k * ((KTree.perfect (k * d)).size + 1) ^ nfree k S := by
  have hc := kd_closed k S go d
  have h2 : 2 ≤ 2 ^ nfree k S := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ nfree k S := Nat.pow_le_pow_right two_pos hu
  have hle : pmVisits (kdSpec k S) go [] (KTree.perfect (k * d)) ≤
      cycleVisits k S * 2 ^ (nfree k S * d) := by
    have := Nat.mul_le_mul_right (pmVisits (kdSpec k S) go [] (KTree.perfect (k * d))) h2
    linarith [Nat.zero_le (cycleVisits k S)]
  refine ⟨hle, ?_⟩
  calc pmVisits (kdSpec k S) go [] (KTree.perfect (k * d)) ^ k
      ≤ (cycleVisits k S * 2 ^ (nfree k S * d)) ^ k := Nat.pow_le_pow_left hle k
    _ = cycleVisits k S ^ k * ((KTree.perfect (k * d)).size + 1) ^ nfree k S := by
      rw [KTree.size_perfect, mul_pow, ← pow_mul, ← pow_mul,
        show nfree k S * d * k = k * d * nfree k S by ring]

end KDTree

/-! ### Superimposed coding: Table 2 -/

section Superimposed

/-- The thirty flavorings of Table 2. -/
inductive Flavor
  | almond | allspice | anise | applesauce | apricots | bananas | cherries | cardamom
  | chocolate | cinnamon | citron | cloves | coconut | coffee | currantJelly
  | dates | ginger | honey | lemonJuice | lemonPeel | mace | molasses | nutmeg | nuts
  | oranges | peanutButter | pepper | prunes | raisins | vanilla
  deriving DecidableEq

open Flavor in
instance : Fintype Flavor :=
  Fintype.ofList [almond, allspice, anise, applesauce, apricots, bananas, cherries, cardamom,
    chocolate, cinnamon, citron, cloves, coconut, coffee, currantJelly, dates, ginger, honey,
    lemonJuice, lemonPeel, mace, molasses, nutmeg, nuts, oranges, peanutButter, pepper, prunes,
    raisins, vanilla] (fun x => by cases x <;> decide)

/-- The positions of the `1`s of a ten-bit code, numbered `0` to `9` from the left. The subtraction `9 - i` is exact since `i < 10`. -/
def ofBits (n : ℕ) : Finset (Fin 10) := univ.filter (fun i => n.testBit (9 - (i : ℕ)))

open Flavor in
/-- The two-bit codes of the flavorings in Table 2. -/
def Flavor.code : Flavor → Finset (Fin 10)
  | almond => ofBits 0b0100000001 | allspice => ofBits 0b0000100001
  | anise => ofBits 0b0000011000 | applesauce => ofBits 0b0010010000
  | apricots => ofBits 0b1000010000 | bananas => ofBits 0b0000100010
  | cherries => ofBits 0b0000101000 | cardamom => ofBits 0b1000000001
  | chocolate => ofBits 0b0010001000 | cinnamon => ofBits 0b1000000010
  | citron => ofBits 0b0100000010 | cloves => ofBits 0b0001100000
  | coconut => ofBits 0b0001010000 | coffee => ofBits 0b0001000100
  | currantJelly => ofBits 0b0010000001 | dates => ofBits 0b1000000100
  | ginger => ofBits 0b0000110000 | honey => ofBits 0b0000000011
  | lemonJuice => ofBits 0b1000100000 | lemonPeel => ofBits 0b0011000000
  | mace => ofBits 0b0000010100 | molasses => ofBits 0b1001000000
  | nutmeg => ofBits 0b0000010010 | nuts => ofBits 0b0000100100
  | oranges => ofBits 0b0100000100 | peanutButter => ofBits 0b0000000101
  | pepper => ofBits 0b0010000100 | prunes => ofBits 0b0010000010
  | raisins => ofBits 0b0101000000 | vanilla => ofBits 0b0000001001

/-- Every flavoring has a code of two bits, and the thirty codes are distinct. -/
theorem Flavor.code_card : (∀ f : Flavor, f.code.card = 2) ∧ Function.Injective Flavor.code := by
  decide +kernel

/-- The superimposed code of a set of flavorings: the union (bitwise or) of their codes. -/
def sigCode (Q : Finset Flavor) : Finset (Fin 10) := Q.biUnion Flavor.code

/-- A record with flavorings `R` is a false drop for the inclusive query `Q` when its code holds the code of `Q` but `R` does not have all the flavorings of `Q`. -/
def FalseDrop (R Q : Finset Flavor) : Prop := sigCode Q ⊆ sigCode R ∧ ¬ Q ⊆ R

/-- The code of a query lies inside a code `c` exactly when the code of each of its flavorings does. -/
theorem sigCode_subset_iff (Q : Finset Flavor) (c : Finset (Fin 10)) :
    sigCode Q ⊆ c ↔ ∀ f ∈ Q, f.code ⊆ c :=
  biUnion_subset

open Flavor in
/-- The flavorings of three records of Table 1: Old-Fashioned Sugar Cookies, Oatmeal-Date Bars and Chocolate Chip Cookies. -/
def sugarCookies : Finset Flavor := {nutmeg, vanilla}

open Flavor in
@[inherit_doc sugarCookies] def dateBars : Finset Flavor := {dates, lemonJuice, nuts}

open Flavor in
@[inherit_doc sugarCookies] def chocolateChip : Finset Flavor := {chocolate, nuts, vanilla}

/-- The superimposed codes of these three records, as listed in Table 2. -/
theorem table2_codes : sigCode sugarCookies = ofBits 0b0000011011 ∧
    sigCode dateBars = ofBits 0b1000100100 ∧ sigCode chocolateChip = ofBits 0b0010101101 := by
  decide +kernel

open Flavor in
/-- The code of Chocolate Chip Cookies also holds the codes of five flavorings that the recipe does not use: allspice, candied cherries, currant jelly, peanut butter and pepper. -/
theorem chocolateChip_spurious :
    univ.filter (fun f : Flavor => f.code ⊆ sigCode chocolateChip) \ chocolateChip =
      {allspice, cherries, currantJelly, peanutButter, pepper} := by
  decide +kernel

end Superimposed

/-! ### The construction of exercise 1 -/

section Lum

/-- One step of the construction of exercise 1: an up step puts `i` into `B`; a down step puts `i` into `A` and moves the largest element of `B` into `C`. -/
def lumStep : List ℕ × List ℕ × List ℕ → ℕ × Bool → List ℕ × List ℕ × List ℕ
  | (A, B, C), (i, true) => (A, B ++ [i], C)
  | (A, B, C), (i, false) =>
    match B.max? with
    | none => (A ++ [i], B, C)
    | some m => (A ++ [i], B.erase m, C ++ [m])

/-- The permutation of a path, given as its list of steps (`true` for up): the lists `A`, `B`, `C`, each sorted. -/
def lumPerm (w : List Bool) : List ℕ :=
  match ((List.range' 1 w.length).zip w).foldl lumStep ([], [], []) with
  | (A, B, C) => A.insertionSort (· ≤ ·) ++ B.insertionSort (· ≤ ·) ++ C.insertionSort (· ≤ ·)

/-- A path never goes below the axis: each prefix has at most as many down steps as up steps. -/
def PathOK (w : List Bool) : Prop :=
  ∀ j < w.length + 1, (w.take j).count false ≤ (w.take j).count true

instance (w : List Bool) : Decidable (PathOK w) := by
  unfold PathOK; infer_instance

/-- The paths of exercise 1: `n` steps, never below the axis, ending at height `r ≥ n - 2k`, that is with at most `k` down steps. -/
def lumPaths (n k : ℕ) : Finset (List Bool) :=
  ((univ : Finset (Fin n → Bool)).image List.ofFn).filter
    (fun w => PathOK w ∧ w.count false ≤ k)

/-- The example of exercise 1 for `n = 4` and `k = 2`: the six permutations, which match the compound attributes (8). -/
theorem lum_example : (lumPaths 4 2).image lumPerm =
    {[1, 2, 3, 4], [2, 3, 4, 1], [2, 4, 1, 3], [3, 1, 4, 2], [3, 4, 1, 2], [4, 1, 2, 3]} := by
  decide +kernel

end Lum

/-! ### Small designs of the exercises -/

section Designs

/-- The list of exercise 2 when each key triple has one record: the triples `010 110 011 111 001 101 111 110 100`, written as bit vectors. -/
def ghoshList : List (Fin 3 → Bool) :=
  [![false, true, false], ![true, true, false], ![false, true, true], ![true, true, true],
    ![false, false, true], ![true, false, true], ![true, true, true], ![true, true, false],
    ![true, false, false]]

/-- A list of records, one for each key triple, in which the answer to every inclusive query on three keys is a run of consecutive places. The subtraction `j - i` is exact since `i ≤ j`. -/
def GhoshOK (l : List (Fin 3 → Bool)) : Prop :=
  ∀ Q : Finset (Fin 3), Q.Nonempty → ∃ i < l.length + 1, ∃ j < l.length + 1, i ≤ j ∧
    ((l.drop i).take (j - i)).toFinset = univ.filter (fun x => ∀ a ∈ Q, x a = true)

instance (l : List (Fin 3 → Bool)) : Decidable (GhoshOK l) := by
  unfold GhoshOK; infer_instance

/-- The list of length `9` of exercise 2 works. -/
theorem ghoshList_ok : GhoshOK ghoshList ∧ ghoshList.length = 9 := by decide +kernel

/-- The first table of exercise 7: `00* → 0`, `1*0 → 1`, `*11 → 2`, and `101`, `010 → 3`. -/
def ex7a : Fin 5 → Query (Fin 3) :=
  ![![b0, b0, bx], ![b1, bx, b0], ![bx, b1, b1], ![b1, b0, b1], ![b0, b1, b0]]

/-- The lists of the rows of `ex7a`. -/
def ex7aLoc : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]

/-- The second table of exercise 7: `00** → 0`, `*1*0 → 1`, `*111`, `101* → 2`, and `*101`, `100* → 3`. -/
def ex7b : Fin 6 → Query (Fin 4) :=
  ![![b0, b0, bx, bx], ![bx, b1, bx, b0], ![bx, b1, b1, b1], ![b1, b0, b1, bx],
    ![bx, b1, b0, b1], ![b1, b0, b0, bx]]

/-- The lists of the rows of `ex7b`. -/
def ex7bLoc : Fin 6 → Fin 4 := ![0, 1, 2, 2, 3, 3]

theorem ex7a_partition : IsPartition ex7a := by decide +kernel

theorem ex7b_partition : IsPartition ex7b := by decide +kernel

/-- The fourteen translates modulo `14` of the base block `{0, 1, 9, 11}`, where the residue `j` is the object `(j mod 7, false)` when `j < 7` and its complement `(j mod 7, true)` otherwise. -/
def cqs : Finset (Finset (Fin 7 × Bool)) :=
  {{(0, false), (1, false), (2, true), (4, true)}, {(1, false), (2, false), (3, true), (5, true)},
    {(2, false), (3, false), (4, true), (6, true)}, {(0, false), (3, false), (4, false), (5, true)},
    {(1, false), (4, false), (5, false), (6, true)}, {(0, false), (2, false), (5, false), (6, false)},
    {(1, false), (3, false), (6, false), (0, true)}, {(2, false), (4, false), (0, true), (1, true)},
    {(3, false), (5, false), (1, true), (2, true)}, {(4, false), (6, false), (2, true), (3, true)},
    {(5, false), (0, true), (3, true), (4, true)}, {(6, false), (1, true), (4, true), (5, true)},
    {(0, true), (2, true), (5, true), (6, true)}, {(0, false), (1, true), (3, true), (6, true)}}

/-- A complemented system of order `v` with blocks of size `k`, as in exercises 11 and 12: the objects are `Fin v × Bool`, where `(i, true)` is the complement of `(i, false)`; two complementary objects lie in no block, and any two other distinct objects lie in exactly one. -/
def IsComplemented (v : ℕ) (B : Finset (Finset (Fin v × Bool))) (k : ℕ) : Prop :=
  (∀ b ∈ B, b.card = k) ∧ ∀ x y : Fin v × Bool, x ≠ y →
    (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = if x.1 = y.1 then 0 else 1

instance (v : ℕ) (B : Finset (Finset (Fin v × Bool))) (k : ℕ) :
    Decidable (IsComplemented v B k) := by
  unfold IsComplemented; infer_instance

/-- A complemented triple system of order `3`: `{x₁, x₂, x₃}` and the three triples with two complements. -/
theorem cts_three : IsComplemented 3
    {{(0, false), (1, false), (2, false)}, {(0, false), (1, true), (2, true)},
      {(0, true), (1, false), (2, true)}, {(0, true), (1, true), (2, false)}} 3 := by
  decide +kernel

/-- The pair `{x_i, x_j}` is one of the `v` pairs `{x_i, x_((i+1) mod v)}`, `i < v`, left out of a Kirkman system. -/
def KAdj (v : ℕ) (i j : Fin (v + 1)) : Prop :=
  ((i : ℕ) < v ∧ (j : ℕ) = ((i : ℕ) + 1) % v) ∨ ((j : ℕ) < v ∧ (i : ℕ) = ((j : ℕ) + 1) % v)

instance (v : ℕ) (i j : Fin (v + 1)) : Decidable (KAdj v i j) := by
  unfold KAdj; infer_instance

/-- A Kirkman triple system of order `v` on the objects `x_0, ..., x_v` of exercise 10: triples such that each pair of distinct objects lies in exactly one triple, except the pairs of `KAdj`, which lie in none. -/
def IsKirkman (v : ℕ) (B : Finset (Finset (Fin (v + 1)))) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧ ∀ i j : Fin (v + 1), i ≠ j →
    (B.filter (fun b => i ∈ b ∧ j ∈ b)).card = if KAdj v i j then 0 else 1

instance (v : ℕ) (B : Finset (Finset (Fin (v + 1)))) : Decidable (IsKirkman v B) := by
  unfold IsKirkman; infer_instance

/-- The Kirkman system `{x_0, x_2, x_4}`, `{x_1, x_3, x_4}` of order `4`. -/
theorem kirkman_four : IsKirkman 4 {{0, 2, 4}, {1, 3, 4}} := by decide +kernel

/-- An associative block design `ABD(m, n)` of exercise 18: `2 ^ n` rows of length `m` with `n` specified digits each (so `m - n` stars), equally many stars in every column, and a mismatch between any two rows. -/
def IsABD (m n : ℕ) (D : Fin (2 ^ n) → Query (Fin m)) : Prop :=
  (∀ r, nspec (D r) = n) ∧
    (∀ i j : Fin m, (univ.filter (fun r => D r i = none)).card =
      (univ.filter (fun r => D r j = none)).card) ∧
    ∀ r s, r ≠ s → ¬ Compat (D r) (D s)

instance (m n : ℕ) (D : Fin (2 ^ n) → Query (Fin m)) : Decidable (IsABD m n D) := by
  unfold IsABD; infer_instance

/-- Table (13) is an `ABD(4, 3)`. -/
theorem rivest13_isABD : IsABD 4 3 rivest13 := by decide +kernel

/-- The design of exercise 18(c): `*101`, `*111`, `000*`, `001*`, `01*0`, `1*00`, `1*10`, `10*1`. -/
def abd43 : Fin 8 → Query (Fin 4) :=
  ![![bx, b1, b0, b1], ![bx, b1, b1, b1], ![b0, b0, b0, bx], ![b0, b0, b1, bx],
    ![b0, b1, bx, b0], ![b1, bx, b0, b0], ![b1, bx, b1, b0], ![b1, b0, bx, b1]]

/-- The design `abd43` is an `ABD(4, 3)`, and so a partition of the sixteen words. -/
theorem abd43_isABD : IsABD 4 3 abd43 ∧ IsPartition abd43 := by decide +kernel

end Designs

end TAOCP.S6_5
