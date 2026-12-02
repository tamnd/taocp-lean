/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_1

/-!
# Section 5.2.5: Sorting by distribution

Records are the elements of a type `α`, and the key of a record is a natural number `f x`, read in base `M` with the least significant digit first (`digit M k n` is digit `k` of `n`). One pass of Algorithm R (`radixPass`) puts each record, in list order, at the end of the queue of its digit (`enq`, `queues`, with a queue modelled as a list) and then hooks the queues `0, 1, ..., M - 1` into one list (`hook`). The radix sort (`radix`) makes `p` such passes, for digits `0, 1, ..., p - 1`.

The file proves that a pass is the stable distribution by one digit (`queues_apply`, `distribute_eq`), a permutation of its input (`distribute_perm`) and stable (`distribute_filter`). The key lemma is `distribute_pairwise`: a stable distribution by a digit, applied to a list sorted by the lower part of the key, gives a list sorted by the lower part including that digit (`radix_sorted_low`). Hence `p` passes sort every list whose keys are below `M ^ p` (`radix_sorted`), the result is a permutation of the input (`radix_perm`), and records with equal keys keep their order (`radix_filter`). The cost is `p` passes of `N` records each (`passSizes_eq`, `radixCost_eq`: `p * (N + M)` steps, of which `p * N` are enqueues). Table 1 of the book is reproduced by `table1_pass1`, `table1_pass2`, `table1_pass3` and `table1_sorted`.

Exercise support: Algorithm R as the book states it, with the first pass reading the records from the last to the first (`algR`, `algR_filter`), the passes with the queues replaced by stacks and the hooking order reversed on alternate passes (`stackRadix`, `stackRadix_sorted`), the radix sort of two's and ones' complement keys with the last pass hooked from the pile `M / 2` (`radixSigned`, `radixSigned_sorted`, `radixOnes_sorted`), and the inversion counts of the sixteen numbers of Table 1 (`table1_invs`, `table1_invs_12`, `table1_invs_2`).

Left out: the linked representation and the MIX Program R, the mean and variance of the number of empty piles, the most significant digit methods, and the two-level distribution of Tamminen.
-/

namespace TAOCP.S5_2_5

open TAOCP.S5_2_1 (KSorted invs)

variable {α : Type*}

/-! ### Digits and queues -/

/-- Digit `k` of `n` in base `M`, with `k = 0` the least significant digit. -/
def digit (M k n : ℕ) : ℕ := n / M ^ k % M

/-- Append the record `x` to the end of the queue of its digit `d x`. -/
def enq (d : α → ℕ) (q : ℕ → List α) (x : α) : ℕ → List α :=
  Function.update q (d x) (q (d x) ++ [x])

/-- The queues after the records of a list have been put in, one by one, from an empty state. -/
def queues (d : α → ℕ) (l : List α) : ℕ → List α := l.foldl (enq d) (fun _ => [])

/-- Hook the queues `0, 1, ..., M - 1` into one list. -/
def hook (M : ℕ) (q : ℕ → List α) : List α := (List.range M).flatMap q

/-- One distribution pass on the digit function `d`: queue the records, then hook the queues. -/
def distribute (M : ℕ) (d : α → ℕ) (l : List α) : List α := hook M (queues d l)

theorem foldl_enq (d : α → ℕ) (l : List α) :
    ∀ (q : ℕ → List α) (i : ℕ),
      l.foldl (enq d) q i = q i ++ l.filter (fun x => d x = i) := by
  induction l with
  | nil => intro q i; simp
  | cons x l ih =>
    intro q i
    rw [List.foldl_cons, ih]
    by_cases h : d x = i
    · subst h
      simp [enq, List.filter_cons]
    · simp [enq, Function.update_apply, List.filter_cons, h, Ne.symm h]

/-- The queue of digit `i` holds the records of that digit in their order of arrival. -/
theorem queues_apply (d : α → ℕ) (l : List α) (i : ℕ) :
    queues d l i = l.filter (fun x => d x = i) := by
  simp [queues, foldl_enq]

theorem distribute_eq (M : ℕ) (d : α → ℕ) (l : List α) :
    distribute M d l = (List.range M).flatMap (fun i => l.filter (fun x => d x = i)) := by
  have : queues d l = fun i => l.filter (fun x => d x = i) := funext (queues_apply d l)
  rw [distribute, hook, this]

/-- A distribution pass is a permutation of its input, when every digit is below `M`. -/
theorem distribute_perm (M : ℕ) (d : α → ℕ) (l : List α) (hd : ∀ x ∈ l, d x < M) :
    (distribute M d l).Perm l := by
  rw [distribute_eq]
  have key : ∀ n, n ≤ M → ((List.range n).flatMap
      (fun i => l.filter (fun x => d x = i))).Perm (l.filter (fun x => d x < n)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append]
      have h1 := ih (by omega)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have h2 := List.filter_append_perm (fun x => decide (d x < n))
        (l.filter (fun x => decide (d x < n + 1)))
      rw [List.filter_filter, List.filter_filter] at h2
      have e1 : l.filter (fun x => decide (d x < n) && decide (d x < n + 1)) =
          l.filter (fun x => decide (d x < n)) :=
        List.filter_congr (fun x _ => by
          by_cases h : d x < n <;> simp [h] <;> omega)
      have e2 : l.filter (fun x => !decide (d x < n) && decide (d x < n + 1)) =
          l.filter (fun x => decide (d x = n)) :=
        List.filter_congr (fun x _ => by
          by_cases h : d x < n <;> by_cases h' : d x = n <;> simp [h, h'] <;> omega)
      rw [e1, e2] at h2
      exact (h1.append_right _).trans h2
  have := key M le_rfl
  have e : l.filter (fun x => decide (d x < M)) = l :=
    List.filter_eq_self.mpr (fun x hx => by simpa using hd x hx)
  rwa [e] at this

/-- The key lemma in its general form. A stable distribution on `d`, applied to a list sorted on
`g`, gives a list sorted on the pair `(d, g)` in the lexicographic order. -/
theorem distribute_pairwise (M : ℕ) (d g : α → ℕ) (l : List α)
    (h : l.Pairwise fun a b => g a ≤ g b) :
    (distribute M d l).Pairwise fun a b => d a < d b ∨ d a = d b ∧ g a ≤ g b := by
  rw [distribute_eq, List.pairwise_flatMap]
  constructor
  · intro i _
    refine (h.filter (fun x => decide (d x = i))).imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact Or.inr ⟨ha.2.trans hb.2.symm, hab⟩
  · refine (List.pairwise_lt_range (n := M)).imp ?_
    intro i j hij x hx y hy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    exact Or.inl (by omega)

/-- If every record with property `q` has digit `i₀`, a distribution pass leaves the sublist of
records with `q` unchanged. -/
theorem distribute_filter (M : ℕ) (d : α → ℕ) (l : List α) (q : α → Bool) (i₀ : ℕ)
    (hi : i₀ < M) (hq : ∀ x, q x = true → d x = i₀) :
    (distribute M d l).filter q = l.filter q := by
  rw [distribute_eq, List.filter_flatMap]
  have step : ∀ i, (l.filter (fun x => d x = i)).filter q =
      if i = i₀ then l.filter q else [] := by
    intro i
    by_cases h : i = i₀
    · subst h
      rw [if_pos rfl, List.filter_filter]
      exact List.filter_congr (fun x _ => by
        by_cases hx : q x = true
        · simp [hx, hq x hx]
        · simp at hx; simp [hx])
    · rw [if_neg h]
      refine List.filter_eq_nil_iff.mpr (fun x hx => ?_)
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      intro hc
      exact h (hx.2.symm.trans (hq x hc))
  simp only [step]
  have key : ∀ n, i₀ < n → (List.range n).flatMap
      (fun i => if i = i₀ then l.filter q else []) = l.filter q := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h
      rw [List.range_succ, List.flatMap_append]
      by_cases hn : n = i₀
      · subst hn
        have : (List.range n).flatMap (fun i => if i = n then l.filter q else []) = [] := by
          simp only [List.flatMap_eq_nil_iff, List.mem_range]
          intro i hi'
          rw [if_neg (by omega)]
        simp [this]
      · rw [ih (by omega)]
        simp [hn]
  exact key M hi

/-! ### Radix sort -/

/-- One pass of Algorithm R: the stable distribution on digit `k` of the key `f x`. -/
def radixPass (M k : ℕ) (f : α → ℕ) (l : List α) : List α :=
  distribute M (fun x => digit M k (f x)) l

/-- The radix sort of `p` passes, least significant digit first. -/
def radix (M p : ℕ) (f : α → ℕ) (l : List α) : List α :=
  (List.range p).foldl (fun l k => radixPass M k f l) l

theorem radix_zero (M : ℕ) (f : α → ℕ) (l : List α) : radix M 0 f l = l := by
  simp [radix]

theorem radix_succ (M p : ℕ) (f : α → ℕ) (l : List α) :
    radix M (p + 1) f l = radixPass M p f (radix M p f l) := by
  simp [radix, List.range_succ, List.foldl_append]

theorem digit_lt {M : ℕ} (hM : 0 < M) (k n : ℕ) : digit M k n < M := Nat.mod_lt _ hM

/-- Each pass, and hence the whole sort, rearranges the input. -/
theorem radix_perm {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α) :
    (radix M p f l).Perm l := by
  induction p with
  | zero => rw [radix_zero]
  | succ p ih =>
    rw [radix_succ]
    exact (distribute_perm M _ _ (fun x _ => digit_lt hM _ _)).trans ih

theorem lex_le {c lo1 lo2 d1 d2 : ℕ} (h1 : lo1 < c)
    (h : d1 < d2 ∨ d1 = d2 ∧ lo1 ≤ lo2) : lo1 + c * d1 ≤ lo2 + c * d2 := by
  rcases h with h | ⟨rfl, h⟩
  · have : c * (d1 + 1) ≤ c * d2 := Nat.mul_le_mul_left c h
    nlinarith
  · omega

/-- The key lemma at work: after `p` passes the list is sorted by the lower `p` digits of the key. -/
theorem radix_sorted_low {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α) :
    (radix M p f l).Pairwise fun a b => f a % M ^ p ≤ f b % M ^ p := by
  induction p with
  | zero =>
    rw [radix_zero]
    simp only [pow_zero, Nat.mod_one]
    induction l with
    | nil => simp
    | cons a l ih => exact List.pairwise_cons.mpr ⟨fun _ _ => le_rfl, ih⟩
  | succ p ih =>
    rw [radix_succ]
    have hc : 0 < M ^ p := pow_pos hM p
    refine (distribute_pairwise M (fun x => digit M p (f x)) (fun x => f x % M ^ p) _ ih).imp ?_
    intro a b hab
    simp only [digit] at hab
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
    exact lex_le (Nat.mod_lt _ hc) hab

/-- `p` passes sort every list whose keys are below `M ^ p`. -/
theorem radix_sorted {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α)
    (hk : ∀ x ∈ l, f x < M ^ p) : KSorted f (radix M p f l) := by
  refine (radix_sorted_low hM p f l).imp_of_mem ?_
  intro a b ha hb h
  have ha' := (radix_perm hM p f l).subset ha
  have hb' := (radix_perm hM p f l).subset hb
  rwa [Nat.mod_eq_of_lt (hk a ha'), Nat.mod_eq_of_lt (hk b hb')] at h

/-- Each pass is stable, so records with equal keys keep their input order. -/
theorem radix_filter {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α) (v : ℕ) :
    (radix M p f l).filter (fun x => f x = v) = l.filter (fun x => f x = v) := by
  induction p with
  | zero => rw [radix_zero]
  | succ p ih =>
    rw [radix_succ, radixPass,
      distribute_filter M _ _ (fun x => decide (f x = v)) (digit M p v) (digit_lt hM _ _)
        (fun x hx => by simp only [decide_eq_true_eq] at hx; simp [digit, hx]),
      ih]

/-! ### Cost -/

/-- The cost of one pass on `N` records: one enqueue for each record and one visit of each of
the `M` queues when they are hooked together. -/
def passCost (M : ℕ) (l : List α) : ℕ := l.length + M

/-- The number of records that each of the `p` passes of the radix sort handles. -/
def passSizes (M p : ℕ) (f : α → ℕ) (l : List α) : List ℕ :=
  (List.range p).map fun k => (radix M k f l).length

/-- The total cost of the first `p` passes, pass by pass. -/
def radixCost (M : ℕ) (f : α → ℕ) (l : List α) : ℕ → ℕ
  | 0 => 0
  | p + 1 => radixCost M f l p + passCost M (radix M p f l)

/-- Every pass handles all `N` records. -/
theorem passSizes_eq {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α) :
    passSizes M p f l = List.replicate p l.length := by
  apply List.ext_getElem
  · simp [passSizes]
  · intro i h1 h2
    simp only [passSizes, List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact (radix_perm hM i f l).length_eq

/-- The number of enqueues of the radix sort is exactly `p * N`. -/
theorem passSizes_sum {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α) :
    (passSizes M p f l).sum = p * l.length := by
  rw [passSizes_eq hM, List.sum_replicate, smul_eq_mul]

/-- The total cost is `p * (N + M)`: `p` passes, each of `N` enqueues and `M` queue visits. -/
theorem radixCost_eq {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α) :
    radixCost M f l p = p * (l.length + M) := by
  induction p with
  | zero => simp [radixCost]
  | succ p ih =>
    rw [radixCost, ih, passCost, (radix_perm hM p f l).length_eq]
    ring

/-! ### Table 1 of the book -/

/-- The sixteen numbers of Table 1. -/
def table1 : List ℕ :=
  [503, 87, 512, 61, 908, 170, 897, 275, 653, 426, 154, 509, 612, 677, 765, 703]

theorem table1_pass1 : radix 10 1 id table1 =
    [170, 61, 512, 612, 503, 653, 703, 154, 275, 765, 426, 87, 897, 677, 908, 509] := by decide

theorem table1_pass2 : radix 10 2 id table1 =
    [503, 703, 908, 509, 512, 612, 426, 653, 154, 61, 765, 170, 275, 677, 87, 897] := by decide

theorem table1_pass3 : radix 10 3 id table1 =
    [61, 87, 154, 170, 275, 426, 503, 509, 512, 612, 653, 677, 703, 765, 897, 908] := by decide

/-- The final list of Table 1 is sorted, by the general theorem. -/
theorem table1_sorted : KSorted (id : ℕ → ℕ) (radix 10 3 id table1) :=
  radix_sorted (by norm_num) 3 id table1 (by decide)

/-! ### Algorithm R as the book states it -/

/-- Algorithm R: the first pass reads the records from the last to the first, so it is the radix
sort applied to the reversed list. -/
def algR (M p : ℕ) (f : α → ℕ) (l : List α) : List α := radix M p f l.reverse

/-- Algorithm R is a sorting method. -/
theorem algR_sorted {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α)
    (hk : ∀ x ∈ l, f x < M ^ p) : KSorted f (algR M p f l) :=
  radix_sorted hM p f l.reverse (fun x hx => hk x (List.mem_reverse.mp hx))

/-- Algorithm R is a permutation of its input. -/
theorem algR_perm {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α) :
    (algR M p f l).Perm l :=
  (radix_perm hM p f l.reverse).trans (List.reverse_perm l)

/-- Records with equal keys leave Algorithm R in the reverse of their input order. -/
theorem algR_filter {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α) (v : ℕ) :
    (algR M p f l).filter (fun x => f x = v) = (l.filter (fun x => f x = v)).reverse := by
  rw [algR, radix_filter hM, List.filter_reverse]

/-! ### Passes on stacks -/

/-- Push the record `x` on the stack of its digit. -/
def push (d : α → ℕ) (q : ℕ → List α) (x : α) : ℕ → List α :=
  Function.update q (d x) (x :: q (d x))

/-- The stacks after the records of a list have been pushed, in order. -/
def stackPiles (d : α → ℕ) (l : List α) : ℕ → List α := l.foldl (push d) (fun _ => [])

theorem foldl_push (d : α → ℕ) (l : List α) :
    ∀ (q : ℕ → List α) (i : ℕ),
      l.foldl (push d) q i = (l.filter (fun x => d x = i)).reverse ++ q i := by
  induction l with
  | nil => intro q i; simp
  | cons x l ih =>
    intro q i
    rw [List.foldl_cons, ih]
    by_cases h : d x = i
    · subst h
      simp [push, List.filter_cons]
    · simp [push, Function.update_apply, List.filter_cons, h, Ne.symm h]

/-- Each stack, read from the top, holds the records of its digit in the reverse of their order
of arrival. -/
theorem stackPiles_apply (d : α → ℕ) (l : List α) (i : ℕ) :
    stackPiles d l i = (l.filter (fun x => d x = i)).reverse := by
  simp [stackPiles, foldl_push]

/-- Hook the stacks with the piles `0, 1, ..., M - 1` in this order, reading each from the top. -/
def stackUp (M : ℕ) (d : α → ℕ) (l : List α) : List α := (List.range M).flatMap (stackPiles d l)

/-- Hook the stacks with the piles `M - 1, ..., 1, 0` in this order, reading each from the top. -/
def stackDown (M : ℕ) (d : α → ℕ) (l : List α) : List α :=
  (List.range M).reverse.flatMap (stackPiles d l)

theorem stackUp_eq (M : ℕ) (d : α → ℕ) (l : List α) :
    stackUp M d l = distribute M d l.reverse := by
  have : stackPiles d l = fun i => (l.filter (fun x => d x = i)).reverse :=
    funext (stackPiles_apply d l)
  rw [stackUp, this, distribute_eq]
  simp [List.filter_reverse]

theorem stackDown_eq (M : ℕ) (d : α → ℕ) (l : List α) :
    stackDown M d l = (distribute M d l).reverse := by
  have : stackPiles d l = fun i => (l.filter (fun x => d x = i)).reverse :=
    funext (stackPiles_apply d l)
  rw [stackDown, this, distribute_eq, List.reverse_flatMap]
  simp [Function.comp_def]

/-- The radix sort on stacks. The last pass hooks the piles in increasing order when `up` is true,
and the order alternates from pass to pass. -/
def stackRadix (M : ℕ) (f : α → ℕ) (l : List α) : ℕ → Bool → List α
  | 0, _ => l
  | p + 1, up =>
    if up then stackUp M (fun x => digit M p (f x)) (stackRadix M f l p false)
    else stackDown M (fun x => digit M p (f x)) (stackRadix M f l p true)

theorem stackRadix_perm {M : ℕ} (hM : 0 < M) (f : α → ℕ) (l : List α) :
    ∀ (p : ℕ) (up : Bool), (stackRadix M f l p up).Perm l
  | 0, _ => List.Perm.refl _
  | p + 1, true => by
    simp only [stackRadix, if_true, stackUp_eq]
    exact ((distribute_perm M _ _ (fun x _ => digit_lt hM _ _)).trans
      (List.reverse_perm _)).trans (stackRadix_perm hM f l p false)
  | p + 1, false => by
    simp only [stackRadix, Bool.false_eq_true, if_false, stackDown_eq]
    exact ((List.reverse_perm _).trans
      (distribute_perm M _ _ (fun x _ => digit_lt hM _ _))).trans (stackRadix_perm hM f l p true)

/-- With stacks, the passes sort the lower digits upwards when the last pass hooks upwards, and
downwards when it hooks downwards. -/
theorem stackRadix_low {M : ℕ} (hM : 0 < M) (f : α → ℕ) (l : List α) (p : ℕ) :
    (stackRadix M f l p true).Pairwise (fun a b => f a % M ^ p ≤ f b % M ^ p) ∧
    (stackRadix M f l p false).Pairwise (fun a b => f b % M ^ p ≤ f a % M ^ p) := by
  induction p with
  | zero =>
    simp only [stackRadix, pow_zero, Nat.mod_one]
    constructor <;>
    · induction l with
      | nil => simp
      | cons a l ih => exact List.pairwise_cons.mpr ⟨fun _ _ => le_rfl, ih⟩
  | succ p ih =>
    have hc : 0 < M ^ p := pow_pos hM p
    constructor
    · simp only [stackRadix, if_true, stackUp_eq]
      have h := List.pairwise_reverse.mpr ih.2
      refine (distribute_pairwise M (fun x => digit M p (f x)) (fun x => f x % M ^ p) _ h).imp ?_
      intro a b hab
      simp only [digit] at hab
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
      exact lex_le (Nat.mod_lt _ hc) hab
    · simp only [stackRadix, Bool.false_eq_true, if_false, stackDown_eq]
      rw [List.pairwise_reverse]
      refine (distribute_pairwise M (fun x => digit M p (f x)) (fun x => f x % M ^ p) _ ih.1).imp ?_
      intro a b hab
      simp only [digit] at hab
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
      exact lex_le (Nat.mod_lt _ hc) hab

/-- The radix sort on stacks, with the piles hooked in increasing order on the last pass and in the
opposite order on the pass before, and so on, sorts every list whose keys are below `M ^ p`. -/
theorem stackRadix_sorted {M : ℕ} (hM : 0 < M) (p : ℕ) (f : α → ℕ) (l : List α)
    (hk : ∀ x ∈ l, f x < M ^ p) : KSorted f (stackRadix M f l p true) := by
  refine (stackRadix_low hM f l p).1.imp_of_mem ?_
  intro a b ha hb h
  have ha' := (stackRadix_perm hM f l p true).subset ha
  have hb' := (stackRadix_perm hM f l p true).subset hb
  rwa [Nat.mod_eq_of_lt (hk a ha'), Nat.mod_eq_of_lt (hk b hb')] at h

/-! ### Complement notations -/

/-- The radix sort of `q + 1` passes whose last pass hooks the piles `M / 2, ..., M - 1`, then
`0, ..., M / 2 - 1`. This is the distribution on the digit `(a + M / 2) mod M`. -/
def radixSigned (M q : ℕ) (f : α → ℕ) (l : List α) : List α :=
  distribute M (fun x => (digit M q (f x) + M / 2) % M) (radix M q f l)

/-- The value of a `p`-digit pattern `n` in two's complement notation with radix `M`: patterns of
at least half of `M ^ p` are negative. -/
def twosVal (M p n : ℕ) : ℤ := if M ^ p ≤ 2 * n then (n : ℤ) - (M : ℤ) ^ p else n

/-- The value of a `p`-digit pattern `n` in ones' complement notation with radix `M`. -/
def onesVal (M p n : ℕ) : ℤ := if M ^ p ≤ 2 * n then (n : ℤ) - (M : ℤ) ^ p + 1 else n

/-- The rotated pattern: the digit of the pattern is shifted by `M / 2`, so that the negative
patterns come first. -/
theorem rot_eq {c m n : ℕ} (hc : 0 < c) (hm : 0 < m) (hn : n < c * (2 * m)) :
    ((n % c + c * ((n / c % (2 * m) + m) % (2 * m)) : ℕ) : ℤ) =
      if c * (2 * m) ≤ 2 * n then (n : ℤ) - (c * m : ℕ) else (n : ℤ) + (c * m : ℕ) := by
  have h1 : c * (n / c) + n % c = n := Nat.div_add_mod n c
  have h2 : n % c < c := Nat.mod_lt _ hc
  have h3 : n / c < 2 * m := by
    rw [Nat.div_lt_iff_lt_mul hc]; linarith
  generalize n / c = t at *
  generalize n % c = lo at *
  subst h1
  rw [Nat.mod_eq_of_lt h3]
  by_cases htm : t < m
  · rw [Nat.mod_eq_of_lt (by omega)]
    have hB : ¬ c * (2 * m) ≤ 2 * (c * t + lo) := by
      apply Nat.not_le_of_gt
      nlinarith [Nat.mul_le_mul_left c htm]
    rw [if_neg hB]
    push_cast
    ring
  · have hmt : m ≤ t := by omega
    have e4 : t + m = (t - m) + 2 * m := by omega
    rw [e4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hB : c * (2 * m) ≤ 2 * (c * t + lo) := by
      nlinarith [Nat.mul_le_mul_left c hmt]
    rw [if_pos hB]
    push_cast [Nat.cast_sub hmt]
    ring

/-- Two's complement keys of `q + 1` digits are sorted by the radix sort whose last pass is hooked
from the pile `M / 2`. Here `M` is even, so `M / 2` is exact. -/
theorem radixSigned_low {M : ℕ} (hM : 0 < M) (he : M % 2 = 0) (q : ℕ) (f : α → ℕ) (l : List α)
    (hk : ∀ x ∈ l, f x < M ^ (q + 1)) :
    (radixSigned M q f l).Pairwise fun a b =>
      f a % M ^ q + M ^ q * ((digit M q (f a) + M / 2) % M) ≤
        f b % M ^ q + M ^ q * ((digit M q (f b) + M / 2) % M) := by
  have hc : 0 < M ^ q := pow_pos hM q
  refine (distribute_pairwise M (fun x => (digit M q (f x) + M / 2) % M)
    (fun x => f x % M ^ q) _ (radix_sorted_low hM q f l)).imp ?_
  intro a b hab
  exact lex_le (Nat.mod_lt _ hc) hab

theorem radixSigned_val {M : ℕ} (hM : 0 < M) (he : M % 2 = 0) (q n : ℕ) (hn : n < M ^ (q + 1)) :
    ((n % M ^ q + M ^ q * ((digit M q n + M / 2) % M) : ℕ) : ℤ) =
      twosVal M (q + 1) n + ((M ^ q * (M / 2) : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = 2 * m := ⟨M / 2, by omega⟩
  have hm : 0 < m := by omega
  have hc : 0 < (2 * m) ^ q := pow_pos hM q
  have hd : 2 * m / 2 = m := by omega
  have hpow : (2 * m) ^ (q + 1) = (2 * m) ^ q * (2 * m) := pow_succ _ _
  rw [hpow] at hn
  rw [hd]
  have := rot_eq hc hm hn
  simp only [digit]
  rw [this, twosVal, hpow]
  by_cases h : (2 * m) ^ q * (2 * m) ≤ 2 * n
  · rw [if_pos h, if_pos h]
    try push_cast
    try ring
  · rw [if_neg h, if_neg h]
    try push_cast
    try ring

/-- The sort of two's complement keys: the result is sorted by value. -/
theorem radixSigned_sorted {M : ℕ} (hM : 0 < M) (he : M % 2 = 0) (q : ℕ) (f : α → ℕ)
    (l : List α) (hk : ∀ x ∈ l, f x < M ^ (q + 1)) :
    (radixSigned M q f l).Pairwise fun a b =>
      twosVal M (q + 1) (f a) ≤ twosVal M (q + 1) (f b) := by
  have hperm : (radixSigned M q f l).Perm l :=
    (distribute_perm M _ _ (fun x _ => Nat.mod_lt _ hM)).trans (radix_perm hM q f l)
  refine (radixSigned_low hM he q f l hk).imp_of_mem ?_
  intro a b ha hb h
  have ha' := hperm.subset ha
  have hb' := hperm.subset hb
  have ea := radixSigned_val hM he q (f a) (hk a ha')
  have eb := radixSigned_val hM he q (f b) (hk b hb')
  have h' : (((f a % M ^ q + M ^ q * ((digit M q (f a) + M / 2) % M) : ℕ)) : ℤ) ≤
      (((f b % M ^ q + M ^ q * ((digit M q (f b) + M / 2) % M) : ℕ)) : ℤ) := by
    exact_mod_cast h
  rw [ea, eb] at h'
  linarith

theorem onesVal_mono {M : ℕ} (q a b : ℕ) (ha : a < M ^ (q + 1)) (hb : b < M ^ (q + 1))
    (h : twosVal M (q + 1) a ≤ twosVal M (q + 1) b) :
    onesVal M (q + 1) a ≤ onesVal M (q + 1) b := by
  have hc : ((M ^ (q + 1) : ℕ) : ℤ) = (M : ℤ) ^ (q + 1) := Nat.cast_pow _ _
  unfold twosVal at h
  unfold onesVal
  split_ifs at * <;> omega

/-- The same sort orders ones' complement keys by value. The two zeros, `-0` and `+0`, have equal
value and `-0` comes first. -/
theorem radixOnes_sorted {M : ℕ} (hM : 0 < M) (he : M % 2 = 0) (q : ℕ) (f : α → ℕ)
    (l : List α) (hk : ∀ x ∈ l, f x < M ^ (q + 1)) :
    (radixSigned M q f l).Pairwise fun a b =>
      onesVal M (q + 1) (f a) ≤ onesVal M (q + 1) (f b) := by
  have hperm : (radixSigned M q f l).Perm l :=
    (distribute_perm M _ _ (fun x _ => Nat.mod_lt _ hM)).trans (radix_perm hM q f l)
  refine (radixSigned_sorted hM he q f l hk).imp_of_mem ?_
  intro a b ha hb h
  exact onesVal_mono q _ _ (hk a (hperm.subset ha)) (hk b (hperm.subset hb)) h

/-! ### Inversions of Table 1 -/

theorem table1_invs : invs (fun x : ℕ => x) table1 = 41 := by decide

/-- The passes on the digits `k` in the list `ks`, in this order. -/
def radixPasses (M : ℕ) (ks : List ℕ) (f : α → ℕ) (l : List α) : List α :=
  ks.foldl (fun l k => radixPass M k f l) l

/-- Without pass 1 (the units digit), the file is in order. -/
theorem table1_invs_12 : invs (fun x : ℕ => x) (radixPasses 10 [1, 2] id table1) = 0 := by decide

/-- Without passes 1 and 2, five inversions remain. -/
theorem table1_invs_2 : invs (fun x : ℕ => x) (radixPasses 10 [2] id table1) = 5 := by decide

end TAOCP.S5_2_5
