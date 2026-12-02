/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.3.4: Networks for sorting

A comparator is a pair of lines `(i, j)`. It acts on a vector `x : ℕ → α` over a linear order: line `i` receives the smaller of `x i` and `x j`, and line `j` receives the larger one (`Comp.apply`). A network is a list of comparators, run from left to right (`eval`). A comparator `(i, j)` with `i < j` is standard, and the book also allows nonstandard ones with `i > j`, so the evaluation does not assume `i < j`. A network sorts `n` lines when lines `0, ..., n - 1` of the output are in nondecreasing order for every input (`Sorts`).

The file proves the zero-one principle (`zero_one_principle`): a network on `n` lines sorts every input if and only if it sorts the `2 ^ n` zero-one inputs (`Sorts01`, which is decidable). The proof goes through the fact that a comparator commutes with every monotone map (`eval_map`). A version for a class of inputs that is closed under monotone maps is `zero_one_class`. Batcher's odd-even merge network `oem t` merges two sorted blocks of `2 ^ t` lines (`oem_merges`), and the sorting network `sortNet t` built from it sorts `2 ^ t` lines (`sortNet_sorts`). The sizes are `t * 2 ^ t + 1` for the merge (`oem_length`) and `4 * c + 4 + t * 2 ^ t = (t ^ 2 + 4) * 2 ^ t` for the sorter of `c` comparators (`sortNet_length`), which is the book's `c(2 ^ t) = (t ^ 2 - t + 4) 2 ^ (t - 2) - 1`.

Small cases are decided by checking all zero-one inputs: five comparators sort four lines (`net4_sorts`) and nine sort five lines (`net5_sorts`). Every network that sorts `n` lines has at least `⌈lg n!⌉` comparators (`factorial_le_two_pow_length`, `clog_factorial_le_length`), by counting the paths of the comparators through the network, so `Ŝ(n)` (`Shat`) equals `0, 1, 3, 5` for `n = 1, 2, 3, 4`.

Left out: the delay of a network, the odd-even merge for lists of unequal lengths and its count `C(m, n)`, Algorithm 5.2.2M (merge exchange), the networks for `n > 5` found by search, merging networks and selection networks, and the lower bounds of the second half of the section. The link to the comparison trees of Section 5.3.1 is not used: the counting argument for networks is short and self-contained.
-/

open Finset

namespace TAOCP.S5_3_4

/-- A comparator is a pair of lines `(i, j)`. The smaller value goes to line `i`. -/
abbrev Comp := ℕ × ℕ

/-- A comparator network is a list of comparators, applied from left to right. -/
abbrev Network := List Comp

section Eval

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The action of one comparator `(i, j)` on a vector indexed by the lines. -/
def Comp.apply (c : Comp) (x : ℕ → α) : ℕ → α := fun k =>
  if k = c.1 then min (x c.1) (x c.2) else if k = c.2 then max (x c.1) (x c.2) else x k

/-- The output of a network on an input vector. -/
def eval (net : Network) (x : ℕ → α) : ℕ → α := net.foldl (fun y c => Comp.apply c y) x

@[simp] theorem eval_nil (x : ℕ → α) : eval [] x = x := rfl

@[simp] theorem eval_cons (c : Comp) (net : Network) (x : ℕ → α) :
    eval (c :: net) x = eval net (Comp.apply c x) := rfl

theorem eval_append (n₁ n₂ : Network) (x : ℕ → α) :
    eval (n₁ ++ n₂) x = eval n₂ (eval n₁ x) := by
  simp [eval, List.foldl_append]

/-- The values `y (lo + 0), ..., y (lo + n - 1)` are in nondecreasing order. -/
def SortedIn (lo n : ℕ) (y : ℕ → α) : Prop := ∀ i j, i ≤ j → j < n → y (lo + i) ≤ y (lo + j)

/-- A network sorts `n` lines if lines `0, ..., n - 1` of its output are in nondecreasing order for
every input of natural numbers. -/
def Sorts (n : ℕ) (net : Network) : Prop := ∀ x : ℕ → ℕ, SortedIn 0 n (eval net x)

/-- All comparators of the network lie on the lines `0, ..., n - 1`. -/
def Within (n : ℕ) (net : Network) : Prop := ∀ c ∈ net, c.1 < n ∧ c.2 < n

/-- All comparators are standard: the smaller value goes to the lower line. -/
def IsStandard (net : Network) : Prop := ∀ c ∈ net, c.1 < c.2

theorem Comp.apply_of_le (c : Comp) {x : ℕ → α} (h : x c.1 ≤ x c.2) : Comp.apply c x = x := by
  funext k
  unfold Comp.apply
  split_ifs with h1 h2
  · rw [min_eq_left h, h1]
  · rw [max_eq_right h, h2]
  · rfl

theorem Comp.apply_of_gt (c : Comp) {x : ℕ → α} (h : x c.2 < x c.1) :
    Comp.apply c x = x ∘ Equiv.swap c.1 c.2 := by
  funext k
  unfold Comp.apply
  simp only [Function.comp]
  split_ifs with h1 h2
  · rw [min_eq_right h.le, h1, Equiv.swap_apply_left]
  · rw [max_eq_left h.le, h2, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem Comp.apply_eq (c : Comp) (x : ℕ → α) :
    Comp.apply c x = x ∨ Comp.apply c x = x ∘ Equiv.swap c.1 c.2 := by
  by_cases h : x c.1 ≤ x c.2
  · exact Or.inl (Comp.apply_of_le c h)
  · exact Or.inr (Comp.apply_of_gt c (lt_of_not_ge h))

/-- A comparator commutes with a monotone map applied to all values. -/
theorem Comp.apply_map {f : α → β} (hf : Monotone f) (c : Comp) (x : ℕ → α) :
    Comp.apply c (f ∘ x) = f ∘ Comp.apply c x := by
  funext k
  simp only [Comp.apply, Function.comp]
  split_ifs <;> simp [hf.map_min, hf.map_max]

/-- Part (a) of the zero-one principle: a network commutes with a monotone map applied to all
values. -/
theorem eval_map {f : α → β} (hf : Monotone f) (net : Network) (x : ℕ → α) :
    eval net (f ∘ x) = f ∘ eval net x := by
  induction net generalizing x with
  | nil => rfl
  | cons c net ih => simp only [eval_cons, Comp.apply_map hf, ih]

theorem Comp.apply_le {B : ℕ} (c : Comp) {x : ℕ → ℕ} (h : ∀ k, x k ≤ B) :
    ∀ k, Comp.apply c x k ≤ B := by
  intro k
  unfold Comp.apply
  split_ifs
  · exact (min_le_left _ _).trans (h _)
  · exact max_le (h _) (h _)
  · exact h _

theorem eval_le {B : ℕ} (net : Network) {x : ℕ → ℕ} (h : ∀ k, x k ≤ B) :
    ∀ k, eval net x k ≤ B := by
  induction net generalizing x with
  | nil => exact h
  | cons c net ih => exact ih (Comp.apply_le c h)

theorem eval_of_ge {n : ℕ} {net : Network} (hw : Within n net) (x : ℕ → α) {k : ℕ} (hk : n ≤ k) :
    eval net x k = x k := by
  induction net generalizing x with
  | nil => rfl
  | cons c net ih =>
    have hc := hw c (by simp)
    rw [eval_cons, ih (fun d hd => hw d (by simp [hd]))]
    unfold Comp.apply
    rw [if_neg (by omega), if_neg (by omega)]

theorem eval_congr {n : ℕ} {net : Network} (hw : Within n net) {x y : ℕ → α}
    (h : ∀ k < n, x k = y k) : ∀ k < n, eval net x k = eval net y k := by
  induction net generalizing x y with
  | nil => exact h
  | cons c net ih =>
    have hc := hw c (by simp)
    refine ih (fun d hd => hw d (by simp [hd])) ?_
    intro k hk
    simp only [Comp.apply, h c.1 hc.1, h c.2 hc.2, h k hk]

theorem Within.append {n : ℕ} {a b : Network} (ha : Within n a) (hb : Within n b) :
    Within n (a ++ b) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact ha c h
  · exact hb c h

end Eval

/-! ### The zero-one principle -/

section ZeroOne

/-- A zero-one vector of `n` lines, extended by zeros. -/
def ext (n : ℕ) (v : Fin n → Bool) : ℕ → ℕ := fun k => if h : k < n then (v ⟨k, h⟩).toNat else 0

/-- The network puts every zero-one input of `n` lines in order. This is decidable. -/
def Sorts01 (n : ℕ) (net : Network) : Prop :=
  ∀ v : Fin n → Bool, ∀ i j : Fin n, i ≤ j → eval net (ext n v) i ≤ eval net (ext n v) j

instance (n : ℕ) (net : Network) : Decidable (Sorts01 n net) := by
  unfold Sorts01; infer_instance

instance (n : ℕ) (net : Network) : Decidable (Within n net) := by
  unfold Within; infer_instance

instance (net : Network) : Decidable (IsStandard net) := by
  unfold IsStandard; infer_instance

/-- The zero-one principle for a class `P` of inputs that is closed under monotone maps: a network
that puts all zero-one inputs of the class in order does so for all inputs of the class. -/
theorem zero_one_class {n : ℕ} {net : Network} {P : (ℕ → ℕ) → Prop}
    (hP : ∀ (f : ℕ → ℕ) (x : ℕ → ℕ), Monotone f → P x → P (f ∘ x))
    (h01 : ∀ x : ℕ → ℕ, (∀ k, x k ≤ 1) → P x → SortedIn 0 n (eval net x)) :
    ∀ x, P x → SortedIn 0 n (eval net x) := by
  intro x hx i j hij hj
  by_contra hlt
  simp only [Nat.zero_add] at hlt
  have hlt := lt_of_not_ge hlt
  set y := eval net x with hy
  let f : ℕ → ℕ := fun u => if y j < u then 1 else 0
  have hf : Monotone f := by
    intro a b hab
    simp only [f]
    split_ifs <;> omega
  have h1 := h01 (f ∘ x) (fun k => by simp only [Function.comp, f]; split_ifs <;> omega)
    (hP f x hf hx)
  rw [eval_map hf, ← hy] at h1
  have h2 := h1 i j hij hj
  simp only [Function.comp, Nat.zero_add, f] at h2
  rw [if_pos hlt, if_neg (lt_irrefl _)] at h2
  omega

/-- If a network sorts all natural number inputs, it sorts the inputs over every linear order. -/
theorem sorts_all {α : Type*} [LinearOrder α] {n : ℕ} {net : Network} (h : Sorts n net)
    (x : ℕ → α) : SortedIn 0 n (eval net x) := by
  intro i j hij hj
  by_contra hlt
  simp only [Nat.zero_add] at hlt
  have hlt := lt_of_not_ge hlt
  set y := eval net x with hy
  let f : α → ℕ := fun u => if y j < u then 1 else 0
  have hf : Monotone f := by
    intro a b hab
    simp only [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have h1 := h (f ∘ x) i j hij hj
  rw [eval_map hf, ← hy] at h1
  simp only [Function.comp, Nat.zero_add, f] at h1
  rw [if_pos hlt, if_neg (lt_irrefl _)] at h1
  omega

/-- **Theorem Z (the zero-one principle).** A network on the lines `0, ..., n - 1` sorts all inputs
if and only if it sorts the `2 ^ n` zero-one inputs. -/
theorem zero_one_principle {n : ℕ} {net : Network} (hw : Within n net) :
    Sorts n net ↔ Sorts01 n net := by
  constructor
  · intro h v i j hij
    have := h (ext n v) i j hij j.2
    simpa using this
  · intro h x
    refine zero_one_class (P := fun _ => True) (fun _ _ _ _ => trivial) ?_ x trivial
    intro x01 hx01 _ i j hij hj
    have hx01k := hx01
    let v : Fin n → Bool := fun i => decide (x01 i = 1)
    have hx : ∀ k < n, x01 k = ext n v k := by
      intro k hk
      simp only [ext, dif_pos hk, v]
      rcases (by have := hx01k k; omega : x01 k = 0 ∨ x01 k = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    have e := eval_congr hw hx
    rw [Nat.zero_add, Nat.zero_add, e i (by omega), e j hj]
    exact h v ⟨i, by omega⟩ ⟨j, hj⟩ hij

end ZeroOne

/-! ### Relabelling and sums -/

section Relabel

/-- Rename the lines of a network by `g`. -/
def relabel (g : ℕ → ℕ) (net : Network) : Network := net.map fun c => (g c.1, g c.2)

@[simp] theorem relabel_nil (g : ℕ → ℕ) : relabel g [] = [] := rfl

@[simp] theorem relabel_cons (g : ℕ → ℕ) (c : Comp) (net : Network) :
    relabel g (c :: net) = (g c.1, g c.2) :: relabel g net := rfl

@[simp] theorem relabel_append (g : ℕ → ℕ) (a b : Network) :
    relabel g (a ++ b) = relabel g a ++ relabel g b := by
  simp [relabel]

@[simp] theorem length_relabel (g : ℕ → ℕ) (net : Network) : (relabel g net).length = net.length := by
  simp [relabel]

variable {α : Type*} [LinearOrder α]

/-- A network renamed by an injective map acts on the images of the lines as the original network. -/
theorem eval_relabel_apply {g : ℕ → ℕ} (hg : Function.Injective g) (net : Network) (x : ℕ → α)
    (k : ℕ) : eval (relabel g net) x (g k) = eval net (x ∘ g) k := by
  induction net generalizing x with
  | nil => rfl
  | cons c net ih =>
    have e : Comp.apply (g c.1, g c.2) x ∘ g = Comp.apply c (x ∘ g) := by
      funext m
      simp only [Function.comp, Comp.apply, hg.eq_iff]
    rw [relabel_cons, eval_cons, eval_cons, ih, e]

/-- A renamed network leaves the lines outside the image of the renaming alone. -/
theorem eval_relabel_off {g : ℕ → ℕ} (net : Network) (x : ℕ → α) {l : ℕ} (hl : ∀ k, g k ≠ l) :
    eval (relabel g net) x l = x l := by
  induction net generalizing x with
  | nil => rfl
  | cons c net ih =>
    rw [relabel_cons, eval_cons, ih]
    unfold Comp.apply
    rw [if_neg (hl c.1).symm, if_neg (hl c.2).symm]

theorem Within.relabel {g : ℕ → ℕ} {n m : ℕ} {net : Network} (hw : Within n net)
    (hg : ∀ k < n, g k < m) : Within m (relabel g net) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact ⟨hg _ (hw d hd).1, hg _ (hw d hd).2⟩

theorem sum_swap {a b n : ℕ} (ha : a < n) (hb : b < n) (x : ℕ → ℕ) :
    ∑ k ∈ range n, x (Equiv.swap a b k) = ∑ k ∈ range n, x k := by
  apply Equiv.Perm.sum_comp
  intro k hk
  simp only [Set.mem_setOf_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hkn
  have h1 : k ≠ a := fun h => hkn (h ▸ ha)
  have h2 : k ≠ b := fun h => hkn (h ▸ hb)
  exact hk (Equiv.swap_apply_of_ne_of_ne h1 h2)

/-- A network does not change the sum of the values on its lines. -/
theorem sum_eval {n : ℕ} {net : Network} (hw : Within n net) (x : ℕ → ℕ) :
    ∑ k ∈ range n, eval net x k = ∑ k ∈ range n, x k := by
  induction net generalizing x with
  | nil => rfl
  | cons c net ih =>
    have hc := hw c (by simp)
    rw [eval_cons, ih (fun d hd => hw d (by simp [hd]))]
    rcases Comp.apply_eq c x with h | h
    · rw [h]
    · rw [h]
      exact sum_swap hc.1 hc.2 x

end Relabel

/-! ### Zero-one sequences -/

section Threshold

theorem exists_thr {lo : ℕ} {y : ℕ → ℕ} (h01 : ∀ k, y k ≤ 1) :
    ∀ N : ℕ, SortedIn lo N y → ∃ p ≤ N, ∀ k < N, y (lo + k) = if k < p then 0 else 1 := by
  intro N
  induction N with
  | zero => intro _; exact ⟨0, le_rfl, fun k hk => absurd hk (by omega)⟩
  | succ N ih =>
    intro hs
    obtain ⟨p, hp, hy⟩ := ih (fun i j hij hj => hs i j hij (by omega))
    have hN := h01 (lo + N)
    by_cases hpN : p < N
    · have h1 := hs p N hpN.le (by omega)
      rw [hy p hpN, if_neg (lt_irrefl _)] at h1
      refine ⟨p, by omega, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · exact hy k hk
      · rw [hk, if_neg (by omega)]; omega
    · have hpe : p = N := by omega
      rcases (by omega : y (lo + N) = 0 ∨ y (lo + N) = 1) with h0 | h1
      · refine ⟨N + 1, le_rfl, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · rw [hy k hk, if_pos (by omega), if_pos (by omega)]
        · rw [hk, h0, if_pos (by omega)]
      · refine ⟨p, by omega, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact hy k hk
        · rw [hk, h1, if_neg (by omega)]

theorem sum_thr (N p : ℕ) : ∑ k ∈ range N, (if k < p then 0 else 1) = N - p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    split_ifs <;> omega

end Threshold

/-! ### Batcher's odd-even merge and the sorting network built from it -/

section Batcher

theorem Comp.apply_of_eq_fst (c : Comp) (x : ℕ → ℕ) {k : ℕ} (h : k = c.1) :
    Comp.apply c x k = min (x c.1) (x c.2) := by
  simp [Comp.apply, h]

theorem Comp.apply_of_eq_snd (c : Comp) (x : ℕ → ℕ) {k : ℕ} (h1 : k ≠ c.1) (h2 : k = c.2) :
    Comp.apply c x k = max (x c.1) (x c.2) := by
  unfold Comp.apply
  rw [if_neg h1, if_pos h2]

theorem Comp.apply_of_ne (c : Comp) (x : ℕ → ℕ) {k : ℕ} (h1 : k ≠ c.1) (h2 : k ≠ c.2) :
    Comp.apply c x k = x k := by
  simp [Comp.apply, h1, h2]

/-- The comparators `(2 i + 1, 2 i + 2)` for `i < M`. -/
def oddPairs (M : ℕ) : Network := (List.range M).map fun i => (2 * i + 1, 2 * i + 2)

theorem oddPairs_succ (M : ℕ) : oddPairs (M + 1) = oddPairs M ++ [(2 * M + 1, 2 * M + 2)] := by
  simp [oddPairs, List.range_succ]

@[simp] theorem length_oddPairs (M : ℕ) : (oddPairs M).length = M := by simp [oddPairs]

theorem oddPairs_within {M n : ℕ} (h : 2 * M < n) : Within n (oddPairs M) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
  have := List.mem_range.1 hi
  exact ⟨by show 2 * i + 1 < n; omega, by show 2 * i + 2 < n; omega⟩

theorem eval_oddPairs_off (M : ℕ) (y : ℕ → ℕ) {k : ℕ} (hk : k = 0 ∨ 2 * M < k) :
    eval (oddPairs M) y k = y k := by
  induction M with
  | zero => simp [oddPairs]
  | succ M ih =>
    rw [oddPairs_succ, eval_append]
    simp only [eval_cons, eval_nil]
    rw [Comp.apply_of_ne (2 * M + 1, 2 * M + 2) _ (k := k) (by show k ≠ 2 * M + 1; omega)
      (by show k ≠ 2 * M + 2; omega)]
    exact ih (by omega)

theorem eval_oddPairs_lo (M : ℕ) (y : ℕ → ℕ) {i : ℕ} (hi : i < M) :
    eval (oddPairs M) y (2 * i + 1) = min (y (2 * i + 1)) (y (2 * i + 2)) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [oddPairs_succ, eval_append]
    simp only [eval_cons, eval_nil]
    by_cases h : i = M
    · rw [Comp.apply_of_eq_fst (2 * M + 1, 2 * M + 2) _ (k := 2 * i + 1)
        (by show 2 * i + 1 = 2 * M + 1; omega)]
      show min (eval (oddPairs M) y (2 * M + 1)) (eval (oddPairs M) y (2 * M + 2)) = _
      rw [eval_oddPairs_off M y (Or.inr (by omega)), eval_oddPairs_off M y (Or.inr (by omega)), h]
    · rw [Comp.apply_of_ne (2 * M + 1, 2 * M + 2) _ (k := 2 * i + 1)
        (by show 2 * i + 1 ≠ 2 * M + 1; omega) (by show 2 * i + 1 ≠ 2 * M + 2; omega)]
      exact ih (by omega)

theorem eval_oddPairs_hi (M : ℕ) (y : ℕ → ℕ) {i : ℕ} (hi : i < M) :
    eval (oddPairs M) y (2 * i + 2) = max (y (2 * i + 1)) (y (2 * i + 2)) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [oddPairs_succ, eval_append]
    simp only [eval_cons, eval_nil]
    by_cases h : i = M
    · rw [Comp.apply_of_eq_snd (2 * M + 1, 2 * M + 2) _ (k := 2 * i + 2)
        (by show 2 * i + 2 ≠ 2 * M + 1; omega) (by show 2 * i + 2 = 2 * M + 2; omega)]
      show max (eval (oddPairs M) y (2 * M + 1)) (eval (oddPairs M) y (2 * M + 2)) = _
      rw [eval_oddPairs_off M y (Or.inr (by omega)), eval_oddPairs_off M y (Or.inr (by omega)), h]
    · rw [Comp.apply_of_ne (2 * M + 1, 2 * M + 2) _ (k := 2 * i + 2)
        (by show 2 * i + 2 ≠ 2 * M + 1; omega) (by show 2 * i + 2 ≠ 2 * M + 2; omega)]
      exact ih (by omega)

/-- Batcher's odd-even merge network on `2 ^ (t + 1)` lines. The two sorted blocks of `2 ^ t` lines
sit on the lines `0, ..., 2 ^ t - 1` and `2 ^ t, ..., 2 ^ (t + 1) - 1`. The even lines and the odd
lines are merged separately, and then the comparators `(2 i + 1, 2 i + 2)` finish the work. -/
def oem : ℕ → Network
  | 0 => [(0, 1)]
  | t + 1 => relabel (fun k => 2 * k) (oem t) ++ relabel (fun k => 2 * k + 1) (oem t) ++
      oddPairs (2 ^ (t + 1) - 1)

theorem oem_within : ∀ t : ℕ, Within (2 ^ (t + 1)) (oem t)
  | 0 => by decide
  | t + 1 => by
    have ih := oem_within t
    have hpos := Nat.two_pow_pos (t + 1)
    have hH : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by ring
    refine Within.append (Within.append (ih.relabel ?_) (ih.relabel ?_)) (oddPairs_within ?_)
    · intro k hk; omega
    · intro k hk; omega
    · omega

/-- The odd-even merge of two blocks of `2 ^ t` lines has `t * 2 ^ t + 1` comparators. -/
theorem oem_length : ∀ t : ℕ, (oem t).length = t * 2 ^ t + 1
  | 0 => rfl
  | t + 1 => by
    have ih := oem_length t
    have hpos := Nat.two_pow_pos (t + 1)
    simp only [oem, List.length_append, length_relabel, length_oddPairs, ih]
    -- `2 ^ (t + 1) - 1` is a natural subtraction of a positive power of two minus one, no truncation
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have : (t + 1) * 2 ^ (t + 1) + 1 = 2 * (t * 2 ^ t + 1) + (2 ^ (t + 1) - 1) := by
      rw [h2]; rw [h2] at hpos; zify [Nat.one_le_iff_ne_zero.2 (by omega : 2 * 2 ^ t ≠ 0)]; ring
    omega

theorem oem_merges : ∀ (t : ℕ) (x : ℕ → ℕ), SortedIn 0 (2 ^ t) x → SortedIn (2 ^ t) (2 ^ t) x →
    SortedIn 0 (2 ^ (t + 1)) (eval (oem t) x)
  | 0, x, _, _ => by
    intro i j hij hj
    have hj2 : j < 2 := by simpa using hj
    interval_cases j <;> interval_cases i <;>
      simp [oem, eval, Comp.apply, min_le_max]
  | t + 1, x, h1, h2 => by
    have hpos := Nat.two_pow_pos t
    have hH : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have hH2 : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by ring
    refine zero_one_class (P := fun x => SortedIn 0 (2 ^ (t + 1)) x ∧
      SortedIn (2 ^ (t + 1)) (2 ^ (t + 1)) x) ?_ ?_ x ⟨h1, h2⟩
    · intro f x hf hx
      exact ⟨fun i j hij hj => hf (hx.1 i j hij hj), fun i j hij hj => hf (hx.2 i j hij hj)⟩
    · intro x hx01 hP
      obtain ⟨hA, hB⟩ := hP
      obtain ⟨a, ha, hxa⟩ := exists_thr (lo := 0) hx01 _ hA
      obtain ⟨b, hb, hxb⟩ := exists_thr (lo := 2 ^ (t + 1)) hx01 _ hB
      -- the even and the odd subsequences
      have he1 : SortedIn 0 (2 ^ t) (fun k => x (2 * k)) := by
        intro i j hij hj
        have := hA (2 * i) (2 * j) (by omega) (by omega)
        simpa using this
      have he2 : SortedIn (2 ^ t) (2 ^ t) (fun k => x (2 * k)) := by
        intro i j hij hj
        have := hB (2 * i) (2 * j) (by omega) (by omega)
        have e1 : 2 * (2 ^ t + i) = 2 ^ (t + 1) + 2 * i := by omega
        have e2 : 2 * (2 ^ t + j) = 2 ^ (t + 1) + 2 * j := by omega
        simp only [e1, e2]
        exact this
      have ho1 : SortedIn 0 (2 ^ t) (fun k => x (2 * k + 1)) := by
        intro i j hij hj
        have := hA (2 * i + 1) (2 * j + 1) (by omega) (by omega)
        simpa using this
      have ho2 : SortedIn (2 ^ t) (2 ^ t) (fun k => x (2 * k + 1)) := by
        intro i j hij hj
        have := hB (2 * i + 1) (2 * j + 1) (by omega) (by omega)
        have e1 : 2 * (2 ^ t + i) + 1 = 2 ^ (t + 1) + (2 * i + 1) := by omega
        have e2 : 2 * (2 ^ t + j) + 1 = 2 ^ (t + 1) + (2 * j + 1) := by omega
        simp only [e1, e2]
        exact this
      have hEA := oem_merges t _ he1 he2
      have hEB := oem_merges t _ ho1 ho2
      -- the outputs of the two sub-merges
      set EA : ℕ → ℕ := eval (oem t) (fun k => x (2 * k)) with hEAdef
      set EB : ℕ → ℕ := eval (oem t) (fun k => x (2 * k + 1)) with hEBdef
      have hEA01 : ∀ k, EA k ≤ 1 := eval_le _ (fun k => hx01 _)
      have hEB01 : ∀ k, EB k ≤ 1 := eval_le _ (fun k => hx01 _)
      obtain ⟨p, hp, hEAp⟩ := exists_thr (lo := 0) hEA01 _ hEA
      obtain ⟨q, hq, hEBq⟩ := exists_thr (lo := 0) hEB01 _ hEB
      simp only [Nat.zero_add] at hxa hEAp hEBq
      -- the number of zeros
      have sA : ∑ k ∈ range (2 ^ (t + 1)), EA k = ∑ k ∈ range (2 ^ (t + 1)), x (2 * k) :=
        sum_eval (oem_within t) _
      have sB : ∑ k ∈ range (2 ^ (t + 1)), EB k = ∑ k ∈ range (2 ^ (t + 1)), x (2 * k + 1) :=
        sum_eval (oem_within t) _
      rw [sum_congr rfl (fun k hk => hEAp k (mem_range.1 hk)), sum_thr] at sA
      rw [sum_congr rfl (fun k hk => hEBq k (mem_range.1 hk)), sum_thr] at sB
      have hsplit : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by omega
      rw [hsplit, sum_range_add] at sA sB
      have c1 : ∑ k ∈ range (2 ^ t), x (2 * k) = 2 ^ t - (a + 1) / 2 := by
        rw [← sum_thr (2 ^ t) ((a + 1) / 2)]
        refine sum_congr rfl fun k hk => ?_
        have hk := mem_range.1 hk
        rw [hxa (2 * k) (by omega)]
        split_ifs <;> omega
      have c2 : ∑ k ∈ range (2 ^ t), x (2 * (2 ^ t + k)) = 2 ^ t - (b + 1) / 2 := by
        rw [← sum_thr (2 ^ t) ((b + 1) / 2)]
        refine sum_congr rfl fun k hk => ?_
        have hk := mem_range.1 hk
        have e : 2 * (2 ^ t + k) = 2 ^ (t + 1) + 2 * k := by omega
        rw [e, hxb (2 * k) (by omega)]
        split_ifs <;> omega
      have c3 : ∑ k ∈ range (2 ^ t), x (2 * k + 1) = 2 ^ t - a / 2 := by
        rw [← sum_thr (2 ^ t) (a / 2)]
        refine sum_congr rfl fun k hk => ?_
        have hk := mem_range.1 hk
        rw [hxa (2 * k + 1) (by omega)]
        split_ifs <;> omega
      have c4 : ∑ k ∈ range (2 ^ t), x (2 * (2 ^ t + k) + 1) = 2 ^ t - b / 2 := by
        rw [← sum_thr (2 ^ t) (b / 2)]
        refine sum_congr rfl fun k hk => ?_
        have hk := mem_range.1 hk
        have e : 2 * (2 ^ t + k) + 1 = 2 ^ (t + 1) + (2 * k + 1) := by omega
        rw [e, hxb (2 * k + 1) (by omega)]
        split_ifs <;> omega
      simp only [c1, c2] at sA
      simp only [c3, c4] at sB
      have hpdef : p = (a + 1) / 2 + (b + 1) / 2 := by omega
      have hqdef : q = a / 2 + b / 2 := by omega
      have hpq1 : q ≤ p := by omega
      have hpq2 : p ≤ q + 2 := by omega
      -- the evaluation of the whole network
      have key : eval (oem (t + 1)) x = eval (oddPairs (2 ^ (t + 1) - 1))
          (eval (relabel (fun k => 2 * k + 1) (oem t))
            (eval (relabel (fun k => 2 * k) (oem t)) x)) := by
        simp only [oem, eval_append]
      set y1 := eval (relabel (fun k => 2 * k) (oem t)) x with hy1
      set y2 := eval (relabel (fun k => 2 * k + 1) (oem t)) y1 with hy2
      have inj1 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by
        simp only at h; omega
      have inj2 : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
        simp only at h; omega
      have hy1e : ∀ k, y1 (2 * k) = EA k := fun k => eval_relabel_apply inj1 (oem t) x k
      have hy1o : ∀ k, y1 (2 * k + 1) = x (2 * k + 1) := fun k =>
        eval_relabel_off (oem t) x (fun k' => by show 2 * k' ≠ 2 * k + 1; omega)
      have hy2o : ∀ k, y2 (2 * k + 1) = EB k := by
        intro k
        have h := eval_relabel_apply inj2 (oem t) y1 k
        have e : y1 ∘ (fun k => 2 * k + 1) = fun k => x (2 * k + 1) := funext hy1o
        rw [e] at h
        exact h
      have hy2e : ∀ k, y2 (2 * k) = EA k := by
        intro k
        rw [← hy1e k]
        exact eval_relabel_off (oem t) y1 (fun k' => by show 2 * k' + 1 ≠ 2 * k; omega)
      have hz : ∀ k < 2 ^ (t + 1 + 1),
          eval (oddPairs (2 ^ (t + 1) - 1)) y2 k = if k < p + q then 0 else 1 := by
        intro k hk
        by_cases hk0 : k = 0
        · rw [eval_oddPairs_off _ y2 (Or.inl hk0), hk0]
          have := hy2e 0
          simp only [Nat.mul_zero] at this
          rw [this, hEAp 0 (by omega)]
          split_ifs <;> omega
        · obtain ⟨i, hi⟩ : ∃ i, k = 2 * i + 1 ∨ k = 2 * i + 2 := ⟨(k - 1) / 2, by omega⟩
          rcases hi with hi | hi
          · by_cases hiM : i < 2 ^ (t + 1) - 1
            · rw [hi, eval_oddPairs_lo _ y2 hiM, hy2o i]
              have := hy2e (i + 1)
              rw [show 2 * (i + 1) = 2 * i + 2 by ring] at this
              rw [this, hEBq i (by omega), hEAp (i + 1) (by omega)]
              simp only [min_def]
              split_ifs <;> omega
            · rw [eval_oddPairs_off _ y2 (Or.inr (by omega)), hi, hy2o i,
                hEBq i (by omega)]
              split_ifs <;> omega
          · have hiM : i < 2 ^ (t + 1) - 1 := by omega
            rw [hi, eval_oddPairs_hi _ y2 hiM, hy2o i]
            have := hy2e (i + 1)
            rw [show 2 * (i + 1) = 2 * i + 2 by ring] at this
            rw [this, hEBq i (by omega), hEAp (i + 1) (by omega)]
            simp only [max_def]
            split_ifs <;> omega
      rw [key]
      intro i j hij hj
      simp only [Nat.zero_add]
      rw [hz i (by omega), hz j hj]
      split_ifs <;> omega

/-- Batcher's merge sort network on `2 ^ t` lines: sort the two halves, then merge. -/
def sortNet : ℕ → Network
  | 0 => []
  | t + 1 => sortNet t ++ relabel (fun k => k + 2 ^ t) (sortNet t) ++ oem t

theorem sortNet_within : ∀ t : ℕ, Within (2 ^ t) (sortNet t)
  | 0 => by decide
  | t + 1 => by
    have ih := sortNet_within t
    have hH : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have hmono : Within (2 ^ (t + 1)) (sortNet t) := fun c hc =>
      ⟨lt_of_lt_of_le (ih c hc).1 (Nat.pow_le_pow_right (by norm_num) (by omega)),
        lt_of_lt_of_le (ih c hc).2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    refine Within.append (Within.append hmono (ih.relabel ?_)) ?_
    · intro k hk; omega
    · have := oem_within t
      exact this

theorem sortNet_sorted : ∀ (t : ℕ) (x : ℕ → ℕ), SortedIn 0 (2 ^ t) (eval (sortNet t) x)
  | 0, x => by intro i j hij hj; simp at hj; subst hj; simp at hij; subst hij; exact le_rfl
  | t + 1, x => by
    have hpos := Nat.two_pow_pos t
    have hH : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have ih := sortNet_sorted t
    have hw := sortNet_within t
    set y1 := eval (sortNet t) x with hy1
    set y2 := eval (relabel (fun k => k + 2 ^ t) (sortNet t)) y1 with hy2
    have inj : Function.Injective (fun k : ℕ => k + 2 ^ t) := fun a b h => by
      simp only at h; omega
    have hlow : ∀ k, k < 2 ^ t → y2 k = y1 k := fun k hk =>
      eval_relabel_off (sortNet t) y1 (fun k' => by show k' + 2 ^ t ≠ k; omega)
    have hhigh : ∀ k, y2 (k + 2 ^ t) = eval (sortNet t) (y1 ∘ fun k => k + 2 ^ t) k :=
      fun k => eval_relabel_apply inj (sortNet t) y1 k
    have hs1 : SortedIn 0 (2 ^ t) y2 := by
      intro i j hij hj
      simp only [Nat.zero_add]
      rw [hlow i (by omega), hlow j hj]
      have := ih x i j hij hj
      simp only [Nat.zero_add] at this
      exact this
    have hs2 : SortedIn (2 ^ t) (2 ^ t) y2 := by
      intro i j hij hj
      rw [Nat.add_comm (2 ^ t) i, Nat.add_comm (2 ^ t) j, hhigh i, hhigh j]
      have := ih (y1 ∘ fun k => k + 2 ^ t) i j hij hj
      simpa using this
    have := oem_merges t y2 hs1 hs2
    simpa [sortNet, eval_append, hy1, hy2] using this

/-- **Batcher's sorting network.** The network `sortNet t` sorts `2 ^ t` lines. -/
theorem sortNet_sorts (t : ℕ) : Sorts (2 ^ t) (sortNet t) := sortNet_sorted t

/-- The size of Batcher's sorting network. With `c` comparators, the equation says
`c = (t ^ 2 - t + 4) 2 ^ (t - 2) - 1`, written without subtraction. -/
theorem sortNet_length : ∀ t : ℕ,
    4 * (sortNet t).length + 4 + t * 2 ^ t = (t ^ 2 + 4) * 2 ^ t
  | 0 => rfl
  | t + 1 => by
    have ih := sortNet_length t
    simp only [sortNet, List.length_append, length_relabel, oem_length]
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [h2]
    nlinarith [ih]

end Batcher

/-! ### Small networks -/

section Small

/-- A network of one comparator for two lines. -/
def net2 : Network := [(0, 1)]

/-- Three comparators sort three lines. -/
def net3 : Network := [(0, 1), (1, 2), (0, 1)]

/-- Five comparators sort four lines. -/
def net4 : Network := [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]

/-- Nine comparators sort five lines. -/
def net5 : Network := [(0, 3), (1, 4), (0, 2), (1, 3), (0, 1), (2, 4), (1, 2), (3, 4), (2, 3)]

theorem net2_sorts : Sorts 2 net2 := (zero_one_principle (by decide)).2 (by decide)
theorem net3_sorts : Sorts 3 net3 := (zero_one_principle (by decide)).2 (by decide)
theorem net4_sorts : Sorts 4 net4 := (zero_one_principle (by decide)).2 (by decide)
theorem net5_sorts : Sorts 5 net5 := (zero_one_principle (by decide)).2 (by decide)

theorem net2_within : Within 2 net2 := by decide
theorem net3_within : Within 3 net3 := by decide
theorem net4_within : Within 4 net4 := by decide
theorem net5_within : Within 5 net5 := by decide

end Small

/-! ### The lower bound `⌈lg n!⌉` -/

section Counting

/-- The answers of the comparators on the input `x`: `true` when the comparator exchanges. -/
def trace : Network → (ℕ → ℕ) → List Bool
  | [], _ => []
  | c :: net, x => decide (x c.2 < x c.1) :: trace net (Comp.apply c x)

/-- The permutation of the lines that the network applies to its input, given the answers. -/
def route : Network → List Bool → Equiv.Perm ℕ
  | [], _ => 1
  | _ :: _, [] => 1
  | c :: net, b :: bs => (if b then Equiv.swap c.1 c.2 else 1) * route net bs

theorem length_trace (net : Network) (x : ℕ → ℕ) : (trace net x).length = net.length := by
  induction net generalizing x with
  | nil => rfl
  | cons c net ih => simp [trace, ih]

/-- A network on a vector of numbers is a rearrangement of the lines, determined by the answers. -/
theorem eval_eq_route (net : Network) (x : ℕ → ℕ) :
    eval net x = x ∘ ⇑(route net (trace net x)) := by
  induction net generalizing x with
  | nil => rfl
  | cons c net ih =>
    rw [eval_cons, ih]
    by_cases h : x c.2 < x c.1
    · simp [trace, route, h, Function.comp_assoc]
      rw [Comp.apply_of_gt c h]
      rfl
    · simp [trace, route, h]
      rw [Comp.apply_of_le c (not_lt.1 h)]

theorem route_lt {n : ℕ} {net : Network} (hw : Within n net) (bs : List Bool) {k : ℕ}
    (hk : k < n) : route net bs k < n := by
  induction net generalizing bs with
  | nil => simpa [route] using hk
  | cons c net ih =>
    have hc := hw c (by simp)
    cases bs with
    | nil => simpa [route] using hk
    | cons b bs =>
      have h := ih (fun d hd => hw d (by simp [hd])) bs
      simp only [route, Equiv.Perm.coe_mul, Function.comp]
      split_ifs
      · rw [Equiv.swap_apply_def]
        split_ifs <;> omega
      · simpa using h

/-- The input of `n` lines given by a permutation of `Fin n`. -/
def permVec (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ → ℕ :=
  fun k => if h : k < n then (σ ⟨k, h⟩ : ℕ) else k

theorem permVec_apply {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : k < n) :
    permVec n σ k = σ ⟨k, h⟩ := by
  simp [permVec, h]

/-- A rearrangement that puts two permutation inputs in order is the same for both, so the two
inputs are equal. -/
theorem perm_unique {n : ℕ} (ρ : Equiv.Perm ℕ) (hρ : ∀ k < n, ρ k < n)
    (σ τ : Equiv.Perm (Fin n)) (hσ : SortedIn 0 n (permVec n σ ∘ ρ))
    (hτ : SortedIn 0 n (permVec n τ ∘ ρ)) : σ = τ := by
  let g : Fin n → Fin n := fun k => ⟨ρ k, hρ k k.2⟩
  have ginj : Function.Injective g := fun a b h =>
    Fin.ext (ρ.injective (by simpa [g] using congrArg Fin.val h))
  have gsurj : Function.Surjective g := Finite.injective_iff_surjective.1 ginj
  have key : ∀ π : Equiv.Perm (Fin n), SortedIn 0 n (permVec n π ∘ ρ) → ∀ k, π (g k) = k := by
    intro π hs
    have hmono : Monotone (π ∘ g) := by
      intro i j hij
      have := hs i j hij j.2
      simp only [Function.comp, Nat.zero_add, permVec_apply π (hρ i i.2),
        permVec_apply π (hρ j j.2)] at this
      exact this
    have hsm : StrictMono (π ∘ g) := hmono.strictMono_of_injective (π.injective.comp ginj)
    have hsurj : Function.Surjective (π ∘ g) := Finite.injective_iff_surjective.1
      (π.injective.comp ginj)
    have e : StrictMono.orderIsoOfSurjective _ hsm hsurj = OrderIso.refl _ := Subsingleton.elim _ _
    intro k
    have := congrArg (fun e => e k) e
    simpa using this
  ext i
  obtain ⟨k, rfl⟩ := gsurj i
  rw [key σ hσ k, key τ hτ k]

/-- The paths through a network that sorts `n` lines are at least `n !` many: a network with `s`
comparators has at least `n !` and at most `2 ^ s` sets of answers. -/
theorem factorial_le_two_pow_length {n : ℕ} {net : Network} (hw : Within n net)
    (hs : Sorts n net) : n.factorial ≤ 2 ^ net.length := by
  let F : Equiv.Perm (Fin n) → List.Vector Bool net.length :=
    fun σ => ⟨trace net (permVec n σ), length_trace _ _⟩
  have hF : Function.Injective F := by
    intro σ τ h
    have h' : trace net (permVec n σ) = trace net (permVec n τ) := congrArg Subtype.val h
    have eσ := eval_eq_route net (permVec n σ)
    have eτ := eval_eq_route net (permVec n τ)
    rw [← h'] at eτ
    have hρ : ∀ k < n, (route net (trace net (permVec n σ))) k < n := fun k hk =>
      route_lt hw _ hk
    refine perm_unique _ hρ σ τ ?_ ?_
    · rw [← eσ]; exact hs _
    · rw [← eτ]; exact hs _
  have := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_perm] using this

/-- Every network that sorts `n` lines has at least `⌈lg n !⌉` comparators. -/
theorem clog_factorial_le_length {n : ℕ} {net : Network} (hw : Within n net) (hs : Sorts n net) :
    Nat.clog 2 n.factorial ≤ net.length :=
  Nat.clog_le_of_le_pow (factorial_le_two_pow_length hw hs)

end Counting

/-! ### The minimum size of a sorting network -/

section Shat

/-- `Ŝ(n)`: the least number of comparators of a network that sorts `n` lines. -/
noncomputable def Shat (n : ℕ) : ℕ :=
  sInf {s | ∃ net : Network, Within n net ∧ Sorts n net ∧ net.length = s}

theorem Shat_le {n : ℕ} {net : Network} (hw : Within n net) (hs : Sorts n net) :
    Shat n ≤ net.length :=
  Nat.sInf_le ⟨net, hw, hs, rfl⟩

theorem exists_Shat {n : ℕ} {net : Network} (hw : Within n net) (hs : Sorts n net) :
    ∃ net' : Network, Within n net' ∧ Sorts n net' ∧ net'.length = Shat n :=
  Nat.sInf_mem (s := {s | ∃ net : Network, Within n net ∧ Sorts n net ∧ net.length = s})
    ⟨_, net, hw, hs, rfl⟩

/-- The lower bound `Ŝ(n) ≥ ⌈lg n !⌉`, for every `n` that has a sorting network on lines `0, ..., n - 1`. -/
theorem clog_factorial_le_Shat {n : ℕ} {net : Network} (hw : Within n net) (hs : Sorts n net) :
    Nat.clog 2 n.factorial ≤ Shat n := by
  obtain ⟨net', hw', hs', hl⟩ := exists_Shat hw hs
  rw [← hl]
  exact clog_factorial_le_length hw' hs'

theorem Shat_one : Shat 1 = 0 := by
  have h : Within 1 ([] : Network) := by decide
  have hs : Sorts 1 ([] : Network) := (zero_one_principle h).2 (by decide)
  exact Nat.le_zero.1 (Shat_le h hs)

theorem Shat_two : Shat 2 = 1 := by
  apply le_antisymm (Shat_le net2_within net2_sorts)
  obtain ⟨net, hw, hs, hl⟩ := exists_Shat net2_within net2_sorts
  have := factorial_le_two_pow_length hw hs
  rw [hl] at this
  have hlen : List.length net2 = 1 := rfl
  by_contra hlt
  have h0 : Shat 2 = 0 := by omega
  rw [h0] at this
  norm_num [Nat.factorial] at this

theorem Shat_three : Shat 3 = 3 := by
  apply le_antisymm (Shat_le net3_within net3_sorts)
  obtain ⟨net, hw, hs, hl⟩ := exists_Shat net3_within net3_sorts
  have h := factorial_le_two_pow_length hw hs
  rw [hl] at h
  have hlen : List.length net3 = 3 := rfl
  by_contra hlt
  have h2 : 2 ^ Shat 3 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num [Nat.factorial] at h h2
  omega

theorem Shat_four : Shat 4 = 5 := by
  apply le_antisymm (Shat_le net4_within net4_sorts)
  obtain ⟨net, hw, hs, hl⟩ := exists_Shat net4_within net4_sorts
  have h := factorial_le_two_pow_length hw hs
  rw [hl] at h
  have hlen : List.length net4 = 5 := rfl
  by_contra hlt
  have h2 : 2 ^ Shat 4 ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num [Nat.factorial] at h h2
  omega

theorem Shat_five_le : Shat 5 ≤ 9 := Shat_le net5_within net5_sorts

end Shat

end TAOCP.S5_3_4
