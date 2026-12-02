/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_1

/-!
# Section 5.3.3: Minimum-comparison selection

Selection of the `r`-th largest of `n` records by comparison trees, and its cost `V n r`.

The comparison trees are those of Section 5.3.1 (`TAOCP.S5_3_1.CTree`): the inputs are the
permutations of `Fin n`, a node `i : j` takes its left subtree when `σ i < σ j`, and the leaves
carry a label. A tree `Selects r` when the label of the leaf reached is, for every input `σ`, the
record of the `r`-th largest key. `V n r` is the least height of such a tree.

The file also has a small monad of trees (`bind`), so that an algorithm is written as a program
that makes comparisons one after the other and the cost is the height of the tree it produces.

What is proved:

* `V_symm`: the symmetry `V_r(n) = V_{n+1-r}(n)` (Eq. (1) of the section), through the mirror image
  of a tree.
* `V_one`: `V_1(n) = n - 1` (Eq. (5)). The upper bound is a knockout tournament (`buildTour`);
  the lower bound is an adversary argument on trees (`Selects.height_ge`): the adversary keeps a
  weak order on the records and the set of records on the top level, and every comparison removes
  at most one record from it.
* `V_le_hs`: the bound of Hadian and Sobel, Eq. (11), `V_t(n) ≤ n - t + (t - 1) ⌈lg (n + 2 - t)⌉`
  for `2 ≤ t ≤ n`. The algorithm (`hs`) is replacement selection on a knockout tournament (`Tour`);
  its correctness is proved for every input and its height is bounded.
* `V_two_le`: the upper half of Theorem S, `V_2(n) ≤ n - 2 + ⌈lg n⌉`, and `V_le_symm`, the bound (11)
  with `t` replaced by `n + 1 - t`.
* `V_three_five_le`: `V_3(5) ≤ 6`.

What is left out: the lower bound of Theorem S, `V_2(n) ≥ n - 2 + ⌈lg n⌉`, the quantities `W_t(n)`,
the lower bounds (12) and (14), Kislitsyn's bound (6), the table of exact values, and the linear
method of Theorem L.
-/

open TAOCP.S5_3_1

namespace TAOCP.S5_3_3

/-! ### Programs as comparison trees -/

section Programs

variable {n : ℕ} {α β : Type*}

/-- Run a tree and continue with a tree that depends on the leaf that was reached. -/
def bind : CTree n α → (α → CTree n β) → CTree n β
  | .leaf a, f => f a
  | .node i j l r, f => .node i j (bind l f) (bind r f)

/-- The input `σ` follows the tree and then the continuation chosen by the leaf. -/
theorem eval_bind (σ : Equiv.Perm (Fin n)) :
    ∀ (t : CTree n α) (f : α → CTree n β), (bind t f).eval σ = (f (t.eval σ)).eval σ
  | .leaf a, f => rfl
  | .node i j l r, f => by
    by_cases h : σ i < σ j <;>
      simp [bind, CTree.eval, h, eval_bind σ l f, eval_bind σ r f]

/-- Every leaf label of the tree has the property `P`. -/
def AllLabels (P : α → Prop) : CTree n α → Prop
  | .leaf a => P a
  | .node _ _ l r => AllLabels P l ∧ AllLabels P r

/-- The leaf reached by any input has the property. -/
theorem AllLabels.eval {P : α → Prop} {t : CTree n α} (h : AllLabels P t)
    (σ : Equiv.Perm (Fin n)) : P (t.eval σ) := by
  induction t with
  | leaf a => exact h
  | node i j l r ihl ihr =>
    by_cases hc : σ i < σ j
    · simp only [CTree.eval, hc, if_true]; exact ihl h.1
    · simp only [CTree.eval, hc, if_false]; exact ihr h.2

/-- A weaker property holds for every label as well. -/
theorem AllLabels.mono {P Q : α → Prop} (h : ∀ a, P a → Q a) {t : CTree n α}
    (ht : AllLabels P t) : AllLabels Q t := by
  induction t with
  | leaf a => exact h a ht
  | node i j l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩

/-- A property that holds for every label. -/
theorem allLabels_of_forall {P : α → Prop} (h : ∀ a, P a) (t : CTree n α) : AllLabels P t := by
  induction t with
  | leaf a => exact h a
  | node i j l r ihl ihr => exact ⟨ihl, ihr⟩

/-- The height of a composed program: the height of the first part plus the largest height of a
continuation that can follow it. -/
theorem height_bind_le {P : α → Prop} {k : ℕ} (t : CTree n α) (f : α → CTree n β)
    (hP : AllLabels P t) (hf : ∀ a, P a → (f a).height ≤ k) :
    (bind t f).height ≤ t.height + k := by
  induction t with
  | leaf a => simpa [bind, CTree.height] using hf a hP
  | node i j l r ihl ihr =>
    have h1 := ihl hP.1
    have h2 := ihr hP.2
    simp only [bind, CTree.height]
    omega

/-- Labels of a composed program. -/
theorem allLabels_bind {P : α → Prop} {Q : β → Prop} (t : CTree n α) (f : α → CTree n β)
    (hP : AllLabels P t) (hf : ∀ a, P a → AllLabels Q (f a)) : AllLabels Q (bind t f) := by
  induction t with
  | leaf a => exact hf a hP
  | node i j l r ihl ihr => exact ⟨ihl hP.1, ihr hP.2⟩

end Programs

/-! ### Selection trees and the cost `V` -/

section Selection

variable {n : ℕ}

/-- A tree with leaves labelled by records selects the `r`-th largest when, for every input `σ`,
the leaf reached carries the record whose key has rank `n - r` from the bottom, that is,
`σ a + r = n` (the keys are `0, ..., n - 1`; this form has no subtraction). -/
def Selects (r : ℕ) (t : CTree n (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ((σ (t.eval σ) : Fin n) : ℕ) + r = n

/-- `V n r`: the least height of a comparison tree that selects the `r`-th largest of `n`
records (`V_r(n)` of the book). It is meaningful for `1 ≤ r ≤ n`. -/
noncomputable def V (n r : ℕ) : ℕ :=
  sInf {h | ∃ t : CTree n (Fin n), Selects r t ∧ t.height = h}

/-- A selecting tree bounds `V` above by its height. -/
theorem V_le {r : ℕ} {t : CTree n (Fin n)} (ht : Selects r t) : V n r ≤ t.height :=
  Nat.sInf_le ⟨t, ht, rfl⟩

/-- A common lower bound for the height of all selecting trees bounds `V` below, when some
selecting tree exists. -/
theorem le_V {r b : ℕ} (hex : ∃ t : CTree n (Fin n), Selects r t)
    (h : ∀ t : CTree n (Fin n), Selects r t → b ≤ t.height) : b ≤ V n r := by
  obtain ⟨t, ht⟩ := hex
  have hne : {h | ∃ t : CTree n (Fin n), Selects r t ∧ t.height = h}.Nonempty :=
    ⟨t.height, t, ht, rfl⟩
  obtain ⟨s, hs, hsh⟩ := Nat.sInf_mem hne
  rw [V, ← hsh]
  exact h s hs

/-- The mirror image of a tree: every comparison `i : j` becomes `j : i`. -/
def mirror {α : Type*} : CTree n α → CTree n α
  | .leaf a => .leaf a
  | .node i j l r => .node j i (mirror l) (mirror r)

/-- The mirror tree on the input `σ` acts as the tree on the reversed input. -/
theorem eval_mirror {α : Type*} (σ : Equiv.Perm (Fin n)) :
    ∀ t : CTree n α, (mirror t).eval σ = t.eval (σ.trans Fin.revPerm)
  | .leaf a => rfl
  | .node i j l r => by
    have h : (σ.trans Fin.revPerm) i < (σ.trans Fin.revPerm) j ↔ σ j < σ i := by
      simp [Fin.rev_lt_rev]
    by_cases hc : σ j < σ i
    · have hc' : (σ.trans Fin.revPerm) i < (σ.trans Fin.revPerm) j := h.2 hc
      simp [mirror, CTree.eval, hc, eval_mirror σ l]
    · have hc' : ¬ (σ.trans Fin.revPerm) i < (σ.trans Fin.revPerm) j := fun h' => hc (h.1 h')
      simp only [Equiv.trans_apply] at hc'
      simp [mirror, CTree.eval, hc, hc', eval_mirror σ r]

/-- Mirroring does not change the height. -/
theorem height_mirror {α : Type*} : ∀ t : CTree n α, (mirror t).height = t.height
  | .leaf a => rfl
  | .node i j l r => by simp [mirror, CTree.height, height_mirror l, height_mirror r]

/-- Mirroring twice gives the tree back. -/
theorem mirror_mirror {α : Type*} : ∀ t : CTree n α, mirror (mirror t) = t
  | .leaf a => rfl
  | .node i j l r => by simp [mirror, mirror_mirror l, mirror_mirror r]

/-- The mirror image of a tree that selects the `r`-th largest selects the `s`-th largest, when
`r + s = n + 1`. -/
theorem Selects.mirror {r s : ℕ} (hrs : r + s = n + 1) {t : CTree n (Fin n)} (ht : Selects r t) :
    Selects s (TAOCP.S5_3_3.mirror t) := by
  intro σ
  rw [eval_mirror]
  have h := ht (σ.trans Fin.revPerm)
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at h
  have := (σ (t.eval (σ.trans Fin.revPerm))).isLt
  omega

/-- Eq. (1): `V_r(n) = V_{n+1-r}(n)`, written with `r + s = n + 1`. -/
theorem V_symm {r s : ℕ} (hrs : r + s = n + 1) : V n r = V n s := by
  have h : ∀ {r s : ℕ}, r + s = n + 1 →
      {h | ∃ t : CTree n (Fin n), Selects r t ∧ t.height = h} ⊆
        {h | ∃ t : CTree n (Fin n), Selects s t ∧ t.height = h} := by
    intro r s hrs h ⟨t, ht, hh⟩
    exact ⟨TAOCP.S5_3_3.mirror t, ht.mirror hrs, by rw [height_mirror, hh]⟩
  unfold V
  congr 1
  exact Set.Subset.antisymm (h hrs) (h (by omega))

/-- A tree whose leaves list `r` records selects the `r` largest in order when, for every input
`σ`, entry `k` (counted from `0`) of the leaf reached is the record of the `(k + 1)`-st largest key:
`σ a + k + 1 = n`. -/
def SelectsTop (r : ℕ) (t : CTree n (Fin r → Fin n)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (k : Fin r), ((σ (t.eval σ k) : Fin n) : ℕ) + (k : ℕ) + 1 = n

/-- `W n r`: the least height of a tree that determines the largest, second largest, ..., and
`r`-th largest of `n` records together (`W_r(n)` of the book). -/
noncomputable def W (n r : ℕ) : ℕ :=
  sInf {h | ∃ t : CTree n (Fin r → Fin n), SelectsTop r t ∧ t.height = h}

/-- A tree whose leaves are pairs `(a, b)` finds the maximum and the minimum when, for every input,
the pair has the key `n - 1` in its first place and the key `0` in its second. -/
def SelectsMaxMin (t : CTree n (Fin n × Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ((σ (t.eval σ).1 : Fin n) : ℕ) + 1 = n ∧ ((σ (t.eval σ).2 : Fin n) : ℕ) = 0

end Selection

/-! ### The adversary for the maximum -/

section Adversary

variable {n : ℕ}

/-- The inputs consistent with a weak order, given by levels `f`: a record on a lower level has a
smaller key than a record on a higher level. -/
def Lvl (f : Fin n → ℕ) : Set (Equiv.Perm (Fin n)) :=
  {σ | ∀ x y, f x < f y → σ x < σ y}

/-- The records on the top level of `f`: the ones that can still be the maximum. -/
def Top (f : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∀ y, f y ≤ f x

/-- A strictly ordered key gives an input that respects it. -/
theorem exists_perm_key (g : Fin n → ℕ) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x y, g x < g y → σ x < σ y := by
  refine ⟨(Tuple.sort g).symm, fun x y hxy => ?_⟩
  have hm : Monotone (g ∘ Tuple.sort g) := Tuple.monotone_sort g
  have hs : StrictMono (g ∘ Tuple.sort g) :=
    hm.strictMono_of_injective (hg.comp (Tuple.sort g).injective)
  apply hs.lt_iff_lt.1
  simpa using hxy

/-- A record whose key is above the keys of all the others has the largest key. -/
theorem top_of_lt (σ : Equiv.Perm (Fin n)) (x : Fin n) (h : ∀ y, y ≠ x → σ y < σ x) :
    (σ x : ℕ) + 1 = n := by
  have hc : (Finset.univ.erase x).card ≤ (Finset.range (σ x : ℕ)).card := by
    apply Finset.card_le_card_of_injOn (fun y => (σ y : ℕ))
    · intro y hy
      have hy' : y ≠ x := (Finset.mem_erase.1 hy).1
      simpa using h y hy'
    · intro y _ z _ hyz
      exact σ.injective (Fin.ext hyz)
  rw [Finset.card_erase_of_mem (Finset.mem_univ x)] at hc
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at hc
  have := (σ x).isLt
  omega

/-- Every record of the top level can be the maximum of some consistent input. -/
theorem exists_top (f : Fin n → ℕ) {x : Fin n} (hx : x ∈ Top f) :
    ∃ σ ∈ Lvl f, (σ x : ℕ) + 1 = n := by
  have hx' : ∀ y, f y ≤ f x := (Finset.mem_filter.1 hx).2
  let p : Fin n → ℕ := fun y => if y = x then n else (y : ℕ)
  have hp : ∀ y, p y ≤ n := by
    intro y
    simp only [p]
    split_ifs
    · exact le_rfl
    · exact y.isLt.le
  let g : Fin n → ℕ := fun y => f y * (n + 1) + p y
  have hlt : ∀ y z, f y < f z → g y < g z := by
    intro y z h
    have h1 : (f y + 1) * (n + 1) ≤ f z * (n + 1) := Nat.mul_le_mul_right _ h
    have h2 : (f y + 1) * (n + 1) = f y * (n + 1) + (n + 1) := by ring
    have := hp y
    simp only [g]
    omega
  have hinj : Function.Injective g := by
    intro y z h
    rcases lt_trichotomy (f y) (f z) with h1 | h1 | h1
    · exact absurd h (hlt y z h1).ne
    · have h2 : p y = p z := by
        simp only [g, h1] at h
        omega
      by_cases hy : y = x
      · by_cases hz : z = x
        · rw [hy, hz]
        · have : n = (z : ℕ) := by simpa [p, hy, hz] using h2
          exact absurd this (by have := z.isLt; omega)
      · by_cases hz : z = x
        · have : (y : ℕ) = n := by simpa [p, hy, hz] using h2
          exact absurd this (by have := y.isLt; omega)
        · exact Fin.ext (by simpa [p, hy, hz] using h2)
    · exact absurd h (hlt z y h1).ne.symm
  obtain ⟨σ, hσ⟩ := exists_perm_key g hinj
  refine ⟨σ, fun a b hab => hσ a b (hlt a b hab), top_of_lt σ x fun y hy => hσ y x ?_⟩
  rcases (hx' y).lt_or_eq with h1 | h1
  · exact hlt y x h1
  · have h2 : p y < p x := by
      have : p x = n := by simp [p]
      have h3 : p y = (y : ℕ) := by simp [p, hy]
      rw [this, h3]
      exact y.isLt
    simp only [g, h1]
    omega

/-- One comparison `i : j`: the adversary refines the weak order so that the answer is decided,
and the top level loses at most one record. -/
theorem step (f : Fin n → ℕ) (i j : Fin n) :
    ∃ g : Fin n → ℕ, Lvl g ⊆ Lvl f ∧
      ((∀ σ ∈ Lvl g, σ i < σ j) ∨ (∀ σ ∈ Lvl g, ¬ σ i < σ j)) ∧
      (Top f).card ≤ (Top g).card + 1 := by
  rcases lt_trichotomy (f i) (f j) with h | h | h
  · exact ⟨f, subset_rfl, Or.inl fun σ hσ => hσ i j h, by omega⟩
  · by_cases hij : i = j
    · subst hij
      exact ⟨f, subset_rfl, Or.inr fun σ _ => lt_irrefl _, by omega⟩
    · let g : Fin n → ℕ := fun x => 2 * f x + if x ≠ i ∧ f x = f i then 1 else 0
      have hg1 : ∀ x, 2 * f x ≤ g x ∧ g x ≤ 2 * f x + 1 := by
        intro x
        simp only [g]
        split_ifs <;> omega
      have hg2 : ∀ x, f x ≠ f i → g x = 2 * f x := by
        intro x hx
        simp [g, hx]
      have hg3 : g i = 2 * f i := by simp [g]
      have hg4 : ∀ x, x ≠ i → f x = f i → g x = 2 * f x + 1 := by
        intro x hx hf
        simp [g, hx, hf]
      refine ⟨g, ?_, Or.inl ?_, ?_⟩
      · intro σ hσ x y hxy
        apply hσ
        have := hg1 x
        have := hg1 y
        omega
      · intro σ hσ
        apply hσ
        have := hg4 j (Ne.symm hij) h.symm
        omega
      · have hsub : Top f ⊆ insert i (Top g) := by
          intro x hx
          rw [Finset.mem_insert]
          by_cases hxi : x = i
          · exact Or.inl hxi
          · right
            have hx' : ∀ y, f y ≤ f x := (Finset.mem_filter.1 hx).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y => ?_⟩
            have hy := hx' y
            have a1 := hg1 y
            by_cases e1 : f x = f i
            · have := hg4 x hxi e1
              omega
            · have := hg2 x e1
              by_cases e2 : f y = f x
              · have := hg2 y (by omega)
                omega
              · omega
        calc (Top f).card ≤ (insert i (Top g)).card := Finset.card_le_card hsub
          _ ≤ (Top g).card + 1 := Finset.card_insert_le _ _
  · exact ⟨f, subset_rfl, Or.inr fun σ hσ hlt => lt_asymm (hσ j i h) hlt, by omega⟩

/-- The adversary argument: a tree that picks the maximum on all consistent inputs has height at
least the number of records on the top level, minus one. -/
theorem top_card_le (t : CTree n (Fin n)) : ∀ f : Fin n → ℕ,
    (∀ σ ∈ Lvl f, ((σ (t.eval σ) : Fin n) : ℕ) + 1 = n) → (Top f).card ≤ t.height + 1 := by
  induction t with
  | leaf a =>
    intro f h
    have hsub : Top f ⊆ {a} := by
      intro x hx
      obtain ⟨σ, hσ, hx1⟩ := exists_top f hx
      have h1 := h σ hσ
      simp only [CTree.eval] at h1
      rw [Finset.mem_singleton]
      exact σ.injective (Fin.ext (by omega))
    have := Finset.card_le_card hsub
    simp only [CTree.height, Finset.card_singleton] at this ⊢
    omega
  | node i j l r ihl ihr =>
    intro f h
    obtain ⟨g, hsub, hbr, hcard⟩ := step f i j
    have hl := le_max_left l.height r.height
    have hr := le_max_right l.height r.height
    rcases hbr with hb | hb
    · have := ihl g fun σ hσ => by
        have := h σ (hsub hσ)
        simpa [CTree.eval, hb σ hσ] using this
      simp only [CTree.height]
      omega
    · have := ihr g fun σ hσ => by
        have := h σ (hsub hσ)
        simpa [CTree.eval, hb σ hσ] using this
      simp only [CTree.height]
      omega

/-- The lower bound of Eq. (5): a tree that selects the largest of `n` records has height at
least `n - 1`. Stated as `n ≤ height + 1`, so that `n = 0` needs no case. -/
theorem Selects.height_ge {t : CTree n (Fin n)} (ht : Selects 1 t) : n ≤ t.height + 1 := by
  have := top_card_le t (fun _ => 0) fun σ _ => ht σ
  have hT : Top (fun _ : Fin n => 0) = Finset.univ := by
    ext x
    simp [Top]
  rw [hT] at this
  simpa using this

end Adversary

/-! ### Knockout tournaments with replacement -/

/-- A knockout tournament. A leaf holds a record or nothing (`-∞`). An internal node remembers
the winner of its two subtrees, again an option. -/
inductive Tour (n : ℕ) : Type
  | leaf (x : Option (Fin n)) : Tour n
  | node (l r : Tour n) (w : Option (Fin n)) : Tour n

namespace Tour

variable {n : ℕ}

/-- The winner at the root. -/
def win : Tour n → Option (Fin n)
  | leaf x => x
  | node _ _ w => w

/-- The records in the leaves, from left to right. -/
def toList : Tour n → List (Fin n)
  | leaf x => x.toList
  | node l r _ => l.toList ++ r.toList

/-- The depth of the tree. -/
def depth : Tour n → ℕ
  | leaf _ => 0
  | node l r _ => max l.depth r.depth + 1

/-- The larger of two options for the input `σ`; `none` is smaller than every record. -/
def omax (σ : Equiv.Perm (Fin n)) : Option (Fin n) → Option (Fin n) → Option (Fin n)
  | none, b => b
  | some x, none => some x
  | some x, some y => if σ x < σ y then some y else some x

/-- The winners stored in the nodes are the larger of the winners of the subtrees. -/
def Valid (σ : Equiv.Perm (Fin n)) : Tour n → Prop
  | leaf _ => True
  | node l r w => Valid σ l ∧ Valid σ r ∧ w = omax σ l.win r.win

theorem omax_eq_none {σ : Equiv.Perm (Fin n)} {a b : Option (Fin n)} (h : omax σ a b = none) :
    a = none ∧ b = none := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp_all [omax]
  split_ifs at h

theorem omax_eq_some {σ : Equiv.Perm (Fin n)} {a b : Option (Fin n)} {c : Fin n}
    (h : omax σ a b = some c) : a = some c ∨ b = some c := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp_all [omax]
  split_ifs at h <;> simp_all

theorem le_omax_left {σ : Equiv.Perm (Fin n)} {a b : Option (Fin n)} {c x : Fin n}
    (h : omax σ a b = some c) (ha : a = some x) : σ x ≤ σ c := by
  subst ha
  rcases b with _ | y
  · simp only [omax, Option.some.injEq] at h
    subst h; exact le_rfl
  · simp only [omax] at h
    split_ifs at h with hc
    · cases h; exact hc.le
    · cases h; exact le_rfl

theorem le_omax_right {σ : Equiv.Perm (Fin n)} {a b : Option (Fin n)} {c y : Fin n}
    (h : omax σ a b = some c) (hb : b = some y) : σ y ≤ σ c := by
  subst hb
  rcases a with _ | x
  · simp only [omax, Option.some.injEq] at h
    subst h; exact le_rfl
  · simp only [omax] at h
    split_ifs at h with hc
    · cases h; exact le_rfl
    · cases h; exact not_lt.1 hc

/-- A nonempty tournament has a winner. -/
theorem win_ne_none {σ : Equiv.Perm (Fin n)} : ∀ {T : Tour n}, T.Valid σ → T.toList ≠ [] →
    ∃ c, T.win = some c
  | .leaf x, _, h => by
    rcases x with _ | c
    · simp [toList] at h
    · exact ⟨c, rfl⟩
  | .node l r w, ⟨hl, hr, hw⟩, h => by
    have : l.toList ≠ [] ∨ r.toList ≠ [] := by
      by_contra hc
      push_neg at hc
      simp [toList, hc.1, hc.2] at h
    rcases this with h1 | h1
    · obtain ⟨c, hc⟩ := win_ne_none hl h1
      rcases hw' : omax σ l.win r.win with _ | d
      · exact absurd (omax_eq_none hw').1 (by simp [hc])
      · exact ⟨d, by show w = some d; rw [hw]; exact hw'⟩
    · obtain ⟨c, hc⟩ := win_ne_none hr h1
      rcases hw' : omax σ l.win r.win with _ | d
      · exact absurd (omax_eq_none hw').2 (by simp [hc])
      · exact ⟨d, by show w = some d; rw [hw]; exact hw'⟩

/-- The winner is one of the records of the tree. -/
theorem win_mem {σ : Equiv.Perm (Fin n)} : ∀ {T : Tour n} {c : Fin n}, T.Valid σ →
    T.win = some c → c ∈ T.toList
  | .leaf x, c, _, h => by simp_all [win, toList]
  | .node l r w, c, ⟨hl, hr, hw⟩, h => by
    have h' : omax σ l.win r.win = some c := by simpa [win, hw] using h
    rcases omax_eq_some h' with h1 | h1
    · exact List.mem_append_left _ (win_mem hl h1)
    · exact List.mem_append_right _ (win_mem hr h1)

/-- The winner is at least as large as every record of the tree. -/
theorem le_win {σ : Equiv.Perm (Fin n)} : ∀ {T : Tour n} {c : Fin n}, T.Valid σ →
    T.win = some c → ∀ x ∈ T.toList, σ x ≤ σ c
  | .leaf x, c, _, h, y, hy => by
    simp_all [win, toList]
  | .node l r w, c, ⟨hl, hr, hw⟩, h, y, hy => by
    have h' : omax σ l.win r.win = some c := by simpa [win, hw] using h
    rcases List.mem_append.1 hy with h1 | h1
    · obtain ⟨z, hz⟩ := win_ne_none hl (List.ne_nil_of_mem h1)
      exact (le_win hl hz y h1).trans (le_omax_left h' hz)
    · obtain ⟨z, hz⟩ := win_ne_none hr (List.ne_nil_of_mem h1)
      exact (le_win hr hz y h1).trans (le_omax_right h' hz)

end Tour

section Tournament

variable {n : ℕ}

/-- Play the winners of two tournaments against each other; a match with `-∞` is not played. -/
def combine (a b : Tour n) : CTree n (Tour n) :=
  match a.win, b.win with
  | none, w => .leaf (.node a b w)
  | some x, none => .leaf (.node a b (some x))
  | some x, some y => .node x y (.leaf (.node a b (some y))) (.leaf (.node a b (some x)))

theorem eval_combine (σ : Equiv.Perm (Fin n)) (a b : Tour n) :
    (combine a b).eval σ = .node a b (Tour.omax σ a.win b.win) := by
  unfold combine
  rcases ha : a.win with _ | x <;> rcases hb : b.win with _ | y
  · simp [Tour.omax, CTree.eval]
  · simp [Tour.omax, CTree.eval]
  · simp [Tour.omax, CTree.eval]
  · by_cases hc : σ x < σ y <;> simp [Tour.omax, CTree.eval, hc]

theorem height_combine_le (a b : Tour n) : (combine a b).height ≤ 1 := by
  unfold combine
  rcases ha : a.win with _ | x <;> rcases hb : b.win with _ | y <;> simp [CTree.height]

theorem height_combine_zero (a b : Tour n) (h : a.win = none ∨ b.win = none) :
    (combine a b).height = 0 := by
  unfold combine
  rcases ha : a.win with _ | x <;> rcases hb : b.win with _ | y <;> simp_all [CTree.height]

theorem allLabels_combine {Q : Tour n → Prop} (a b : Tour n) (hQ : ∀ w, Q (.node a b w)) :
    AllLabels Q (combine a b) := by
  unfold combine
  rcases ha : a.win with _ | x <;> rcases hb : b.win with _ | y <;> simp [AllLabels, hQ]

/-- Replace the champion of the tournament by `y` (a record or `-∞`) and replay the matches on the
path from that leaf to the root. -/
def replaceChamp (y : Option (Fin n)) : Tour n → CTree n (Tour n)
  | .leaf _ => .leaf (.leaf y)
  | .node l r w =>
    if l.win = w then bind (replaceChamp y l) fun l' => combine l' r
    else bind (replaceChamp y r) fun r' => combine l r'

/-- Replacement does not change the shape of the tree. -/
theorem depth_replaceChamp (y : Option (Fin n)) :
    ∀ T : Tour n, AllLabels (fun T' => T'.depth = T.depth) (replaceChamp y T)
  | .leaf _ => by simp [replaceChamp, AllLabels, Tour.depth]
  | .node l r w => by
    simp only [replaceChamp]
    split_ifs
    · exact allLabels_bind _ _ (depth_replaceChamp y l) fun l' hl' =>
        allLabels_combine _ _ fun w' => by simp [Tour.depth, hl']
    · exact allLabels_bind _ _ (depth_replaceChamp y r) fun r' hr' =>
        allLabels_combine _ _ fun w' => by simp [Tour.depth, hr']

/-- A replacement makes at most as many comparisons as the depth of the tree. -/
theorem height_replaceChamp_le (y : Option (Fin n)) :
    ∀ T : Tour n, (replaceChamp y T).height ≤ T.depth
  | .leaf _ => by simp [replaceChamp, CTree.height, Tour.depth]
  | .node l r w => by
    have h1 := height_replaceChamp_le y l
    have h2 := height_replaceChamp_le y r
    simp only [replaceChamp, Tour.depth]
    split_ifs
    · have := height_bind_le (replaceChamp y l) (fun l' => combine l' r)
        (allLabels_of_forall (P := fun _ => True) (fun _ => trivial) _)
        (fun l' _ => height_combine_le l' r)
      omega
    · have := height_bind_le (replaceChamp y r) (fun r' => combine l r')
        (allLabels_of_forall (P := fun _ => True) (fun _ => trivial) _)
        (fun r' _ => height_combine_le l r')
      omega

/-- Replacing the champion by `-∞` saves the last match on the path, which is against `-∞`. -/
theorem height_replaceChamp_none :
    ∀ T : Tour n, T.depth = 0 ∨ (replaceChamp none T).height + 1 ≤ T.depth
  | .leaf _ => Or.inl rfl
  | .node l r w => by
    right
    have h1 := height_replaceChamp_le (none : Option (Fin n)) l
    have h2 := height_replaceChamp_le (none : Option (Fin n)) r
    simp only [replaceChamp, Tour.depth]
    split_ifs
    · cases l with
      | leaf x =>
        have := height_combine_zero (.leaf none) r (Or.inl rfl)
        simp [bind, replaceChamp, this]
      | node l1 l2 w1 =>
        have ih := height_replaceChamp_none (.node l1 l2 w1)
        have := height_bind_le (replaceChamp none (.node l1 l2 w1)) (fun l' => combine l' r)
          (allLabels_of_forall (P := fun _ => True) (fun _ => trivial) _)
          (fun l' _ => height_combine_le l' r)
        simp only [Tour.depth] at ih this ⊢
        omega
    · cases r with
      | leaf x =>
        have := height_combine_zero l (.leaf none) (Or.inr rfl)
        simp [bind, replaceChamp, this]
      | node r1 r2 w1 =>
        have ih := height_replaceChamp_none (.node r1 r2 w1)
        have := height_bind_le (replaceChamp none (.node r1 r2 w1)) (fun r' => combine l r')
          (allLabels_of_forall (P := fun _ => True) (fun _ => trivial) _)
          (fun r' _ => height_combine_le l r')
        simp only [Tour.depth] at ih this ⊢
        omega

/-- Replacement keeps the tournament valid and swaps the champion for the new record. -/
theorem valid_replaceChamp (σ : Equiv.Perm (Fin n)) (y : Option (Fin n)) :
    ∀ (T : Tour n) (c : Fin n), T.Valid σ → T.win = some c → T.toList.Nodup →
      ((replaceChamp y T).eval σ).Valid σ ∧
        ((replaceChamp y T).eval σ).toList.Perm (y.toList ++ T.toList.erase c)
  | .leaf x, c, _, hw, _ => by
    have : x = some c := hw
    subst this
    simp [replaceChamp, CTree.eval, Tour.Valid, Tour.toList]
  | .node l r w, c, ⟨hl, hr, hwe⟩, hw, hnd => by
    have hw' : w = some c := hw
    obtain ⟨hndl, hndr, hdis⟩ := List.nodup_append.1 hnd
    simp only [replaceChamp]
    split_ifs with hlw
    · have hlc : l.win = some c := by rw [hlw, hw']
      obtain ⟨hv', hp⟩ := valid_replaceChamp σ y l c hl hlc hndl
      have hmem := Tour.win_mem hl hlc
      rw [eval_bind, eval_combine]
      refine ⟨⟨hv', hr, rfl⟩, ?_⟩
      simp only [Tour.toList]
      rw [List.erase_append_left _ hmem, ← List.append_assoc]
      exact hp.append_right _
    · have hrc : r.win = some c := by
        have h' : Tour.omax σ l.win r.win = some c := by rw [← hwe, hw']
        rcases Tour.omax_eq_some h' with h1 | h1
        · exact absurd (by rw [h1, hw']) hlw
        · exact h1
      obtain ⟨hv', hp⟩ := valid_replaceChamp σ y r c hr hrc hndr
      have hmem := Tour.win_mem hr hrc
      have hnot : c ∉ l.toList := fun hc => hdis c hc c hmem rfl
      rw [eval_bind, eval_combine]
      refine ⟨⟨hl, hv', rfl⟩, ?_⟩
      simp only [Tour.toList]
      rw [List.erase_append_right _ hnot]
      refine (hp.append_left _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

end Tournament

/-! ### Building a tournament and the algorithms -/

section Algorithms

variable {n : ℕ}

/-- Build a knockout tournament on a list of at most `2 ^ k` records, by splitting it at `2 ^ (k-1)`
and playing the winners of the two parts against each other. -/
def buildTour : ℕ → List (Fin n) → CTree n (Tour n)
  | 0, l => .leaf (.leaf l.head?)
  | k + 1, l =>
    if l.drop (2 ^ k) = [] then buildTour k l
    else bind (buildTour k (l.take (2 ^ k))) fun a =>
      bind (buildTour k (l.drop (2 ^ k))) fun b => combine a b

/-- The tournament built has depth at most `k`. -/
theorem buildTour_labels (k : ℕ) : ∀ l : List (Fin n),
    AllLabels (fun T : Tour n => T.depth ≤ k) (buildTour k l) := by
  induction k with
  | zero => intro l; simp [buildTour, AllLabels, Tour.depth]
  | succ k ih =>
    intro l
    simp only [buildTour]
    split_ifs
    · exact AllLabels.mono (fun T h => h.trans (Nat.le_succ k)) (ih l)
    · refine allLabels_bind _ _ (ih _) fun a ha => allLabels_bind _ _ (ih _) fun b hb => ?_
      exact allLabels_combine _ _ fun w => by simp [Tour.depth]; omega

/-- Building a tournament on a nonempty list of at most `2 ^ k` records takes
`length - 1` comparisons at most; the form here has no subtraction. -/
theorem buildTour_height (k : ℕ) : ∀ l : List (Fin n), l.length ≤ 2 ^ k → l ≠ [] →
    (buildTour k l).height + 1 ≤ l.length := by
  induction k with
  | zero =>
    intro l hl hne
    have : 0 < l.length := List.length_pos_iff.2 hne
    simp [buildTour, CTree.height]
    omega
  | succ k ih =>
    intro l hl hne
    simp only [buildTour]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpos : 0 < 2 ^ k := by positivity
    by_cases hd : l.drop (2 ^ k) = []
    · rw [if_pos hd]
      exact ih l (List.drop_eq_nil_iff.1 hd) hne
    · rw [if_neg hd]
      have hlen : 2 ^ k < l.length := by
        by_contra hc
        exact hd (List.drop_eq_nil_iff.2 (not_lt.1 hc))
      have hA := ih (l.take (2 ^ k)) (by simp) (by
        intro h; have h2 := congrArg List.length h; rw [List.length_take] at h2; simp only [List.length_nil] at h2; omega)
      have hB := ih (l.drop (2 ^ k)) (by simp; omega) hd
      have h1 := height_bind_le (buildTour k (l.take (2 ^ k)))
        (fun a => bind (buildTour k (l.drop (2 ^ k))) fun b => combine a b)
        (allLabels_of_forall (P := fun _ => True) (fun _ => trivial) _)
        (fun a _ => by
          have := height_bind_le (buildTour k (l.drop (2 ^ k))) (fun b => combine a b)
            (allLabels_of_forall (P := fun _ => True) (fun _ => trivial) _)
            (fun b _ => height_combine_le a b)
          exact this.trans (by omega : _ ≤ (buildTour k (l.drop (2 ^ k))).height + 1))
      have e1 : (l.take (2 ^ k)).length = 2 ^ k := by simp; omega
      have e2 : (l.drop (2 ^ k)).length = l.length - 2 ^ k := by simp
      omega

/-- The tournament built on `l` has the records of `l` as its leaves, in order, and is valid. -/
theorem buildTour_sem (σ : Equiv.Perm (Fin n)) (k : ℕ) : ∀ l : List (Fin n), l.length ≤ 2 ^ k →
    ((buildTour k l).eval σ).Valid σ ∧ ((buildTour k l).eval σ).toList = l := by
  induction k with
  | zero =>
    intro l hl
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp [buildTour, CTree.eval, Tour.Valid, Tour.toList]
    · simp [buildTour, CTree.eval, Tour.Valid, Tour.toList]
    · simp at hl
  | succ k ih =>
    intro l hl
    simp only [buildTour]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    by_cases hd : l.drop (2 ^ k) = []
    · rw [if_pos hd]
      exact ih l (List.drop_eq_nil_iff.1 hd)
    · rw [if_neg hd]
      obtain ⟨hv1, he1⟩ := ih (l.take (2 ^ k)) (by simp)
      obtain ⟨hv2, he2⟩ := ih (l.drop (2 ^ k)) (by simp; omega)
      rw [eval_bind, eval_bind, eval_combine]
      refine ⟨⟨hv1, hv2, rfl⟩, ?_⟩
      simp only [Tour.toList, he1, he2, List.take_append_drop]

/-- The champion of a tournament, a record (the first one if there is no winner). -/
def Tour.champ [NeZero n] (T : Tour n) : Fin n := T.win.getD 0

/-- Replacement selection: put the next record of the reserve in the place of the champion, one
record after the other. -/
def hsLoop : List (Fin n) → Tour n → CTree n (Tour n)
  | [], T => .leaf T
  | y :: R, T => bind (replaceChamp (some y) T) (hsLoop R)

/-- The loop keeps the depth of the tournament and makes at most `k` comparisons for each record
of the reserve, where `k` bounds the depth. -/
theorem hsLoop_cost (k : ℕ) : ∀ (R : List (Fin n)) (T : Tour n), T.depth ≤ k →
    AllLabels (fun T' : Tour n => T'.depth ≤ k) (hsLoop R T) ∧ (hsLoop R T).height ≤ R.length * k
  | [], T, hT => by simp [hsLoop, AllLabels, hT, CTree.height]
  | y :: R, T, hT => by
    have hd := depth_replaceChamp (some y) T
    have hP : AllLabels (fun T' : Tour n => T'.depth ≤ k) (replaceChamp (some y) T) :=
      AllLabels.mono (fun T' h => h.symm ▸ hT) hd
    refine ⟨allLabels_bind _ _ hP fun T' hT' => (hsLoop_cost k R T' hT').1, ?_⟩
    have := height_bind_le (replaceChamp (some y) T) (hsLoop R) (k := R.length * k) hP
      (fun T' hT' => (hsLoop_cost k R T' hT').2)
    have h2 := height_replaceChamp_le (some y) T
    simp only [hsLoop, List.length_cons, Nat.succ_mul]
    omega

/-- The champion of a tournament with `u + 2` distinct records has at least `u + 1` records
below it, so its key is at least `u + 1`. -/
theorem champ_ge (σ : Equiv.Perm (Fin n)) (u : ℕ) (T : Tour n) (c : Fin n) (hv : T.Valid σ)
    (hw : T.win = some c) (hnd : T.toList.Nodup) (hlen : T.toList.length = u + 2) :
    u + 1 ≤ (σ c : ℕ) := by
  have hmem := Tour.win_mem hv hw
  have hS : (T.toList.erase c).Nodup := hnd.erase c
  have hlenS : (T.toList.erase c).length = u + 1 := by
    rw [List.length_erase_of_mem hmem, hlen]; rfl
  have hc : (T.toList.erase c).toFinset.card ≤ (Finset.range (σ c : ℕ)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (σ x : ℕ))
    · intro x hx
      have hx' := List.mem_toFinset.1 hx
      have hne : x ≠ c := ((hnd.mem_erase_iff).1 hx').1
      have hin : x ∈ T.toList := ((hnd.mem_erase_iff).1 hx').2
      have hle := Tour.le_win hv hw x hin
      have : σ x ≠ σ c := fun h => hne (σ.injective h)
      simpa using lt_of_le_of_ne hle this
    · intro x _ y _ hxy
      exact σ.injective (Fin.ext hxy)
  rw [List.toFinset_card_of_nodup hS, hlenS, Finset.card_range] at hc
  exact hc

/-- The invariant of replacement selection, for an input `σ`. The tournament `T` holds `u + 2`
records, `R` is the reserve, and `D` the discarded records, whose keys are all at least `u + 1`. -/
theorem hsLoop_sem (σ : Equiv.Perm (Fin n)) (u : ℕ) :
    ∀ (R : List (Fin n)) (T : Tour n) (D : List (Fin n)),
    T.Valid σ → T.toList.length = u + 2 → (T.toList ++ R ++ D).Perm (List.finRange n) →
    (∀ d ∈ D, u + 1 ≤ (σ d : ℕ)) →
    ∃ D' : List (Fin n), ((hsLoop R T).eval σ).Valid σ ∧
      ((hsLoop R T).eval σ).toList.length = u + 2 ∧
      (((hsLoop R T).eval σ).toList ++ D').Perm (List.finRange n) ∧
      (∀ d ∈ D', u + 1 ≤ (σ d : ℕ)) ∧ D'.length = D.length + R.length
  | [], T, D, hv, hlen, hperm, hD => ⟨D, by simp only [hsLoop, CTree.eval]; exact ⟨hv, hlen, by simpa using hperm, hD, by simp⟩⟩
  | y :: R, T, D, hv, hlen, hperm, hD => by
    have hnd : T.toList.Nodup :=
      ((hperm.nodup_iff.2 (List.nodup_finRange n)).sublist
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
    have hne : T.toList ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    obtain ⟨c, hc⟩ := Tour.win_ne_none hv hne
    have hcge := champ_ge σ u T c hv hc hnd hlen
    have hmem := Tour.win_mem hv hc
    obtain ⟨hv1, hp1⟩ := valid_replaceChamp σ (some y) T c hv hc hnd
    have hlen1 : ((replaceChamp (some y) T).eval σ).toList.length = u + 2 := by
      rw [hp1.length_eq]
      simp [List.length_erase_of_mem hmem, hlen]
    have hperm1 : (((replaceChamp (some y) T).eval σ).toList ++ R ++ c :: D).Perm
        (List.finRange n) := by
      have hcons : T.toList.Perm (c :: T.toList.erase c) := List.perm_cons_erase hmem
      have key : (((replaceChamp (some y) T).eval σ).toList ++ R ++ c :: D).Perm
          (T.toList ++ y :: R ++ D) := by
        rw [List.perm_iff_count]
        intro a
        have e1 := List.perm_iff_count.1 hp1 a
        have e2 := List.perm_iff_count.1 hcons a
        simp only [List.count_append, List.count_cons, Option.toList_some,
          List.count_nil, List.count_erase] at e1 e2 ⊢
        omega
      exact key.trans hperm
    obtain ⟨D', h1, h2, h3, h4, h5⟩ := hsLoop_sem σ u R _ (c :: D) hv1 hlen1 hperm1 (by
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hcge
      · exact hD d hd)
    refine ⟨D', ?_⟩
    simp only [hsLoop, eval_bind]
    exact ⟨h1, h2, h3, h4, by simp at h5 ⊢; omega⟩

/-- Replacement selection for the `t`-th largest, `t = s + 2`, of `n = s + u + 2` records: a
tournament on `m = u + 2` records, built with depth `k`, then the `s` other records, one at a
time in place of the champion, and finally the champion is replaced by `-∞`. The champion of
the result is the answer. -/
def hs [NeZero n] (k m : ℕ) (L : List (Fin n)) : CTree n (Fin n) :=
  bind (buildTour k (L.take m)) fun T => bind (hsLoop (L.drop m) T) fun T' =>
    bind (replaceChamp none T') fun T'' => .leaf T''.champ

end Algorithms

section Bounds

variable {n : ℕ}

/-- Correctness of replacement selection: for `n = s + u + 2` records the algorithm `hs` selects the
`(s + 2)`-th largest. At the end, the `s + 1` discarded records are exactly the `s + 1` largest. -/
theorem hs_selects [NeZero n] (s u : ℕ) (hn : n = s + u + 2) :
    Selects (s + 2) (hs (Nat.clog 2 (u + 2)) (u + 2) (List.finRange n)) := by
  intro σ
  have hle : u + 2 ≤ 2 ^ (Nat.clog 2 (u + 2)) := Nat.le_pow_clog (by norm_num) _
  have hlenT : ((List.finRange n).take (u + 2)).length = u + 2 := by simp; omega
  obtain ⟨hv0, he0⟩ := buildTour_sem σ (Nat.clog 2 (u + 2)) ((List.finRange n).take (u + 2))
    (by omega)
  have hlen0 : ((buildTour (Nat.clog 2 (u + 2)) ((List.finRange n).take (u + 2))).eval σ
      ).toList.length = u + 2 := by rw [he0, hlenT]
  have hperm0 : (((buildTour (Nat.clog 2 (u + 2)) ((List.finRange n).take (u + 2))).eval σ
      ).toList ++ (List.finRange n).drop (u + 2) ++ ([] : List (Fin n))).Perm
      (List.finRange n) := by
    rw [he0]; simp
  obtain ⟨D', hv1, hlen1, hperm1, hD1, hDl⟩ := hsLoop_sem σ u _ _ [] hv0 hlen0 hperm0
    (by simp)
  have hDl' : D'.length = s := by
    rw [hDl]; simp; omega
  simp only [hs, eval_bind, CTree.eval]
  generalize (hsLoop ((List.finRange n).drop (u + 2))
    ((buildTour (Nat.clog 2 (u + 2)) ((List.finRange n).take (u + 2))).eval σ)).eval σ = T1
    at hv1 hlen1 hperm1 ⊢
  have hnd1 : T1.toList.Nodup :=
    (hperm1.nodup_iff.2 (List.nodup_finRange n)).sublist (List.sublist_append_left _ _)
  obtain ⟨c, hc⟩ := Tour.win_ne_none hv1 (by intro h; rw [h] at hlen1; simp at hlen1)
  have hcge := champ_ge σ u T1 c hv1 hc hnd1 hlen1
  have hmem := Tour.win_mem hv1 hc
  obtain ⟨hv2, hp2⟩ := valid_replaceChamp σ none T1 c hv1 hc hnd1
  generalize (replaceChamp none T1).eval σ = T2 at hv2 hp2 ⊢
  have hlen2 : T2.toList.length = u + 1 := by
    rw [hp2.length_eq]; simp [List.length_erase_of_mem hmem, hlen1]
  obtain ⟨z, hz⟩ := Tour.win_ne_none hv2 (by intro h; rw [h] at hlen2; simp at hlen2)
  have hperm2 : (T2.toList ++ (c :: D')).Perm (List.finRange n) := by
    have hcons : T1.toList.Perm (c :: T1.toList.erase c) := List.perm_cons_erase hmem
    have key : (T2.toList ++ (c :: D')).Perm (T1.toList ++ D') := by
      rw [List.perm_iff_count]
      intro a
      have e1 := List.perm_iff_count.1 hp2 a
      have e2 := List.perm_iff_count.1 hcons a
      simp only [List.count_append, List.count_cons, Option.toList_none, List.count_nil] at e1 e2 ⊢
      omega
    exact key.trans hperm1
  have hnd2 := hperm2.nodup_iff.2 (List.nodup_finRange n)
  obtain ⟨_, hnd3, hdis⟩ := List.nodup_append.1 hnd2
  have hDall : ∀ d ∈ c :: D', u + 1 ≤ (σ d : ℕ) := by
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hcge
    · exact hD1 d hd
  have hzmem := Tour.win_mem hv2 hz
  have hzle := Tour.le_win hv2 hz
  have hu : u < n := by omega
  have hge : u ≤ (σ z : ℕ) := by
    have hm : σ.symm ⟨u, hu⟩ ∈ T2.toList ++ (c :: D') :=
      hperm2.mem_iff.2 (List.mem_finRange _)
    rcases List.mem_append.1 hm with h | h
    · have := hzle _ h
      simpa [Fin.le_def] using this
    · have := hDall _ h
      simp at this
  have hle : (σ z : ℕ) ≤ u := by
    by_contra hgt
    push_neg at hgt
    have hsub : (c :: D').toFinset ⊆ Finset.univ.filter (fun x : Fin n => u + 1 ≤ (σ x : ℕ)) := by
      intro x hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hDall x (List.mem_toFinset.1 hx)⟩
    have hcard1 : (c :: D').toFinset.card = s + 1 := by
      rw [List.toFinset_card_of_nodup hnd3]; simp [hDl']
    have hcard2 : (Finset.univ.filter (fun x : Fin n => u + 1 ≤ (σ x : ℕ))).card ≤ s + 1 := by
      have := Finset.card_le_card_of_injOn (fun x : Fin n => (σ x : ℕ))
        (s := Finset.univ.filter (fun x : Fin n => u + 1 ≤ (σ x : ℕ)))
        (t := Finset.Ico (u + 1) n) (by
          intro x hx
          have := (Finset.mem_filter.1 hx).2
          exact Finset.mem_Ico.2 ⟨this, (σ x).isLt⟩) (by
          intro x _ y _ hxy
          exact σ.injective (Fin.ext hxy))
      simp only [Nat.card_Ico] at this
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hzin : z ∈ Finset.univ.filter (fun x : Fin n => u + 1 ≤ (σ x : ℕ)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    rw [← heq] at hzin
    exact hdis z hzmem z (List.mem_toFinset.1 hzin) rfl
  have hchamp : T2.champ = z := by simp [Tour.champ, hz]
  rw [hchamp]
  omega

/-- The cost of replacement selection: `u + (s + 1) ⌈lg (u + 2)⌉` comparisons at most. -/
theorem hs_height [NeZero n] (s u : ℕ) (hn : n = s + u + 2) :
    (hs (Nat.clog 2 (u + 2)) (u + 2) (List.finRange n)).height ≤
      u + (s + 1) * Nat.clog 2 (u + 2) := by
  have hk : 0 < Nat.clog 2 (u + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hle : u + 2 ≤ 2 ^ (Nat.clog 2 (u + 2)) := Nat.le_pow_clog (by norm_num) _
  have hlenT : ((List.finRange n).take (u + 2)).length = u + 2 := by simp; omega
  have hlenR : ((List.finRange n).drop (u + 2)).length = s := by simp; omega
  have hb := buildTour_height (Nat.clog 2 (u + 2)) ((List.finRange n).take (u + 2))
    (by omega) (by intro h; rw [h] at hlenT; simp at hlenT)
  have hbl := buildTour_labels (n := n) (Nat.clog 2 (u + 2)) ((List.finRange n).take (u + 2))
  have inner : ∀ T : Tour n, T.depth ≤ Nat.clog 2 (u + 2) →
      (bind (hsLoop ((List.finRange n).drop (u + 2)) T) fun T' =>
        bind (replaceChamp none T') fun T'' => (CTree.leaf T''.champ : CTree n (Fin n))).height ≤
      s * Nat.clog 2 (u + 2) + (Nat.clog 2 (u + 2) - 1) := by
    intro T hT
    obtain ⟨hl1, hl2⟩ := hsLoop_cost (Nat.clog 2 (u + 2)) ((List.finRange n).drop (u + 2)) T hT
    rw [hlenR] at hl2
    have := height_bind_le (hsLoop ((List.finRange n).drop (u + 2)) T)
      (fun T' => bind (replaceChamp none T') fun T'' => (CTree.leaf T''.champ : CTree n (Fin n)))
      (k := Nat.clog 2 (u + 2) - 1) hl1 (fun T' hT' => by
        have h1 := height_bind_le (replaceChamp none T')
          (fun T'' => (CTree.leaf T''.champ : CTree n (Fin n))) (k := 0)
          (allLabels_of_forall (P := fun _ => True) (fun _ => trivial) _)
          (fun _ _ => by simp [CTree.height])
        have h2 := height_replaceChamp_le (none : Option (Fin n)) T'
        have h3 := height_replaceChamp_none T'
        omega)
    omega
  have := height_bind_le (buildTour (Nat.clog 2 (u + 2)) ((List.finRange n).take (u + 2)))
    (fun T => bind (hsLoop ((List.finRange n).drop (u + 2)) T) fun T' =>
        bind (replaceChamp none T') fun T'' => (CTree.leaf T''.champ : CTree n (Fin n)))
    hbl (fun T hT => inner T hT)
  unfold hs
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- There is a selecting tree of the height of the bound of Hadian and Sobel. -/
theorem exists_tree_hs (s u : ℕ) :
    ∃ t : CTree (s + u + 2) (Fin (s + u + 2)), Selects (s + 2) t ∧
      t.height ≤ u + (s + 1) * Nat.clog 2 (u + 2) := by
  haveI : NeZero (s + u + 2) := ⟨by omega⟩
  exact ⟨_, hs_selects s u rfl, hs_height s u rfl⟩

/-- The bound of Hadian and Sobel, Eq. (11), for `n = s + u + 2` and `t = s + 2`: then
`n - t = u` and `n + 2 - t = u + 2`. -/
theorem V_le_hs (s u : ℕ) :
    V (s + u + 2) (s + 2) ≤ u + (s + 1) * Nat.clog 2 (u + 2) := by
  haveI : NeZero (s + u + 2) := ⟨by omega⟩
  exact (V_le (hs_selects s u rfl)).trans (hs_height s u rfl)

/-- The same bound with `t` replaced by `n + 1 - t = u + 1`. -/
theorem V_le_hs_symm (s u : ℕ) :
    V (s + u + 2) (u + 1) ≤ u + (s + 1) * Nat.clog 2 (u + 2) := by
  rw [V_symm (r := u + 1) (s := s + 2) (by omega)]
  exact V_le_hs s u

/-- The upper half of Theorem S: `V_2(n) ≤ n - 2 + ⌈lg n⌉`, written for `n = u + 2`. -/
theorem V_two_le (u : ℕ) : V (u + 2) 2 ≤ u + Nat.clog 2 (u + 2) := by
  simpa using V_le_hs 0 u

/-- The median of five elements in six comparisons: `V_3(5) ≤ 6`. -/
theorem V_three_five_le : V 5 3 ≤ 6 := by
  have h := V_le_hs 1 2
  have hc : Nat.clog 2 4 = 2 := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num]; exact Nat.clog_pow 2 2 (by norm_num)
  norm_num [hc] at h
  exact h

end Bounds

/-! ### The maximum -/

section Maximum

variable {n : ℕ}

/-- A knockout tournament on all the records, and its champion. -/
def maxTree [NeZero n] : CTree n (Fin n) :=
  bind (buildTour (Nat.clog 2 n) (List.finRange n)) fun T => .leaf T.champ

theorem maxTree_selects [NeZero n] : Selects 1 (maxTree : CTree n (Fin n)) := by
  intro σ
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hle : n ≤ 2 ^ (Nat.clog 2 n) := Nat.le_pow_clog (by norm_num) _
  obtain ⟨hv, he⟩ := buildTour_sem σ (Nat.clog 2 n) (List.finRange n) (by simpa using hle)
  simp only [maxTree, eval_bind, CTree.eval]
  generalize (buildTour (Nat.clog 2 n) (List.finRange n)).eval σ = T at hv he
  obtain ⟨z, hz⟩ := Tour.win_ne_none hv (by
    rw [he]; intro h; have := congrArg List.length h; simp at this; omega)
  have hchamp : T.champ = z := by simp [Tour.champ, hz]
  rw [hchamp]
  have hge : n - 1 ≤ (σ z : ℕ) := by
    have hm : σ.symm ⟨n - 1, by omega⟩ ∈ T.toList := by rw [he]; exact List.mem_finRange _
    have := Tour.le_win hv hz _ hm
    simpa [Fin.le_def] using this
  have := (σ z).isLt
  omega

theorem maxTree_height [NeZero n] : (maxTree : CTree n (Fin n)).height + 1 ≤ n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hle : n ≤ 2 ^ (Nat.clog 2 n) := Nat.le_pow_clog (by norm_num) _
  have hb := buildTour_height (Nat.clog 2 n) (List.finRange n) (by simpa using hle) (by
    intro h; have := congrArg List.length h; simp at this; omega)
  have := height_bind_le (buildTour (Nat.clog 2 n) (List.finRange n))
    (fun T => (CTree.leaf T.champ : CTree n (Fin n)))
    (allLabels_of_forall (P := fun _ => True) (fun _ => trivial) _)
    (fun _ _ => by simp [CTree.height]) (k := 0)
  simp only [List.length_finRange] at hb
  unfold maxTree
  omega

/-- Eq. (5): `V_1(n) = n - 1`, written for `n + 1` records. -/
theorem V_one (n : ℕ) : V (n + 1) 1 = n := by
  haveI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  apply le_antisymm
  · have := V_le (maxTree_selects (n := n + 1))
    have := maxTree_height (n := n + 1)
    omega
  · have := le_V (n := n + 1) (r := 1) (b := n) ⟨maxTree, maxTree_selects⟩ (fun t ht => by
      have := ht.height_ge
      omega)
    exact this

/-- By Eq. (1), the same count for the smallest: `V_n(n) = n - 1`, written for `n + 1` records. -/
theorem V_last (n : ℕ) : V (n + 1) (n + 1) = n := by
  rw [V_symm (r := n + 1) (s := 1) (by omega)]
  exact V_one n

end Maximum

end TAOCP.S5_3_3
