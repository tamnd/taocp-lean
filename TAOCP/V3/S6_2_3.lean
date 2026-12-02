/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 6.2.3: Balanced trees

A binary tree (`BTree`) has a label at each internal node. Its `size` is the number of internal nodes, its `height` is the length of a longest path from the root down to an empty subtree, and `inorder` lists the labels in symmetric order. A tree is balanced (`IsBalanced`) when at every node the heights of the two subtrees differ by at most one. The Fibonacci trees (`fibTree`) are the balanced trees of the fewest nodes for their height.

The file proves Theorem A on the height of balanced trees: a balanced tree of height `h` has at least `F (h + 2) - 1` internal nodes (`fib_le_size_succ`), the Fibonacci tree attains this (`size_fibTree_succ`, `theorem_A`), and so the height of a balanced tree with `n` nodes is below `log_φ (n + 2) + log_φ √5 - 2` (`height_lt_logb`), where `log_φ √5 - 2 = -0.3277...`. The upper bound `n + 1 ≤ 2 ^ h` is `size_succ_le_two_pow`.

Insertion with rebalancing (`ins`, Algorithm A written as a pure function) uses single and double rotations (`balL`, `balR`). The rotations keep the in-order sequence and the balance (`balL_inorder`, `balL_spec`, and the mirror versions). Insertion keeps the tree balanced, grows the height by at most one, keeps the tree sorted in symmetric order, and adds exactly the new key to the set of keys (`ins_spec`, `ins_inorder_sorted`, `mem_inorder_ins`, `ins_correct`).

The balance factors are not stored in the nodes. The rebalancing step compares heights, which gives the same trees as the balance factors of the book. The cost of the algorithm (the number of rotations, at most two per insertion) is not counted here. The statement that the tree grows by one level exactly when the last unbalanced node on the search path is the root, deletion, concatenation and splitting, weight-balanced trees and 2-3 trees are left out.
-/

open Real

namespace TAOCP.S6_2_3

/-- A binary tree with a label at each internal node. -/
inductive BTree (α : Type*) where
  /-- The empty tree. -/
  | nil : BTree α
  /-- A node with a left subtree, a label and a right subtree. -/
  | node : BTree α → α → BTree α → BTree α

namespace BTree

variable {α : Type*}

/-- The number of internal nodes. -/
def size : BTree α → ℕ
  | nil => 0
  | node l _ r => size l + size r + 1

/-- The height: zero for the empty tree, otherwise one more than the larger subtree height. -/
def height : BTree α → ℕ
  | nil => 0
  | node l _ r => max (height l) (height r) + 1

/-- The labels in symmetric order. -/
def inorder : BTree α → List α
  | nil => []
  | node l x r => inorder l ++ x :: inorder r

/-- Balanced (AVL) trees: at every node the subtree heights differ by at most one. -/
def IsBalanced : BTree α → Prop
  | nil => True
  | node l _ r => IsBalanced l ∧ IsBalanced r ∧ height l ≤ height r + 1 ∧ height r ≤ height l + 1

/-- Balance is decidable. -/
def decBalanced : (t : BTree α) → Decidable (IsBalanced t)
  | nil => isTrue trivial
  | node l x r =>
    haveI := decBalanced l
    haveI := decBalanced r
    by simp only [IsBalanced]; infer_instance

instance (t : BTree α) : Decidable (IsBalanced t) := decBalanced t

/-- The internal path length: the sum of the depths of the internal nodes, the root at depth 0. -/
def ipl : BTree α → ℕ
  | nil => 0
  | node l _ r => ipl l + ipl r + size l + size r

/-- The Fibonacci tree of height `n`: the empty tree, one node, and then a root whose left subtree
is the Fibonacci tree of height `n + 1` and whose right subtree is the one of height `n`. In the
book's numbering it is the Fibonacci tree of order `n + 1`. -/
def fibTree : ℕ → BTree Unit
  | 0 => nil
  | 1 => node nil () nil
  | n + 2 => node (fibTree (n + 1)) () (fibTree n)

/-- The perfect tree of height `n`. -/
def perfect : ℕ → BTree Unit
  | 0 => nil
  | n + 1 => node (perfect n) () (perfect n)

/-- The number of internal nodes whose balance factor is not zero, that is, whose two subtrees have
different heights. -/
def unbalancedCount : BTree α → ℕ
  | nil => 0
  | node l _ r => unbalancedCount l + unbalancedCount r + if height l = height r then 0 else 1

/-- The list of balance factors, one per node, read in symmetric order. A factor is the right
height minus the left height, computed in `ℤ` so that it can be negative. -/
def bfList : BTree α → List ℤ
  | nil => []
  | node l _ r => bfList l ++ ((height r : ℤ) - height l) :: bfList r

/-- The weight of a tree: its number of external nodes, which is its size plus one. -/
def weight (t : BTree α) : ℕ := size t + 1

/-- The strengthened weight condition `1/2 < left weight / right weight < 2` at every node, written
by cross multiplication of the positive weights. -/
def WeightBalanced2 : BTree α → Prop
  | nil => True
  | node l _ r =>
    WeightBalanced2 l ∧ WeightBalanced2 r ∧ weight r < 2 * weight l ∧ weight l < 2 * weight r

end BTree

open BTree

/-! ### Theorem A: the height of a balanced tree -/

section TheoremA

variable {α : Type*}

/-- The Fibonacci recurrence in the form used below. -/
theorem fib_rec4 (m : ℕ) : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) :=
  Nat.fib_add_two (n := m + 2)

/-- The Fibonacci recurrence step: two subtrees of heights differing by at most one. -/
theorem fib_step (a b : ℕ) (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    Nat.fib (max a b + 1 + 2) ≤ Nat.fib (a + 2) + Nat.fib (b + 2) := by
  obtain rfl | rfl | rfl : a = b ∨ a = b + 1 ∨ b = a + 1 := by omega
  · rw [max_self]
    show Nat.fib (a + 3) ≤ _
    have e : Nat.fib (a + 3) = Nat.fib (a + 1) + Nat.fib (a + 2) := Nat.fib_add_two (n := a + 1)
    have := Nat.fib_mono (show a + 1 ≤ a + 2 by omega)
    omega
  · rw [max_eq_left (by omega)]
    show Nat.fib (b + 4) ≤ Nat.fib (b + 3) + Nat.fib (b + 2)
    have := fib_rec4 b
    omega
  · rw [max_eq_right (by omega)]
    show Nat.fib (a + 4) ≤ Nat.fib (a + 2) + Nat.fib (a + 3)
    have := fib_rec4 a
    omega

/-- A balanced tree of height `h` has at least `F (h + 2) - 1` internal nodes, written without
subtraction. -/
theorem fib_le_size_succ : ∀ t : BTree α, IsBalanced t → Nat.fib (height t + 2) ≤ size t + 1
  | nil, _ => by simp [height, size]
  | node l x r, h => by
    obtain ⟨hl, hr, h1, h2⟩ := h
    have := fib_step _ _ h1 h2
    have := fib_le_size_succ l hl
    have := fib_le_size_succ r hr
    simp only [height, size]
    omega

/-- A binary tree of height `h` has fewer than `2 ^ h` internal nodes. -/
theorem size_succ_le_two_pow : ∀ t : BTree α, size t + 1 ≤ 2 ^ height t
  | nil => by simp [height, size]
  | node l x r => by
    have h1 := size_succ_le_two_pow l
    have h2 := size_succ_le_two_pow r
    have h3 : 2 ^ height l ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : 2 ^ height r ≤ 2 ^ max (height l) (height r) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [height, size, pow_succ]
    omega

/-- The Fibonacci tree of height `n` is balanced, has height `n` and `F (n + 2) - 1` nodes. -/
theorem fibTree_spec (n : ℕ) :
    (IsBalanced (fibTree n) ∧ height (fibTree n) = n ∧ size (fibTree n) + 1 = Nat.fib (n + 2)) ∧
    (IsBalanced (fibTree (n + 1)) ∧ height (fibTree (n + 1)) = n + 1 ∧
      size (fibTree (n + 1)) + 1 = Nat.fib (n + 3)) := by
  induction n with
  | zero => simp [fibTree, IsBalanced, height, size, Nat.fib_add_two]
  | succ n ih =>
    obtain ⟨⟨b0, h0, s0⟩, b1, h1, s1⟩ := ih
    have e : fibTree (n + 2) = node (fibTree (n + 1)) () (fibTree n) := rfl
    have key := fib_rec4 n
    refine ⟨⟨b1, h1, s1⟩, ?_, ?_, ?_⟩
    · rw [e]
      exact ⟨b1, b0, by omega, by omega⟩
    · rw [e]
      simp only [height]
      omega
    · rw [e]
      simp only [size]
      show _ = Nat.fib (n + 4)
      omega

/-- The Fibonacci tree is balanced. -/
theorem balanced_fibTree (n : ℕ) : IsBalanced (fibTree n) := (fibTree_spec n).1.1

/-- The Fibonacci tree of height `n` has height `n`. -/
theorem height_fibTree (n : ℕ) : height (fibTree n) = n := (fibTree_spec n).1.2.1

/-- The Fibonacci tree of height `n` has `F (n + 2) - 1` internal nodes, written without
subtraction. -/
theorem size_fibTree_succ (n : ℕ) : size (fibTree n) + 1 = Nat.fib (n + 2) :=
  (fibTree_spec n).1.2.2

/-- Theorem A, the node count. For each height `h`, every balanced tree of height `h` has at least
`F (h + 2) - 1` internal nodes, and the Fibonacci tree of height `h` is a balanced tree of height
`h` with exactly that many. The subtraction `F (h + 2) - 1` does not truncate, since
`F (h + 2) ≥ 1`. -/
theorem theorem_A (h : ℕ) :
    IsLeast {s : ℕ | ∃ t : BTree Unit, IsBalanced t ∧ height t = h ∧ size t = s}
      (Nat.fib (h + 2) - 1) := by
  have hpos : 0 < Nat.fib (h + 2) := Nat.fib_pos.mpr (by omega)
  refine ⟨⟨fibTree h, balanced_fibTree h, height_fibTree h, ?_⟩, ?_⟩
  · have := size_fibTree_succ h
    omega
  · rintro s ⟨t, bt, ht, rfl⟩
    have := fib_le_size_succ t bt
    rw [ht] at this
    omega

/-- Theorem A, the power bound: `φ ^ (h + 2) < √5 * (n + 2)` for a balanced tree of height `h`
with `n` internal nodes. -/
theorem goldenRatio_pow_lt (t : BTree α) (bt : IsBalanced t) :
    goldenRatio ^ (height t + 2) < √5 * ((size t : ℝ) + 2) := by
  have hF : (Nat.fib (height t + 2) : ℝ) ≤ (size t : ℝ) + 1 := by exact_mod_cast fib_le_size_succ t bt
  have hc := Real.coe_fib_eq (height t + 2)
  have h5 : (0 : ℝ) < √5 := by positivity
  have h51 : (1 : ℝ) < √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpsi : goldenConj ^ (height t + 2) < 1 := by
    have h1 : |goldenConj ^ (height t + 2)| < 1 := by
      rw [abs_pow]
      apply pow_lt_one₀ (abs_nonneg _) _ (by omega)
      rw [abs_lt]
      exact ⟨neg_one_lt_goldenConj, by linarith [goldenConj_neg]⟩
    exact lt_of_le_of_lt (le_abs_self _) h1
  have : goldenRatio ^ (height t + 2) = √5 * Nat.fib (height t + 2) + goldenConj ^ (height t + 2) := by
    rw [hc]; field_simp; ring
  rw [this]
  nlinarith

/-- Theorem A, the logarithmic bound: a balanced tree with `n` internal nodes has height below
`log_φ (n + 2) + log_φ √5 - 2`. The constant `log_φ √5 - 2` is `-0.3277...`. -/
theorem height_lt_logb (t : BTree α) (bt : IsBalanced t) :
    (height t : ℝ) < logb goldenRatio ((size t : ℝ) + 2) + logb goldenRatio (√5) - 2 := by
  have h := goldenRatio_pow_lt t bt
  have hb : 1 < goldenRatio := one_lt_goldenRatio
  have h5 : (0 : ℝ) < √5 := by positivity
  have hn : (0 : ℝ) < (size t : ℝ) + 2 := by positivity
  have := Real.logb_lt_logb hb (by positivity) h
  rw [Real.logb_pow, Real.logb_mul h5.ne' hn.ne', Real.logb_self_eq_one hb] at this
  push_cast at this
  linarith

end TheoremA

/-! ### Perfect trees and the strengthened weight condition -/

/-- The perfect tree of height `n` has weight `2 ^ n`. -/
theorem weight_perfect (n : ℕ) : weight (perfect n) = 2 ^ n := by
  induction n with
  | zero => simp [perfect, weight, size]
  | succ n ih =>
    simp only [weight, perfect, size] at *
    rw [pow_succ]
    omega

/-- Perfect trees satisfy the strengthened weight condition. -/
theorem weightBalanced2_perfect (n : ℕ) : WeightBalanced2 (perfect n) := by
  induction n with
  | zero => simp [perfect, WeightBalanced2]
  | succ n ih =>
    simp only [perfect, WeightBalanced2, weight_perfect]
    have : 0 < 2 ^ n := by positivity
    exact ⟨ih, ih, by omega, by omega⟩

/-- A tree that satisfies the strengthened weight condition is perfect. -/
theorem eq_perfect_of_weightBalanced2 :
    ∀ t : BTree Unit, WeightBalanced2 t → ∃ n, t = perfect n
  | nil, _ => ⟨0, rfl⟩
  | node l x r, h => by
    obtain ⟨hl, hr, h1, h2⟩ := h
    obtain ⟨a, rfl⟩ := eq_perfect_of_weightBalanced2 l hl
    obtain ⟨b, rfl⟩ := eq_perfect_of_weightBalanced2 r hr
    rw [weight_perfect, weight_perfect] at h1 h2
    have hab : a = b := by
      have e1 : 2 ^ b < 2 ^ (a + 1) := by rw [pow_succ]; omega
      have e2 : 2 ^ a < 2 ^ (b + 1) := by rw [pow_succ]; omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp e1
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp e2
      omega
    subst hab
    exact ⟨a + 1, by cases x; rfl⟩

/-! ### Rotations and Algorithm A -/

namespace BTree

variable {α : Type*}

/-- Rebalance a node whose left subtree may be two higher than the right one: a single rotation
when the outer grandchild is at least as high as the inner one, a double rotation otherwise. -/
def balL (l : BTree α) (x : α) (r : BTree α) : BTree α :=
  if height r + 2 ≤ height l then
    match l with
    | nil => node l x r
    | node a y b =>
      if height b ≤ height a then node a y (node b x r)
      else
        match b with
        | nil => node l x r
        | node b1 z b2 => node (node a y b1) z (node b2 x r)
  else node l x r

/-- The mirror image of `balL`: the right subtree may be two higher than the left one. -/
def balR (l : BTree α) (x : α) (r : BTree α) : BTree α :=
  if height l + 2 ≤ height r then
    match r with
    | nil => node l x r
    | node b y c =>
      if height b ≤ height c then node (node l x b) y c
      else
        match b with
        | nil => node l x r
        | node b1 z b2 => node (node l x b1) z (node b2 y c)
  else node l x r

/-- Algorithm A as a pure function: insert `x` into a search tree, rebalancing on the way back.
A key that is already present is left alone. -/
def ins [LinearOrder α] (x : α) : BTree α → BTree α
  | nil => node nil x nil
  | node l y r =>
    if x < y then balL (ins x l) y r
    else if y < x then balR l y (ins x r)
    else node l y r

/-- A binary search tree: the labels are strictly increasing in symmetric order. -/
def IsBST [LT α] (t : BTree α) : Prop := (inorder t).Pairwise (· < ·)

end BTree

section Rotations

variable {α : Type*}

theorem balL_nil_left (x : α) (r : BTree α) : balL nil x r = node nil x r := by
  simp [balL, height]

/-- The rebalancing step on the left keeps the in-order sequence. -/
theorem balL_inorder (l : BTree α) (x : α) (r : BTree α) :
    inorder (balL l x r) = inorder l ++ x :: inorder r := by
  by_cases hc : height r + 2 ≤ height l
  · cases l with
    | nil => simp [height] at hc
    | node a y b =>
      by_cases hd : height b ≤ height a
      · simp [balL, hc, hd, inorder]
      · cases b with
        | nil => simp [height] at hd
        | node b1 z b2 => simp [balL, hc, hd, inorder]
  · simp [balL, hc, inorder]

/-- The rebalancing step on the right keeps the in-order sequence. -/
theorem balR_inorder (l : BTree α) (x : α) (r : BTree α) :
    inorder (balR l x r) = inorder l ++ x :: inorder r := by
  by_cases hc : height l + 2 ≤ height r
  · cases r with
    | nil => simp [height] at hc
    | node b y c =>
      by_cases hd : height b ≤ height c
      · simp [balR, hc, hd, inorder]
      · cases b with
        | nil => simp [height] at hd
        | node b1 z b2 => simp [balR, hc, hd, inorder]
  · simp [balR, hc, inorder]

/-- Invariants of the left rebalancing step. If the subtrees are balanced and the left one is at
most two higher than the right one, and the right one at most one higher than the left one, the
result is balanced, its height is the larger subtree height plus 0 or 1, and plus exactly 1 when
no rotation is needed. -/
theorem balL_spec (l : BTree α) (x : α) (r : BTree α) (hl : IsBalanced l) (hr : IsBalanced r)
    (h1 : height l ≤ height r + 2) (h2 : height r ≤ height l + 1) :
    IsBalanced (balL l x r) ∧ max (height l) (height r) ≤ height (balL l x r) ∧
      height (balL l x r) ≤ max (height l) (height r) + 1 ∧
      (height l ≤ height r + 1 → height (balL l x r) = max (height l) (height r) + 1) := by
  by_cases hc : height r + 2 ≤ height l
  · cases l with
    | nil => simp [height] at hc
    | node a y b =>
      obtain ⟨ba, bb, hab1, hab2⟩ := hl
      by_cases hd : height b ≤ height a
      · have e : balL (node a y b) x r = node a y (node b x r) := by simp [balL, hc, hd]
        rw [e]
        simp only [height, IsBalanced] at *
        refine ⟨⟨ba, ⟨bb, hr, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, by omega⟩
      · cases b with
        | nil => simp [height] at hd
        | node b1 z b2 =>
          obtain ⟨bb1, bb2, hb1, hb2⟩ := bb
          have e : balL (node a y (node b1 z b2)) x r =
              node (node a y b1) z (node b2 x r) := by simp [balL, hc, hd]
          rw [e]
          simp only [height, IsBalanced] at *
          refine ⟨⟨⟨ba, bb1, by omega, by omega⟩, ⟨bb2, hr, by omega, by omega⟩, by omega,
            by omega⟩, by omega, by omega, by omega⟩
  · have e : balL l x r = node l x r := by simp [balL, hc]
    rw [e]
    simp only [height, IsBalanced]
    refine ⟨⟨hl, hr, by omega, by omega⟩, by omega, by omega, fun _ => by simp⟩

/-- Invariants of the right rebalancing step, the mirror image of `balL_spec`. -/
theorem balR_spec (l : BTree α) (x : α) (r : BTree α) (hl : IsBalanced l) (hr : IsBalanced r)
    (h1 : height r ≤ height l + 2) (h2 : height l ≤ height r + 1) :
    IsBalanced (balR l x r) ∧ max (height l) (height r) ≤ height (balR l x r) ∧
      height (balR l x r) ≤ max (height l) (height r) + 1 ∧
      (height r ≤ height l + 1 → height (balR l x r) = max (height l) (height r) + 1) := by
  by_cases hc : height l + 2 ≤ height r
  · cases r with
    | nil => simp [height] at hc
    | node b y c =>
      obtain ⟨bb, bc, hbc1, hbc2⟩ := hr
      by_cases hd : height b ≤ height c
      · have e : balR l x (node b y c) = node (node l x b) y c := by simp [balR, hc, hd]
        rw [e]
        simp only [height, IsBalanced] at *
        refine ⟨⟨⟨hl, bb, by omega, by omega⟩, bc, by omega, by omega⟩, by omega, by omega, by omega⟩
      · cases b with
        | nil => simp [height] at hd
        | node b1 z b2 =>
          obtain ⟨bb1, bb2, hb1, hb2⟩ := bb
          have e : balR l x (node (node b1 z b2) y c) =
              node (node l x b1) z (node b2 y c) := by simp [balR, hc, hd]
          rw [e]
          simp only [height, IsBalanced] at *
          refine ⟨⟨⟨hl, bb1, by omega, by omega⟩, ⟨bb2, bc, by omega, by omega⟩, by omega,
            by omega⟩, by omega, by omega, by omega⟩
  · have e : balR l x r = node l x r := by simp [balR, hc]
    rw [e]
    simp only [height, IsBalanced]
    refine ⟨⟨hl, hr, by omega, by omega⟩, by omega, by omega, fun _ => by simp⟩

end Rotations

/-! ### Correctness of insertion -/

section Insertion

variable {α : Type*} [LinearOrder α]

/-- Insertion keeps the tree balanced and raises the height by zero or one. -/
theorem ins_spec (x : α) : ∀ t : BTree α, IsBalanced t →
    IsBalanced (ins x t) ∧ height t ≤ height (ins x t) ∧ height (ins x t) ≤ height t + 1
  | nil, _ => by simp [ins, height, IsBalanced]
  | node l y r, h => by
    obtain ⟨hl, hr, h1, h2⟩ := h
    simp only [ins]
    split_ifs with hxy hyx
    · obtain ⟨b, g1, g2⟩ := ins_spec x l hl
      obtain ⟨s1, s2, s3, s4⟩ := balL_spec (ins x l) y r b hr (by omega) (by omega)
      simp only [height] at *
      refine ⟨s1, ?_, ?_⟩
      · by_cases hc : height (ins x l) ≤ height r + 1
        · have := s4 hc; omega
        · omega
      · omega
    · obtain ⟨b, g1, g2⟩ := ins_spec x r hr
      obtain ⟨s1, s2, s3, s4⟩ := balR_spec l y (ins x r) hl b (by omega) (by omega)
      simp only [height] at *
      refine ⟨s1, ?_, ?_⟩
      · by_cases hc : height (ins x r) ≤ height l + 1
        · have := s4 hc; omega
        · omega
      · omega
    · exact ⟨⟨hl, hr, h1, h2⟩, le_refl _, by omega⟩

/-- The keys of the tree after insertion are the old keys and the new one. -/
theorem mem_inorder_ins (x : α) : ∀ (t : BTree α) (a : α),
    a ∈ inorder (ins x t) ↔ a = x ∨ a ∈ inorder t
  | nil, a => by simp [ins, inorder]
  | node l y r, a => by
    simp only [ins]
    split_ifs with hxy hyx
    · rw [balL_inorder]
      simp only [List.mem_append, List.mem_cons, mem_inorder_ins x l a, inorder]
      tauto
    · rw [balR_inorder]
      simp only [List.mem_append, List.mem_cons, mem_inorder_ins x r a, inorder]
      tauto
    · have : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
      subst this
      simp [inorder]
      tauto

/-- A node is a search tree when both subtrees are, the left keys are below the label and the right
keys are above it. -/
theorem isBST_node_iff (l : BTree α) (y : α) (r : BTree α) :
    IsBST (node l y r) ↔
      IsBST l ∧ IsBST r ∧ (∀ a ∈ inorder l, a < y) ∧ (∀ b ∈ inorder r, y < b) := by
  simp only [IsBST, inorder, List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨hl, ⟨hy, hr⟩, h⟩
    exact ⟨hl, hr, fun a ha => h a ha y (by simp), hy⟩
  · rintro ⟨hl, hr, hy1, hy2⟩
    refine ⟨hl, ⟨hy2, hr⟩, fun a ha b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hy1 a ha
    · exact lt_trans (hy1 a ha) (hy2 b hb)

/-- Insertion keeps the tree sorted in symmetric order. -/
theorem ins_inorder_sorted (x : α) : ∀ t : BTree α, IsBST t → IsBST (ins x t)
  | nil, _ => by simp [ins, IsBST, inorder]
  | node l y r, h => by
    obtain ⟨hl, hr, hy1, hy2⟩ := (isBST_node_iff l y r).mp h
    simp only [ins]
    split_ifs with hxy hyx
    · have e : IsBST (balL (ins x l) y r) ↔ IsBST (node (ins x l) y r) := by
        unfold IsBST; rw [balL_inorder]; rfl
      rw [e, isBST_node_iff]
      refine ⟨ins_inorder_sorted x l hl, hr, fun a ha => ?_, hy2⟩
      rcases (mem_inorder_ins x l a).mp ha with rfl | ha
      · exact hxy
      · exact hy1 a ha
    · have e : IsBST (balR l y (ins x r)) ↔ IsBST (node l y (ins x r)) := by
        unfold IsBST; rw [balR_inorder]; rfl
      rw [e, isBST_node_iff]
      refine ⟨hl, ins_inorder_sorted x r hr, hy1, fun b hb => ?_⟩
      rcases (mem_inorder_ins x r b).mp hb with rfl | hb
      · exact hyx
      · exact hy2 b hb
    · exact h

/-- Correctness of insertion: the result is a balanced search tree whose keys are the old keys and
the new one, and its height is the old height or one more. -/
theorem ins_correct (x : α) (t : BTree α) (hb : IsBalanced t) (hs : IsBST t) :
    IsBalanced (ins x t) ∧ IsBST (ins x t) ∧ (∀ a, a ∈ inorder (ins x t) ↔ a = x ∨ a ∈ inorder t) ∧
      height t ≤ height (ins x t) ∧ height (ins x t) ≤ height t + 1 :=
  ⟨(ins_spec x t hb).1, ins_inorder_sorted x t hs, mem_inorder_ins x t, (ins_spec x t hb).2⟩

end Insertion

end TAOCP.S6_2_3
