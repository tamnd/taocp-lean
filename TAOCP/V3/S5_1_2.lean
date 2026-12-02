/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.1.2: permutations of a multiset

A permutation of a multiset is a word `w : Fin n → Fin m`. Its content is the list of the numbers `content w j` of the places that hold the letter `j`. The inversions of a word are the pairs of places `i < k` with `w k < w i`.

The main result is the `q`-multinomial theorem `genFun_mul_prod`: the generating function of the inversions over the words of a given content, multiplied by the product of the `q`-factorials of the contents, is the `q`-factorial of the length. It has the count of the words, a multinomial coefficient, as a corollary.
-/

open Finset Polynomial

namespace TAOCP.S5_1_2

/-- The number of inversions of a word: the pairs of places `i < k` with `w k < w i`. -/
def inv {n m : ℕ} (w : Fin n → Fin m) : ℕ :=
  #(univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)

/-- The number of places of the word `w` that hold the letter `j`. -/
def content {n m : ℕ} (w : Fin n → Fin m) (j : Fin m) : ℕ :=
  #(univ.filter fun i => w i = j)

/-- The `q`-integer `1 + X + ... + X^(k-1)`. -/
noncomputable def qInt (k : ℕ) : ℕ[X] := ∑ i ∈ range k, X ^ i

/-- The `q`-factorial `[1] [2] ... [n]`. -/
noncomputable def qFact (n : ℕ) : ℕ[X] := ∏ j ∈ range n, qInt (j + 1)

/-- The generating function `∑ X^(inv w)` of the words of length `n` with the content `c`. -/
noncomputable def genFun {m : ℕ} (n : ℕ) (c : Fin m → ℕ) : ℕ[X] :=
  ∑ w ∈ univ.filter (fun w : Fin n → Fin m => ∀ j, content w j = c j), X ^ inv w

/-- The sum of the contents of the letters below `a`. -/
def pre {m : ℕ} (c : Fin m → ℕ) (a : Fin m) : ℕ := ∑ j, if j < a then c j else 0

theorem qInt_zero : qInt 0 = 0 := by simp [qInt]

theorem qFact_zero : qFact 0 = 1 := by simp [qFact]

theorem qFact_succ (n : ℕ) : qFact (n + 1) = qFact n * qInt (n + 1) := by
  simp [qFact, prod_range_succ]

theorem qInt_add (a b : ℕ) : qInt (a + b) = qInt a + X ^ a * qInt b := by
  unfold qInt
  rw [sum_range_add, mul_sum]
  simp [pow_add]

/-- The blocks of exponents of the letters fill the exponents `0` to `n - 1`. -/
theorem sum_pre_mul_qInt {m : ℕ} (c : Fin m → ℕ) :
    ∑ a, (X : ℕ[X]) ^ pre c a * qInt (c a) = qInt (∑ j, c j) := by
  induction m with
  | zero => simp [qInt]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := c)]
    have h1 : ∀ a : Fin m, pre c (Fin.castSucc a) = pre (fun j => c (Fin.castSucc j)) a := by
      intro a
      unfold pre
      rw [Fin.sum_univ_castSucc]
      have h := Fin.castSucc_lt_last a
      simp [not_lt.mpr h.le]
    have h2 : pre c (Fin.last m) = ∑ j : Fin m, c (Fin.castSucc j) := by
      unfold pre
      rw [Fin.sum_univ_castSucc]
      simp
    simp only [h1, h2]
    rw [ih (fun j => c (Fin.castSucc j)), qInt_add, add_comm (qInt _)]

theorem inv_eq_sum {n m : ℕ} (w : Fin n → Fin m) :
    inv w = ∑ i, ∑ k, if i < k ∧ w k < w i then 1 else 0 := by
  unfold inv
  rw [card_filter, Fintype.sum_prod_type]

/-- A new first letter `a` adds one inversion for each later letter smaller than `a`. -/
theorem inv_cons {n m : ℕ} (a : Fin m) (w : Fin n → Fin m) :
    inv (Fin.cons a w : Fin (n + 1) → Fin m) = inv w + #(univ.filter fun i => w i < a) := by
  rw [inv_eq_sum, inv_eq_sum, card_filter]
  simp [Fin.sum_univ_succ, -sum_boole, add_comm]

theorem content_cons {n m : ℕ} (a : Fin m) (w : Fin n → Fin m) (j : Fin m) :
    content (Fin.cons a w : Fin (n + 1) → Fin m) j = content w j + if a = j then 1 else 0 := by
  unfold content
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp [add_comm]

theorem card_lt_eq_pre {n m : ℕ} (w : Fin n → Fin m) (a : Fin m) :
    #(univ.filter fun i => w i < a) = pre (content w) a := by
  unfold pre
  rw [← sum_filter]
  rw [card_eq_sum_card_fiberwise (f := w) (t := univ.filter fun j : Fin m => j < a)
    (fun x hx => by simpa using hx)]
  refine sum_congr rfl fun j hj => ?_
  unfold content
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨by rw [h]; exact hj, h⟩

/-- Removing the first letter `a` of a word. -/
theorem genFun_succ {m : ℕ} (n : ℕ) (c : Fin m → ℕ) :
    genFun (n + 1) c =
      ∑ a, if 1 ≤ c a then X ^ pre c a * genFun n (Function.update c a (c a - 1)) else 0 := by
  unfold genFun
  rw [sum_filter, ← (Fin.consEquiv (fun _ => Fin m)).sum_comp, Fintype.sum_prod_type]
  have hce : ∀ (a : Fin m) (w' : Fin n → Fin m),
      Fin.consEquiv (fun _ => Fin m) (a, w') = (Fin.cons a w' : Fin (n + 1) → Fin m) :=
    fun _ _ => rfl
  simp only [hce]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : 1 ≤ c a
  · rw [if_pos h, sum_filter, mul_sum]
    refine sum_congr rfl fun w' _ => ?_
    have hcond : (∀ j, content (Fin.cons a w' : Fin (n + 1) → Fin m) j = c j) ↔
        (∀ j, content w' j = Function.update c a (c a - 1) j) := by
      constructor
      · intro hc j
        have := hc j
        rw [content_cons] at this
        by_cases hj : j = a
        · subst hj
          simp only [Function.update_self]
          simp at this
          omega
        · rw [Function.update_of_ne hj]
          simp [Ne.symm hj] at this
          exact this
      · intro hw j
        rw [content_cons, hw j]
        by_cases hj : j = a
        · subst hj
          simp only [Function.update_self]
          simp
          omega
        · rw [Function.update_of_ne hj]
          simp [Ne.symm hj]
    by_cases hw : ∀ j, content w' j = Function.update c a (c a - 1) j
    · rw [if_pos (hcond.mpr hw), if_pos hw, inv_cons, card_lt_eq_pre, pow_add]
      have : pre (content w') a = pre c a := by
        unfold pre
        refine sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [hw j, Function.update_of_ne (ne_of_lt hj)]
        · rfl
      rw [this, mul_comm]
    · rw [if_neg (mt hcond.mp hw), if_neg hw, mul_zero]
  · rw [if_neg h]
    refine sum_eq_zero fun w' _ => ?_
    rw [if_neg]
    intro hc
    have := hc a
    rw [content_cons] at this
    simp at this
    omega

theorem sum_update_eq {m : ℕ} (c : Fin m → ℕ) (a : Fin m) (h : 1 ≤ c a) :
    ∑ j, Function.update c a (c a - 1) j + 1 = ∑ j, c j := by
  rw [← add_sum_erase univ c (mem_univ a), ← add_sum_erase univ (Function.update c a (c a - 1))
    (mem_univ a)]
  have : ∑ x ∈ univ.erase a, Function.update c a (c a - 1) x = ∑ x ∈ univ.erase a, c x :=
    sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  rw [this]
  simp only [Function.update_self]
  omega

/-- The `q`-multinomial theorem, Eq. (5.1.2-16): the generating function of the inversions of the words with the content `c`, times the `q`-factorials of the letter counts, is the `q`-factorial of the length. -/
theorem genFun_mul_prod {m : ℕ} (n : ℕ) :
    ∀ c : Fin m → ℕ, ∑ j, c j = n → genFun n c * ∏ j, qFact (c j) = qFact n := by
  induction n with
  | zero =>
    intro c hc
    have hc0 : ∀ j, c j = 0 := fun j => sum_eq_zero_iff.mp hc j (mem_univ _)
    have hfil : univ.filter (fun w : Fin 0 → Fin m => ∀ j, content w j = c j) = univ := by
      ext w
      simp [content, hc0]
    unfold genFun
    rw [hfil]
    simp [inv, hc0, qFact_zero]
  | succ n ih =>
    intro c hc
    have key : ∀ a, (if 1 ≤ c a then X ^ pre c a * genFun n (Function.update c a (c a - 1))
        else 0) * ∏ j, qFact (c j) = X ^ pre c a * qInt (c a) * qFact n := by
      intro a
      by_cases h : 1 ≤ c a
      · rw [if_pos h]
        have hs : ∑ j, Function.update c a (c a - 1) j = n := by
          have := sum_update_eq c a h
          omega
        have ih' := ih _ hs
        have hprod : ∏ j, qFact (c j) =
            qInt (c a) * ∏ j, qFact (Function.update c a (c a - 1) j) := by
          rw [← mul_prod_erase univ (fun j => qFact (c j)) (mem_univ a),
            ← mul_prod_erase univ (fun j => qFact (Function.update c a (c a - 1) j)) (mem_univ a)]
          simp only [Function.update_self]
          have hq : qFact (c a) = qInt (c a) * qFact (c a - 1) := by
            obtain ⟨k, hk⟩ : ∃ k, c a = k + 1 := ⟨c a - 1, by omega⟩
            rw [hk, qFact_succ, Nat.add_sub_cancel, mul_comm]
          have he : ∏ x ∈ univ.erase a, qFact (c x) =
              ∏ x ∈ univ.erase a, qFact (Function.update c a (c a - 1) x) :=
            prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
          rw [hq, he, mul_assoc]
        rw [hprod]
        calc X ^ pre c a * genFun n (Function.update c a (c a - 1)) *
              (qInt (c a) * ∏ j, qFact (Function.update c a (c a - 1) j))
            = X ^ pre c a * qInt (c a) *
              (genFun n (Function.update c a (c a - 1)) *
                ∏ j, qFact (Function.update c a (c a - 1) j)) := by ring
          _ = _ := by rw [ih']
      · rw [if_neg h]
        have : c a = 0 := by omega
        rw [this, qInt_zero]
        simp
    rw [genFun_succ, sum_mul, sum_congr rfl fun a _ => key a, ← sum_mul, sum_pre_mul_qInt, hc,
      qFact_succ, mul_comm]

theorem eval_qFact (k : ℕ) : (qFact k).eval 1 = k.factorial := by
  induction k with
  | zero => simp [qFact_zero]
  | succ k ih => simp [qFact_succ, ih, qInt, Nat.factorial_succ, mul_comm]

/-- The number of words with the content `c` is the multinomial coefficient. -/
theorem card_words {m : ℕ} (n : ℕ) (c : Fin m → ℕ) (hc : ∑ j, c j = n) :
    #(univ.filter fun w : Fin n → Fin m => ∀ j, content w j = c j) = Nat.multinomial univ c := by
  have h := congrArg (Polynomial.eval 1) (genFun_mul_prod n c hc)
  have hg : (genFun n c).eval 1 =
      #(univ.filter fun w : Fin n → Fin m => ∀ j, content w j = c j) := by
    simp [genFun, eval_finsetSum]
  rw [eval_mul, eval_prod, hg, eval_qFact] at h
  simp only [eval_qFact] at h
  have hspec := Nat.multinomial_spec (univ : Finset (Fin m)) c
  rw [hc] at hspec
  have hpos : 0 < ∏ j, (c j).factorial := prod_pos fun j _ => Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc _ = _ := h
    _ = _ := by rw [← hspec, mul_comm]

end TAOCP.S5_1_2
