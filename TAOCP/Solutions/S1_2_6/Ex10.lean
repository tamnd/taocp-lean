/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex10

/-! # Exercise 1.2.6-10: a solution -/

namespace TAOCP.S1_2_6.Ex10

theorem digit_div_mod (p : ℕ) (hp : 0 < p) :
    ∀ (R : ℕ) (a : ℕ → ℕ), (∀ i, a i < p) → ∀ j : ℕ,
      (∑ i ∈ Finset.range R, a i * p ^ i) / p ^ j % p = if j < R then a j else 0
  | 0, a, _, j => by simp
  | R + 1, a, ha, j => by
    have hsplit : ∑ i ∈ Finset.range (R + 1), a i * p ^ i
        = a 0 + p * ∑ i ∈ Finset.range R, a (i + 1) * p ^ i := by
      have e : ∑ i ∈ Finset.range R, a (i + 1) * p ^ (i + 1)
          = p * ∑ i ∈ Finset.range R, a (i + 1) * p ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)
      rw [Finset.sum_range_succ', e, pow_zero, mul_one, add_comm]
    rw [hsplit]
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.lt_add_left_iff_pos, Nat.succ_pos, if_true]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0)]
    | succ j =>
      have h1 : (a 0 + p * ∑ i ∈ Finset.range R, a (i + 1) * p ^ i) / p ^ (j + 1)
          = (∑ i ∈ Finset.range R, a (i + 1) * p ^ i) / p ^ j := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
          Nat.div_eq_of_lt (ha 0), zero_add]
      rw [h1, digit_div_mod p hp R (fun i => a (i + 1)) (fun i => ha _) j]
      simp

theorem digit_lt (p : ℕ) (hp : 0 < p) :
    ∀ (R : ℕ) (a : ℕ → ℕ), (∀ i, a i < p) → ∑ i ∈ Finset.range R, a i * p ^ i < p ^ R
  | 0, a, _ => by simp
  | R + 1, a, ha => by
    have := digit_lt p hp R a ha
    rw [Finset.sum_range_succ, pow_succ]
    have h2 : a R ≤ p - 1 := by have := ha R; omega
    have h3 : a R * p ^ R ≤ (p - 1) * p ^ R := Nat.mul_le_mul_right _ h2
    have h4 : (p - 1) * p ^ R + p ^ R = p * p ^ R := by
      rw [← Nat.succ_mul]; congr 1; omega
    rw [mul_comm (p ^ R) p]
    omega

namespace a

/-- Part (a). -/
theorem solved : statement := by
  intro p n hp
  haveI := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := p) (p := p)
  simpa [Nat.div_self hp.pos, Nat.mod_self] using h

end a

namespace b

/-- Part (b). -/
theorem solved : statement := by
  intro p k hp h1 h2
  exact (Nat.modEq_zero_iff_dvd).2 (hp.dvd_choose_self (by omega) h2)

end b

namespace c

/-- Part (c). -/
theorem solved : statement := by
  intro p k hp hk
  haveI := Fact.mk hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  have key : ∀ k : ℕ, k ≤ q → ((Nat.choose q k : ℕ) : ZMod (q + 1)) = (-1) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : ((Nat.choose (q + 1) (k + 1) : ℕ) : ZMod (q + 1)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_self (by omega) (by omega))
      rw [Nat.choose_succ_succ, Nat.cast_add, ih (by omega)] at h1
      rw [pow_succ]
      linear_combination h1
  exact key k (by omega)

end c

namespace d

/-- Part (d). -/
theorem solved : statement := by
  intro p k hp h1 h2
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ]
  have a : p ∣ Nat.choose p j := hp.dvd_choose_self (by omega) (by omega)
  have b : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) (by omega)
  exact (Nat.modEq_zero_iff_dvd).2 (dvd_add a b)

end d

namespace e

/-- Part (e). -/
theorem solved : statement := by
  intro p n k hp
  haveI := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rwa [mul_comm] at h

end e

namespace f

/-- Part (f). -/
theorem solved : statement := by
  intro p r a b hp ha hb n k hn hk
  haveI := Fact.mk hp
  have hn' : n < p ^ (r + 1) := hn ▸ digit_lt p hp.pos (r + 1) a ha
  have hk' : k < p ^ (r + 1) := hk ▸ digit_lt p hp.pos (r + 1) b hb
  refine (Choose.choose_modEq_prod_range_choose_nat hn' hk').trans ?_
  refine Nat.ModEq.prod (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  rw [hn, hk, digit_div_mod p hp.pos _ a ha, digit_div_mod p hp.pos _ b hb, if_pos hi', if_pos hi']

end f

end TAOCP.S1_2_6.Ex10
