/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_2
import TAOCP.Problems.S4_3_2.Ex6

namespace TAOCP.S4_3_2.Ex6

open Finset

/-- `2^a ≡ 2^(a mod g) (modulo 2^g - 1)`. The subtraction cannot truncate, since `2^g ≥ 1`. -/
theorem two_pow_modEq_mod (a g : ℕ) : 2 ^ a ≡ 2 ^ (a % g) [MOD 2 ^ g - 1] := by
  conv_lhs => rw [← Nat.div_add_mod a g, pow_add, pow_mul]
  have := ((TAOCP.S4_3_2.two_pow_modEq_one g).pow (a / g)).mul_right (2 ^ (a % g))
  simpa using this

theorem part_a (e f g : ℕ) : 2 ^ e ≡ 2 ^ f [MOD 2 ^ g - 1] ↔ e ≡ f [MOD g] := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · simp only [Nat.ModEq, pow_zero, Nat.sub_self, Nat.mod_zero]
      exact ⟨fun h => Nat.pow_right_injective le_rfl h, fun h => h ▸ rfl⟩
    · simp [Nat.ModEq, Nat.mod_one]
  · have hlt : ∀ a, 2 ^ (a % g) < 2 ^ g - 1 := fun a => by
      have h0 : a % g < g := Nat.mod_lt _ (by omega)
      have h1 : 2 ^ (a % g) ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ g = 2 * 2 ^ (g - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have h3 : 2 ^ 1 ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    constructor
    · intro h
      have h' := (two_pow_modEq_mod e g).symm.trans (h.trans (two_pow_modEq_mod f g))
      unfold Nat.ModEq at h'
      rw [Nat.mod_eq_of_lt (hlt e), Nat.mod_eq_of_lt (hlt f)] at h'
      exact Nat.pow_right_injective le_rfl h'
    · intro h
      refine (two_pow_modEq_mod e g).trans ?_
      rw [show e % g = f % g from h]
      exact (two_pow_modEq_mod f g).symm

theorem part_b (c d e f : ℕ) (hd : e % f = d) (hc : c * e % f = 1) :
    ((∑ k ∈ range c, 2 ^ (k * d)) * (2 ^ e - 1)) % (2 ^ f - 1) = 1 := by
  rcases Nat.lt_or_ge f 2 with hf | hf
  · interval_cases f
    · simp only [Nat.mod_zero] at hd hc
      obtain ⟨rfl, rfl⟩ := mul_eq_one.1 hc
      subst hd
      simp
    · omega
  · set N := 2 ^ f - 1 with hNdef
    have h4 : 2 ^ 2 ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
    have hN : 1 < N := by omega
    have h2 : (2 : ZMod N) ^ f = 1 := by
      have : ((2 ^ f - 1 : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
      rw [Nat.cast_sub Nat.one_le_two_pow] at this
      push_cast at this
      linear_combination this
    have hpow : ∀ a, (2 : ZMod N) ^ a = 2 ^ (a % f) := fun a => by
      conv_lhs => rw [← Nat.div_add_mod a f, pow_add, pow_mul, h2, one_pow, one_mul]
    have hcd : d * c % f = 1 := by
      rw [← hd, mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hc]
    have key : (((∑ k ∈ range c, 2 ^ (k * d)) * (2 ^ e - 1) : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
      rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      rw [hpow e, hd, sum_congr rfl (fun k _ => pow_mul' (2 : ZMod N) k d), geom_sum_mul,
        ← pow_mul, hpow, hcd]
      norm_num
    rw [ZMod.natCast_eq_natCast_iff'] at key
    rw [key, Nat.mod_eq_of_lt hN]

theorem solved : statement := ⟨part_a, part_b⟩

end TAOCP.S4_3_2.Ex6
