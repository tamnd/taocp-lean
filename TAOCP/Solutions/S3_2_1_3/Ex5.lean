/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3
import TAOCP.Problems.S3_2_1_3.Ex5

/-! # Exercise 3.2.1.3-5: a solution -/

namespace TAOCP.S3_2_1_3.Ex5

/-- The exponent of a prime `p` of `m` in `k * ∏ q ^ f q` is `f p` when `k` is prime to `m`. -/
theorem factorization_eq (m k : ℕ) (f : ℕ → ℕ) (hk : k ≠ 0) (hf : ∀ p ∈ m.primeFactors, 1 ≤ f p)
    (hc : Nat.Coprime k m) (p : ℕ) (hp : p ∈ m.primeFactors) :
    (k * ∏ q ∈ m.primeFactors, q ^ f q).factorization p = f p := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ f q ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [Nat.factorization_mul hk hprod, Nat.factorization_prod (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  have hpp := Nat.mem_primeFactors.1 hp
  have hkp : k.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpk
    exact hpp.1.one_lt.ne' (Nat.dvd_one.1 (hc.gcd_eq_one ▸ Nat.dvd_gcd hpk hpp.2.1))
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, hkp, zero_add]
  rw [Finset.sum_eq_single p]
  · simp [Nat.Prime.factorization_pow, hpp.1]
  · intro q hq hqp
    have hqq := Nat.prime_of_mem_primeFactors hq
    rw [Nat.Prime.factorization_pow hqq]
    simp [Nat.Prime.factorization hqq, Finsupp.single_apply, hqp, Ne.symm hqp]
  · intro h; exact absurd hp h

/-- The solution of exercise 3.2.1.3-5. -/
theorem solved : statement := by
  intro m k f hm hf hc
  by_cases hk : k = 0
  · subst hk
    have : m = 1 := by simpa using hc
    subst this
    simp [potency]
  have hprod : ∏ q ∈ m.primeFactors, q ^ f q ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hb : k * ∏ q ∈ m.primeFactors, q ^ f q ≠ 0 := mul_ne_zero hk hprod
  have hdiv : ∀ p, p.Prime → p ∣ m → p ∣ k * ∏ q ∈ m.primeFactors, q ^ f q := by
    intro p hp hpm
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpm, hm.ne'⟩
    refine Dvd.dvd.mul_left ?_ _
    have hf1 : f p ≠ 0 := by have := hf p hmem; omega
    exact dvd_trans (dvd_pow_self p hf1) (Finset.dvd_prod_of_mem (fun q => q ^ f q) hmem)
  rw [add_comm, potency_eq_sup m _ hm.ne' hb hdiv]
  refine Finset.sup_congr rfl fun p hp => ?_
  rw [factorization_eq m k f hk hf hc p hp]

end TAOCP.S3_2_1_3.Ex5
