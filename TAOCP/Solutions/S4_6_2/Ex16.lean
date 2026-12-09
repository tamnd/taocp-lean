/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex16

/-!
# Solution of Exercise 4.6.2-16

(a) An irreducible `f` generates a maximal ideal of the principal ideal domain `(ZMod p)[x]`,
so the quotient is a field; the residues of `1, x, ..., x ^ (n - 1)` form a basis of it over
`ZMod p` (`AdjoinRoot.powerBasis`), so it has `p ^ n` elements.

(b) The group of units of a finite field is cyclic; a generator `ξ` has order `p ^ n - 1`, and
every nonzero element is `ξ ^ k` with `k` below that order.

(c) This is `dvd_X_pow_pow_sub_X_iff` (Mathlib's
`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`). For the test, an irreducible `f` of
degree `n` divides `x ^ (p ^ n) - x`, and does not divide `x ^ (p ^ (n / q)) - x` since
`0 < n / q < n`, so it is prime to it. The converse is `irreducible_of_test`.
-/

namespace TAOCP.S4_6_2.Ex16

open Polynomial TAOCP.S4_6_2

theorem solved : statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp f hf
    have : Fact p.Prime := ⟨hp⟩
    have : Fact (Irreducible f) := ⟨hf⟩
    refine ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1
      (PrincipalIdealRing.isMaximal_of_irreducible hf), ?_⟩
    let pb := AdjoinRoot.powerBasis hf.ne_zero
    have : Module.Finite (ZMod p) (AdjoinRoot f) := pb.finite
    change Nat.card (AdjoinRoot f) = p ^ f.natDegree
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, pb.finrank,
      AdjoinRoot.powerBasis_dim]
  · intro F _ _ p n hp hF
    classical
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = p ^ n - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hF]
    refine ⟨(g : F), fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1
      ((mem_powers_iff_mem_zpowers).2 (hg (Units.mk0 x hx)))
    refine ⟨k % orderOf g, hord ▸ Nat.mod_lt _ (orderOf_pos g), ?_⟩
    rw [← Units.val_pow_eq_pow_val, pow_mod_orderOf, hk, Units.val_mk0]
  · intro p hp f hf m
    have : Fact p.Prime := ⟨hp⟩
    exact dvd_X_pow_pow_sub_X_iff hf m
  · intro p hp f hn
    have : Fact p.Prime := ⟨hp⟩
    constructor
    · intro hf
      refine ⟨(dvd_X_pow_pow_sub_X_iff hf _).2 dvd_rfl, fun q hq hqn => ?_⟩
      rw [hf.coprime_iff_not_dvd, dvd_X_pow_pow_sub_X_iff hf]
      intro h
      have hpos : 0 < f.natDegree / q := Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos
      exact absurd (Nat.le_of_dvd hpos h) (not_le.2 (Nat.div_lt_self hn hq.one_lt))
    · rintro ⟨h1, h2⟩
      exact irreducible_of_test hn h1 h2

end TAOCP.S4_6_2.Ex16
