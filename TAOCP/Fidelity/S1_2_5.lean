/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.Problems.S1_2_5.Ex1
import TAOCP.Problems.S1_2_5.Ex2
import TAOCP.Problems.S1_2_5.Ex3
import TAOCP.Problems.S1_2_5.Ex4
import TAOCP.Problems.S1_2_5.Ex5
import TAOCP.Problems.S1_2_5.Ex6
import TAOCP.Problems.S1_2_5.Ex7
import TAOCP.Problems.S1_2_5.Ex8
import TAOCP.Problems.S1_2_5.Ex9
import TAOCP.Problems.S1_2_5.Ex10
import TAOCP.Problems.S1_2_5.Ex11
import TAOCP.Problems.S1_2_5.Ex12
import TAOCP.Problems.S1_2_5.Ex13
import TAOCP.Problems.S1_2_5.Ex14
import TAOCP.Problems.S1_2_5.Ex15
import TAOCP.Problems.S1_2_5.Ex16
import TAOCP.Problems.S1_2_5.Ex17
import TAOCP.Problems.S1_2_5.Ex18
import TAOCP.Problems.S1_2_5.Ex19
import TAOCP.Problems.S1_2_5.Ex20
import TAOCP.Problems.S1_2_5.Ex21
import TAOCP.Problems.S1_2_5.Ex22
import TAOCP.Problems.S1_2_5.Ex23
import TAOCP.Problems.S1_2_5.Ex24
import TAOCP.Problems.S1_2_5.Ex25
/-!
# Fidelity checks F1, F2 and F7 for Section 1.2.5

See `TAOCP/Fidelity/S1_2_1.lean` for the purpose of these checks. The results of all checks are in `fidelity/S1_2.yaml`.
-/

namespace TAOCP.Fidelity.S1_2_5

open TAOCP.S1_2_5

/-! ### Exercise 2 -/

/-- F2: the two counts agree for `m` from 0 to 5. -/
theorem ex2_f2 : ∀ m ∈ Finset.range 6,
    Fintype.card (Fin m ↪ Fin (m + 1)) = Fintype.card (Fin (m + 1) ↪ Fin (m + 1)) := by
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  decide +kernel

/-! ### Exercise 3 -/

/-- F2: both methods give 5 permutations, and they are different lists in each method. -/
theorem ex3_f2 : (Ex3.method1 5 [3, 1, 2, 4]).Nodup ∧ (Ex3.method2 5 [3, 1, 2, 4]).Nodup := by
  decide

/-- F2: the book's example for `n = 4` and the list `[2, 3, 1]` for Method 2. -/
theorem ex3_f2_example : Ex3.method2 4 [2, 3, 1] = [[3, 4, 2, 1], [3, 4, 1, 2], [2, 4, 1, 3], [2, 3, 1, 4]] := by
  decide

/-! ### Exercise 6 -/

/-- F2: the product of the prime powers of the answer is `20!`. -/
theorem ex6_f2 : 2 ^ 18 * 3 ^ 8 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 17 * 19 = Nat.factorial 20 := by
  decide +kernel

/-! ### Exercise 11 -/

/-- F2: the statement holds for `n` from 0 to 20, with the binary digits of `n`. -/
theorem ex11_f2 : ∀ n ∈ Finset.range 21, 2 ^ (n - (Nat.digits 2 n).sum) ∣ n.factorial ∧
    ¬ 2 ^ (n - (Nat.digits 2 n).sum + 1) ∣ n.factorial := by
  decide +kernel

/-! ### Exercise 13 -/

/-- F2: the statement holds for the primes up to 13. -/
theorem ex13_f2 : ∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (p - 1).factorial % p = p - 1 := by
  decide +kernel

/-! ### Exercise 15 -/

/-- F2: the answer is correct for `n` from 0 to 3. -/
theorem ex15_f2 : ∀ n ∈ Finset.range 4,
    Ex15.permanent (Matrix.of fun i j : Fin n => ((i : ℕ) + 1) * ((j : ℕ) + 1)) = Ex15.answer n := by
  decide +kernel

end TAOCP.Fidelity.S1_2_5
