/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-2 [M25]

Records have three binary secondary keys. The exercise asks for the least length of a list of references to records in which the answer to each of the seven inclusive queries `**1`, `*1*`, `1**`, `*11`, `1*1`, `11*`, `111` fills a run of consecutive places. The answer is `9` when each key triple has one record, and the statement is this case: the records are the key triples, a list is good when it satisfies `GhoshOK` of the section file, and the least length of a good list is `9`.

The section file proves that the list `010 110 011 111 001 101 111 110 100` is good, as `ghoshList_ok`; the lower bound is stated only.

Kind: K3.
-/

namespace TAOCP.S6_5.Ex2

def statement : Prop :=
  (∃ l : List (Fin 3 → Bool), GhoshOK l ∧ l.length = 9) ∧
    ∀ l : List (Fin 3 → Bool), GhoshOK l → 9 ≤ l.length

end TAOCP.S6_5.Ex2
