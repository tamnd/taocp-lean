/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_1

/-!
# Exercise 5.4.1-3 [16]

E. F. Moore's sentence: four-way replacement selection is applied to the words `fourscore and seven years ago our fathers brought forth on this continent a new nation conceived in liberty and dedicated to the proposition that all men are created equal`, in the ordinary alphabetic order of whole words. The output is the five runs `and fourscore our seven years`, `ago brought fathers forth on this`, `a conceived continent in liberty nation new the to`, `and dedicated men proposition that` and `all are created equal`.

Kind: K1.
-/

namespace TAOCP.S5_4_1.Ex3

def statement : Prop :=
  TAOCP.S5_4_1.runs (id : String → String) 4
      ["fourscore", "and", "seven", "years", "ago", "our", "fathers", "brought", "forth",
       "on", "this", "continent", "a", "new", "nation", "conceived", "in", "liberty", "and",
       "dedicated", "to", "the", "proposition", "that", "all", "men", "are", "created",
       "equal"] =
    [["and", "fourscore", "our", "seven", "years"],
     ["ago", "brought", "fathers", "forth", "on", "this"],
     ["a", "conceived", "continent", "in", "liberty", "nation", "new", "the", "to"],
     ["and", "dedicated", "men", "proposition", "that"],
     ["all", "are", "created", "equal"]]

end TAOCP.S5_4_1.Ex3
