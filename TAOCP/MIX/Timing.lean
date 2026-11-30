/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Instr

/-!
# The running time of an instruction (Section 1.3.1)

The time is counted in units `u`. These are the times of the book's table:

* ADD, SUB, all loads, all stores (also STJ and STZ), all shifts and all comparisons: 2.
* MUL, NUM and CHAR: 10. DIV: 12.
* MOVE: 1 for the instruction and 2 for each word moved, so `1 + 2 * F`.
* Every other instruction takes 1. This includes NOP, HLT, the jumps and the address transfers.

The extra time of IN, OUT, IOC and HLT that the machine waits is not modelled. The machine does not run the input and output instructions yet.

HLT takes 1, as the text of the section says. Table 1 gives the time 10 to the whole row of `C = 5`, which also holds NUM and CHAR, and the simulator of Section 1.4.3.1 charges 10 for every `C = 5`. The text is followed here. A program proof that counts the HLT at its end should say so.
-/

namespace TAOCP.MIX

/-- The time of the instruction, in units `u`, from its operation code `C` and its modification
`F`. An operation code that is not an instruction gets the time 1. -/
def Instr.time (ins : Instr) : ℕ :=
  if ins.c = 0 then 1
  else if ins.c = 1 ∨ ins.c = 2 then 2
  else if ins.c = 3 then 10
  else if ins.c = 4 then 12
  else if ins.c = 5 then (if ins.f = 0 ∨ ins.f = 1 then 10 else 1)
  else if ins.c = 6 then 2
  else if ins.c = 7 then 1 + 2 * ins.f
  else if ins.c ≤ 33 then 2
  else if ins.c ≤ 55 then 1
  else if ins.c ≤ 63 then 2
  else 1

/-- Each load takes 2u. -/
theorem Instr.time_load (ins : Instr) (h : 8 ≤ ins.c ∧ ins.c ≤ 23) : ins.time = 2 := by
  unfold Instr.time
  split_ifs <;> omega

/-- Each store takes 2u. -/
theorem Instr.time_store (ins : Instr) (h : 24 ≤ ins.c ∧ ins.c ≤ 33) : ins.time = 2 := by
  unfold Instr.time
  split_ifs <;> omega

/-- Each comparison takes 2u. -/
theorem Instr.time_cmp (ins : Instr) (h : 56 ≤ ins.c ∧ ins.c ≤ 63) : ins.time = 2 := by
  unfold Instr.time
  split_ifs <;> omega

/-- A jump or an address transfer takes 1u. -/
theorem Instr.time_jump (ins : Instr) (h : 34 ≤ ins.c ∧ ins.c ≤ 55) : ins.time = 1 := by
  unfold Instr.time
  split_ifs <;> omega

/-- MOVE takes `1 + 2 * F` units. -/
theorem Instr.time_move (ins : Instr) (h : ins.c = 7) : ins.time = 1 + 2 * ins.f := by
  unfold Instr.time
  split_ifs <;> omega

/-- The example of the book: `LDA 1000; INCA 1; STA 1000` takes 5u. -/
example : (Instr.mk' 1000 0 5 8).time + (Instr.mk' 1 0 0 48).time
    + (Instr.mk' 1000 0 5 24).time = 5 := by decide

end TAOCP.MIX
