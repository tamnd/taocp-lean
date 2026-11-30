/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Assembler.Pass

/-!
# Checks of the two passes

Programs written as lists of lines, with the byte sizes 64 and 100.
-/

namespace TAOCP.MIX.Asm.Tests

/-- A line with a label and the parts of its operand. -/
def ln (label : Option String) (op : String) (parts : List Item := []) : Line :=
  ⟨label, op, .items none parts⟩

/-- The part that is the number `k`. -/
def n (k : ℕ) : Item := ⟨some (Expr.ofNat k), none⟩

/-- The part that is the symbol `x`. -/
def y (x : String) : Item := ⟨some (Expr.ofSym x), none⟩

/-- The part `x - 1`. -/
def yPred (x : String) : Item := ⟨some ⟨false, .sym x, [(.sub, .num 1)]⟩, none⟩

/-- The part that is the negative number `-k`. -/
def neg (k : ℕ) : Item := ⟨some ⟨true, .num k, []⟩, none⟩

/-- The word at `k` of an assembled program, if the program assembles. -/
def wordAt (b : ℕ) [NeZero b] (src : Source) (k : ℕ) : Option (Word b) :=
  (assemble (b := b) src).toOption.map fun p => if h : k < memSize then p.image ⟨k, h⟩ else Word.zero

/-- The error of a program, if it has one. -/
def errOf (b : ℕ) [NeZero b] (src : Source) : Option (ℕ × ErrKind) :=
  match assemble (b := b) src with
  | .error e => some e
  | .ok _ => none

/-- Add five numbers and store the sum. It has a future reference (`RESULT`), a local symbol
(`2H` and `2B`), `EQU`, two uses of `ORIG` and an expression in an address. -/
def sumSrc : Source :=
  [ ln none "ORIG" [n 1000],
    ln (some "ARR") "CON" [n 4], ln none "CON" [n 9], ln none "CON" [neg 2],
    ln none "CON" [n 7], ln none "CON" [n 5],
    ln (some "N") "EQU" [n 5],
    ln none "ORIG" [n 3000],
    ln (some "START") "ENT1" [y "N"],
    ln none "ENTA" [n 0],
    ln (some "2H") "ADD" [yPred "ARR", n 1],
    ln none "DEC1" [n 1],
    ln none "J1P" [y "2B"],
    ln none "STA" [y "RESULT"],
    ln none "HLT",
    ln (some "RESULT") "CON" [n 0],
    ln none "END" [y "START"] ]

-- The words of the program, as `Instr.encode` makes them.
example : wordAt 64 sumSrc 3000 = some (Instr.mk' 5 0 2 49).encode := by decide +kernel
example : wordAt 64 sumSrc 3002 = some (Instr.mk' 999 1 5 1).encode := by decide +kernel
example : wordAt 100 sumSrc 3002 = some (Instr.mk' 999 1 5 1).encode := by decide +kernel
example : wordAt 64 sumSrc 3004 = some (Instr.mk' 3002 0 2 41).encode := by decide +kernel
example : wordAt 64 sumSrc 3005 = some (Instr.mk' 3007 0 5 24).encode := by decide +kernel
example : wordAt 64 sumSrc 3007 = some (Word.ofInt 0 .plus) := by decide +kernel
example : wordAt 64 sumSrc 1002 = some (Word.ofInt (-2) .plus) := by decide +kernel
example : ((assemble (b := 64) sumSrc).toOption.map (·.start)) = some 3000 := by decide +kernel

/-- Run the sum program. -/
example : let s := (sumSrc.program 64).run 40
    s.rA = 23 ∧ s.rI 0 = 0 ∧ s.cell 3007 = 23 ∧ s.time = 25 ∧ s.status = .halted := by
  decide +kernel

example : let s := (sumSrc.program 100).run 40
    s.rA = 23 ∧ s.rI 0 = 0 ∧ s.cell 3007 = 23 ∧ s.time = 25 ∧ s.status = .halted := by
  decide +kernel

/-- Literal constants go after the program, and equal ones share a cell. -/
def litSrc : Source :=
  [ ln none "ORIG" [n 100],
    ⟨none, "LDA", .items (some [n 7]) []⟩,
    ⟨none, "ADD", .items (some [n 7]) []⟩,
    ⟨none, "SUB", .items (some [n 9]) [⟨none, none⟩, n 2]⟩,
    ln none "END" [n 100] ]

example : wordAt 64 litSrc 100 = some (Instr.mk' 103 0 5 8).encode := by decide +kernel
example : wordAt 64 litSrc 101 = some (Instr.mk' 103 0 5 1).encode := by decide +kernel
example : wordAt 64 litSrc 102 = some (Instr.mk' 104 2 5 2).encode := by decide +kernel
example : wordAt 64 litSrc 103 = some (Word.ofInt 7 .plus) := by decide +kernel
example : wordAt 64 litSrc 104 = some (Word.ofInt 9 .plus) := by decide +kernel
example : wordAt 64 litSrc 105 = some Word.zero := by decide +kernel

/-- `ALF` fills the missing characters with blanks. -/
example : wordAt 64 [ln none "ORIG" [n 5], ⟨none, "ALF", .alf "AB C"⟩, ln none "END" [n 5]] 5
    = some ⟨.plus, 1, 2, 0, 3, 0⟩ := by decide +kernel

/-- A W-value with fields. -/
example : wordAt 64 [ln none "CON" [⟨some (Expr.ofNat 1), some ⟨false, .num 1, [(.field, .num 2)]⟩⟩,
    ⟨some (Expr.ofNat 5), some (Expr.ofNat 45)⟩], ln none "END" [n 0]] 0
    = some ⟨.plus, 0, 1, 0, 0, 5⟩ := by decide +kernel

-- Errors, with the index of the line.
example : errOf 64 [ln (some "X") "NOP", ln (some "X") "NOP", ln none "END"]
    = some (1, .duplicate "X") := by decide +kernel
example : errOf 64 [ln none "JMP" [y "NOWHERE"], ln none "END"]
    = some (0, .undefined "NOWHERE") := by decide +kernel
example : errOf 64 [ln none "FOO", ln none "END"] = some (0, .unknownOp "FOO") := by
  decide +kernel
example : errOf 64 [ln none "NOP"] = some (1, .noEnd) := by decide +kernel
-- The address 4100 does not fit in two bytes of size 64 each: 64 * 64 = 4096.
example : errOf 64 [ln none "LDA" [n 4100], ln none "END"] = some (0, .range "address" 4100) := by
  decide +kernel
example : errOf 100 [ln none "LDA" [n 4100], ln none "END"] = none := by decide +kernel
-- The index does not fit in a byte.
example : errOf 64 [ln none "LDA" [n 1, n 64], ln none "END"] = some (0, .range "index" 64) := by
  decide +kernel
-- A cell outside the memory.
example : errOf 64 [ln none "ORIG" [n 4000], ln none "NOP", ln none "END"]
    = some (1, .range "location" 4000) := by decide +kernel

end TAOCP.MIX.Asm.Tests
