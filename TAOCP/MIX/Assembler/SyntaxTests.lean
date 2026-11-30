/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Assembler.PassTests
import TAOCP.MIX.Assembler.Syntax

/-!
# Checks of the `mixal` syntax

Small programs of our own, assembled for the byte sizes 64 and 100.
-/

namespace TAOCP.MIX.Asm.SyntaxTests

open Tests (wordAt)

/-- Add five numbers of an array. The label `RESULT` is used before it is defined. -/
mixal sumArray where
        ORIG 1000
ARR     CON  4
        CON  9
        CON  -2
        CON  7
        CON  5
N       EQU  5
        ORIG 3000
START   ENT1 N
        ENTA 0
«2H»    ADD  ARR-1,1
        DEC1 1
        J1P  «2B»
        STA  RESULT
        HLT
RESULT  CON  0
        END  START

example : wordAt 64 sumArray 3002 = some (Instr.mk' 999 1 5 1).encode := by decide +kernel
example : wordAt 100 sumArray 3002 = some (Instr.mk' 999 1 5 1).encode := by decide +kernel
example : wordAt 64 sumArray 3004 = some (Instr.mk' 3002 0 2 41).encode := by decide +kernel
example : wordAt 64 sumArray 3005 = some (Instr.mk' 3007 0 5 24).encode := by decide +kernel
example : wordAt 64 sumArray 1002 = some (Word.ofInt (-2) .plus) := by decide +kernel

example : let s := (sumArray.program 64).run 40
    s.rA = 23 ∧ s.rI 0 = 0 ∧ s.cell 3007 = 23 ∧ s.time = 25 ∧ s.status = .halted := by
  decide +kernel

example : let s := (sumArray.program 100).run 40
    s.rA = 23 ∧ s.rI 0 = 0 ∧ s.cell 3007 = 23 ∧ s.time = 25 ∧ s.status = .halted := by
  decide +kernel

/-- Find the largest of six numbers and its position. The scan goes down, and a number replaces
the maximum only when it is larger. -/
mixal maxSearch where
        ORIG 2000
DATA    CON  3
        CON  17
        CON  8
        CON  17
        CON  -5
        CON  12
        ORIG 3000
MAIN    ENT1 5
        LDA  DATA,1
        ENT2 5
        JMP  «2F»
«1H»    CMPA DATA,1
        JGE  «2F»
        LDA  DATA,1
        ENT2 0,1
«2H»    DEC1 1
        J1NN «1B»
        HLT
        END  MAIN

/-- The maximum 17 is found first at the place 3, the register rI1 ends at -1, and the run takes
36 units. -/
example : let s := (maxSearch.program 64).run 60
    s.rA = 17 ∧ s.rI 1 = 3 ∧ s.rI 0 = -1 ∧ s.time = 36 ∧ s.status = .halted := by
  decide +kernel

example : let s := (maxSearch.program 100).run 60
    s.rA = 17 ∧ s.rI 1 = 3 ∧ s.rI 0 = -1 ∧ s.time = 36 ∧ s.status = .halted := by
  decide +kernel

/-- Literal constants are placed after the program, and equal ones share a cell. -/
mixal literals where
        ORIG 100
        LDA  =7=
        ADD  =7=
        ADD  = -3 =
        STA  CELL
        HLT
CELL    CON  0
        END  100

example : wordAt 64 literals 100 = some (Instr.mk' 106 0 5 8).encode := by decide +kernel
example : wordAt 64 literals 101 = some (Instr.mk' 106 0 5 1).encode := by decide +kernel
example : wordAt 64 literals 102 = some (Instr.mk' 107 0 5 1).encode := by decide +kernel
example : wordAt 64 literals 103 = some (Instr.mk' 105 0 5 24).encode := by decide +kernel
example : wordAt 64 literals 106 = some (Word.ofInt 7 .plus) := by decide +kernel
example : wordAt 100 literals 107 = some (Word.ofInt (-3) .plus) := by decide +kernel
example : let s := (literals.program 64).run 10
    s.rA = 11 ∧ s.cell 105 = 11 ∧ s.time = 9 ∧ s.status = .halted := by
  decide +kernel

/-- Local symbols `1H`, `1B`, `1F` that are defined twice, and the location counter. -/
mixal locals where
        ORIG 200
«1H»    NOP
        JMP  «1F»
«1H»    NOP
        JMP  «1B»
        JMP  *+2
        JMP  *-5
        END  200

example : wordAt 64 locals 201 = some (Instr.mk' 202 0 0 39).encode := by decide +kernel
example : wordAt 64 locals 203 = some (Instr.mk' 202 0 0 39).encode := by decide +kernel
example : wordAt 64 locals 204 = some (Instr.mk' 206 0 0 39).encode := by decide +kernel
example : wordAt 64 locals 205 = some (Instr.mk' 200 0 0 39).encode := by decide +kernel

/-- Fields, a W-value, `ALF`, and the two kinds of division. -/
mixal misc where
        ORIG 10
        LDA  2000(1:3)
        LDX  5,2(0:2)
        STZ  7,1
        CON  1(1:1),3(2:2)
        CON  -4
        CON  1//2
        CON  17/5*2
        ALF  "AB C"
        END  10

example : wordAt 64 misc 10 = some (Instr.mk' 2000 0 11 8).encode := by decide +kernel
example : wordAt 64 misc 11 = some (Instr.mk' 5 2 2 15).encode := by decide +kernel
example : wordAt 64 misc 12 = some (Instr.mk' 7 1 5 33).encode := by decide +kernel
example : wordAt 64 misc 13 = some ⟨.plus, 1, 3, 0, 0, 0⟩ := by decide +kernel
example : wordAt 64 misc 14 = some ⟨.minus, 0, 0, 0, 0, 4⟩ := by decide +kernel
example : wordAt 64 misc 15 = some ⟨.plus, 32, 0, 0, 0, 0⟩ := by decide +kernel
example : wordAt 100 misc 15 = some ⟨.plus, 50, 0, 0, 0, 0⟩ := by decide +kernel
example : wordAt 64 misc 16 = some ⟨.plus, 0, 0, 0, 0, 6⟩ := by decide +kernel
example : wordAt 64 misc 17 = some ⟨.plus, 1, 2, 0, 3, 0⟩ := by decide +kernel

-- Errors are reported when the block is elaborated.
/-- error: undefined symbol NOWHERE -/
#guard_msgs in
mixal badUndefined where
        JMP  NOWHERE
        END  0

/-- error: symbol X is defined twice -/
#guard_msgs in
mixal badDuplicate where
X       NOP
X       NOP
        END  0

/-- error: value out of range: 1073741824 -/
#guard_msgs in
mixal badRange where
        CON  1073741824
        END  0

end TAOCP.MIX.Asm.SyntaxTests
