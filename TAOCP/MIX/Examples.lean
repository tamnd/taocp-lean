/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Semantics

/-!
# Small MIX programs and instruction checks

Programs run with the byte sizes 64 and 100. The checks agree with the examples in the description of the machine in Section 1.3.1 and with its table of times.
-/

namespace TAOCP.MIX.Examples

variable {b : ℕ} [NeZero b]

/-- The word of the instruction `OP addr,i(f)` with operation code `c`. -/
def ins (addr : ℤ) (i f c : ℕ) : Word b := (Instr.mk' addr i f c).encode

/-- The word with value `v`. -/
def num (v : ℤ) : Word b := Word.ofInt v .plus

/-- Add the cells 1000 to 1002 and store the sum in the cell 1003. The code starts at 3000.

```
3000 ENTA 0
3001 ENT1 3
3002 ADD  999,1
3003 DEC1 1
3004 J1P  3002
3005 STA  1003
3006 HLT
```
-/
def sumProgram (x y z : ℤ) : Program b :=
  ⟨(Mem.zero.patch 1000 [num x, num y, num z]).patch 3000
    [ins 0 0 2 48, ins 3 0 2 49, ins 999 1 5 1, ins 1 0 1 49, ins 3002 0 2 41, ins 1003 0 5 24,
     ins 0 0 2 5], 3000⟩

/-- The sum program ends with the sum in rA and in the cell 1003, rI1 zero, and the time 17u:
two for the setup, three rounds of 4u, then 2u for STA and 1u for HLT. -/
example : let s := (sumProgram (b := 64) 5 7 (-2)).run 30
    s.rA = 10 ∧ s.rI 0 = 0 ∧ s.cell 1003 = 10 ∧ s.time = 17 ∧ s.status = .halted := by decide +kernel

example : let s := (sumProgram (b := 100) 5 7 (-2)).run 30
    s.rA = 10 ∧ s.rI 0 = 0 ∧ s.cell 1003 = 10 ∧ s.time = 17 ∧ s.status = .halted := by decide +kernel

/-- A machine that has halted stays halted and the clock stops. -/
example : let s := (sumProgram (b := 64) 5 7 (-2)).run 300
    s.time = 17 ∧ s.status = .halted := by decide +kernel

/-- The book's example `LDA 1000; INCA 1; STA 1000` takes 5u and adds one to the cell. -/
def incProgram : Program b :=
  ⟨Mem.zero.patch 1000 [num 41] |>.patch 3000 [ins 1000 0 5 8, ins 1 0 0 48, ins 1000 0 5 24], 3000⟩

example : let s := (incProgram (b := 64)).run 3
    s.time = 5 ∧ s.cell 1000 = 42 ∧ s.pc = 3003 := by decide +kernel

/-- Overflow: adding one to the largest word sets the toggle and leaves `+ 0 0 0 0 0`. -/
example : let s : State 64 := { (Program.init ⟨Mem.zero, 0⟩) with a := Word.ofMag .plus (64 ^ 5 - 1) }
    (match s.addReg .a 1 with
    | .ok s' => decide (s'.rA = 0 ∧ s'.ov = true)
    | .error _ => false) = true := by decide +kernel

/-- The undefined case of an address: `LDA 4000` stops the machine. -/
example : let p : Program 64 := ⟨Mem.zero.patch 0 [ins 4000 0 5 8], 0⟩
    (p.run 1).status = .fault .address := by decide +kernel

/-- MUL, the example `+ 1 1 1 1 1` times `+ 1 1 1 1 1`. -/
example : (Word.mul (⟨.plus, 1, 1, 1, 1, 1⟩ : Word 64) ⟨.plus, 1, 1, 1, 1, 1⟩)
    = (⟨.plus, 0, 1, 2, 3, 4⟩, ⟨.plus, 5, 4, 3, 2, 1⟩) := by decide

/-- DIV, the example `rAX = 17` divided by 3: quotient 5, remainder 2. -/
example : Word.div (Word.zero : Word 64) ⟨.plus, 0, 0, 0, 0, 17⟩ ⟨.plus, 0, 0, 0, 0, 3⟩
    = some (⟨.plus, 0, 0, 0, 0, 5⟩, ⟨.plus, 0, 0, 0, 0, 2⟩) := by decide

/-- DIV overflow: a zero divisor gives `none`. -/
example : Word.div (Word.zero : Word 64) Word.zero Word.zero = none := by decide

/-- The shift examples of the book, from `+ 1 2 3 4 5` and `- 6 7 8 9 10`. -/
def shiftA : Word 64 := ⟨.plus, 1, 2, 3, 4, 5⟩

/-- Register X of the shift examples. -/
def shiftX : Word 64 := ⟨.minus, 6, 7, 8, 9, 10⟩

example : Word.shiftRightAX shiftA shiftX 1
    = (⟨.plus, 0, 1, 2, 3, 4⟩, ⟨.minus, 5, 6, 7, 8, 9⟩) := by decide

example : Word.shiftLeftAX shiftA shiftX 1
    = (⟨.plus, 2, 3, 4, 5, 6⟩, ⟨.minus, 7, 8, 9, 10, 0⟩) := by decide

example : Word.rotateRightAX shiftA shiftX 4
    = (⟨.plus, 7, 8, 9, 10, 1⟩, ⟨.minus, 2, 3, 4, 5, 6⟩) := by decide

example : Word.rotateLeftAX shiftA shiftX 1
    = (⟨.plus, 2, 3, 4, 5, 6⟩, ⟨.minus, 7, 8, 9, 10, 1⟩) := by decide

/-- NUM and CHAR, the example of the book. -/
example : (Word.num (⟨.minus, 0, 0, 31, 32, 39⟩ : Word 64) ⟨.plus, 37, 57, 47, 30, 30⟩).1.value
    = -12977700 := by decide

example : Word.char (⟨.minus, 0, 0, 0, 0, 0⟩ : Word 64) ⟨.plus, 0, 0, 0, 0, 0⟩ |>.1.sign = .minus := by
  decide

example : Word.char (Word.ofInt (-12977699) .plus : Word 64) ⟨.plus, 37, 57, 47, 30, 30⟩
    = (⟨.minus, 30, 30, 31, 32, 39⟩, ⟨.plus, 37, 37, 36, 39, 39⟩) := by decide

/-! ### Single instructions -/

/-- The start state used by the checks of single instructions. -/
def s0 : State b := Program.init ⟨Mem.zero, 0⟩

/-- Run the instruction word `w` once, from the cell 3000 of the state `s`. -/
def runOne (s : State b) (w : Word b) : State b :=
  { s with mem := s.mem.set ⟨3000, by decide⟩ w, pc := 3000 }.step

/-- The instruction `LDA 2000,2(0:3)` of the book is `+ 2000 2 3 8`, and it decodes back. -/
example : (Instr.mk' 2000 2 3 8).encode (b := 64) = ⟨.plus, 31, 16, 2, 3, 8⟩ := by decide

example : ((Instr.mk' 2000 2 3 8).encode (b := 64)).decode = Instr.mk' 2000 2 3 8 := by decide

example : ((Instr.mk' (-2000) 4 5 8).encode (b := 100)).decode = Instr.mk' (-2000) 4 5 8 := by
  decide

example : ((Instr.mk' 3999 6 45 63).encode (b := 64)).decode = Instr.mk' 3999 6 45 63 := by
  decide

/-- Every word is the encoding of its decoding. -/
example : (Word.decode (⟨.minus, 63, 0, 7, 45, 39⟩ : Word 64)).encode (b := 64)
    = ⟨.minus, 63, 0, 7, 45, 39⟩ := by
  decide

/-- The cells 1000 to 1002 hold 7, 8, 9. -/
def moveMem : Mem b := Mem.zero.patch 1000 [num 7, num 8, num 9]

/-- MOVE 1000(3) with rI1 = 999: the three words move down by one, rI1 becomes 1002, the time is
`1 + 2 * 3`. -/
example : let s := runOne ({ s0 with mem := moveMem, i := fun _ => Half.ofMag .plus 999 } : State 64)
            (ins 1000 0 3 7)
    s.cell 999 = 7 ∧ s.cell 1000 = 8 ∧ s.cell 1001 = 9 ∧ s.cell 1002 = 9 ∧ s.rI 0 = 1002 ∧
      s.time = 7 ∧ s.status = .running := by decide +kernel

/-- MOVE 1000(3) with rI1 = 1001: the words move one at a time, so the word of the cell 1000 is
copied three times. -/
example : let s := runOne ({ s0 with mem := moveMem, i := fun _ => Half.ofMag .plus 1001 } : State 100)
            (ins 1000 0 3 7)
    s.cell 1000 = 7 ∧ s.cell 1001 = 7 ∧ s.cell 1002 = 7 ∧ s.cell 1003 = 7 ∧ s.rI 0 = 1004 ∧
      s.time = 7 := by decide +kernel

/-- MOVE with `F = 0` changes nothing but the clock and the program counter. -/
example : let s := runOne ({ s0 with mem := moveMem, i := fun _ => Half.ofMag .plus 999 } : State 64)
            (ins 1000 0 0 7)
    s.cell 999 = 0 ∧ s.rI 0 = 999 ∧ s.time = 1 ∧ s.pc = 3001 := by decide +kernel

/-- The cell 1000 holds `+ 1 2 3 4 5`. -/
def cmpMem : Mem b := Mem.zero.patch 1000 [⟨.plus, 1, 2, 3, 4, 5⟩]

/-- CMPA: with rA = `- 1 2 3 4 5`, the whole words compare LESS, the field (1:5) compares EQUAL,
and the field (4:5) of `- 1 2 3 9 9` compares GREATER. -/
example : (runOne ({ s0 with mem := cmpMem, a := ⟨.minus, 1, 2, 3, 4, 5⟩ } : State 64)
    (ins 1000 0 5 56)).cmp = .lt := by decide +kernel

example : (runOne ({ s0 with mem := cmpMem, a := ⟨.minus, 1, 2, 3, 4, 5⟩ } : State 64)
    (ins 1000 0 13 56)).cmp = .eq := by decide +kernel

example : (runOne ({ s0 with mem := cmpMem, a := ⟨.minus, 1, 2, 3, 9, 9⟩, cmp := .lt } : State 100)
    (ins 1000 0 37 56)).cmp = .gt := by decide +kernel

/-- Minus zero equals plus zero, and the field (0:0) always compares EQUAL. -/
example : (runOne ({ s0 with a := ⟨.minus, 0, 0, 0, 0, 0⟩, cmp := .lt } : State 64)
    (ins 1000 0 5 56)).cmp = .eq := by decide +kernel

example : (runOne ({ s0 with mem := cmpMem, a := ⟨.minus, 9, 9, 9, 9, 9⟩, cmp := .gt } : State 64)
    (ins 1000 0 0 56)).cmp = .eq := by decide +kernel

/-- CMP1 with the field (1:2) sees only zero bytes of rI1, so it cannot give GREATER. -/
example : (runOne ({ s0 with mem := cmpMem, i := fun _ => Half.ofMag .plus 4000 } : State 64)
    (ins 1000 0 10 57)).cmp = .lt := by decide +kernel

/-- A state with rJ = 77, the overflow toggle `ov` and the comparison indicator `c`. -/
def jState (ov : Bool) (c : Ordering) : State b :=
  { s0 with j := Half.ofMag .plus 77, ov := ov, cmp := c }

/-- JMP 1000 jumps and sets rJ to the address of the next instruction. -/
example : let s := runOne (jState false .eq : State 64) (ins 1000 0 0 39)
    s.pc = 1000 ∧ s.rJ = 3001 ∧ s.time = 1 := by decide +kernel

/-- JSJ 1000 jumps and keeps rJ. -/
example : let s := runOne (jState false .eq : State 64) (ins 1000 0 1 39)
    s.pc = 1000 ∧ s.rJ = 77 := by decide +kernel

/-- JL taken: rJ is set. JL not taken: the program goes on and rJ stays. -/
example : let s := runOne (jState false .lt : State 100) (ins 1000 0 4 39)
    s.pc = 1000 ∧ s.rJ = 3001 ∧ s.cmp = .lt := by decide +kernel

example : let s := runOne (jState false .gt : State 100) (ins 1000 0 4 39)
    s.pc = 3001 ∧ s.rJ = 77 := by decide +kernel

/-- JNE jumps on GREATER, JLE does not. -/
example : (runOne (jState false .gt : State 64) (ins 1000 0 8 39)).pc = 1000 := by decide +kernel

example : (runOne (jState false .gt : State 64) (ins 1000 0 9 39)).pc = 3001 := by decide +kernel

/-- JOV with the toggle on: the toggle goes off and the jump sets rJ. With the toggle off nothing
happens. -/
example : let s := runOne (jState true .eq : State 64) (ins 1000 0 2 39)
    s.pc = 1000 ∧ s.ov = false ∧ s.rJ = 3001 := by decide +kernel

example : let s := runOne (jState false .eq : State 64) (ins 1000 0 2 39)
    s.pc = 3001 ∧ s.ov = false ∧ s.rJ = 77 := by decide +kernel

/-- JNOV with the toggle on: no jump, and the toggle goes off. With the toggle off: a jump. -/
example : let s := runOne (jState true .eq : State 100) (ins 1000 0 3 39)
    s.pc = 3001 ∧ s.ov = false ∧ s.rJ = 77 := by decide +kernel

example : let s := runOne (jState false .eq : State 100) (ins 1000 0 3 39)
    s.pc = 1000 ∧ s.rJ = 3001 := by decide +kernel

/-- JAZ jumps on minus zero. JAP does not. JANN does. -/
example : (runOne ({ jState false .eq with a := ⟨.minus, 0, 0, 0, 0, 0⟩ } : State 64)
    (ins 1000 0 1 40)).pc = 1000 := by decide +kernel

example : let s := runOne ({ jState false .eq with a := ⟨.minus, 0, 0, 0, 0, 0⟩ } : State 64)
            (ins 1000 0 2 40)
    s.pc = 3001 ∧ s.rJ = 77 := by decide +kernel

example : (runOne ({ jState false .eq with a := ⟨.minus, 0, 0, 0, 0, 0⟩ } : State 64)
    (ins 1000 0 3 40)).pc = 1000 := by decide +kernel

/-- J1P with rI1 = -5 does not jump. J1N does. -/
example : (runOne ({ jState false .eq with i := fun _ => Half.ofMag .minus 5 } : State 100)
    (ins 1000 0 2 41)).pc = 3001 := by decide +kernel

example : (runOne ({ jState false .eq with i := fun _ => Half.ofMag .minus 5 } : State 100)
    (ins 1000 0 0 41)).pc = 1000 := by decide +kernel

/-- The cell 1000 holds `- 1 2 3 4 5`, and rJ is 77. -/
def stjState : State b :=
  { jState false .eq with mem := Mem.zero.patch 1000 [⟨.minus, 1, 2, 3, 4, 5⟩] }

/-- STJ 1000 with its normal field (0:2): the address part gets rJ with the sign plus, and bytes 3
to 5 stay. -/
example : let s := runOne (stjState : State 64) (ins 1000 0 2 32)
    (s.mem ⟨1000, by decide⟩).decode = ⟨.plus, 77, 3, 4, 5⟩ := by decide +kernel

/-- STJ after a jump stores the return address, in 2u. -/
example : let s := runOne ({ stjState with j := Half.ofMag .plus 3001 } : State 100)
            (ins 1000 0 2 32)
    (s.mem ⟨1000, by decide⟩).decode = ⟨.plus, 3001, 3, 4, 5⟩ ∧ s.time = 2 := by decide +kernel

/-- ENTA 0 loads plus zero, ENTA -0 loads minus zero, and ENN3 0,3 keeps minus zero in rI3. -/
example : (runOne ({ s0 with a := ⟨.minus, 1, 2, 3, 4, 5⟩ } : State 64) (ins 0 0 2 48)).a
    = ⟨.plus, 0, 0, 0, 0, 0⟩ := by decide +kernel

example : (runOne (s0 : State 64) (⟨.minus, 0, 0, 0, 2, 48⟩ : Word 64)).a
    = ⟨.minus, 0, 0, 0, 0, 0⟩ := by decide +kernel

example : ((runOne ({ s0 with i := fun _ => Half.ofMag .minus 0 } : State 64) (ins 0 3 3 51)).i 2)
    = Half.ofMag .minus 0 := by decide +kernel

/-- ADD with a zero sum keeps the sign of rA. -/
example : (runOne ({ s0 with a := ⟨.minus, 0, 0, 0, 0, 5⟩, mem := Mem.zero.patch 1000 [num 5] }
        : State 64)
    (ins 1000 0 5 1)).a = ⟨.minus, 0, 0, 0, 0, 0⟩ := by decide +kernel

/-- LDAN of a field without the sign loads a minus sign. -/
example : (runOne ({ s0 with mem := cmpMem } : State 64) (ins 1000 0 13 16)).a
    = ⟨.minus, 1, 2, 3, 4, 5⟩ := by decide +kernel

/-- LD1 of a word with a nonzero byte 3 is undefined. -/
example : (runOne ({ s0 with mem := cmpMem } : State 64) (ins 1000 0 5 9)).status
    = .fault .register := by decide +kernel

end TAOCP.MIX.Examples
