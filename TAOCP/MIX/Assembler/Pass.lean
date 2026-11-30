/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Semantics
import TAOCP.MIX.Assembler.Expr

/-!
# The two passes of the assembler (Section 1.3.2)

A program is a list of lines. The first pass runs the location counter, defines the symbols and collects the literal constants. It gives the list of cells to fill, each with its location and its line. The second pass turns every cell into a word, now that all symbols have a value, so future references work. The literal constants are placed after the program, in the order of their first use, and the `END` label gets the first location after them.

The address of the first instruction is the value of the `END` operand. An error is reported with the index of the line, counted from 0.
-/

namespace TAOCP.MIX.Asm

variable {b : ℕ}

/-- The operand of a line. -/
inductive Opnd where
  /-- The parts separated by commas. The first part is the `A` part. When `lit` is given, the
  `A` part is that literal constant `=...=`, and the first part is empty. -/
  | items (lit : Option (List Item)) (parts : List Item)
  /-- The five characters of an `ALF` line. -/
  | alf (s : String)
  deriving DecidableEq, Repr

/-- A line of a MIXAL program: an optional label, an operation and an operand. -/
structure Line where
  /-- The symbol in the location field. -/
  label : Option String := none
  /-- The operation: a MIX mnemonic or a pseudo operation. -/
  op : String
  /-- The operand. -/
  opnd : Opnd := .items none []
  deriving DecidableEq, Repr

/-- A program. -/
abbrev Source := List Line

/-- The registers of the families of instructions, with their number from 0 (A) to 7 (X). -/
def regNames : List String := ["A", "1", "2", "3", "4", "5", "6", "X"]

/-- The mnemonics of the MIX model, with their operation code `C` and their usual `F`. -/
def opTable : List (String × ℕ × ℕ) :=
  [("NOP", 0, 0), ("ADD", 1, 5), ("SUB", 2, 5), ("MUL", 3, 5), ("DIV", 4, 5),
   ("NUM", 5, 0), ("CHAR", 5, 1), ("HLT", 5, 2),
   ("SLA", 6, 0), ("SRA", 6, 1), ("SLAX", 6, 2), ("SRAX", 6, 3), ("SLC", 6, 4), ("SRC", 6, 5),
   ("MOVE", 7, 1), ("STJ", 32, 2), ("STZ", 33, 5),
   ("JBUS", 34, 0), ("IOC", 35, 0), ("IN", 36, 0), ("OUT", 37, 0), ("JRED", 38, 0),
   ("JMP", 39, 0), ("JSJ", 39, 1), ("JOV", 39, 2), ("JNOV", 39, 3), ("JL", 39, 4),
   ("JE", 39, 5), ("JG", 39, 6), ("JGE", 39, 7), ("JNE", 39, 8), ("JLE", 39, 9)]
  ++ (regNames.zipIdx.flatMap fun (r, k) =>
    [("LD" ++ r, 8 + k, 5), ("LD" ++ r ++ "N", 16 + k, 5), ("ST" ++ r, 24 + k, 5),
     ("CMP" ++ r, 56 + k, 5), ("INC" ++ r, 48 + k, 0), ("DEC" ++ r, 48 + k, 1),
     ("ENT" ++ r, 48 + k, 2), ("ENN" ++ r, 48 + k, 3)])
  ++ (regNames.zipIdx.flatMap fun (r, k) =>
    [("J" ++ r ++ "N", 40 + k, 0), ("J" ++ r ++ "Z", 40 + k, 1), ("J" ++ r ++ "P", 40 + k, 2),
     ("J" ++ r ++ "NN", 40 + k, 3), ("J" ++ r ++ "NZ", 40 + k, 4), ("J" ++ r ++ "NP", 40 + k, 5)])

/-- The operation code and the usual `F` of a mnemonic. -/
def opLookup (s : String) : Option (ℕ × ℕ) := (opTable.find? fun p => p.1 = s).map (·.2)

/-- The MIX character code of a character. -/
def charCode (c : Char) : Option ℕ :=
  if c = ' ' then some 0
  else if 'A' ≤ c ∧ c ≤ 'I' then some (c.toNat - 64)
  else if c = 'Δ' then some 10
  else if 'J' ≤ c ∧ c ≤ 'R' then some (c.toNat - 64 + 1)
  else if c = 'Σ' then some 20
  else if c = 'Π' then some 21
  else if 'S' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 64 + 2)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48 + 30)
  else (".,()+-*/=$<>@;:'".toList.idxOf? c).map (· + 40)


/-! ### Words -/

variable [NeZero b]

/-- The word of a W-value: the terms `E(F)` stored one after the other into a word that starts as
plus zero. A term without a field has the field `(0:5)`. An empty term is skipped. -/
def Ctx.wvalue (c : Ctx b) (l : List Item) : Except ErrKind (Word b) :=
  l.foldlM (fun w it => do
    match it.e, it.f with
    | none, none => pure w
    | none, some _ => throw (.badOperand "a field needs a value")
    | some e, f => do
      let v ← c.expr e
      let code ← match f with
        | none => pure 5
        | some f => c.expr f
      match Field.decode code.toNat with
      | some fld => if 0 ≤ code then pure (Word.store fld (Word.ofInt v .plus) w)
                    else throw (.badField code)
      | none => throw (.badField code)) Word.zero

/-- The word of an instruction with operation code `cc` and usual field `f0`. The `A` part is the
literal address `litAddr` when the operand is a literal constant. -/
def Ctx.instr (c : Ctx b) (cc f0 : ℕ) (litAddr : Option ℤ) (parts : List Item) :
    Except ErrKind (Word b) := do
  if 2 < parts.length then throw (.badOperand "too many parts")
  let a0 := parts[0]?
  let i0 := parts[1]?
  if i0.isSome ∧ (a0.bind (·.f)).isSome then throw (.badOperand "the field follows the index")
  let ev (e : Option Expr) (d : ℤ) : Except ErrKind ℤ :=
    match e with
    | some e => c.expr e
    | none => pure d
  let a ← match litAddr with
    | some v => if (a0.bind (·.e)).isSome then throw (.badOperand "literal and address") else pure v
    | none => ev (a0.bind (·.e)) 0
  let i ← ev (i0.bind (·.e)) 0
  let f ← ev ((i0.bind (·.f)) <|> (a0.bind (·.f))) f0
  if b ^ 2 ≤ a.natAbs then throw (.range "address" a)
  if i < 0 ∨ b ≤ i then throw (.range "index" i)
  if f < 0 ∨ b ≤ f then throw (.range "field" f)
  pure (Instr.mk' a i.toNat f.toNat cc).encode

/-- The word of an `ALF` line. A short text is filled with blanks on the right. -/
def alfWord (s : String) : Except ErrKind (Word b) := do
  let cs := s.toList
  if 5 < cs.length then throw (.badOperand "ALF takes at most five characters")
  let cs := cs ++ List.replicate (5 - cs.length) ' '
  let codes ← cs.mapM fun ch =>
    match charCode ch with
    | some n => pure n
    | none => throw (.badChar ch)
  match codes with
  | [c1, c2, c3, c4, c5] => pure ⟨.plus, byteOf c1, byteOf c2, byteOf c3, byteOf c4, byteOf c5⟩
  | _ => throw (.badOperand "ALF takes five characters")

/-! ### The first pass -/

/-- A cell to fill: its location, the index of its line, and the line. -/
structure Slot where
  /-- The location. -/
  loc : ℕ
  /-- The index of the line. -/
  idx : ℕ
  /-- The line: a `CON`, an `ALF` or an instruction. -/
  line : Line
  deriving Repr

/-- The state of the first pass. -/
structure St where
  /-- The symbols so far. -/
  syms : Syms := {}
  /-- The location counter. -/
  loc : ℕ := 0
  /-- The cells so far. -/
  slots : List Slot := []
  /-- The distinct literal constants, in order of first use. -/
  lits : List (List Item) := []

/-- The result of the first pass. -/
structure Pass1 where
  /-- All symbols. -/
  syms : Syms
  /-- The cells of the program. -/
  slots : List Slot
  /-- The literal constants. They are placed from `endLoc` on. -/
  lits : List (List Item)
  /-- The location counter at the `END` line. -/
  endLoc : ℕ
  /-- The index of the `END` line. -/
  endIdx : ℕ
  /-- The operand of the `END` line. -/
  endParts : List Item

/-- Define the label of a line, if it has one. -/
def St.defineLabel (st : St) (k : ℕ) (l : Line) (v : ℤ) : Except ErrKind St :=
  match l.label with
  | none => pure st
  | some s => do pure { st with syms := ← st.syms.define k s v }

/-- The parts of the operand of a pseudo operation. -/
def Line.parts (l : Line) : Except ErrKind (List Item) :=
  match l.opnd with
  | .items none p => pure p
  | _ => throw (.badOperand "a W-value is expected")

/-- One line of the first pass, for a line that is not `END`. -/
def pass1Step (b : ℕ) [NeZero b] (st : St) (k : ℕ) (l : Line) : Except ErrKind St := do
  let c : Ctx b := ⟨st.syms, st.loc, k⟩
  let slot : Slot := ⟨st.loc, k, l⟩
  match l.op with
  | "EQU" =>
    let some s := l.label | throw (.badOperand "EQU needs a label")
    let v := (← c.wvalue (← l.parts)).value
    pure { st with syms := ← st.syms.define k s v }
  | "ORIG" =>
    let st ← st.defineLabel k l st.loc
    let v := (← c.wvalue (← l.parts)).value
    if v < 0 ∨ memSize < v then throw (.range "location" v)
    pure { st with loc := v.toNat }
  | "CON" | "ALF" =>
    let st ← st.defineLabel k l st.loc
    pure { st with loc := st.loc + 1, slots := st.slots ++ [slot] }
  | op =>
    if (opLookup op).isNone then throw (.unknownOp op)
    let st ← st.defineLabel k l st.loc
    let lits := match l.opnd with
      | .items (some lit) _ => if st.lits.contains lit then st.lits else st.lits ++ [lit]
      | _ => st.lits
    pure { st with loc := st.loc + 1, slots := st.slots ++ [slot], lits := lits }

/-- The first pass over the lines from the index `k`. It stops at `END`. -/
def pass1Go (b : ℕ) [NeZero b] : List Line → ℕ → St → Except (ℕ × ErrKind) Pass1
  | [], k, _ => throw (k, .noEnd)
  | l :: ls, k, st =>
    if l.op = "END" then
      match l.parts, st.defineLabel k l (st.loc + st.lits.length) with
      | .ok parts, .ok st' =>
        pure ⟨st'.syms, st.slots, st.lits, st.loc, k, parts⟩
      | .error e, _ => throw (k, e)
      | _, .error e => throw (k, e)
    else
      match pass1Step b st k l with
      | .ok st' => pass1Go b ls (k + 1) st'
      | .error e => throw (k, e)

/-- The first pass over a program. -/
def pass1 (b : ℕ) [NeZero b] (src : Source) : Except (ℕ × ErrKind) Pass1 := pass1Go b src 0 {}

/-! ### The second pass -/

/-- The word of a cell, when all symbols have values. -/
def slotWord (p : Pass1) (s : Slot) : Except ErrKind (Word b) :=
  let c : Ctx b := ⟨p.syms, s.loc, s.idx⟩
  match s.line.op, s.line.opnd with
  | "CON", .items none parts => c.wvalue parts
  | "ALF", .alf str => alfWord str
  | op, .items lit parts =>
    match opLookup op with
    | none => throw (.unknownOp op)
    | some (cc, f0) =>
      match lit with
      | none => c.instr cc f0 none parts
      | some l =>
        match p.lits.idxOf? l with
        | some j => c.instr cc f0 (some ((p.endLoc + j : ℕ) : ℤ)) parts
        | none => throw (.badOperand "literal not found")
  | _, _ => throw (.badOperand "operand does not fit the operation")

/-- The cell of a slot: its location and its word. -/
def cell (p : Pass1) (s : Slot) : Except (ℕ × ErrKind) (ℕ × Word b) :=
  match slotWord p s with
  | .error e => throw (s.idx, e)
  | .ok w =>
    if s.loc < memSize then pure (s.loc, w) else throw (s.idx, ErrKind.range "location" s.loc)

/-- Assemble a program for the byte size `b`: the memory image and the start address. An error
comes with the index of its line. -/
def assemble (src : Source) : Except (ℕ × ErrKind) (Program b) := do
  let p ← pass1 b src
  let lits : List Slot := p.lits.zipIdx.map fun (l, j) =>
    ⟨p.endLoc + j, p.endIdx, ⟨none, "CON", .items none l⟩⟩
  let cells ← (p.slots ++ lits).mapM (cell p)
  let c : Ctx b := ⟨p.syms, p.endLoc, p.endIdx⟩
  let start ← match c.wvalue p.endParts with
    | .ok w => pure (w.fieldMag (Field.of 4 5))
    | .error e => throw (p.endIdx, e)
  pure ⟨cells.foldl (fun m x => m.patch x.1 [x.2]) Mem.zero, start⟩

/-- The assembled program, or the empty program when there is an error. Use `assemble` to see the
error. -/
def Source.program (b : ℕ) [NeZero b] (src : Source) : Program b :=
  match assemble (b := b) src with
  | .ok p => p
  | .error _ => ⟨Mem.zero, 0⟩

end TAOCP.MIX.Asm
