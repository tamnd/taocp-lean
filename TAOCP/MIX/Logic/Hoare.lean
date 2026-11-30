/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Basic
import TAOCP.MIX.Logic.Frame

/-!
# The MIX program logic: triples with exact time

A piece of code is a list of pairs of an address and an instruction. The code is loaded in a memory when each of these cells decodes to its instruction.

The triple `Triple c W P e t x Q` says: from every running state with the code `c` loaded, the program counter at the entry `e` and `P` true, the machine reaches, after exactly `t` units of time and without a fault, a running state with the code still loaded, the program counter at the exit `x` and `Q` true. On the way it writes only cells whose addresses are in `W`.

The time `t` is a number, not a function of the state. A time that depends on the data is stated with a ghost variable: a family of triples, one for each value of the data.

The rules are theorems about `State.run`: `Triple.refl`, `Triple.seq`, `Triple.conseq`, `Triple.cases`, `Triple.exists`, `Triple.instr`, `Triple.instr_next`, the jump rules `Triple.jmp`, `Triple.cmpJump_taken`, `Triple.cmpJump_not`, `Triple.regJump_taken`, `Triple.regJump_not`, the loop rule `Triple.loop`, the frame rule `Triple.frame`, the rule `Triple.code_mono` that adds code, and the rule `Triple.code_pre` for code that the precondition puts in memory. The inductive `Derives` collects the rules as a proof system, and `Derives.sound` says that every derivable triple holds. The theorem `Triple.halts` gives the halted state when the exit holds HLT.
-/

namespace TAOCP.MIX

open Finset

variable {b : ℕ} [NeZero b]

/-- A piece of MIX code: the instruction at each of some addresses. -/
abbrev Code := List (ℕ × Instr)

/-- The code `c` is loaded in the memory `m`: each of its addresses is a cell that decodes to its instruction. -/
def Code.Loaded (c : Code) (m : Mem b) : Prop :=
  ∀ p ∈ c, ∃ h : p.1 < memSize, (m ⟨p.1, h⟩).decode = p.2

/-- The memory `m'` agrees with `m` outside the set of addresses `W`. -/
def Mem.Agree (W : Set ℕ) (m m' : Mem b) : Prop :=
  ∀ k : Fin memSize, k.val ∉ W → m' k = m k

omit [NeZero b] in
theorem Mem.Agree.refl (W : Set ℕ) (m : Mem b) : Mem.Agree W m m := fun _ _ => rfl

omit [NeZero b] in
theorem Mem.Agree.trans {W : Set ℕ} {m1 m2 m3 : Mem b} (h1 : Mem.Agree W m1 m2)
    (h2 : Mem.Agree W m2 m3) : Mem.Agree W m1 m3 := fun k hk => (h2 k hk).trans (h1 k hk)

omit [NeZero b] in
theorem Mem.Agree.mono {W W' : Set ℕ} {m m' : Mem b} (h : Mem.Agree W m m') (hW : W ⊆ W') :
    Mem.Agree W' m m' := fun k hk => h k (fun h' => hk (hW h'))

omit [NeZero b] in
/-- Code in cells that are not written stays loaded. -/
theorem Code.Loaded.of_agree {c : Code} {W : Set ℕ} {m m' : Mem b} (hc : c.Loaded m)
    (hW : ∀ p ∈ c, p.1 ∉ W) (h : Mem.Agree W m m') : c.Loaded m' := by
  intro p hp
  obtain ⟨hl, hd⟩ := hc p hp
  exact ⟨hl, by rw [h ⟨p.1, hl⟩ (hW p hp)]; exact hd⟩

omit [NeZero b] in
theorem Code.Loaded.fetch {c : Code} {s : State b} {ins : Instr} (hc : c.Loaded s.mem)
    (hp : (s.pc, ins) ∈ c) : s.fetch = some ins := by
  obtain ⟨hl, hd⟩ := hc _ hp
  exact State.fetch_eq hl hd

/-- The machine is running, the program counter is at `e` and the code `c` is loaded. -/
def State.Ready (c : Code) (e : ℕ) (s : State b) : Prop :=
  s.status = .running ∧ s.pc = e ∧ c.Loaded s.mem

/-- The triple of the program logic. From a running state at `e` with `c` loaded and `P` true, the machine reaches a running state at `x` with `c` loaded and `Q` true, after exactly `t` units of time, and writes only cells in `W` on the way. -/
def Triple (c : Code) (W : Set ℕ) (P : State b → Prop) (e t x : ℕ) (Q : State b → Prop) :
    Prop :=
  ∀ s : State b, s.Ready c e → P s → ∃ n,
    (State.run n s).Ready c x ∧ (State.run n s).time = s.time + t ∧
      Mem.Agree W s.mem (State.run n s).mem ∧ Q (State.run n s)

namespace Triple

variable {c : Code} {W : Set ℕ} {P Q R : State b → Prop} {e t x : ℕ}

/-- The empty piece of code takes no time. -/
theorem refl (c : Code) (W : Set ℕ) (P : State b → Prop) (e : ℕ) : Triple c W P e 0 e P :=
  fun s hs hP => ⟨0, hs, by simp [State.run], Mem.Agree.refl W s.mem, hP⟩

/-- Sequencing: the times add. -/
theorem seq {y t1 t2 : ℕ} (h1 : Triple c W P e t1 y R) (h2 : Triple c W R y t2 x Q) :
    Triple c W P e (t1 + t2) x Q := by
  intro s hs hP
  obtain ⟨n1, hr1, ht1, ha1, hR⟩ := h1 s hs hP
  obtain ⟨n2, hr2, ht2, ha2, hQ⟩ := h2 _ hr1 hR
  refine ⟨n1 + n2, ?_, ?_, ?_, ?_⟩ <;> rw [State.run_add]
  · exact hr2
  · rw [ht2, ht1, Nat.add_assoc]
  · exact ha1.trans ha2
  · exact hQ

/-- Consequence: a stronger precondition, a weaker postcondition and a larger write set. -/
theorem conseq {P' Q' : State b → Prop} {W' : Set ℕ} (h : Triple c W P e t x Q)
    (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s) (hW : W ⊆ W') : Triple c W' P' e t x Q' := by
  intro s hs hP'
  obtain ⟨n, hr, ht, ha, hq⟩ := h s hs (hP s hP')
  exact ⟨n, hr, ht, ha.mono hW, hQ _ hq⟩

theorem pre {P' : State b → Prop} (h : Triple c W P e t x Q) (hP : ∀ s, P' s → P s) :
    Triple c W P' e t x Q :=
  h.conseq hP (fun _ h => h) subset_rfl

theorem post {Q' : State b → Prop} (h : Triple c W P e t x Q) (hQ : ∀ s, Q s → Q' s) :
    Triple c W P e t x Q' :=
  h.conseq (fun _ h => h) hQ subset_rfl

/-- The time of a triple may be written in another form. -/
theorem time_eq {t' : ℕ} (h : Triple c W P e t x Q) (ht : t = t') : Triple c W P e t' x Q :=
  ht ▸ h

/-- Case analysis on a property of the state at the entry. -/
theorem cases (B : State b → Prop) (h1 : Triple c W (fun s => P s ∧ B s) e t x Q)
    (h2 : Triple c W (fun s => P s ∧ ¬ B s) e t x Q) : Triple c W P e t x Q := by
  intro s hs hP
  by_cases hB : B s
  · exact h1 s hs ⟨hP, hB⟩
  · exact h2 s hs ⟨hP, hB⟩

/-- A precondition with an existential: one triple for each witness, with the same time. -/
theorem «exists» {α : Sort*} {P : α → State b → Prop} (h : ∀ a, Triple c W (P a) e t x Q) :
    Triple c W (fun s => ∃ a, P a s) e t x Q := by
  intro s hs ⟨a, ha⟩
  exact h a s hs ha

/-- A fact that does not depend on the state may be assumed in the proof of a triple. -/
theorem hyp {φ : Prop} (h : φ → Triple c W P e t x Q) : Triple c W (fun s => φ ∧ P s) e t x Q := by
  intro s hs ⟨hφ, hP⟩
  exact h hφ s hs hP

/-- A precondition that gives no case is never met. -/
theorem of_false : Triple c W (fun _ => False) e t x Q := fun _ _ h => h.elim

/-- One instruction. The instruction at `e` does not fault on the state after its fetch, and its result is at `x`, keeps the code, writes only cells in `W` and satisfies `Q`. The time is the time of the instruction. -/
theorem instr {ins : Instr} (hc : (e, ins) ∈ c)
    (h : ∀ s : State b, s.Ready c e → P s → ∃ s', (s.advance ins).exec ins = .ok s' ∧
      s'.Ready c x ∧ Mem.Agree W s.mem s'.mem ∧ Q s') :
    Triple c W P e ins.time x Q := by
  intro s hs hP
  obtain ⟨s', hx, hr, ha, hq⟩ := h s hs hP
  have hf : s.fetch = some ins := hs.2.2.fetch (hs.2.1 ▸ hc)
  refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> simp only [State.run] <;>
    rw [State.step_of_exec hs.1 hf hx]
  · exact hr
  · rw [State.exec_time hx]; rfl
  · exact ha
  · exact hq

/-- One instruction that is not a store, MOVE, a jump or HLT. Its result is at the next cell and the memory does not change, so only the effect on `Q` is left to show. -/
theorem instr_next {ins : Instr} (hc : (e, ins) ∈ c) (h7 : ins.c ≠ 7)
    (hst : ¬ (24 ≤ ins.c ∧ ins.c ≤ 33)) (h39 : ins.c ≠ 39) (hj : ¬ (40 ≤ ins.c ∧ ins.c ≤ 47))
    (hh : ¬ (ins.c = 5 ∧ ins.f = 2))
    (h : ∀ s : State b, s.Ready c e → P s → ∃ s', (s.advance ins).exec ins = .ok s' ∧ Q s') :
    Triple c W P e ins.time (e + 1) Q := by
  apply instr hc
  intro s hs hP
  obtain ⟨s', hx, hq⟩ := h s hs hP
  obtain ⟨-, hst', hpc, hmem⟩ := State.exec_frame hx
  have hm : s'.mem = s.mem := by
    funext k
    rcases hmem k with e' | e' | e'
    · exact e'
    · exact absurd e' h7
    · exact absurd ⟨e'.1, e'.2.1⟩ hst
  refine ⟨s', hx, ⟨?_, ?_, hm ▸ hs.2.2⟩, by rw [hm]; exact Mem.Agree.refl W _, hq⟩
  · rcases hst' with e' | e'
    · exact e'.trans hs.1
    · exact absurd e' hh
  · rcases hpc with e' | e' | e'
    · rw [e']; simp [hs.2.1]
    · exact absurd e' h39
    · exact absurd e' hj

/-- The state after a jump from `e` to `L` that is taken. -/
def _root_.TAOCP.MIX.State.jumped (s : State b) (e L : ℕ) : State b :=
  { s with pc := L, j := Half.ofMag .plus (e + 1), time := s.time + 1 }

/-- The state after a jump at `e` that is not taken. -/
def _root_.TAOCP.MIX.State.passed (s : State b) (e : ℕ) : State b :=
  { s with pc := e + 1, time := s.time + 1 }

omit [NeZero b] in
/-- A jump instruction with address `L` and no index. Its address is `L`. -/
theorem effAddr_jump [ByteSize b] (s : State b) {ins : Instr} {L : ℕ} (hi : ins.i = 0)
    (ha : ins.addr = L) (hL : L < memSize) : s.effAddr ins = .ok (L : ℤ) := by
  have h := State.effAddr_of_cell s (ins := ins) (v := 0) (by rw [hi]; rfl) (by rw [ha]; omega)
    (by rw [ha]; have : L < 4000 := hL; omega)
  rw [h, ha, add_zero]

/-- The general jump rule: a jump whose test is `test` on the state before the fetch. -/
theorem jump_gen [ByteSize b] {ins : Instr} {L : ℕ} (hc : (e, ins) ∈ c) (hi : ins.i = 0)
    (ha : ins.addr = L) (hL : L < memSize) (htime : ins.time = 1) (test : State b → Bool)
    (hexec : ∀ s : State b, ∀ m : ℤ, (s.advance ins).effAddr ins = .ok m →
      (s.advance ins).exec ins = (s.advance ins).jumpIf m (test s)) :
    Triple c W (fun s => test s = true ∧ Q (s.jumped e L)) e 1 L Q ∧
      Triple c W (fun s => test s = false ∧ Q (s.passed e)) e 1 (e + 1) Q := by
  have key : ∀ s : State b, s.Ready c e → (s.advance ins).exec ins =
      .ok (if test s then s.jumped e L else s.passed e) := by
    intro s hs
    have hm : (s.advance ins).effAddr ins = .ok (L : ℤ) := effAddr_jump _ hi ha hL
    rw [hexec s _ hm]
    rw [State.jumpIf_of_lt _ hL]
    cases test s
    · simp [State.advance, State.passed, htime, hs.2.1]
    · simp [State.advance, State.jumped, htime, hs.2.1]
  constructor
  · refine time_eq (instr hc ?_) htime
    intro s hs ⟨ht, hq⟩
    refine ⟨_, key s hs, ?_⟩
    simp only [ht, ↓reduceIte]
    exact ⟨⟨hs.1, rfl, hs.2.2⟩, Mem.Agree.refl W _, hq⟩
  · refine time_eq (instr hc ?_) htime
    intro s hs ⟨ht, hq⟩
    refine ⟨_, key s hs, ?_⟩
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨hs.1, rfl, hs.2.2⟩, Mem.Agree.refl W _, hq⟩

/-- JMP: the jump with `C = 39`, `F = 0` is always taken. -/
theorem jmp [ByteSize b] {ins : Instr} {L : ℕ} (hc : (e, ins) ∈ c) (hC : ins.c = 39)
    (hF : ins.f = 0) (hi : ins.i = 0) (ha : ins.addr = L) (hL : L < memSize) :
    Triple c W (fun s => Q (s.jumped e L)) e 1 L Q := by
  have htime : ins.time = 1 := Instr.time_jump ins (by omega)
  refine (jump_gen hc hi ha hL htime (fun _ => true) ?_).1.pre fun s h => ⟨rfl, h⟩
  intro s m hm
  rw [State.exec_jump _ hC hm, State.execJump_jmp _ hF]
  rfl

/-- A jump on the comparison indicator (`C = 39`, `F` from 4 to 9) that is taken. -/
theorem cmpJump_taken [ByteSize b] {ins : Instr} {L : ℕ} (hc : (e, ins) ∈ c) (hC : ins.c = 39)
    (hF4 : 4 ≤ ins.f) (hF9 : ins.f ≤ 9) (hi : ins.i = 0) (ha : ins.addr = L) (hL : L < memSize) :
    Triple c W (fun s => cmpTest ins.f s.cmp = true ∧ Q (s.jumped e L)) e 1 L Q := by
  have htime : ins.time = 1 := Instr.time_jump ins (by omega)
  refine (jump_gen hc hi ha hL htime (fun s => cmpTest ins.f s.cmp) ?_).1
  intro s m hm
  rw [State.exec_jump _ hC hm, State.execJump_cmp _ hF4 hF9]
  rfl

/-- A jump on the comparison indicator (`C = 39`, `F` from 4 to 9) that is not taken. -/
theorem cmpJump_not [ByteSize b] {ins : Instr} {L : ℕ} (hc : (e, ins) ∈ c) (hC : ins.c = 39)
    (hF4 : 4 ≤ ins.f) (hF9 : ins.f ≤ 9) (hi : ins.i = 0) (ha : ins.addr = L) (hL : L < memSize) :
    Triple c W (fun s => cmpTest ins.f s.cmp = false ∧ Q (s.passed e)) e 1 (e + 1) Q := by
  have htime : ins.time = 1 := Instr.time_jump ins (by omega)
  refine (jump_gen hc hi ha hL htime (fun s => cmpTest ins.f s.cmp) ?_).2
  intro s m hm
  rw [State.exec_jump _ hC hm, State.execJump_cmp _ hF4 hF9]
  rfl

/-- A jump on the register `r` (`C = 40 + r.offset`, `F` from 0 to 5) that is taken. -/
theorem regJump_taken [ByteSize b] {ins : Instr} {L : ℕ} (r : Reg) (hc : (e, ins) ∈ c)
    (hC : ins.c = 40 + r.offset) (hF : ins.f ≤ 5) (hi : ins.i = 0) (ha : ins.addr = L)
    (hL : L < memSize) :
    Triple c W (fun s => regTest ins.f (s.getReg r).value = true ∧ Q (s.jumped e L)) e 1 L Q := by
  have := r.offset_lt
  have htime : ins.time = 1 := Instr.time_jump ins (by omega)
  refine (jump_gen hc hi ha hL htime (fun s => regTest ins.f (s.getReg r).value) ?_).1
  intro s m hm
  rw [State.exec_regJump _ r hC hm, State.execRegJump_eq _ r hF]
  cases r <;> rfl

/-- A jump on the register `r` (`C = 40 + r.offset`, `F` from 0 to 5) that is not taken. -/
theorem regJump_not [ByteSize b] {ins : Instr} {L : ℕ} (r : Reg) (hc : (e, ins) ∈ c)
    (hC : ins.c = 40 + r.offset) (hF : ins.f ≤ 5) (hi : ins.i = 0) (ha : ins.addr = L)
    (hL : L < memSize) :
    Triple c W (fun s => regTest ins.f (s.getReg r).value = false ∧ Q (s.passed e)) e 1 (e + 1)
      Q := by
  have := r.offset_lt
  have htime : ins.time = 1 := Instr.time_jump ins (by omega)
  refine (jump_gen hc hi ha hL htime (fun s => regTest ins.f (s.getReg r).value) ?_).2
  intro s m hm
  rw [State.exec_regJump _ r hC hm, State.execRegJump_eq _ r hF]
  cases r <;> rfl

/-- The loop rule. The invariant `I k` holds at the head `h` when `k` iterations are left; the variant is `k`. The body takes `tb k` units from `I (k + 1)` back to `I k`, and the exit takes `te` units from `I 0`. The whole loop takes the sum of the times of the iterations plus `te`. -/
theorem loop {I : ℕ → State b → Prop} {h te : ℕ} {tb : ℕ → ℕ}
    (body : ∀ k, Triple c W (I (k + 1)) h (tb k) h (I k)) (exit : Triple c W (I 0) h te x Q) :
    ∀ n, Triple c W (I n) h ((∑ k ∈ range n, tb k) + te) x Q := by
  intro n
  induction n with
  | zero => simpa using exit
  | succ n ih =>
    refine ((body n).seq ih).time_eq ?_
    rw [sum_range_succ]
    omega

/-- The frame rule. A property of the memory that only reads cells outside `W` is kept. -/
theorem frame (R : Mem b → Prop) (hR : ∀ m m', Mem.Agree W m m' → R m → R m')
    (h : Triple c W P e t x Q) :
    Triple c W (fun s => P s ∧ R s.mem) e t x (fun s => Q s ∧ R s.mem) := by
  intro s hs ⟨hP, hr⟩
  obtain ⟨n, hrd, ht, ha, hq⟩ := h s hs hP
  exact ⟨n, hrd, ht, ha, hq, hR _ _ ha hr⟩

/-- The frame rule for cells: the contents of cells outside `W` are kept. -/
theorem frame_cells (K : Set (Fin memSize)) (v : Fin memSize → Word b)
    (hK : ∀ k ∈ K, k.val ∉ W) (h : Triple c W P e t x Q) :
    Triple c W (fun s => P s ∧ ∀ k ∈ K, s.mem k = v k) e t x
      (fun s => Q s ∧ ∀ k ∈ K, s.mem k = v k) :=
  frame (fun m => ∀ k ∈ K, m k = v k)
    (fun _ _ ha hm k hk => (ha k (hK k hk)).trans (hm k hk)) h

/-- More code: a triple for `c` holds for a larger piece of code `c'`, when `W` does not meet the addresses of `c'`. -/
theorem code_mono {c' : Code} (hsub : ∀ p ∈ c, p ∈ c') (hW : ∀ p ∈ c', p.1 ∉ W)
    (h : Triple c W P e t x Q) : Triple c' W P e t x Q := by
  intro s hs hP
  have hl : c.Loaded s.mem := fun p hp => hs.2.2 p (hsub p hp)
  obtain ⟨n, hrd, ht, ha, hq⟩ := h s ⟨hs.1, hs.2.1, hl⟩ hP
  exact ⟨n, ⟨hrd.1, hrd.2.1, hs.2.2.of_agree hW ha⟩, ht, ha, hq⟩

/-- Code from the precondition: a triple for a larger piece of code `c'` holds for `c` when `P` makes sure that the rest of `c'` is loaded too. This is how code that a program writes before it runs it, such as the return jump of a subroutine, is used. -/
theorem code_pre {c' : Code} (hsub : ∀ p ∈ c, p ∈ c')
    (hl : ∀ s : State b, c.Loaded s.mem → P s → c'.Loaded s.mem) (h : Triple c' W P e t x Q) :
    Triple c W P e t x Q := by
  intro s hs hP
  obtain ⟨n, hrd, ht, ha, hq⟩ := h s ⟨hs.1, hs.2.1, hl s hs.2.2 hP⟩ hP
  exact ⟨n, ⟨hrd.1, hrd.2.1, fun p hp => hrd.2.2 p (hsub p hp)⟩, ht, ha, hq⟩

end Triple

/-! ### Halting -/

theorem State.run_of_ne_running (s : State b) (h : s.status ≠ .running) (n : ℕ) :
    State.run n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [State.run, State.step_of_ne_running s h, ih]

/-- HLT at the exit. After the code and one more unit of time the machine has halted, and it stays in that state. -/
theorem Triple.halts {c : Code} {W : Set ℕ} {P Q : State b → Prop} {e t x : ℕ} {hlt : Instr}
    (h : Triple c W P e t x Q) (hc : (x, hlt) ∈ c) (hC : hlt.c = 5) (hF : hlt.f = 2)
    (s : State b) (hs : s.Ready c e) (hP : P s) :
    ∃ n, ∃ s' : State b, Q s' ∧ s'.time = s.time + t ∧ Mem.Agree W s.mem s'.mem ∧
      State.run n s = { s' with pc := x + 1, time := s'.time + 1, status := .halted } ∧
      ∀ m, State.run (n + m) s = State.run n s := by
  obtain ⟨n, hr, ht, ha, hq⟩ := h s hs hP
  set s' := State.run n s
  have hf : s'.fetch = some hlt := hr.2.2.fetch (hr.2.1 ▸ hc)
  have hx : (s'.advance hlt).exec hlt = .ok { s'.advance hlt with status := .halted } :=
    State.exec_hlt _ hC hF
  have htime : hlt.time = 1 := by simp [Instr.time, hC, hF]
  have hstep : s'.step = { s' with pc := x + 1, time := s'.time + 1, status := .halted } := by
    rw [State.step_of_exec hr.1 hf hx]
    simp [State.advance, hr.2.1, htime]
  refine ⟨n + 1, s', hq, ht, ha, ?_, ?_⟩
  · rw [State.run_add]
    show State.run 0 s'.step = _
    rw [hstep]
    rfl
  · intro m
    rw [Nat.add_assoc, State.run_add n (1 + m), State.run_add n 1]
    rw [State.run_add 1 m]
    apply State.run_of_ne_running
    show s'.step.status ≠ _
    rw [hstep]
    simp

/-! ### The rules as a proof system -/

/-- The triples that the rules derive. Each constructor is one rule. -/
inductive Derives (c : Code) (W : Set ℕ) : (State b → Prop) → ℕ → ℕ → ℕ → (State b → Prop) → Prop
  | seq {P R Q : State b → Prop} {e y x t1 t2 : ℕ} :
      Derives c W P e t1 y R → Derives c W R y t2 x Q → Derives c W P e (t1 + t2) x Q
  | refl (P : State b → Prop) (e : ℕ) : Derives c W P e 0 e P
  | conseq {P P' Q Q' : State b → Prop} {e t x : ℕ} :
      (∀ s, P' s → P s) → (∀ s, Q s → Q' s) → Derives c W P e t x Q → Derives c W P' e t x Q'
  | cases {P Q : State b → Prop} {e t x : ℕ} (B : State b → Prop) :
      Derives c W (fun s => P s ∧ B s) e t x Q → Derives c W (fun s => P s ∧ ¬ B s) e t x Q →
        Derives c W P e t x Q
  | ex {α : Type} {P : α → State b → Prop} {Q : State b → Prop} {e t x : ℕ} :
      (∀ a, Derives c W (P a) e t x Q) → Derives c W (fun s => ∃ a, P a s) e t x Q
  | instr {P Q : State b → Prop} {e x : ℕ} {ins : Instr} : (e, ins) ∈ c →
      (∀ s : State b, s.Ready c e → P s → ∃ s', (s.advance ins).exec ins = .ok s' ∧
        s'.Ready c x ∧ Mem.Agree W s.mem s'.mem ∧ Q s') →
      Derives c W P e ins.time x Q
  | loop {I : ℕ → State b → Prop} {Q : State b → Prop} {h te x : ℕ} {tb : ℕ → ℕ} (n : ℕ) :
      (∀ k, Derives c W (I (k + 1)) h (tb k) h (I k)) → Derives c W (I 0) h te x Q →
        Derives c W (I n) h ((∑ k ∈ range n, tb k) + te) x Q
  | frame {P Q : State b → Prop} {e t x : ℕ} (R : Mem b → Prop) :
      (∀ m m', Mem.Agree W m m' → R m → R m') → Derives c W P e t x Q →
        Derives c W (fun s => P s ∧ R s.mem) e t x (fun s => Q s ∧ R s.mem)

/-- Soundness: every triple that the rules derive holds for the machine. -/
theorem Derives.sound {c : Code} {W : Set ℕ} {P Q : State b → Prop} {e t x : ℕ}
    (h : Derives c W P e t x Q) : Triple c W P e t x Q := by
  induction h with
  | seq _ _ ih1 ih2 => exact ih1.seq ih2
  | refl P e => exact Triple.refl c W P e
  | conseq hP hQ _ ih => exact ih.conseq hP hQ subset_rfl
  | cases B _ _ ih1 ih2 => exact Triple.cases B ih1 ih2
  | ex _ ih => exact Triple.exists ih
  | instr hc h => exact Triple.instr hc h
  | loop n _ _ ihb ihe => exact Triple.loop ihb ihe n
  | frame R hR _ ih => exact Triple.frame R hR ih

end TAOCP.MIX
