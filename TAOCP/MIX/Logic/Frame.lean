/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Logic.Step

/-!
# The MIX program logic: frame lemmas

What an instruction that does not fault leaves unchanged.

* The parts of an instruction keep the memory, the program counter, the clock and the status, or change only the part they are for (`State.RegsOnly` and the lemmas `*_regsOnly`, `*_frame`).
* `State.exec_frame`: an instruction never changes the clock. It changes the status only if it is HLT, the program counter only if it is a jump, and a cell only if it is MOVE or a store whose address `M` is that cell.
* For a step: the time of the instruction goes on the clock (`State.step_time`), a step that is not a store and not MOVE keeps the memory (`State.step_mem`), a store changes at most the cell of its address (`State.step_mem_store`), and a step that is not a jump goes to the next cell (`State.step_pc`).
-/

namespace TAOCP.MIX

variable {b : ℕ} [NeZero b]

/-! ### Frame lemmas -/

section frame

variable {s s' : State b} {ins : Instr} {m : ℤ}

/-- The state `s'` differs from `s` at most in the registers, the toggle and the indicator. -/
def State.RegsOnly (s s' : State b) : Prop :=
  s'.mem = s.mem ∧ s'.pc = s.pc ∧ s'.time = s.time ∧ s'.status = s.status

omit [NeZero b] in
theorem State.setReg_regsOnly {r : Reg} {w : Word b} (h : s.setReg r w = .ok s') :
    s.RegsOnly s' := by
  unfold State.setReg at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem State.addReg_regsOnly {r : Reg} {v : ℤ} (h : s.addReg r v = .ok s') : s.RegsOnly s' := by
  cases r with
  | a => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | x => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | i k =>
    simp only [State.addReg] at h
    split_ifs at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem State.enterReg_regsOnly {r : Reg} {v : ℤ} {o : Sign} (h : s.enterReg r v o = .ok s') :
    s.RegsOnly s' := by
  unfold State.enterReg at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem State.execLoad_regsOnly {r : Reg} {neg : Bool} (h : s.execLoad ins m r neg = .ok s') :
    s.RegsOnly s' := by
  simp only [State.execLoad, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact State.setReg_regsOnly h

theorem State.execAdd_regsOnly {sub : Bool} (h : s.execAdd ins m sub = .ok s') : s.RegsOnly s' := by
  simp only [State.execAdd, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem State.execMul_regsOnly (h : s.execMul ins m = .ok s') : s.RegsOnly s' := by
  simp only [State.execMul, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem State.execDiv_regsOnly (h : s.execDiv ins m = .ok s') : s.RegsOnly s' := by
  simp only [State.execDiv, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem State.execEnter_regsOnly {r : Reg} (h : s.execEnter ins m r = .ok s') : s.RegsOnly s' := by
  unfold State.execEnter at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact State.addReg_regsOnly h
    | exact State.enterReg_regsOnly h

theorem State.execCmp_regsOnly {r : Reg} (h : s.execCmp ins m r = .ok s') : s.RegsOnly s' := by
  simp only [State.execCmp, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem State.execShift_regsOnly (h : s.execShift ins m = .ok s') : s.RegsOnly s' := by
  unfold State.execShift at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem State.execSpecial_frame (h : s.execSpecial ins = .ok s') :
    s'.mem = s.mem ∧ s'.pc = s.pc ∧ s'.time = s.time ∧ (s'.status = s.status ∨ ins.f = 2) := by
  unfold State.execSpecial at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩)
    | (cases h; exact ⟨rfl, rfl, rfl, Or.inr ‹_›⟩)

theorem State.jump_frame {saveJ : Bool} (h : s.jump m saveJ = .ok s') :
    s'.mem = s.mem ∧ s'.time = s.time ∧ s'.status = s.status := by
  unfold State.jump at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem State.jumpIf_frame {t : Bool} (h : s.jumpIf m t = .ok s') :
    s'.mem = s.mem ∧ s'.time = s.time ∧ s'.status = s.status := by
  unfold State.jumpIf at h
  split at h
  · exact State.jump_frame h
  · cases h; exact ⟨rfl, rfl, rfl⟩

theorem State.execJump_frame (h : s.execJump ins m = .ok s') :
    s'.mem = s.mem ∧ s'.time = s.time ∧ s'.status = s.status := by
  unfold State.execJump at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl⟩)
    | exact State.jump_frame h
    | exact State.jumpIf_frame h
    | (obtain ⟨h1, h2, h3⟩ := State.jump_frame h; exact ⟨h1, h2, h3⟩)

theorem State.execRegJump_frame {r : Reg} (h : s.execRegJump ins m r = .ok s') :
    s'.mem = s.mem ∧ s'.time = s.time ∧ s'.status = s.status := by
  unfold State.execRegJump at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact State.jumpIf_frame h

omit [NeZero b] in
/-- A write to the cell `m` changes no other cell. -/
theorem State.writeCell_frame {w : Word b} (h : s.writeCell m w = .ok s') :
    s'.pc = s.pc ∧ s'.time = s.time ∧ s'.status = s.status ∧
      ∀ k : Fin memSize, (k.val : ℤ) ≠ m → s'.mem k = s.mem k := by
  unfold State.writeCell at h
  split at h
  · next hm =>
    cases h
    refine ⟨rfl, rfl, rfl, fun k hk => Mem.set_other _ _ ?_⟩
    intro e
    apply hk
    rw [e]
    simp only
    omega
  · cases h

theorem State.execStore_frame {src : Word b} (h : s.execStore ins m src = .ok s') :
    s'.pc = s.pc ∧ s'.time = s.time ∧ s'.status = s.status ∧
      ∀ k : Fin memSize, (k.val : ℤ) ≠ m → s'.mem k = s.mem k := by
  simp only [State.execStore, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact State.writeCell_frame h

omit [NeZero b] in
theorem State.moveWords_frame {src dst : ℤ} {n : ℕ} (h : s.moveWords src dst n = .ok s') :
    s'.pc = s.pc ∧ s'.time = s.time ∧ s'.status = s.status := by
  induction n generalizing s src dst with
  | zero => cases h; exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [State.moveWords, bind, Except.bind] at h
    cases hr : s.readCell src with
    | error e => simp [hr] at h
    | ok w =>
      cases hw : s.writeCell dst w with
      | error e => simp [hr, hw] at h
      | ok s1 =>
        simp only [hr, hw] at h
        obtain ⟨a1, a2, a3⟩ := ih h
        obtain ⟨b1, b2, b3, -⟩ := State.writeCell_frame hw
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩

theorem State.execMove_frame (h : s.execMove ins m = .ok s') :
    s'.pc = s.pc ∧ s'.time = s.time ∧ s'.status = s.status := by
  simp only [State.execMove, bind, Except.bind] at h
  split at h
  · cases h
  · next s1 hs1 =>
    obtain ⟨a1, a2, a3⟩ := State.moveWords_frame hs1
    obtain ⟨-, b1, b2, b3⟩ := State.addReg_regsOnly h
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

/-- What an instruction that does not fault keeps: the clock always; the status unless it is HLT; the program counter unless it is a jump; each cell unless the instruction is MOVE or a store to that cell. The address of a store is the address `M` of the instruction. -/
def State.ExecFrame (ins : Instr) (s s' : State b) : Prop :=
  s'.time = s.time ∧
  (s'.status = s.status ∨ (ins.c = 5 ∧ ins.f = 2)) ∧
  (s'.pc = s.pc ∨ ins.c = 39 ∨ (40 ≤ ins.c ∧ ins.c ≤ 47)) ∧
  (∀ k : Fin memSize, s'.mem k = s.mem k ∨ ins.c = 7 ∨
    (24 ≤ ins.c ∧ ins.c ≤ 33 ∧ s.effAddr ins = .ok (k.val : ℤ)))

omit [NeZero b] in
theorem State.ExecFrame.of_regsOnly (h : s.RegsOnly s') : State.ExecFrame ins s s' :=
  ⟨h.2.2.1, Or.inl h.2.2.2, Or.inl h.2.1, fun k => Or.inl (congrFun h.1 k)⟩

omit [NeZero b] in
theorem State.ExecFrame.of_jump (h : s'.mem = s.mem ∧ s'.time = s.time ∧ s'.status = s.status)
    (hc : ins.c = 39 ∨ (40 ≤ ins.c ∧ ins.c ≤ 47)) : State.ExecFrame ins s s' :=
  ⟨h.2.1, Or.inl h.2.2, Or.inr hc, fun k => Or.inl (congrFun h.1 k)⟩

omit [NeZero b] in
theorem State.ExecFrame.of_store (h : s'.pc = s.pc ∧ s'.time = s.time ∧ s'.status = s.status ∧
      ∀ k : Fin memSize, (k.val : ℤ) ≠ m → s'.mem k = s.mem k)
    (hm : s.effAddr ins = .ok m) (hc : 24 ≤ ins.c ∧ ins.c ≤ 33) : State.ExecFrame ins s s' := by
  refine ⟨h.2.1, Or.inl h.2.2.1, Or.inl h.1, fun k => ?_⟩
  by_cases hk : (k.val : ℤ) = m
  · exact Or.inr (Or.inr ⟨hc.1, hc.2, by rw [hm, hk]⟩)
  · exact Or.inl (h.2.2.2 k hk)

omit [NeZero b] in
theorem State.ExecFrame.of_move (h : s'.pc = s.pc ∧ s'.time = s.time ∧ s'.status = s.status)
    (hc : ins.c = 7) : State.ExecFrame ins s s' :=
  ⟨h.2.1, Or.inl h.2.2, Or.inl h.1, fun _ => Or.inr (Or.inl hc)⟩

/-- Every instruction that does not fault keeps the clock, and keeps the other parts as `State.ExecFrame` says. -/
theorem State.exec_frame (h : s.exec ins = .ok s') : State.ExecFrame ins s s' := by
  unfold State.exec at h
  split_ifs at h with h0 h5
  · cases h
    exact ⟨rfl, Or.inl rfl, Or.inl rfl, fun _ => Or.inl rfl⟩
  · obtain ⟨a1, a2, a3, a4⟩ := State.execSpecial_frame h
    exact ⟨a3, a4.imp_right fun hf => ⟨h5, hf⟩, Or.inl a2, fun k => Or.inl (congrFun a1 k)⟩
  · cases hm : s.effAddr ins with
    | error e => simp [hm, bind, Except.bind] at h
    | ok m =>
      simp only [hm, bind, Except.bind] at h
      repeat' split at h
      all_goals first
        | contradiction
        | exact State.ExecFrame.of_regsOnly (State.execAdd_regsOnly h)
        | exact State.ExecFrame.of_regsOnly (State.execMul_regsOnly h)
        | exact State.ExecFrame.of_regsOnly (State.execDiv_regsOnly h)
        | exact State.ExecFrame.of_regsOnly (State.execShift_regsOnly h)
        | exact State.ExecFrame.of_regsOnly (State.execLoad_regsOnly h)
        | exact State.ExecFrame.of_regsOnly (State.execEnter_regsOnly h)
        | exact State.ExecFrame.of_regsOnly (State.execCmp_regsOnly h)
        | exact State.ExecFrame.of_move (State.execMove_frame h) (by omega)
        | exact State.ExecFrame.of_jump (State.execJump_frame h) (by omega)
        | exact State.ExecFrame.of_jump (State.execRegJump_frame h) (by omega)
        | exact State.ExecFrame.of_store (State.execStore_frame h) hm (by omega)

/-- An instruction does not change the clock. -/
theorem State.exec_time (h : s.exec ins = .ok s') : s'.time = s.time :=
  (State.exec_frame h).1

/-- A step of a running machine adds the time of the fetched instruction, also when the instruction faults. -/
theorem State.step_time (hs : s.status = .running) (hf : s.fetch = some ins) :
    s.step.time = s.time + ins.time := by
  rw [State.step_eq hs hf]
  split
  · next s1 h => rw [State.exec_time h]; rfl
  · rfl

/-- A step that is not a store and not MOVE leaves the memory unchanged. -/
theorem State.step_mem (hs : s.status = .running) (hf : s.fetch = some ins) (h7 : ins.c ≠ 7)
    (hst : ¬ (24 ≤ ins.c ∧ ins.c ≤ 33)) : s.step.mem = s.mem := by
  rw [State.step_eq hs hf]
  split
  · next s1 h =>
    funext k
    rcases (State.exec_frame h).2.2.2 k with e | e | e
    · exact e
    · exact absurd e h7
    · exact absurd ⟨e.1, e.2.1⟩ hst
  · rfl

/-- A step that is not MOVE changes at most the cell at the address `M` of the instruction. -/
theorem State.step_mem_store (hs : s.status = .running) (hf : s.fetch = some ins) (h7 : ins.c ≠ 7)
    (k : Fin memSize) (hk : s.effAddr ins ≠ .ok (k.val : ℤ)) : s.step.mem k = s.mem k := by
  rw [State.step_eq hs hf]
  split
  · next s1 h =>
    rcases (State.exec_frame h).2.2.2 k with e | e | e
    · exact e
    · exact absurd e h7
    · exact absurd e.2.2 hk
  · rfl

/-- A step that is not a jump and does not fault moves the program counter to the next cell. -/
theorem State.step_pc (hs : s.status = .running) (hf : s.fetch = some ins) (h39 : ins.c ≠ 39)
    (hj : ¬ (40 ≤ ins.c ∧ ins.c ≤ 47)) : s.step.pc = s.pc + 1 := by
  rw [State.step_eq hs hf]
  split
  · next s1 h =>
    rcases (State.exec_frame h).2.2.1 with e | e | e
    · exact e
    · exact absurd e h39
    · exact absurd e hj
  · rfl

/-- A step that is not HLT and does not fault keeps the machine running. -/
theorem State.step_running (hs : s.status = .running) (hf : s.fetch = some ins)
    (h : (s.advance ins).exec ins = .ok s') (hh : ¬ (ins.c = 5 ∧ ins.f = 2)) :
    s.step.status = .running := by
  rw [State.step_of_exec hs hf h]
  rcases (State.exec_frame h).2.1 with e | e
  · exact e.trans hs
  · exact absurd e hh

end frame

end TAOCP.MIX
