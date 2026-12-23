-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Memory
import Trjitt.Lcnf.Elf
import Dsig.Tactics.StdAxioms

/-!
# The machine runs a `Code` as `Exec` says

`Exec.run`: where the slots of a program are those `text fs` lays out, a piece of it that `Exec` takes from `s` to `t`
in `n` units is run by trjitt's machine from a state that is `s` to one that is `t`, in `n` steps and `n` units,
whatever comes after it. `Exec.halts` is the same of the whole program, whose last `exit` ends the run.
-/

namespace SolanaLift.Asm
open Trjitt.Sbpf

set_option autoImplicit false

/-! ## What is asked of a program's text -/

def Insn.regsOk : Insn → Bool
  | .alu64Imm _ d _ | .lddw d _ => d < 11
  | .alu64Reg _ d r | .ldx _ d r _ | .stx _ d r _ => d < 11 && r < 11
  | _ => false

def Cond.ok (c : Cond) : Bool :=
  c.dst < 11 && match c.src with
    | .reg r => r < 11
    | .imm _ => true

/-- The registers exist and the jumps fit their field. -/
def Code.ok : Code → Bool
  | .ops is => is.all Insn.regsOk
  | .seq a b => a.ok && b.ok
  | .unless c b => c.ok && b.ok && b.len < 32767
  | .loop b c => c.ok && b.ok && b.len < 32767
  | .call _ => true

/-- `prog` is the program `fs`, under the configuration sBPF v3 has on chain. -/
structure Is (prog : VerifiedProgram) (fs : List Code) : Prop where
  insns : prog.insns = (text fs).toArray
  slots : prog.numSlots = (text fs).length
  version : prog.version = .v3
  gaps : prog.cfg.enableStackFrameGaps = false
  frame : prog.cfg.stackFrameSize = 4096
  depth : prog.cfg.maxCallDepth = 64
  ok : fs.all Code.ok = true

/-- The slots from `pc` on are `l`. -/
def At (prog : VerifiedProgram) (pc : Nat) (l : List (Option Insn)) : Prop :=
  ∀ i, i < l.length → prog.insns[pc + i]? = l[i]?

theorem At.left {prog : VerifiedProgram} {pc : Nat} {a b : List (Option Insn)} (h : At prog pc (a ++ b)) : At prog pc a :=
  fun i hi => by rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem At.right {prog : VerifiedProgram} {pc : Nat} {a b : List (Option Insn)} (h : At prog pc (a ++ b)) :
    At prog (pc + a.length) b :=
  fun i hi => by
    rw [Nat.add_assoc, h _ (by simp; omega), List.getElem?_append_right (by omega)]
    congr 1; omega

theorem At.head {prog : VerifiedProgram} {pc : Nat} {x : Option Insn} {l : List (Option Insn)} (h : At prog pc (x :: l)) :
    prog.insns[pc]? = some x := h 0 (by simp)

theorem At.tail {prog : VerifiedProgram} {pc : Nat} {x : Option Insn} {l : List (Option Insn)} (h : At prog pc (x :: l)) :
    At prog (pc + 1) l := At.right (a := [x]) h

theorem Code.emit_length (at_ : Nat → Nat) : ∀ c : Code, (c.emit at_).length = c.len
  | .ops is => rfl
  | .seq a b => by simp [Code.emit, Code.len, a.emit_length, b.emit_length]
  | .unless c b => by simp [Code.emit, Code.len, b.emit_length]; omega
  | .loop b c => by simp [Code.emit, Code.len, b.emit_length]
  | .call _ => rfl

/-- A piece of code, with something after it, does not start with the second half of an instruction. -/
theorem Code.emit_head (at_ : Nat → Nat) : ∀ (c : Code) (l : List (Option Insn)),
    (∃ i l', l = some i :: l') → ∃ i l', c.emit at_ ++ l = some i :: l'
  | .ops [], l, h => h
  | .ops (i :: is), l, _ => by
    cases i <;> exact ⟨_, _, rfl⟩
  | .seq a b, l, h => by
    simp only [Code.emit, List.append_assoc]
    exact a.emit_head at_ _ (b.emit_head at_ l h)
  | .unless _ _, _, _ => ⟨_, _, rfl⟩
  | .loop b c, l, _ => by
    simp only [Code.emit, List.append_assoc]
    exact b.emit_head at_ _ ⟨_, _, rfl⟩
  | .call _, _, _ => ⟨_, _, rfl⟩

theorem text_at_aux (at_ : Nat → Nat) : ∀ (fs : List Code) (f : Nat) (b : Code), fs[f]? = some b →
    ∃ l r, fs.flatMap (fun c => c.emit at_ ++ [some .exit]) = l ++ (b.emit at_ ++ [some .exit]) ++ r ∧
      l.length = ((fs.take f).map fun c => c.len + 1).sum
  | [], _, _, h => by simp at h
  | c :: fs, 0, b, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    exact ⟨[], fs.flatMap (fun c => c.emit at_ ++ [some .exit]), by simp, by simp⟩
  | c :: fs, f + 1, b, h => by
    obtain ⟨l, r, e, n⟩ := text_at_aux at_ fs f b (by simpa using h)
    exact ⟨c.emit at_ ++ [some .exit] ++ l, r, by simp [e, List.append_assoc],
      by simp [n, Code.emit_length]; omega⟩

/-- Where function `f` is in the text. -/
theorem Is.at_ {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {f : Nat} {b : Code} (h : fs[f]? = some b) :
    At prog (start fs f) (b.emit (start fs) ++ [some .exit]) ∧ start fs f < prog.numSlots := by
  obtain ⟨l, r, e, n⟩ := text_at_aux (start fs) fs f b h
  have e' : text fs = l ++ (b.emit (start fs) ++ [some .exit]) ++ r := e
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [P.insns, List.getElem?_toArray, e', show start fs f = l.length from n.symm, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]
  · rw [P.slots, e', show start fs f = l.length from n.symm]; simp; omega

/-! ## States -/

/-- The machine is in state `s`: its first eleven registers and its memory. -/
structure VRel (vm : VmState) (s : St) : Prop where
  size : vm.regs.size = 11
  reg : ∀ r : Reg, r < 11 → vm.getReg r = s.reg r
  flat : Flat vm.mem
  mem : memOf vm.mem = s.mem

theorem VRel.set {vm : VmState} {s : St} (h : VRel vm s) (r : Reg) (v : UInt64) (hr : r < 11) :
    VRel (vm.setReg r v) (s.set r v) where
  size := by simp only [VmState.setReg, array_set_bang_size, h.size]
  reg q hq := by
    have hn : r.toNat < 11 := UInt8.lt_iff_toNat_lt.mp hr
    by_cases e : q = r
    · subst e; rw [vmState_getReg_setReg_self _ _ _ (by rw [h.size]; exact hn)]; simp
    · rw [vmState_getReg_setReg_ne _ _ _ _ e, h.reg q hq, St.set_reg, Regs.set_ne _ _ e]
  flat := h.flat
  mem := h.mem

theorem VRel.of_eq {vm vm' : VmState} {s : St} (h : VRel vm s) (hr : vm'.regs = vm.regs) (hm : vm'.mem = vm.mem) :
    VRel vm' s := by
  refine ⟨by rw [hr]; exact h.size, fun r k => ?_, by rw [hm]; exact h.flat, by rw [hm]; exact h.mem⟩
  rw [← h.reg r k]; simp only [VmState.getReg, hr]

/-- The machine's registers and memory as a state. -/
def stOf (vm : VmState) : St := ⟨fun r => vm.getReg r, memOf vm.mem⟩

/-- `n` steps take `vm` to `vm'`, whatever follows. -/
def Steps (prog : VerifiedProgram) (n : Nat) (vm vm' : VmState) : Prop :=
  ∀ k, runFuel prog defaultSyscallHandler (n + k) vm = runFuel prog defaultSyscallHandler k vm'

theorem Steps.zero (prog : VerifiedProgram) (vm : VmState) : Steps prog 0 vm vm := fun k => by rw [Nat.zero_add]

theorem Steps.trans {prog : VerifiedProgram} {n m : Nat} {a b c : VmState} (h : Steps prog n a b) (k : Steps prog m b c) :
    Steps prog (n + m) a c := fun j => by rw [Nat.add_assoc, h, k]

theorem Steps.one {prog : VerifiedProgram} {a b : VmState} (h : stepInsn prog defaultSyscallHandler a = .cont b) :
    Steps prog 1 a b := fun k => by rw [Nat.add_comm]; simp only [runFuel, h]

/-- The machine at `pc` is about to run `i`. -/
theorem step_at {prog : VerifiedProgram} {vm : VmState} {i : Insn} (hn : prog.numSlots = prog.insns.size)
    (hi : prog.insns[vm.pc]? = some (some i)) (hc : 0 < vm.cu.toInt) :
    ¬ vm.cu ≤ 0 ∧ ¬ vm.pc ≥ prog.numSlots ∧ prog.insns[vm.pc]! = some i ∧ (vm.cu - 1).toInt = vm.cu.toInt - 1 := by
  have hcu : ¬ vm.cu ≤ 0 := fun h => by
    have := Int64.le_iff_toInt_le.mp h
    rw [show (0 : Int64).toInt = 0 from rfl] at this; omega
  have hp : vm.pc < prog.insns.size := (Array.getElem?_eq_some_iff.mp hi).1
  exact ⟨hcu, by omega, by rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hi]; rfl,
    Trjitt.Lcnf.int64_toInt_sub_one hcu⟩

/-- Where a run of `n` units from `vm` stands: in state `t`, at `pc`, with the units left and the same frames. -/
structure Ends (prog : VerifiedProgram) (vm : VmState) (n : Nat) (t : St) (pc : Nat) (vm' : VmState) : Prop where
  steps : Steps prog n vm vm'
  rel : VRel vm' t
  pc : vm'.pc = pc
  cu : vm'.cu.toInt = vm.cu.toInt - n
  frames : vm'.frames = vm.frames

theorem Ends.trans {prog : VerifiedProgram} {vm vm' vm'' : VmState} {n m : Nat} {s t : St} {p q : Nat}
    (h : Ends prog vm n s p vm') (k : Ends prog vm' m t q vm'') : Ends prog vm (n + m) t q vm'' :=
  ⟨h.steps.trans k.steps, k.rel, k.pc, by rw [k.cu, h.cu]; omega, by rw [k.frames, h.frames]⟩

theorem Is.size {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) : prog.numSlots = prog.insns.size := by
  rw [P.slots, P.insns]; simp

/-- The machine after an instruction that wrote `v` to `d`. -/
def wrote (vm : VmState) (d : Reg) (v : UInt64) (n : Nat) : VmState :=
  { vm.setReg d v with cu := vm.cu - 1, pc := vm.pc + n }

theorem Op.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {i : Insn} {s t : St} (o : Op i s t)
    (hr : Insn.regsOk i = true) {vm : VmState} (R : VRel vm s) (hi : prog.insns[vm.pc]? = some (some i))
    (hc : 0 < vm.cu.toInt) : ∃ vm', Ends prog vm 1 t (vm.pc + (slots i).length) vm' := by
  obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi hc
  cases o with
  | aluImm op d im _ v h =>
    simp only [Insn.regsOk, decide_eq_true_eq] at hr
    refine ⟨wrote vm d v 1, Steps.one ?_, ((R.set d v hr).of_eq rfl rfl), rfl, c3, rfl⟩
    simp only [stepInsn, c0, c1, c2, ite_false, P.version]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = s.reg d from R.reg d hr, h]
    rfl
  | aluReg op d r _ v h =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine ⟨wrote vm d v 1, Steps.one ?_, ((R.set d v hr.1).of_eq rfl rfl), rfl, c3, rfl⟩
    simp only [stepInsn, c0, c1, c2, ite_false, P.version]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = s.reg d from R.reg d hr.1,
      show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r hr.2, h]
    rfl
  | const d v =>
    simp only [Insn.regsOk, decide_eq_true_eq] at hr
    refine ⟨wrote vm d v 2, Steps.one ?_, ((R.set d v hr).of_eq rfl rfl), rfl, c3, rfl⟩
    simp only [stepInsn, c0, c1, c2, ite_false]
    rfl
  | ld64 d r of _ h =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine ⟨wrote vm d _ 1, Steps.one ?_, ((R.set d _ hr.1).of_eq rfl rfl), rfl, c3, rfl⟩
    simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r hr.2,
      load_eq R.flat .b8 (.inl rfl) (by rw [R.mem]; exact h), R.mem]
    rfl
  | ld16 d r of _ h =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine ⟨wrote vm d _ 1, Steps.one ?_, ((R.set d _ hr.1).of_eq rfl rfl), rfl, c3, rfl⟩
    simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r hr.2,
      load_eq R.flat .b2 (.inr rfl) (by rw [R.mem]; exact h), R.mem]
    rfl
  | st64 d r of _ h =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨g', e, F', m'⟩ := store_eq R.flat (a := s.reg d + off of) (v := s.reg r) (by rw [R.mem]; exact h)
    refine ⟨{ vm with cu := vm.cu - 1, mem := g', pc := vm.pc + 1 }, Steps.one ?_, ⟨R.size, R.reg, F', ?_⟩, rfl, c3, rfl⟩
    · simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = s.reg d from R.reg d hr.1,
        show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r hr.2]
      simp only [off] at e
      rw [e]
      rfl
    · show memOf g' = _
      rw [m', R.mem]

theorem Ops.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {is : List Insn} {s t : St} (o : Ops is s t) :
    is.all Insn.regsOk = true → ∀ {vm : VmState}, VRel vm s → At prog vm.pc (flat is) → (is.length : Int) ≤ vm.cu.toInt →
    ∃ vm', Ends prog vm is.length t (vm.pc + (flat is).length) vm' := by
  induction o with
  | nil s => intro _ vm R _ _; exact ⟨vm, Steps.zero _ _, R, rfl, by simp, rfl⟩
  | @cons i is s t u o _ ih =>
    intro hr vm R A hc
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simp only [List.length_cons] at hc
    have A' : At prog vm.pc (slots i ++ flat is) := A
    have hi : prog.insns[vm.pc]? = some (some i) := by cases i <;> exact A'.head
    obtain ⟨vm1, e1⟩ := o.run P hr.1 R hi (by omega)
    obtain ⟨vm2, e2⟩ := ih hr.2 e1.rel (by rw [e1.pc]; exact A'.right) (by rw [e1.cu]; omega)
    refine ⟨vm2, ?_⟩
    have := e1.trans e2
    rw [e1.pc] at this
    rw [show (i :: is).length = 1 + is.length by simp; omega,
      show (flat (i :: is)).length = (slots i).length + (flat is).length by simp [flat], ← Nat.add_assoc]
    exact this

theorem Cond.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) (c : Cond) (hr : c.ok = true) (o : Int16) {vm : VmState}
    {s : St} (R : VRel vm s) (hi : prog.insns[vm.pc]? = some (some (c.jump o))) (hc : 0 < vm.cu.toInt) :
    ∃ vm', Ends prog vm 1 s (if c.holds s then jumpTargetPc vm.pc o else vm.pc + 1) vm' := by
  obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi hc
  obtain ⟨op, d, src⟩ := c
  simp only [Cond.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
  refine ⟨{ vm with cu := vm.cu - 1, pc := if Cond.holds ⟨op, d, src⟩ s then jumpTargetPc vm.pc o else vm.pc + 1 },
    Steps.one ?_, R.of_eq rfl rfl, rfl, c3, rfl⟩
  cases src with
  | reg r =>
    simp only [Cond.jump] at c2
    simp only [stepInsn, c0, c1, c2, ite_false]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = s.reg d from R.reg d hr.1,
      show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r (by simpa using hr.2)]
    rfl
  | imm i =>
    simp only [Cond.jump] at c2
    simp only [stepInsn, c0, c1, c2, ite_false]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = s.reg d from R.reg d hr.1]
    rfl

theorem back!_push {α : Type} [Inhabited α] (a : Array α) (x : α) : (a.push x).back! = x := by
  simp [Array.back!]

theorem jump_fwd (pc n : Nat) (h : n < 32767) : jumpTargetPc pc (Int16.ofNat n) = pc + 1 + n := by
  unfold jumpTargetPc
  rw [show (Int16.ofNat n).toInt = n from Int16.toInt_ofNat_of_lt (by omega)]
  omega

theorem jump_back (pc n : Nat) (h : n < 32767) : jumpTargetPc (pc + n) (Int16.ofInt (-(n + 1 : Nat))) = pc := by
  unfold jumpTargetPc
  rw [Int16.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int16.size]; omega) (by simp [Int16.size]; omega)]
  omega

theorem Exec.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {d : Nat} {c : Code} {s t : St} {n : Nat}
    (E : Exec fs d c s n t) : c.ok = true → ∀ {vm : VmState}, VRel vm s → At prog vm.pc (c.emit (start fs)) →
    (n : Int) ≤ vm.cu.toInt → vm.frames.size + d < 63 → ∃ vm', Ends prog vm n t (vm.pc + c.len) vm' := by
  induction E with
  | ops o => intro hr vm R A hc _; exact o.run P hr R A hc
  | @seq d a b s t u n m _ _ iha ihb =>
    intro hr vm R A hc hd
    simp only [Code.ok, Bool.and_eq_true] at hr
    obtain ⟨v1, e1⟩ := iha hr.1 R A.left (by omega) hd
    obtain ⟨v2, e2⟩ := ihb hr.2 e1.rel (by rw [e1.pc, ← a.emit_length (start fs)]; exact A.right) (by rw [e1.cu]; omega)
      (by rw [e1.frames]; exact hd)
    refine ⟨v2, ?_⟩
    have := e1.trans e2
    rwa [e1.pc, Nat.add_assoc] at this
  | @skip d c b s h =>
    intro hr vm R A hc _
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := c.run P hr.1.1 _ R A.head (by omega)
    rw [h, ite_eq_left rfl, jump_fwd _ _ hr.2, Nat.add_assoc] at e
    exact ⟨v, e⟩
  | @enter d c b s t n h _ ih =>
    intro hr vm R A hc hd
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := c.run P hr.1.1 _ R A.head (by omega)
    rw [h] at e
    obtain ⟨v2, e2⟩ := ih hr.1.2 e.rel (by rw [e.pc]; exact A.tail) (by rw [e.cu]; omega) (by rw [e.frames]; exact hd)
    refine ⟨v2, ?_⟩
    have := e.trans e2
    rw [e.pc] at this
    simp only [Bool.false_eq_true, ite_false, Nat.add_assoc] at this
    rwa [Nat.add_comm 1 n] at this
  | @done d c b s t n _ h ih =>
    intro hr vm R A hc hd
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := ih hr.1.2 R A.left (by omega) hd
    have A2 := A.right
    rw [b.emit_length] at A2
    obtain ⟨v2, e2⟩ := c.run P hr.1.1 _ e.rel (by rw [e.pc]; exact A2.head) (by rw [e.cu]; omega)
    rw [h] at e2
    refine ⟨v2, ?_⟩
    have := e.trans e2
    rw [e.pc] at this
    simpa only [Bool.false_eq_true, ite_false, Nat.add_assoc, Code.len] using this
  | @again d c b s t u n m _ h _ ih ih2 =>
    intro hr vm R A hc hd
    have hr' := hr
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := ih hr.1.2 R A.left (by omega) hd
    have A2 := A.right
    rw [b.emit_length] at A2
    obtain ⟨v2, e2⟩ := c.run P hr.1.1 _ e.rel (by rw [e.pc]; exact A2.head) (by rw [e.cu]; omega)
    rw [h, ite_eq_left rfl, e.pc, jump_back _ _ hr.2] at e2
    have e3 := e.trans e2
    obtain ⟨v4, e4⟩ := ih2 hr' e2.rel (by rw [e2.pc]; exact A) (by rw [e3.cu]; omega) (by rw [e3.frames]; exact hd)
    refine ⟨v4, ?_⟩
    have := e3.trans e4
    rwa [e2.pc] at this
  | @call d f b s t n hf _ ih =>
    intro _ vm R A hc hd
    have hi : prog.insns[vm.pc]? = some (some (.callImm (start fs f))) := A.head
    obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi (by omega)
    obtain ⟨Af, hs⟩ := P.at_ hf
    have hb : b.ok = true := List.all_eq_true.mp P.ok b (List.mem_of_getElem? hf)
    obtain ⟨i0, l0, h0⟩ := b.emit_head (start fs) [some .exit] ⟨_, _, rfl⟩
    have hns : prog.insns[start fs f]!.isNone = false := by
      rw [h0] at Af
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Af.head]; rfl
    let fr : CallFrame := ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, vm.pc + 1⟩
    let v1 : VmState := { (vm.setReg 10 (vm.getReg 10 + 4096)) with
      cu := vm.cu - 1, frames := vm.frames.push fr, pc := start fs f }
    have s1 : stepInsn prog defaultSyscallHandler vm = .cont v1 := by
      simp only [stepInsn, c0, c1, c2, ite_false]
      rw [ite_eq_right (by simp only [hns, Bool.or_false, decide_eq_true_eq]; omega),
        ite_eq_right (by rw [P.depth]; show ¬ vm.frames.size + 1 ≥ 64; omega)]
      simp only [callFrameBump, P.version, P.gaps, P.frame]
      rfl
    have R1 : VRel v1 s.enter := by
      have := R.set 10 (vm.getReg 10 + 4096) (by decide)
      rw [R.reg 10 (by decide)] at this
      refine VRel.of_eq this ?_ rfl
      show (vm.setReg 10 (vm.getReg 10 + 4096)).regs = _
      rw [R.reg 10 (by decide)]
    obtain ⟨v2, e2⟩ := ih hb R1 Af.left (by show (n : Int) ≤ (vm.cu - 1).toInt; omega)
      (by show (vm.frames.push fr).size + d < 63; simp; omega)
    have p2 : v2.pc = start fs f + b.len := e2.pc
    have A3 := Af.right
    rw [b.emit_length] at A3
    have cu2 : v2.cu.toInt = vm.cu.toInt - 1 - n := by rw [e2.cu]; show (vm.cu - 1).toInt - n = _; omega
    obtain ⟨k0, k1, k2, k3⟩ := step_at (vm := v2) P.size (by rw [p2]; exact A3.head) (by omega)
    have fr2 : v2.frames = vm.frames.push fr := e2.frames
    let v3 : VmState := { (((((v2.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10
      fr.savedR10) with cu := v2.cu - 1, frames := vm.frames, pc := vm.pc + 1 }
    have s3 : stepInsn prog defaultSyscallHandler v2 = .cont v3 := by
      simp only [stepInsn, k0, k1, k2, ite_false]
      rw [ite_eq_left (by rw [fr2]; simp)]
      simp only [fr2, back!_push, Array.pop_push]
      rfl
    refine ⟨v3, ?_, ?_, rfl, ?_, rfl⟩
    · have := (Steps.one s1).trans (e2.steps.trans (Steps.one s3))
      rwa [show 1 + (n + 1) = n + 2 by omega] at this
    · have R3 := ((((e2.rel.set 6 fr.savedR6 (by decide)).set 7 fr.savedR7 (by decide)).set 8 fr.savedR8 (by decide)).set 9
        fr.savedR9 (by decide)).set 10 fr.savedR10 (by decide)
      have : VRel v3 _ := R3.of_eq rfl rfl
      refine ⟨this.size, fun q hq => ?_, this.flat, this.mem⟩
      rw [this.reg q hq]
      simp only [St.set_reg, Regs.set_apply, St.leave]
      have r6 := R.reg 6 (by decide); have r7 := R.reg 7 (by decide); have r8 := R.reg 8 (by decide)
      have r9 := R.reg 9 (by decide); have r10 := R.reg 10 (by decide)
      by_cases h10 : q = 10
      · subst h10; simp [fr, r10]
      by_cases h9 : q = 9
      · subst h9; simp [fr, r9]
      by_cases h8 : q = 8
      · subst h8; simp [fr, r8]
      by_cases h7 : q = 7
      · subst h7; simp [fr, r7]
      by_cases h6 : q = 6
      · subst h6; simp [fr, r6]
      simp only [h10, h9, h8, h7, h6, ite_false]
      rw [ite_eq_right]
      intro ⟨a, b⟩
      have a := UInt8.le_iff_toNat_le.mp a; have b := UInt8.le_iff_toNat_le.mp b
      have e : ∀ k : UInt8, q ≠ k → q.toNat ≠ k.toNat := fun k h c => h (UInt8.toNat_inj.mp c)
      have := e 10 h10; have := e 9 h9; have := e 8 h8; have := e 7 h7; have := e 6 h6
      simp only [UInt8.reduceToNat] at *
      omega
    · show (v2.cu - 1).toInt = _
      rw [k3, cu2]; omega

/-- **The whole program.** From its entry with no frames, the run ends at the entry function's `exit`, in the state
`Exec` says, after `n + 1` steps and as many units. -/
theorem Exec.halts {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {d : Nat} {c : Code} {s t : St} {n : Nat}
    (hf : fs[0]? = some c) (E : Exec fs d c s n t) {vm : VmState} (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[])
    (hd : d < 63) (hc : (n + 1 : Int) ≤ vm.cu.toInt) :
    ∃ vm', runFuel prog defaultSyscallHandler (n + 1) vm = .halt .ok vm' ∧ VRel vm' t ∧
      vm'.cu.toInt = vm.cu.toInt - (n + 1) := by
  obtain ⟨A, -⟩ := P.at_ hf
  rw [show start fs 0 = vm.pc by rw [hp]; simp [start]] at A
  obtain ⟨v, e⟩ := E.run P (List.all_eq_true.mp P.ok c (List.mem_of_getElem? hf)) R A.left (by omega) (by rw [hfr]; simpa using hd)
  have A2 := A.right
  rw [c.emit_length] at A2
  have hcu := e.cu
  obtain ⟨k0, k1, k2, k3⟩ := step_at (vm := v) P.size (by rw [e.pc]; exact A2.head) (by omega)
  refine ⟨{ v with cu := v.cu - 1 }, ?_, e.rel.of_eq rfl rfl, by show (v.cu - 1).toInt = _; omega⟩
  rw [e.steps 1]
  simp only [runFuel, stepInsn, k0, k1, k2, ite_false]
  rw [ite_eq_right (by rw [e.frames, hfr]; simp)]

/-! ## The program that is written -/

section
open Trjitt

theorem verify_cfg (ver : Version) (text : ByteArray) (entryPc : Nat) (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) : prog.cfg = cfg ∧ prog.version = ver := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; exact ⟨rfl, rfl⟩

/-- What `assemble` writes is the program it was given, with that read-only data. -/
theorem assemble_is {fs : List Code} {ro : ByteArray} {out : Assembled} (h : assemble fs ro = .ok out)
    (hok : fs.all Code.ok = true) : Is out.prog fs ∧ out.image.rodata.data = ro.data := by
  unfold assemble at h
  dsimp only at h
  split at h
  · cases h
  · rename_i image hi
    split at h
    · cases h
    · rename_i prog hp
      split at h
      · rename_i hc
        injection h with h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩ := hc
        obtain ⟨hcfg, hver⟩ := verify_cfg _ _ _ _ _ hp
        have iv : image.version = .v3 := hver.symm.trans h3
        refine ⟨⟨h1, by rw [h2]; simp, h3, ?_, ?_, ?_, hok⟩, h5⟩
        · show prog.cfg.enableStackFrameGaps = false
          rw [hcfg]; simp [AgaveConfig.forElf, iv, Version.stackFrameGaps]
        · show prog.cfg.stackFrameSize = 4096
          rw [hcfg]; rfl
        · show prog.cfg.maxCallDepth = 64
          rw [hcfg]; rfl
      · cases h

end

#assert_std_axioms Exec.run Exec.halts get64_put64 get16_limb

end SolanaLift.Asm
