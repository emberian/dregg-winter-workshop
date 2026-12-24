-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Memory
import Trjitt.Lcnf.Elf
import Dsig.Tactics.StdAxioms

/-!
# The machine runs a `Code` as `Exec` says

`Runs.run`: where the slots of a program are those `text fs` lays out, a piece of it that `Runs` takes from `s` to `o`
in `n` units is run by trjitt's machine, under a handler that makes the system calls as `Sys` says (`Handles`), from a
state that is `s` to one that is `o`'s, in at most `n` steps and in `n` units, whatever comes after it; it is then past the
piece, or at an `exit`. `Runs.halts` is the same of the whole program, whose `exit` ends the run. `Exec.run` and `Exec.halts` are of code that goes on.

A piece that makes no system call (`Free`) runs so under every handler, `defaultSyscallHandler` among them, a step a
unit: `Exec.run_free`, `Exec.halts_free`. A statement about `Steps` or `Ends` that names no handler is about
`defaultSyscallHandler`.
-/

namespace SolanaLift.Asm
open Trjitt.Sbpf

set_option autoImplicit false

/-! ## What is asked of a program's text -/

def Insn.regsOk : Insn → Bool
  | .alu64Imm _ d _ | .lddw d _ => d < 11
  | .alu64Reg _ d r | .ldx _ d r _ | .stx _ d r _ => d < 11 && r < 11
  | .callSyscall k => sysKeys.contains k
  | _ => false

def Cond.ok (c : Cond) : Bool :=
  c.dst < 11 && match c.src with
    | .reg r => r < 11
    | .imm _ => true

/-- The registers exist, a system call is one of `sysKeys`, and the jumps fit their field. -/
def Code.ok : Code → Bool
  | .ops is => is.all Insn.regsOk
  | .seq a b => a.ok && b.ok
  | .unless c b => c.ok && b.ok && b.len < 32767
  | .loop b c => c.ok && b.ok && b.len < 32767
  | .call _ | .ret _ => true
  | .ite c a b => c.ok && a.ok && b.ok && a.len < 32767 && b.len + 1 < 32767
  | .guard c _ => c.ok

/-- The function's checks reach their tails. -/
def Code.short (c : Code) : Bool := c.outs.isEmpty || c.size < 32767

/-- `prog` is the program `fs`, under the configuration sBPF v3 has on chain. -/
structure Is (prog : VerifiedProgram) (fs : List Code) : Prop where
  insns : prog.insns = (text fs).toArray
  slots : prog.numSlots = (text fs).length
  version : prog.version = .v3
  gaps : prog.cfg.enableStackFrameGaps = false
  frame : prog.cfg.stackFrameSize = 4096
  depth : prog.cfg.maxCallDepth = 64
  ok : fs.all Code.ok = true
  short : fs.all Code.short = true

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

theorem Code.emit_length (at_ : Nat → Nat) : ∀ (c : Code) (o : Outs), (c.emit at_ o).length = c.len
  | .ops is, _ => rfl
  | .seq a b, _ => by simp [Code.emit, Code.len, a.emit_length, b.emit_length]
  | .unless c b, _ => by simp [Code.emit, Code.len, b.emit_length]; omega
  | .loop b c, _ => by simp [Code.emit, Code.len, b.emit_length]
  | .call _, _ => rfl
  | .ite c a b, _ => by simp [Code.emit, Code.len, a.emit_length, b.emit_length]; omega
  | .ret _, _ => rfl
  | .guard _ _, _ => rfl

/-- A piece of code, with something after it, does not start with the second half of an instruction. -/
theorem Code.emit_head (at_ : Nat → Nat) : ∀ (c : Code) (o : Outs) (l : List (Option Insn)),
    (∃ i l', l = some i :: l') → ∃ i l', c.emit at_ o ++ l = some i :: l'
  | .ops [], _, l, h => h
  | .ops (i :: is), _, l, _ => by
    cases i <;> exact ⟨_, _, rfl⟩
  | .seq a b, _, l, h => by
    simp only [Code.emit, List.append_assoc]
    exact a.emit_head at_ _ _ (b.emit_head at_ _ l h)
  | .unless _ _, _, _, _ => ⟨_, _, rfl⟩
  | .loop b c, _, l, _ => by
    simp only [Code.emit, List.append_assoc]
    exact b.emit_head at_ _ _ ⟨_, _, rfl⟩
  | .call _, _, _, _ | .ite _ _ _, _, _, _ | .guard _ _, _, _, _ | .ret none, _, _, _ | .ret (some _), _, _, _ => ⟨_, _, rfl⟩

theorem tails_length : ∀ vs : List Int32, (vs.flatMap fun v => leaving (some v)).length = 2 * vs.length
  | [] => rfl
  | v :: vs => by simp only [List.flatMap_cons, List.length_append, tails_length vs, List.length_cons]; simp only [leaving, List.length_cons, List.length_nil]; omega

theorem tail_at : ∀ (vs : List Int32) (v : Int32), v ∈ vs → ∃ l r, (vs.flatMap fun v => leaving (some v)) = l ++ leaving (some v) ++ r ∧ l.length = 2 * vs.idxOf v
  | [], _, h => by cases h
  | w :: vs, v, h => by
    by_cases e : w = v
    · subst e; exact ⟨[], vs.flatMap fun v => leaving (some v), by simp, by simp⟩
    · obtain ⟨l, r, e1, e2⟩ := tail_at vs v ((List.mem_cons.1 h).resolve_left fun h => e h.symm)
      refine ⟨leaving (some w) ++ l, r, by simp only [List.flatMap_cons, e1, List.append_assoc], ?_⟩
      rw [List.idxOf_cons, ite_eq_right (by simpa using e), List.length_append, e2]; simp only [leaving, List.length_cons, List.length_nil]; omega

theorem Code.whole_length (at_ : Nat → Nat) (c : Code) : (c.whole at_).length = c.size := by
  simp only [Code.whole, List.length_append, Code.emit_length, Code.tails, tails_length, Code.size, List.length_singleton]

theorem text_at_aux (at_ : Nat → Nat) : ∀ (fs : List Code) (f : Nat) (b : Code), fs[f]? = some b →
    ∃ l r, fs.flatMap (Code.whole at_) = l ++ b.whole at_ ++ r ∧ l.length = ((fs.take f).map Code.size).sum
  | [], _, _, h => by simp at h
  | c :: fs, 0, b, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    exact ⟨[], fs.flatMap (Code.whole at_), by simp, by simp⟩
  | c :: fs, f + 1, b, h => by
    obtain ⟨l, r, e, n⟩ := text_at_aux at_ fs f b (by simpa using h)
    exact ⟨c.whole at_ ++ l, r, by simp [e, List.append_assoc], by simp [n, Code.whole_length]⟩

/-- Every slot of function `f`, in a program whose slots are the text. -/
theorem whole_at {prog : VerifiedProgram} {fs : List Code} (e : prog.insns = (text fs).toArray) {f : Nat} {b : Code} (h : fs[f]? = some b) :
    At prog (start fs f) (b.whole (start fs)) := by
  obtain ⟨l, r, e', n⟩ := text_at_aux (start fs) fs f b h
  intro i hi
  rw [e, List.getElem?_toArray, show text fs = l ++ b.whole (start fs) ++ r from e', show start fs f = l.length from n.symm, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]

theorem start_lt {fs : List Code} {f : Nat} {b : Code} (h : fs[f]? = some b) : start fs f < (text fs).length := by
  obtain ⟨l, r, e, n⟩ := text_at_aux (start fs) fs f b h
  rw [show text fs = l ++ b.whole (start fs) ++ r from e, show start fs f = l.length from n.symm, List.length_append, List.length_append, Code.whole_length, Code.size]
  omega

/-- The returns that `c`, at `pc`, jumps to are where `o` says, and no farther than a jump goes. -/
def Outs.There (prog : VerifiedProgram) (pc : Nat) (c : Code) (o : Outs) : Prop :=
  ∀ v ∈ c.outs, At prog (pc + c.len + o v) (leaving v) ∧ c.len + o v < 32767

section
variable {prog : VerifiedProgram}
/-! Where the tails are, from the parts of a piece of code -/

theorem There.fst {pc : Nat} {a b : Code} {o : Outs} (T : o.There prog pc (.seq a b)) : (o.back b.len).There prog pc a := fun v hv => by
  have := T v (List.mem_append_left _ hv); simpa only [Code.len, Outs.back, Nat.add_assoc] using this
theorem There.snd {pc : Nat} {a b : Code} {o : Outs} (T : o.There prog pc (.seq a b)) : o.There prog (pc + a.len) b := fun v hv => by
  have := T v (List.mem_append_right _ hv)
  simp only [Code.len, Nat.add_assoc] at this
  simp only [Nat.add_assoc]; exact ⟨this.1, by omega⟩
theorem There.inner {pc : Nat} {c : Cond} {b : Code} {o : Outs} (T : o.There prog pc (.unless c b)) : o.There prog (pc + 1) b := fun v hv => by
  have := T v hv
  simp only [Code.len, ← Nat.add_assoc] at this
  exact ⟨this.1, by omega⟩
theorem There.body {pc : Nat} {c : Cond} {b : Code} {o : Outs} (T : o.There prog pc (.loop b c)) : (o.back 1).There prog pc b := fun v hv => by
  have := T v hv; simpa only [Code.len, Outs.back, Nat.add_assoc] using this

theorem There.left {pc : Nat} {c : Cond} {a b : Code} {o : Outs} (T : o.There prog pc (.ite c a b)) : o.There prog (pc + 1 + (b.len + 1)) a := fun v hv => by
  have := T v (List.mem_append_left _ hv)
  simp only [Code.len] at this
  rw [show pc + 1 + (b.len + 1) + a.len = pc + (1 + b.len + (1 + a.len)) by omega]; exact ⟨this.1, by omega⟩
theorem There.right {pc : Nat} {c : Cond} {a b : Code} {o : Outs} (T : o.There prog pc (.ite c a b)) : (o.back (1 + a.len)).There prog (pc + 1) b := fun v hv => by
  have := T v (List.mem_append_right _ hv)
  simp only [Code.len] at this
  simp only [Outs.back]
  rw [show pc + 1 + b.len + (1 + a.len + o v) = pc + (1 + b.len + (1 + a.len)) + o v by omega]; exact ⟨this.1, by omega⟩
end

/-- A function's tails are there. -/
theorem outs_there {prog : VerifiedProgram} {at_ : Nat → Nat} {pc : Nat} {c : Code} (A : At prog pc (c.whole at_)) (h : c.short = true) : c.out.There prog pc c := by
  intro v hv
  have sz : c.size < 32767 := by
    simp only [Code.short, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    exact h.resolve_left fun e => by rw [e] at hv; cases hv
  have A1 : At prog (pc + c.len) ([some Insn.exit] ++ c.tails) := by
    have : At prog pc (c.emit at_ c.out ++ ([some .exit] ++ c.tails)) := by rw [← List.append_assoc]; exact A
    have := this.right
    rwa [c.emit_length] at this
  cases v with
  | none => exact ⟨A1.left, by simp only [Code.size] at sz; simp only [Code.out]; omega⟩
  | some v =>
    have m : v ∈ c.whys := by
      simp only [Code.whys, List.mem_eraseDups, List.mem_filterMap]; exact ⟨_, hv, rfl⟩
    obtain ⟨l, r, e, n⟩ := tail_at c.whys v m
    have A2 : At prog (pc + c.len + 1) (l ++ (leaving (some v) ++ r)) := by
      have := A1.right
      rwa [show c.tails = l ++ (leaving (some v) ++ r) by rw [← List.append_assoc]; exact e] at this
    refine ⟨?_, ?_⟩
    · have := A2.right.left
      rw [n] at this
      simpa only [Code.out, Nat.add_assoc] using this
    · have := List.idxOf_lt_length_of_mem m
      simp only [Code.size] at sz; simp only [Code.out]; omega

/-- Where function `f` is in the text. -/
theorem Is.at_ {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {f : Nat} {b : Code} (h : fs[f]? = some b) :
    At prog (start fs f) (b.emit (start fs) b.out ++ [some .exit]) ∧ start fs f < prog.numSlots :=
  ⟨(whole_at P.insns h).left, by rw [P.slots]; exact start_lt h⟩

theorem Is.there {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {f : Nat} {b : Code} (h : fs[f]? = some b) : b.out.There prog (start fs f) b :=
  outs_there (whole_at P.insns h) (List.all_eq_true.mp P.short b (List.mem_of_getElem? h))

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

/-- `n` steps take `vm` to `vm'` under the handler `sys`, whatever follows. -/
def Steps (prog : VerifiedProgram) (n : Nat) (vm vm' : VmState) (sys : SyscallHandler := defaultSyscallHandler) : Prop :=
  ∀ k, runFuel prog sys (n + k) vm = runFuel prog sys k vm'

theorem Steps.zero (prog : VerifiedProgram) (vm : VmState) (sys : SyscallHandler := defaultSyscallHandler) :
    Steps prog 0 vm vm sys := fun k => by rw [Nat.zero_add]

theorem Steps.trans {prog : VerifiedProgram} {sys : SyscallHandler} {n m : Nat} {a b c : VmState}
    (h : Steps prog n a b sys) (k : Steps prog m b c sys) : Steps prog (n + m) a c sys := fun j => by rw [Nat.add_assoc, h, k]

theorem Steps.one {prog : VerifiedProgram} {sys : SyscallHandler} {a b : VmState} (h : stepInsn prog sys a = .cont b) :
    Steps prog 1 a b sys := fun k => by rw [Nat.add_comm]; simp only [runFuel, h]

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

/-- Where a run of `m` steps and `n` units from `vm` under `sys` stands: in state `t`, at `pc`, with the units left and
the same frames. -/
structure EndsIn (prog : VerifiedProgram) (sys : SyscallHandler) (vm : VmState) (m n : Nat) (t : St) (pc : Nat)
    (vm' : VmState) : Prop where
  steps : Steps prog m vm vm' sys
  rel : VRel vm' t
  pc : vm'.pc = pc
  cu : vm'.cu.toInt = vm.cu.toInt - n
  frames : vm'.frames = vm.frames

/-- A run of `n` units, a step a unit: a run that makes no system call. -/
abbrev Ends (prog : VerifiedProgram) (vm : VmState) (n : Nat) (t : St) (pc : Nat) (vm' : VmState)
    (sys : SyscallHandler := defaultSyscallHandler) : Prop :=
  EndsIn prog sys vm n n t pc vm'

theorem EndsIn.trans {prog : VerifiedProgram} {sys : SyscallHandler} {vm vm' vm'' : VmState} {m n m' n' : Nat} {s t : St}
    {p q : Nat} (h : EndsIn prog sys vm m n s p vm') (k : EndsIn prog sys vm' m' n' t q vm'') :
    EndsIn prog sys vm (m + m') (n + n') t q vm'' :=
  ⟨h.steps.trans k.steps, k.rel, k.pc, by rw [k.cu, h.cu]; omega, by rw [k.frames, h.frames]⟩

theorem Ends.trans {prog : VerifiedProgram} {sys : SyscallHandler} {vm vm' vm'' : VmState} {n m : Nat} {s t : St}
    {p q : Nat} (h : Ends prog vm n s p vm' sys) (k : Ends prog vm' m t q vm'' sys) : Ends prog vm (n + m) t q vm'' sys :=
  EndsIn.trans h k

theorem Is.size {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) : prog.numSlots = prog.insns.size := by
  rw [P.slots, P.insns]; simp

/-- The machine after an instruction that wrote `v` to `d`. -/
def wrote (vm : VmState) (d : Reg) (v : UInt64) (n : Nat) : VmState :=
  { vm.setReg d v with cu := vm.cu - 1, pc := vm.pc + n }

theorem Op.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {i : Insn} {s t : St} (o : Op i s t)
    (hr : Insn.regsOk i = true) {vm : VmState} (R : VRel vm s) (hi : prog.insns[vm.pc]? = some (some i))
    (hc : 0 < vm.cu.toInt) (sys : SyscallHandler := defaultSyscallHandler) :
    ∃ vm', Ends prog vm 1 t (vm.pc + (slots i).length) vm' sys := by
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
  | ld8 d r of _ h =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine ⟨wrote vm d _ 1, Steps.one ?_, ((R.set d _ hr.1).of_eq rfl rfl), rfl, c3, rfl⟩
    simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r hr.2,
      load_eqW R.flat .b1 (by rw [R.mem]; exact h), R.mem]
    rfl
  | ld32 d r of _ h =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine ⟨wrote vm d _ 1, Steps.one ?_, ((R.set d _ hr.1).of_eq rfl rfl), rfl, c3, rfl⟩
    simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r hr.2,
      load_eqW R.flat .b4 (by rw [R.mem]; exact h), R.mem]
    rfl
  | st32 d r of _ h =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨g', e, F', m'⟩ := store_eqW R.flat .b4 (.inr rfl) (a := s.reg d + off of) (v := s.reg r)
      (by rw [R.mem]; exact h)
    refine ⟨{ vm with cu := vm.cu - 1, mem := g', pc := vm.pc + 1 }, Steps.one ?_, ⟨R.size, R.reg, F', ?_⟩, rfl, c3, rfl⟩
    · simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = s.reg d from R.reg d hr.1,
        show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r hr.2]
      simp only [off] at e
      rw [e]
      rfl
    · show memOf g' = _
      rw [m', R.mem, putW_b4]

theorem Ops.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {is : List Insn} {s t : St} (o : Ops is s t)
    (sys : SyscallHandler := defaultSyscallHandler) :
    is.all Insn.regsOk = true → ∀ {vm : VmState}, VRel vm s → At prog vm.pc (flat is) → (is.length : Int) ≤ vm.cu.toInt →
    ∃ vm', Ends prog vm is.length t (vm.pc + (flat is).length) vm' sys := by
  induction o with
  | nil s => intro _ vm R _ _; exact ⟨vm, Steps.zero _ _ sys, R, rfl, by simp, rfl⟩
  | @cons i is s t u o _ ih =>
    intro hr vm R A hc
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simp only [List.length_cons] at hc
    have A' : At prog vm.pc (slots i ++ flat is) := A
    have hi : prog.insns[vm.pc]? = some (some i) := by cases i <;> exact A'.head
    obtain ⟨vm1, e1⟩ := o.run P hr.1 R hi (by omega) sys
    obtain ⟨vm2, e2⟩ := ih hr.2 e1.rel (by rw [e1.pc]; exact A'.right) (by rw [e1.cu]; omega)
    refine ⟨vm2, ?_⟩
    have := e1.trans e2
    rw [e1.pc] at this
    rw [show (i :: is).length = 1 + is.length by simp; omega,
      show (flat (i :: is)).length = (slots i).length + (flat is).length by simp [flat], ← Nat.add_assoc]
    exact this

theorem Cond.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) (c : Cond) (hr : c.ok = true) (o : Int16) {vm : VmState}
    {s : St} (R : VRel vm s) (hi : prog.insns[vm.pc]? = some (some (c.jump o))) (hc : 0 < vm.cu.toInt)
    (sys : SyscallHandler := defaultSyscallHandler) :
    ∃ vm', Ends prog vm 1 s (if c.holds s then jumpTargetPc vm.pc o else vm.pc + 1) vm' sys := by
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

/-! ## System calls -/

/-- `sys` makes the system calls as `Sys` says, on the machine's flat memory, from the state the machine hands it (its
instruction's unit charged and the pc past it): it continues, in the state `Sys` gives, with `n` units more charged. -/
def Handles (sys : SyscallHandler) : Prop :=
  ∀ {k : UInt32} {s t : St} {n : Nat} {vm : VmState}, Sys k s n t → VRel vm s → (n : Int) ≤ vm.cu.toInt →
    ∃ vm', sys k vm = .cont vm' ∧ VRel vm' t ∧ vm'.pc = vm.pc ∧ vm'.cu.toInt = vm.cu.toInt - n ∧
      vm'.frames = vm.frames

def Insn.isSys : Insn → Bool
  | .callSyscall _ => true
  | _ => false

/-- `c` makes no system call, nor does a function it calls. -/
inductive Free (fs : List Code) : Code → Prop where
  | ops {is : List Insn} : is.all (fun i => !Insn.isSys i) = true → Free fs (.ops is)
  | seq {a b : Code} : Free fs a → Free fs b → Free fs (.seq a b)
  | unless {c : Cond} {b : Code} : Free fs b → Free fs (.unless c b)
  | loop {b : Code} {c : Cond} : Free fs b → Free fs (.loop b c)
  | call {f : Nat} {b : Code} : fs[f]? = some b → Free fs b → Free fs (.call f)
  | ite {c : Cond} {a b : Code} : Free fs a → Free fs b → Free fs (.ite c a b)
  | ret {v : Option Int32} : Free fs (.ret v)
  | guard {c : Cond} {v : Option Int32} : Free fs (.guard c v)

/-- No system call and no call. -/
def Code.local : Code → Bool
  | .ops is => is.all fun i => !Insn.isSys i
  | .seq a b => a.local && b.local
  | .unless _ b => b.local
  | .loop b _ => b.local
  | .call _ => false
  | .ite _ a b => a.local && b.local
  | .ret _ | .guard _ _ => true

theorem Free.of_local {fs : List Code} : ∀ c : Code, c.local = true → Free fs c
  | .ops _, h => .ops h
  | .seq a b, h => by
    simp only [Code.local, Bool.and_eq_true] at h
    exact .seq (Free.of_local a h.1) (Free.of_local b h.2)
  | .unless _ b, h => .unless (Free.of_local b h)
  | .loop b _, h => .loop (Free.of_local b h)
  | .call _, h => by simp [Code.local] at h
  | .ite _ a b, h => by
    simp only [Code.local, Bool.and_eq_true] at h
    exact .ite (Free.of_local a h.1) (Free.of_local b h.2)
  | .ret _, _ => .ret
  | .guard _ _, _ => .guard

theorem Free.not_sys {fs : List Code} (k : UInt32) : ¬ Free fs (.ops [.callSyscall k]) := fun h => by
  cases h with
  | ops h => simp [Insn.isSys] at h

/-- Of a piece of code, either the handler makes its system calls or it makes none. -/
abbrev Calls (sys : SyscallHandler) (fs : List Code) (c : Code) : Prop := Handles sys ∨ Free fs c

theorem Calls.seq {sys : SyscallHandler} {fs : List Code} {a b : Code} (h : Calls sys fs (.seq a b)) :
    Calls sys fs a ∧ Calls sys fs b := by
  rcases h with h | h
  · exact ⟨.inl h, .inl h⟩
  · cases h with
    | seq ha hb => exact ⟨.inr ha, .inr hb⟩

theorem Calls.unless {sys : SyscallHandler} {fs : List Code} {c : Cond} {b : Code} (h : Calls sys fs (.unless c b)) :
    Calls sys fs b := by
  rcases h with h | h
  · exact .inl h
  · cases h
    exact .inr ‹_›

theorem Calls.loop {sys : SyscallHandler} {fs : List Code} {b : Code} {c : Cond} (h : Calls sys fs (.loop b c)) :
    Calls sys fs b := by
  rcases h with h | h
  · exact .inl h
  · cases h with
    | loop hb => exact .inr hb

theorem Calls.call {sys : SyscallHandler} {fs : List Code} {f : Nat} {b : Code} (h : Calls sys fs (.call f))
    (hf : fs[f]? = some b) : Calls sys fs b := by
  rcases h with h | h
  · exact .inl h
  · cases h with
    | call hf' hb => rw [hf] at hf'; cases hf'; exact .inr hb

theorem Calls.ite {sys : SyscallHandler} {fs : List Code} {c : Cond} {a b : Code} (h : Calls sys fs (.ite c a b)) :
    Calls sys fs a ∧ Calls sys fs b := by
  rcases h with h | h
  · exact ⟨.inl h, .inl h⟩
  · cases h with
    | ite ha hb => exact ⟨.inr ha, .inr hb⟩

theorem ja_run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) (o : Int16) {vm : VmState} {s : St} (R : VRel vm s)
    (hi : prog.insns[vm.pc]? = some (some (.ja o))) (hc : 0 < vm.cu.toInt) (sys : SyscallHandler := defaultSyscallHandler) :
    ∃ vm', Ends prog vm 1 s (jumpTargetPc vm.pc o) vm' sys := by
  obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi hc
  refine ⟨{ vm with cu := vm.cu - 1, pc := jumpTargetPc vm.pc o }, Steps.one ?_, R.of_eq rfl rfl, rfl, c3, rfl⟩
  simp only [stepInsn, c0, c1, c2, ite_false]

/-- Where a piece of code that ends at `pc` leaves the machine: there, or at an `exit`. -/
def Out.Lands (prog : VerifiedProgram) (pc : Nat) : Out → Nat → Prop
  | .on _, p => p = pc
  | .ret _, p => prog.insns[p]? = some (some .exit)

/-- A return, up to its `exit`. -/
theorem leaving_run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) (v : Option Int32) {vm : VmState} {s : St} (R : VRel vm s)
    (A : At prog vm.pc (leaving v)) (hc : (leavingUnits v : Int) ≤ vm.cu.toInt) (sys : SyscallHandler := defaultSyscallHandler) :
    ∃ vm' p, Ends prog vm (leavingUnits v) (s.leaving v) p vm' sys ∧ prog.insns[p]? = some (some .exit) := by
  cases v with
  | none => exact ⟨vm, vm.pc, ⟨Steps.zero _ _ sys, R, rfl, by simp [leavingUnits], rfl⟩, A.head⟩
  | some v =>
    obtain ⟨vm', e⟩ := (Op.aluImm .mov r0 v s _ rfl).run P rfl R A.head (by simp only [leavingUnits] at hc; omega) sys
    exact ⟨vm', _, e, A.tail.head⟩

/-- The run of a piece of code, in at most as many steps as units, and a step a unit where it makes no system call. -/
theorem Runs.run_calls {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) (sys : SyscallHandler) {d : Nat}
    {c : Code} {s : St} {o : Out} {n : Nat} (E : Runs fs d c s n o) : Calls sys fs c → c.ok = true → ∀ {vm : VmState} {q : Outs},
    VRel vm s → At prog vm.pc (c.emit (start fs) q) → q.There prog vm.pc c → (n : Int) ≤ vm.cu.toInt → vm.frames.size + d < 63 →
    ∃ m vm' p, m ≤ n ∧ (Free fs c → m = n) ∧ EndsIn prog sys vm m n o.st p vm' ∧ o.Lands prog (vm.pc + c.len) p := by
  induction E with
  | ops o =>
    intro _ hr vm q R A _ hc _
    obtain ⟨v, e⟩ := o.run P sys hr R A hc
    exact ⟨_, v, _, Nat.le_refl _, fun _ => rfl, e, rfl⟩
  | @seq d a b s t n m o _ _ iha ihb =>
    intro hy hr vm q R A T hc hd
    simp only [Code.ok, Bool.and_eq_true] at hr
    obtain ⟨ya, yb⟩ := hy.seq
    obtain ⟨m1, v1, p1, l1, f1, e1, rfl⟩ := iha ya hr.1 R A.left (fun v hv => by
      have := T v (List.mem_append_left _ hv); simpa only [Code.len, Outs.back, Nat.add_assoc] using this) (by omega) hd
    obtain ⟨m2, v2, p2, l2, f2, e2, h2⟩ := ihb yb hr.2 e1.rel (by rw [e1.pc, ← a.emit_length (start fs)]; exact A.right) (fun v hv => by
      have := T v (List.mem_append_right _ hv)
      simp only [Code.len, Nat.add_assoc] at this
      rw [e1.pc]; simp only [Nat.add_assoc]; exact ⟨this.1, by omega⟩) (by rw [e1.cu]; omega) (by rw [e1.frames]; exact hd)
    refine ⟨m1 + m2, v2, p2, by omega, fun F => ?_, e1.trans e2, ?_⟩
    · cases F with
      | seq Fa Fb => rw [f1 Fa, f2 Fb]
    · rwa [e1.pc, Nat.add_assoc] at h2
  | @seqRet d a b s t n _ iha =>
    intro hy hr vm q R A T hc hd
    simp only [Code.ok, Bool.and_eq_true] at hr
    obtain ⟨m1, v1, p1, l1, f1, e1, h1⟩ := iha hy.seq.1 hr.1 R A.left (fun v hv => by
      have := T v (List.mem_append_left _ hv); simpa only [Code.len, Outs.back, Nat.add_assoc] using this) (by omega) hd
    exact ⟨m1, v1, p1, l1, fun F => by cases F with | seq Fa _ => exact f1 Fa, e1, h1⟩
  | @skip d c b s h =>
    intro _ hr vm q R A _ hc _
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := c.run P hr.1.1 _ R A.head (by omega) sys
    rw [h, ite_eq_left rfl, jump_fwd _ _ hr.2, Nat.add_assoc] at e
    exact ⟨1, v, _, Nat.le_refl _, fun _ => rfl, e, rfl⟩
  | @enter d c b s n o h _ ih =>
    intro hy hr vm q R A T hc hd
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := c.run P hr.1.1 _ R A.head (by omega) sys
    rw [h] at e
    simp only [Bool.false_eq_true, ite_false] at e
    obtain ⟨m2, v2, p2, l2, f2, e2, h2⟩ := ih hy.unless hr.1.2 e.rel (by rw [e.pc]; exact A.tail) (fun v hv => by
      have := T v hv
      simp only [Code.len, ← Nat.add_assoc] at this
      rw [e.pc]; exact ⟨this.1, by omega⟩) (by rw [e.cu]; omega) (by rw [e.frames]; exact hd)
    refine ⟨1 + m2, v2, p2, by omega, fun F => ?_, ?_, ?_⟩
    · cases F
      rw [f2 ‹_›]; omega
    · have := EndsIn.trans e e2
      rwa [Nat.add_comm 1 n] at this
    · rwa [e.pc, Nat.add_assoc] at h2
  | @done d c b s t n _ h ih =>
    intro hy hr vm q R A T hc hd
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨m1, v, p1, l1, f1, e, rfl⟩ := ih hy.loop hr.1.2 R A.left (fun v hv => by
      have := T v hv; simpa only [Code.len, Outs.back, Nat.add_assoc] using this) (by omega) hd
    have A2 := A.right
    rw [b.emit_length] at A2
    obtain ⟨v2, e2⟩ := c.run P hr.1.1 _ e.rel (by rw [e.pc]; exact A2.head) (by rw [e.cu]; omega) sys
    rw [show c.holds (Out.on t).st = false from h] at e2
    refine ⟨m1 + 1, v2, _, by omega, fun F => ?_, e.trans e2, ?_⟩
    · cases F with
      | loop Fb => rw [f1 Fb]
    · simp only [Bool.false_eq_true, ite_false, e.pc, Out.Lands, Code.len, Nat.add_assoc]
  | @loopRet d c b s t n _ ih =>
    intro hy hr vm q R A T hc hd
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨m1, v, p1, l1, f1, e, h1⟩ := ih hy.loop hr.1.2 R A.left (fun v hv => by
      have := T v hv; simpa only [Code.len, Outs.back, Nat.add_assoc] using this) (by omega) hd
    exact ⟨m1, v, p1, l1, fun F => by cases F with | loop Fb => exact f1 Fb, e, h1⟩
  | @again d c b s t n m o _ h _ ih ih2 =>
    intro hy hr vm q R A T hc hd
    have hr' := hr
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨m1, v, p1, l1, f1, e, rfl⟩ := ih hy.loop hr.1.2 R A.left (fun v hv => by
      have := T v hv; simpa only [Code.len, Outs.back, Nat.add_assoc] using this) (by omega) hd
    have A2 := A.right
    rw [b.emit_length] at A2
    obtain ⟨v2, e2⟩ := c.run P hr.1.1 _ e.rel (by rw [e.pc]; exact A2.head) (by rw [e.cu]; omega) sys
    rw [show c.holds (Out.on t).st = true from h, ite_eq_left rfl, e.pc, jump_back _ _ hr.2] at e2
    have e3 := e.trans e2
    obtain ⟨m4, v4, p4, l4, f4, e4, h4⟩ := ih2 hy hr' e2.rel (by rw [e2.pc]; exact A) (by rw [e2.pc]; exact T) (by rw [e3.cu]; omega)
      (by rw [e3.frames]; exact hd)
    refine ⟨m1 + 1 + m4, v4, p4, by omega, fun F => ?_, e3.trans e4, ?_⟩
    · have Fl := F
      cases F with
      | loop Fb => rw [f1 Fb, f4 Fl]
    · rwa [e2.pc] at h4
  | @left d c a b s n o h _ ih =>
    intro hy hr vm q R A T hc hd
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := c.run P hr.1.1.1.1 _ R A.left.head (by omega) sys
    rw [h, ite_eq_left rfl, jump_fwd _ _ hr.2] at e
    have A2 := A.right.tail
    simp only [List.length_cons, b.emit_length] at A2
    obtain ⟨m2, v2, p2, l2, f2, e2, h2⟩ := ih hy.ite.1 hr.1.1.1.2 e.rel (by rw [e.pc]; rwa [show vm.pc + 1 + (b.len + 1) = vm.pc + (b.len + 1) + 1 by omega])
      (fun v hv => by
        have := T v (List.mem_append_left _ hv)
        simp only [Code.len] at this
        rw [e.pc, show vm.pc + 1 + (b.len + 1) + a.len = vm.pc + (1 + b.len + (1 + a.len)) by omega]; exact ⟨this.1, by omega⟩)
      (by rw [e.cu]; omega) (by rw [e.frames]; exact hd)
    refine ⟨1 + m2, v2, p2, by omega, fun F => ?_, ?_, ?_⟩
    · cases F
      rw [f2 ‹_›]; omega
    · have := EndsIn.trans e e2
      rwa [Nat.add_comm 1 n] at this
    · rwa [e.pc, show vm.pc + 1 + (b.len + 1) + a.len = vm.pc + (1 + b.len + (1 + a.len)) by omega] at h2
  | @right d c a b s t n h _ ih =>
    intro hy hr vm q R A T hc hd
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := c.run P hr.1.1.1.1 _ R A.left.head (by omega) sys
    rw [h] at e
    simp only [Bool.false_eq_true, ite_false] at e
    obtain ⟨m2, v2, p2, l2, f2, e2, rfl⟩ := ih hy.ite.2 hr.1.1.2 e.rel (by rw [e.pc]; exact A.left.tail) (fun v hv => by
        have := T v (List.mem_append_right _ hv)
        simp only [Code.len] at this
        rw [e.pc]; simp only [Outs.back]
        rw [show vm.pc + 1 + b.len + (1 + a.len + q v) = vm.pc + (1 + b.len + (1 + a.len)) + q v by omega]; exact ⟨this.1, by omega⟩)
      (by rw [e.cu]; omega) (by rw [e.frames]; exact hd)
    have A2 := A.right.head
    simp only [List.length_cons, b.emit_length] at A2
    have e3 := EndsIn.trans e e2
    rw [e.pc] at e3
    obtain ⟨v4, e4⟩ := ja_run P _ e3.rel (by rw [e3.pc]; rwa [show vm.pc + 1 + b.len = vm.pc + (b.len + 1) by omega]) (by rw [e3.cu]; omega) sys
    rw [e3.pc, jump_fwd _ _ hr.1.2] at e4
    refine ⟨1 + m2 + 1, v4, vm.pc + 1 + b.len + 1 + a.len, by omega, fun F => ?_, ?_, ?_⟩
    · cases F
      rw [f2 ‹_›]; omega
    · have := EndsIn.trans e3 e4
      rwa [show 1 + n + 1 = n + 2 by omega] at this
    · simp only [Out.Lands, Code.len]; omega
  | @rightRet d c a b s t n h _ ih =>
    intro hy hr vm q R A T hc hd
    simp only [Code.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, e⟩ := c.run P hr.1.1.1.1 _ R A.left.head (by omega) sys
    rw [h] at e
    simp only [Bool.false_eq_true, ite_false] at e
    obtain ⟨m2, v2, p2, l2, f2, e2, h2⟩ := ih hy.ite.2 hr.1.1.2 e.rel (by rw [e.pc]; exact A.left.tail) (fun v hv => by
        have := T v (List.mem_append_right _ hv)
        simp only [Code.len] at this
        rw [e.pc]; simp only [Outs.back]
        rw [show vm.pc + 1 + b.len + (1 + a.len + q v) = vm.pc + (1 + b.len + (1 + a.len)) + q v by omega]; exact ⟨this.1, by omega⟩)
      (by rw [e.cu]; omega) (by rw [e.frames]; exact hd)
    refine ⟨1 + m2, v2, p2, by omega, fun F => ?_, ?_, h2⟩
    · cases F
      rw [f2 ‹_›]; omega
    · have := EndsIn.trans e e2
      rwa [Nat.add_comm 1 n] at this
  | @ret d v s =>
    intro _ _ vm q R A _ hc _
    obtain ⟨v1, p, e, x⟩ := leaving_run P v R A hc sys
    exact ⟨_, v1, p, Nat.le_refl _, fun _ => rfl, e, x⟩
  | @out d c v s h =>
    intro _ hr vm q R A T hc _
    obtain ⟨T1, T2⟩ := T v List.mem_cons_self
    simp only [Code.len] at T1 T2
    obtain ⟨v1, e⟩ := c.run P hr _ R A.head (by omega) sys
    rw [h, ite_eq_left rfl, jump_fwd _ _ (by omega)] at e
    obtain ⟨v2, p, e2, x⟩ := leaving_run P v e.rel (by rw [e.pc]; exact T1) (by rw [e.cu]; omega) sys
    exact ⟨_, v2, p, Nat.le_refl _, fun _ => rfl, EndsIn.trans e e2, x⟩
  | @pass d c v s h =>
    intro _ hr vm q R A _ hc _
    obtain ⟨v1, e⟩ := c.run P hr _ R A.head (by omega) sys
    rw [h] at e
    exact ⟨1, v1, _, Nat.le_refl _, fun _ => rfl, e, rfl⟩
  | @call d f b s n o hf _ ih =>
    intro hy _ vm q R A _ hc hd
    have hi : prog.insns[vm.pc]? = some (some (.callImm (start fs f))) := A.head
    obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi (by omega)
    obtain ⟨Af, hs⟩ := P.at_ hf
    have hb : b.ok = true := List.all_eq_true.mp P.ok b (List.mem_of_getElem? hf)
    obtain ⟨i0, l0, h0⟩ := b.emit_head (start fs) b.out [some .exit] ⟨_, _, rfl⟩
    have hns : prog.insns[start fs f]!.isNone = false := by
      rw [h0] at Af
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Af.head]; rfl
    let fr : CallFrame := ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, vm.pc + 1⟩
    let v1 : VmState := { (vm.setReg 10 (vm.getReg 10 + 4096)) with
      cu := vm.cu - 1, frames := vm.frames.push fr, pc := start fs f }
    have s1 : stepInsn prog sys vm = .cont v1 := by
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
    obtain ⟨m2, v2, p2, l2, f2, e2, h2⟩ := ih (hy.call hf) hb R1 Af.left (P.there hf) (by show (n : Int) ≤ (vm.cu - 1).toInt; omega)
      (by show (vm.frames.push fr).size + d < 63; simp; omega)
    have A3 := Af.right
    rw [b.emit_length] at A3
    have x2 : prog.insns[v2.pc]? = some (some .exit) := by
      rw [e2.pc]
      cases o with
      | on t => rw [show p2 = start fs f + b.len from h2]; exact A3.head
      | ret t => exact h2
    have cu2 : v2.cu.toInt = vm.cu.toInt - 1 - n := by rw [e2.cu]; show (vm.cu - 1).toInt - n = _; omega
    obtain ⟨k0, k1, k2, k3⟩ := step_at (vm := v2) P.size x2 (by omega)
    have fr2 : v2.frames = vm.frames.push fr := e2.frames
    let v3 : VmState := { (((((v2.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10
      fr.savedR10) with cu := v2.cu - 1, frames := vm.frames, pc := vm.pc + 1 }
    have s3 : stepInsn prog sys v2 = .cont v3 := by
      simp only [stepInsn, k0, k1, k2, ite_false]
      rw [ite_eq_left (by rw [fr2]; simp)]
      simp only [fr2, back!_push, Array.pop_push]
      rfl
    refine ⟨m2 + 2, v3, _, by omega, fun F => ?_, ⟨?_, ?_, rfl, ?_, rfl⟩, rfl⟩
    · cases F with
      | call hf' Fb => rw [hf] at hf'; cases hf'; rw [f2 Fb]
    · have := (Steps.one s1).trans (e2.steps.trans (Steps.one s3))
      rwa [show 1 + (m2 + 1) = m2 + 2 by omega] at this
    · have R3 := ((((e2.rel.set 6 fr.savedR6 (by decide)).set 7 fr.savedR7 (by decide)).set 8 fr.savedR8 (by decide)).set 9
        fr.savedR9 (by decide)).set 10 fr.savedR10 (by decide)
      have : VRel v3 _ := R3.of_eq rfl rfl
      refine ⟨this.size, fun q hq => ?_, this.flat, this.mem⟩
      rw [this.reg q hq]
      simp only [St.set_reg, Regs.set_apply, Out.st, St.leave]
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
  | @sys d k s n t hs =>
    intro hy _ vm q R A _ hc _
    have H : Handles sys := hy.resolve_right (Free.not_sys k)
    have hi : prog.insns[vm.pc]? = some (some (.callSyscall k)) := A.head
    obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi (by omega)
    obtain ⟨v1, h1, R1, p1, u1, f1⟩ := H (vm := { vm with cu := vm.cu - 1, pc := vm.pc + 1 }) hs (R.of_eq rfl rfl)
      (by show (n : Int) ≤ (vm.cu - 1).toInt; omega)
    refine ⟨1, v1, _, by omega, fun F => absurd F (Free.not_sys k), ⟨Steps.one ?_, R1, p1, ?_, f1⟩, rfl⟩
    · simp only [stepInsn, c0, c1, c2, ite_false]
      rw [show Insn.slots (.callSyscall k) = 1 from rfl, h1]
    · rw [u1]; show (vm.cu - 1).toInt - n = _; omega

/-- **A piece of code, on the machine.** Under a handler that makes the system calls as `Sys` says, `Runs`'s run of
`c` is the machine's, in at most as many steps as units: it goes on at what comes after `c`, or is at an `exit`. -/
theorem Runs.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {sys : SyscallHandler} (H : Handles sys)
    {d : Nat} {c : Code} {s : St} {o : Out} {n : Nat} (E : Runs fs d c s n o) (hr : c.ok = true) {vm : VmState} {q : Outs} (R : VRel vm s)
    (A : At prog vm.pc (c.emit (start fs) q)) (T : q.There prog vm.pc c) (hc : (n : Int) ≤ vm.cu.toInt) (hd : vm.frames.size + d < 63) :
    ∃ m vm' p, m ≤ n ∧ EndsIn prog sys vm m n o.st p vm' ∧ o.Lands prog (vm.pc + c.len) p := by
  obtain ⟨m, v, p, l, -, e⟩ := E.run_calls P sys (.inl H) hr R A T hc hd
  exact ⟨m, v, p, l, e⟩

theorem Exec.run {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {sys : SyscallHandler} (H : Handles sys)
    {d : Nat} {c : Code} {s t : St} {n : Nat} (E : Exec fs d c s n t) (hr : c.ok = true) {vm : VmState} {q : Outs} (R : VRel vm s)
    (A : At prog vm.pc (c.emit (start fs) q)) (T : q.There prog vm.pc c) (hc : (n : Int) ≤ vm.cu.toInt) (hd : vm.frames.size + d < 63) :
    ∃ m vm', m ≤ n ∧ EndsIn prog sys vm m n t (vm.pc + c.len) vm' := by
  obtain ⟨m, v, p, l, e, rfl⟩ := Runs.run P H E hr R A T hc hd
  exact ⟨m, v, l, e⟩

/-- **A piece of code that makes no system call, on the machine**, under every handler, a step a unit. -/
theorem Exec.run_free {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) (sys : SyscallHandler) {d : Nat}
    {c : Code} {s t : St} {n : Nat} (E : Exec fs d c s n t) (F : Free fs c) (hr : c.ok = true) {vm : VmState} {q : Outs}
    (R : VRel vm s) (A : At prog vm.pc (c.emit (start fs) q)) (T : q.There prog vm.pc c) (hc : (n : Int) ≤ vm.cu.toInt)
    (hd : vm.frames.size + d < 63) : ∃ vm', Ends prog vm n t (vm.pc + c.len) vm' sys := by
  obtain ⟨m, v, p, -, f, e, rfl⟩ := Runs.run_calls P sys E (.inr F) hr R A T hc hd
  rw [f F] at e
  exact ⟨v, e⟩

/-- The whole program, from the end of its entry function's run: the `exit` there ends the run. -/
theorem halts_of_ends {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {sys : SyscallHandler}
    {t : St} {m n p : Nat} {vm v : VmState} (hfr : vm.frames = #[])
    (hc : (n + 1 : Int) ≤ vm.cu.toInt) (hm : m ≤ n) (e : EndsIn prog sys vm m n t p v) (x : prog.insns[p]? = some (some .exit)) :
    ∃ vm', runFuel prog sys (n + 1) vm = .halt .ok vm' ∧ VRel vm' t ∧ vm'.cu.toInt = vm.cu.toInt - (n + 1) := by
  have hcu := e.cu
  obtain ⟨k0, k1, k2, k3⟩ := step_at (vm := v) P.size (by rw [e.pc]; exact x) (by omega)
  refine ⟨{ v with cu := v.cu - 1 }, ?_, e.rel.of_eq rfl rfl, by show (v.cu - 1).toInt = _; omega⟩
  rw [show n + 1 = m + (n - m + 1) by omega, e.steps (n - m + 1)]
  simp only [runFuel, stepInsn, k0, k1, k2, ite_false]
  rw [ite_eq_right (by rw [e.frames, hfr]; simp)]

theorem Runs.halts_calls {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {sys : SyscallHandler}
    {d : Nat} {c : Code} {s : St} {o : Out} {n : Nat} (hf : fs[0]? = some c) (E : Runs fs d c s n o) (hy : Calls sys fs c) {vm : VmState}
    (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[]) (hd : d < 63) (hc : (n + 1 : Int) ≤ vm.cu.toInt) :
    ∃ vm', runFuel prog sys (n + 1) vm = .halt .ok vm' ∧ VRel vm' o.st ∧ vm'.cu.toInt = vm.cu.toInt - (n + 1) := by
  obtain ⟨A, -⟩ := P.at_ hf
  have T := P.there hf
  rw [show start fs 0 = vm.pc by rw [hp]; simp [start]] at A T
  obtain ⟨m, v, p, hm, -, e, l⟩ := E.run_calls P sys hy (List.all_eq_true.mp P.ok c (List.mem_of_getElem? hf)) R A.left T (by omega)
    (by rw [hfr]; simpa using hd)
  refine halts_of_ends P hfr hc hm e ?_
  cases o with
  | on t =>
    have A2 := A.right
    rw [c.emit_length] at A2
    rw [show p = _ from l]; exact A2.head
  | ret t => exact l

/-- **The whole program.** From its entry with no frames, under a handler that makes the system calls as `Sys` says,
the run ends at an `exit` of the entry function, in the state `Runs` says, after `n + 1` units and as many steps or fewer.
Whether the program succeeded is what that state has in `r0`. -/
theorem Runs.halts {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {sys : SyscallHandler} (H : Handles sys)
    {d : Nat} {c : Code} {s : St} {o : Out} {n : Nat} (hf : fs[0]? = some c) (E : Runs fs d c s n o) {vm : VmState}
    (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[]) (hd : d < 63) (hc : (n + 1 : Int) ≤ vm.cu.toInt) :
    ∃ vm', runFuel prog sys (n + 1) vm = .halt .ok vm' ∧ VRel vm' o.st ∧ vm'.cu.toInt = vm.cu.toInt - (n + 1) :=
  Runs.halts_calls P hf E (.inl H) R hp hfr hd hc

theorem Exec.halts {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {sys : SyscallHandler} (H : Handles sys)
    {d : Nat} {c : Code} {s t : St} {n : Nat} (hf : fs[0]? = some c) (E : Exec fs d c s n t) {vm : VmState}
    (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[]) (hd : d < 63) (hc : (n + 1 : Int) ≤ vm.cu.toInt) :
    ∃ vm', runFuel prog sys (n + 1) vm = .halt .ok vm' ∧ VRel vm' t ∧ vm'.cu.toInt = vm.cu.toInt - (n + 1) :=
  Runs.halts P H hf E R hp hfr hd hc

/-- **The whole program, making no system call**, under every handler. -/
theorem Exec.halts_free {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) (sys : SyscallHandler) {d : Nat}
    {c : Code} {s t : St} {n : Nat} (hf : fs[0]? = some c) (E : Exec fs d c s n t) (F : Free fs c) {vm : VmState}
    (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[]) (hd : d < 63) (hc : (n + 1 : Int) ≤ vm.cu.toInt) :
    ∃ vm', runFuel prog sys (n + 1) vm = .halt .ok vm' ∧ VRel vm' t ∧ vm'.cu.toInt = vm.cu.toInt - (n + 1) :=
  Runs.halts_calls P hf E (.inr F) R hp hfr hd hc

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
    (hok : fs.all Code.ok = true) (hs : fs.all Code.short = true) : Is out.prog fs ∧ out.image.rodata.data = ro.data := by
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
        refine ⟨⟨h1, by rw [h2]; simp, h3, ?_, ?_, ?_, hok, hs⟩, h5⟩
        · show prog.cfg.enableStackFrameGaps = false
          rw [hcfg]; simp [AgaveConfig.forElf, iv, Version.stackFrameGaps]
        · show prog.cfg.stackFrameSize = 4096
          rw [hcfg]; rfl
        · show prog.cfg.maxCallDepth = 64
          rw [hcfg]; rfl
      · cases h

end

#assert_std_axioms Runs.run Runs.halts Exec.run Exec.run_free Exec.halts Exec.halts_free get64_put64 get32_put32 get16_limb store_eqW load_eqW

end SolanaLift.Asm
