-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Run
import SolanaLift.Vault.Stm

/-!
# What a statement does, and that the machine does it

`Stm.eval` says what a statement leaves of trjitt's memory, by its own loads and stores: `ok` and the memory, or `no` where the program ends without success. A loop may go on for
longer than anybody waits, so the meaning is up to a number of rounds: `more` says that they were not enough. What the runtime's functions answer is a parameter (`Runtime`), and
`Answers` says that a syscall handler of the machine is that.

* `accepted`: when the machine ends with success on a program of statements, its entry has a meaning, and it is the memory the machine ended with. So what a handler
  does, and that it did not refuse, is read off `eval`.
* `taken`: when the entry has a meaning, the machine ends with success or runs out of units, and ends in no other way.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## Meaning -/

def Bop.val : Bop → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b | .and, a, b => a &&& b | .or, a, b => a ||| b | .xor, a, b => a ^^^ b
  | .lsh, a, b => a <<< (b &&& 63) | .rsh, a, b => a >>> (b &&& 63)

def E.val (g : GuestMem) : E → Option UInt64
  | .lit v => some v
  | .ld w a o => (a.val g).bind fun a => g.load w (a + off (.ofNat o))
  | .bin op a b => (a.val g).bind fun a => (b.val g).map (op.val a)

def vals (g : GuestMem) : List E → Option (List UInt64)
  | [] => some []
  | e :: es => (e.val g).bind fun v => (vals g es).map (v :: ·)

/-- Whether the test holds. -/
def Test.val (g : GuestMem) (t : Test) : Option Bool := (t.a.val g).bind fun a => (t.b.val g).map (evalJcc64 t.op a)

/-- What the runtime's functions answer: the result and the memory after it, or that they end the program. -/
abbrev Runtime := UInt32 → List UInt64 → GuestMem → Option (UInt64 × GuestMem)

/-- One instruction of `Stm.raw`. -/
def rawStep (i : Insn) (s : Regs × GuestMem) : Option (Regs × GuestMem) :=
  match i with
  | .alu64Imm op d i => (evalAlu64 .v3 op true (s.1 d) (sext32To64 i)).map fun v => (s.1.set d v, s.2)
  | .alu64Reg op d r => (evalAlu64 .v3 op false (s.1 d) (s.1 r)).map fun v => (s.1.set d v, s.2)
  | .lddw d v => some (s.1.set d v, s.2)
  | .ldx w d r o => (s.2.load w (s.1 r + off o)).map fun v => (s.1.set d v, s.2)
  | .stx w d r o => (s.2.store w (s.1 d + off o) (s.1 r)).map fun g => (s.1, g)
  | _ => none

def rawRun : List Insn → Regs × GuestMem → Option (Regs × GuestMem)
  | [], s => some s
  | i :: is, s => (rawStep i s).bind (rawRun is)

inductive Res where
  | ok (g : GuestMem)
  | no
  | more

def Res.of : Option GuestMem → Res
  | some g => .ok g
  | none => .no

def Res.bind : Res → (GuestMem → Res) → Res
  | .ok g, f => f g
  | .no, _ => .no
  | .more, _ => .more

/-- `again` is what a call and another round of a loop mean, `d` how deep calls are. -/
def Stm.evalWith (S : Runtime) (fs : List Stm) (again : Nat → Stm → GuestMem → Res) (d : Nat) : Stm → GuestMem → Res
  | .skip, g => .ok g
  | .st w a o v, g => .of <| (a.val g).bind fun a => (v.val g).bind fun v => g.store w (a + off (.ofNat o)) v
  | .sys name args, g => .of <| (vals g args).bind fun vs => (S name vs g).bind fun (r, g') => if r = 0 then some g' else none
  | .refuse _, _ => .no
  | .seq a b, g => (a.evalWith S fs again d g).bind (b.evalWith S fs again d)
  | .unless t s, g => match t.val g with
    | none => .no
    | some true => .ok g
    | some false => s.evalWith S fs again d g
  | .loop s t, g => (s.evalWith S fs again d g).bind fun g => match t.val g with
    | none => .no
    | some true => again d (.loop s t) g
    | some false => .ok g
  | .call f, g => if d < 63 then match fs[f]? with
      | some b => again (d + 1) b g
      | none => .no
    else .no
  | .raw is, g => .of <| (rawRun is (fun _ => 0, g)).map (·.2)

def Stm.eval (S : Runtime) (fs : List Stm) : Nat → Nat → Stm → GuestMem → Res
  | 0, _, _, _ => .more
  | n + 1, d, s, g => s.evalWith S fs (Stm.eval S fs n) d g

/-! ## The machine -/

/-- The handler answers what `S` does, or finds no units left. -/
def Answers (h : SyscallHandler) (S : Runtime) : Prop :=
  ∀ (name : UInt32) (args : List UInt64) (vm : VmState), vm.regs.size = 11 → args.length ≤ 5 →
    (∀ i v, args[i]? = some v → vm.getReg (.ofNat (1 + i)) = v) →
    match S name args vm.mem with
    | some (r, g) => (∃ v, h name vm = .halt .outOfCompute v) ∨
        ∃ v, h name vm = .cont v ∧ v.regs.size = 11 ∧ v.mem = g ∧ v.getReg 0 = r ∧ v.pc = vm.pc ∧ v.frames = vm.frames
    | none => ∃ c v, h name vm = .halt c v ∧ c ≠ .ok

/-- The code of a program's functions, each of which returns zero. -/
def codes (fs : List Stm) : List Code := fs.map fun s => .seq s.code (.ops [movi r0 0])

/-- `prog` is the program of the functions `fs`, under the configuration sBPF v3 has on chain. -/
structure Loaded (prog : VerifiedProgram) (fs : List Stm) : Prop where
  insns : prog.insns = (text (codes fs)).toArray
  slots : prog.numSlots = (text (codes fs)).length
  version : prog.version = .v3
  gaps : prog.cfg.enableStackFrameGaps = false
  depth : prog.cfg.maxCallDepth = 64
  ok : fs.all Stm.ok = true
  short : (codes fs).all (fun c => c.len < 32767) = true

section
variable {prog : VerifiedProgram} {h : SyscallHandler} {fs : List Stm}

theorem Loaded.size (P : Loaded prog fs) : prog.numSlots = prog.insns.size := by rw [P.slots, P.insns]; simp

theorem Loaded.at_ (P : Loaded prog fs) {f : Nat} {b : Code} (e : (codes fs)[f]? = some b) :
    At prog (start (codes fs) f) (b.emit (start (codes fs)) ++ [some .exit]) ∧ start (codes fs) f < prog.numSlots := by
  obtain ⟨l, r, e, n⟩ := text_at_aux (start (codes fs)) (codes fs) f b e
  have e' : text (codes fs) = l ++ (b.emit (start (codes fs)) ++ [some .exit]) ++ r := e
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [P.insns, List.getElem?_toArray, e', show start (codes fs) f = l.length from n.symm, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]
  · rw [P.slots, e', show start (codes fs) f = l.length from n.symm]; simp; omega

/-- With at most `n` steps the run from here does not end with success. -/
def Dies (prog : VerifiedProgram) (h : SyscallHandler) (n : Nat) (vm : VmState) : Prop := ∀ k, k ≤ n → ∀ v, runFuel prog h k vm ≠ .halt .ok v

/-- The run from here has no units left, or comes after at least `s` steps to a state with `Q`. -/
def Goes (prog : VerifiedProgram) (h : SyscallHandler) (s : Nat) (vm : VmState) (Q : VmState → Prop) : Prop :=
  ∀ k, (∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∨ ∃ j vm', j + s ≤ k ∧ Q vm' ∧ runFuel prog h k vm = runFuel prog h j vm'

theorem Goes.here {vm : VmState} {Q : VmState → Prop} (q : Q vm) : Goes prog h 0 vm Q := fun k => .inr ⟨k, vm, Nat.le_refl _, q, rfl⟩

theorem Goes.bind {s t : Nat} {vm : VmState} {Q R : VmState → Prop} (a : Goes prog h s vm Q) (b : ∀ w, Q w → Goes prog h t w R) :
    Goes prog h (s + t) vm R := fun k => by
  rcases a k with o | ⟨j, w, hj, q, e⟩
  · exact .inl o
  · rcases b w q j with ⟨v, o⟩ | ⟨i, x, hi, r, e'⟩
    · exact .inl ⟨v, e.trans o⟩
    · exact .inr ⟨i, x, by omega, r, e.trans e'⟩

theorem Goes.weaken {s t : Nat} {vm : VmState} {Q R : VmState → Prop} (a : Goes prog h s vm Q) (l : t ≤ s) (q : ∀ w, Q w → R w) : Goes prog h t vm R := fun k => by
  rcases a k with o | ⟨j, w, hj, r, e⟩
  · exact .inl o
  · exact .inr ⟨j, w, by omega, q w r, e⟩

theorem Goes.dies {s n : Nat} {vm : VmState} {Q : VmState → Prop} (a : Goes prog h s vm Q) (b : ∀ w, Q w → Dies prog h (n - s) w) : Dies prog h n vm := fun k hk v e => by
  rcases a k with ⟨w, o⟩ | ⟨j, w, hj, q, e'⟩
  · rw [e] at o; cases o
  · exact b w q j (by omega) v (e'.symm.trans e)

theorem Goes.step {vm : VmState} {Q : VmState → Prop} (a : (∃ v, stepInsn prog h vm = .halt .outOfCompute v) ∨ ∃ v, stepInsn prog h vm = .cont v ∧ Q v) :
    Goes prog h 1 vm Q := fun k => by
  cases k with
  | zero => exact .inl ⟨vm, rfl⟩
  | succ k =>
    rcases a with ⟨v, e⟩ | ⟨v, e, q⟩
    · exact .inl ⟨v, by simp only [runFuel, e]⟩
    · exact .inr ⟨k, v, Nat.le_refl _, q, by simp only [runFuel, e]⟩

theorem Dies.step {vm : VmState} (a : ∃ c v, stepInsn prog h vm = .halt c v ∧ c ≠ .ok) (n : Nat) : Dies prog h n vm := fun k _ w => by
  obtain ⟨c, v, e, ne⟩ := a
  cases k with
  | zero => simp [runFuel]
  | succ k => simp only [runFuel, e, ne_eq, StepOutcome.halt.injEq, not_and]; exact fun x => absurd x ne

/-- Either there is no unit left, or the machine is about to run `i`. -/
theorem ready (hn : prog.numSlots = prog.insns.size) {vm : VmState} {i : Insn} (hi : prog.insns[vm.pc]? = some (some i)) :
    (∃ v, stepInsn prog h vm = .halt .outOfCompute v) ∨ (¬ vm.cu ≤ 0 ∧ ¬ vm.pc ≥ prog.numSlots ∧ prog.insns[vm.pc]! = some i) := by
  by_cases c : vm.cu ≤ 0
  · exact .inl ⟨vm, by simp [stepInsn, c]⟩
  · have hp : vm.pc < prog.insns.size := (Array.getElem?_eq_some_iff.mp hi).1
    exact .inr ⟨c, by omega, by rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hi]; rfl⟩

/-- From `vm` to `w`: at `pc`, with the same frames. -/
structure To (vm : VmState) (pc : Nat) (w : VmState) : Prop where
  size : w.regs.size = 11
  pc : w.pc = pc
  frames : w.frames = vm.frames

theorem To.trans {a b c : VmState} {p q : Nat} (x : To a p b) (y : To b q c) : To a q c := ⟨y.size, y.pc, y.frames.trans x.frames⟩

/-! ### Registers by number -/

def rg (n : Nat) : Reg := .ofNat n

theorem rg_toNat {n : Nat} (hn : n < 11) : (rg n).toNat = n := by simp [rg]; omega

theorem get_set (vm : VmState) (sz : vm.regs.size = 11) (r q : Reg) (v : UInt64) (hr : r < 11) :
    (vm.setReg r v).getReg q = if q = r then v else vm.getReg q := by
  by_cases e : q = r
  · subst e
    rw [vmState_getReg_setReg_self _ _ _ (by rw [sz]; exact UInt8.lt_iff_toNat_lt.mp hr)]; simp
  · rw [vmState_getReg_setReg_ne _ _ _ _ e]; simp [e]

theorem set_size (vm : VmState) (sz : vm.regs.size = 11) (r : Reg) (v : UInt64) : (vm.setReg r v).regs.size = 11 := by
  simp only [VmState.setReg, array_set_bang_size, sz]

/-! ### Straight-line instructions -/

/-- The registers of the machine as a function. -/
def regsOf (vm : VmState) : Regs := fun r => vm.getReg r

theorem raw_one (P : Loaded prog fs) {i : Insn} {d : List Reg} {is : List Insn} (c : closed d (i :: is) = true) {vm : VmState} (sz : vm.regs.size = 11)
    (hi : prog.insns[vm.pc]? = some (some i)) :
    match rawStep i (regsOf vm, vm.mem) with
    | some (R, g) => Goes prog h 1 vm fun w => To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R q
    | none => ∀ n, Dies prog h n vm := by
  -- What happens to an instruction that sets a register, or ends the program.
  have sets : ∀ (r : Reg) (o : Option UInt64), r < 11 →
      (∀ v, o = some v → (¬ vm.cu ≤ 0 ∧ ¬ vm.pc ≥ prog.numSlots ∧ prog.insns[vm.pc]! = some i) →
        stepInsn prog h vm = .cont { ({ vm with cu := vm.cu - 1 } : VmState).setReg r v with pc := vm.pc + i.slots }) →
      (o = none → (¬ vm.cu ≤ 0 ∧ ¬ vm.pc ≥ prog.numSlots ∧ prog.insns[vm.pc]! = some i) → ∃ c v, stepInsn prog h vm = .halt c v ∧ c ≠ .ok) →
      match o.map fun v => ((regsOf vm).set r v, vm.mem) with
      | some (R, g) => Goes prog h 1 vm fun w => To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R q
      | none => ∀ n, Dies prog h n vm := by
    intro r o hr s1 s2
    cases o with
    | some v =>
      refine Goes.step ((ready P.size hi).imp_right fun k => ⟨_, s1 v rfl k, ⟨set_size _ sz _ _, rfl, rfl⟩, rfl, fun q _ => ?_⟩)
      exact get_set ({ vm with cu := vm.cu - 1 }) sz r q v hr
    | none =>
      refine fun n => Dies.step ?_ n
      rcases ready (h := h) P.size hi with ⟨v, e⟩ | k
      · exact ⟨_, v, e, by decide⟩
      · exact s2 rfl k
  cases i with
  | alu64Imm op r im =>
    simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r _ c.1.1.1.1 (fun v e k => ?_) (fun e k => ?_)
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, e]
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, e]
      exact ⟨_, _, rfl, by decide⟩
  | alu64Reg op r s =>
    simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r _ c.1.1.1.1.1 (fun v e k => ?_) (fun e k => ?_)
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = regsOf vm s from rfl, e]
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = regsOf vm s from rfl, e]
      exact ⟨_, _, rfl, by decide⟩
  | lddw r v =>
    simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r (some v) c.1 (fun v' e k => ?_) (fun e => by cases e)
    cases e
    simp only [stepInsn, k, ite_false]
  | ldx w r s o =>
    simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r _ c.1.1 (fun v e k => ?_) (fun e k => ?_)
    · simp only [off, regsOf] at e
      simp only [stepInsn, k, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } s = vm.getReg s from rfl, e]
    · simp only [off, regsOf] at e
      simp only [stepInsn, k, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } s = vm.getReg s from rfl, e]
      exact ⟨_, _, rfl, by decide⟩
  | stx w r s o =>
    cases e : vm.mem.store w (vm.getReg r + off o) (vm.getReg s) with
    | some g =>
      have : rawStep (.stx w r s o) (regsOf vm, vm.mem) = some (regsOf vm, g) := by simp only [rawStep, regsOf, e, Option.map_some]
      rw [this]
      simp only [off] at e
      refine Goes.step ((ready P.size hi).imp_right fun k => ⟨{ vm with cu := vm.cu - 1, mem := g, pc := vm.pc + 1 }, ?_, ⟨sz, rfl, rfl⟩, rfl, fun q _ => rfl⟩)
      simp only [stepInsn, k, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = vm.getReg s from rfl, e]
      rfl
    | none =>
      have : rawStep (.stx w r s o) (regsOf vm, vm.mem) = none := by simp only [rawStep, regsOf, e, Option.map_none]
      rw [this]
      simp only [off] at e
      refine fun n => Dies.step ?_ n
      rcases ready (h := h) P.size hi with ⟨v, e⟩ | k
      · exact ⟨_, v, e, by decide⟩
      · simp only [stepInsn, k, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
        rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = vm.getReg s from rfl, e]
        exact ⟨_, _, rfl, by decide⟩
  | _ => simp [closed] at c

/-- Instructions one after another, from the registers as they are. -/
theorem raw_goes (P : Loaded prog fs) : ∀ (is : List Insn) (d : List Reg), closed d is = true → ∀ {vm : VmState}, vm.regs.size = 11 →
    At prog vm.pc (flat is) → ∀ R : Regs, (∀ q, q < 11 → vm.getReg q = R q) →
    match rawRun is (R, vm.mem) with
    | some (R', g) => Goes prog h 0 vm fun w => To vm (vm.pc + (flat is).length) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R' q
    | none => ∀ n, Dies prog h n vm
  | [], d, _, vm, sz, _, R, hR => .here ⟨⟨sz, rfl, rfl⟩, rfl, hR⟩
  | i :: is, d, c, vm, sz, A, R, hR => by
    have A' : At prog vm.pc (slots i ++ flat is) := A
    have hi : prog.insns[vm.pc]? = some (some i) := by cases i <;> exact A'.head
    have one := raw_one (h := h) P c sz hi
    have ll : (slots i).length = i.slots := by cases i <;> rfl
    have cs : ∃ d', closed d' is = true := by
      cases i <;> simp only [closed, Bool.and_eq_true, Bool.false_eq_true] at c <;> exact ⟨_, c.2⟩
    obtain ⟨d', c'⟩ := cs
    -- The registers of the machine are `R` where it has any.
    have same : (match rawStep i (R, vm.mem) with
        | some (R', g) => Goes prog h 1 vm fun w => To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R' q
        | none => ∀ n, Dies prog h n vm) := by
      have set : ∀ (r : Reg) (v : UInt64) (q : Reg), q < 11 → (regsOf vm).set r v q = R.set r v q := fun r v q hq => by
        simp only [Regs.set_apply, regsOf, hR q hq]
      cases i with
      | alu64Imm op r im =>
        simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c.1.1.1.1] at one ⊢
        cases e : evalAlu64 .v3 op true (R r) (sext32To64 im) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | alu64Reg op r s =>
        simp only [closed, known, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c.1.1.1.1.1, hR s c.1.1.1.1.2.1] at one ⊢
        cases e : evalAlu64 .v3 op false (R r) (R s) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | lddw r v => exact Goes.weaken one (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | ldx w r s o =>
        simp only [closed, known, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR s c.1.2.1] at one ⊢
        cases e : vm.mem.load w (R s + off o) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | stx w r s o =>
        simp only [closed, known, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c.1.1.1, hR s c.1.2.1] at one ⊢
        cases e : vm.mem.store w (R r + off o) (R s) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (hR q hq)⟩
      | _ => simp [closed] at c
    simp only [rawRun]
    cases e : rawStep i (R, vm.mem) with
    | none => rw [e] at same; exact same
    | some x =>
      obtain ⟨R1, g⟩ := x
      rw [e] at same
      simp only [Option.bind_some]
      have next : ∀ w, (To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R1 q) → _ := fun w ⟨t, m, k⟩ =>
        raw_goes P is d' c' t.size (by rw [t.pc, ← ll]; exact A'.right) R1 k
      cases e' : rawRun is (R1, g) with
      | none => exact fun n => same.dies fun w q => by have := next w q; rw [q.2.1, e'] at this; exact this _
      | some y =>
        obtain ⟨R2, g'⟩ := y
        refine (same.bind (t := 0) fun w q => ?_).weaken (Nat.zero_le _) fun _ x => x
        have k := next w q
        rw [q.2.1, e'] at k
        refine k.weaken (Nat.le_refl _) fun u ⟨t, m, r⟩ => ⟨?_, m, r⟩
        have := q.1.trans t
        rwa [q.1.pc, Nat.add_assoc, ← ll, ← List.length_append] at this

/-! ### What the instructions of an expression are -/

theorem raw_append (a b : List Insn) (s : Regs × GuestMem) : rawRun (a ++ b) s = (rawRun a s).bind (rawRun b) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append, rawRun]; cases rawStep i s <;> simp [ih]

theorem rg_ne {a b : Nat} (ha : a < 11) (hb : b < 11) (n : a ≠ b) : rg a ≠ rg b := fun e => n (by
  have := congrArg UInt8.toNat e
  rwa [rg_toNat ha, rg_toNat hb] at this)

theorem Bop.eval (op : Bop) (a b : UInt64) : evalAlu64 .v3 op.alu false a b = some (op.val a b) := by cases op <;> rfl

theorem short_eq {v : UInt64} (h : isShort v = true) : sext32To64 (half v) = v := eq_of_beq h

theorem litCode_raw (r : Reg) (v : UInt64) (s : Regs × GuestMem) : rawStep (litCode r v) s = some (s.1.set r v, s.2) := by
  unfold litCode
  split
  · rename_i h
    show some (s.1.set r (sext32To64 (half v)), s.2) = _
    rw [short_eq h]
  · rfl

theorem E.imm?_val {e : E} {i : Int32} (h : e.imm? = some i) (g : GuestMem) : e.val g = some (sext32To64 i) := by
  cases e with
  | lit v =>
    simp only [E.imm?] at h
    split at h
    · rename_i s; cases h; rw [short_eq s]; rfl
    · cases h
  | _ => cases h

/-- An operation with an immediate is the operation, on what the immediate says. -/
theorem Bop.imm?_val {op : Bop} {b : E} {o : AluOp} {i : Int32} (h : op.imm? b = some (o, i)) (g : GuestMem) :
    ∃ y, b.val g = some y ∧ ∀ x, evalAlu64 .v3 o true x (sext32To64 i) = some (op.val x y) := by
  cases op with
  | sub =>
    cases b with
    | lit v =>
      simp only [Bop.imm?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨j, hj, rfl, rfl⟩ := h
      have e := Option.some.inj (E.imm?_val hj g)
      refine ⟨v, rfl, fun x => ?_⟩
      show some (x + sext32To64 j) = some (x - v)
      rw [← e]; congr 1; grind
    | _ => cases h
  | _ =>
    simp only [Bop.imm?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨j, hj, rfl, rfl⟩ := h
    exact ⟨_, E.imm?_val hj g, fun x => rfl⟩

theorem Bop.imm?_op {op : Bop} {b : E} {o : AluOp} {i : Int32} (h : op.imm? b = some (o, i)) : (o != .div && o != .mod) = true := by
  cases op with
  | sub =>
    cases b with
    | lit v => simp only [Bop.imm?, Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, rfl, _⟩ := h; rfl
    | _ => cases h
  | _ => simp only [Bop.imm?, Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, rfl, _⟩ := h; rfl

/-- The value of an expression comes to its register, and the registers below it stay. -/
theorem E.raw (g : GuestMem) : ∀ (e : E) (k : Nat) (R : Regs), k + e.need < 10 →
    match e.val g with
    | some v => ∃ R', rawRun (e.code k) (R, g) = some (R', g) ∧ R' (rg k) = v ∧ ∀ q, q < k → R' (rg q) = R (rg q)
    | none => rawRun (e.code k) (R, g) = none
  | .lit v, k, R, hk => ⟨_, by simp only [E.code, rawRun, litCode_raw, Option.bind_some]; rfl, Regs.set_self _ _ _, fun q hq => Regs.set_ne _ _ (rg_ne (by omega) (by omega) (by omega))⟩
  | .ld w a o, k, R, hk => by
    have ih := E.raw g a k R hk
    simp only [E.val, E.code, raw_append]
    cases ea : a.val g with
    | none => rw [ea] at ih; simp only [Option.bind_none]; rw [ih]; rfl
    | some x =>
      rw [ea] at ih
      obtain ⟨R', e1, e2, e3⟩ := ih
      simp only [Option.bind_some, e1, rawRun, rawStep]
      rw [show R' (UInt8.ofNat k) = x from e2]
      cases el : g.load w (x + off (.ofNat o)) with
      | none => simp
      | some v =>
        refine ⟨_, by simp; rfl, Regs.set_self _ _ _, fun q hq => ?_⟩
        exact (Regs.set_ne _ _ (rg_ne (by omega) (by omega) (by omega))).trans (e3 q hq)
  | .bin op a b, k, R, hk => by
    have hk' : k + a.need < 10 ∧ k + 1 + b.need < 10 := by simp only [E.need] at hk; omega
    have ih := E.raw g a k R hk'.1
    simp only [E.val, E.code, raw_append]
    cases ea : a.val g with
    | none => rw [ea] at ih; simp only [Option.bind_none]; rw [ih]; rfl
    | some x =>
      rw [ea] at ih
      obtain ⟨R', e1, e2, e3⟩ := ih
      have ih2 := E.raw g b (k + 1) R' hk'.2
      simp only [Option.bind_some, e1]
      cases hi : op.imm? b with
      | some oi =>
        obtain ⟨o, i⟩ := oi
        obtain ⟨y, hy, ho⟩ := Bop.imm?_val hi g
        simp only [hy, Option.map_some, rawRun, rawStep]
        rw [show R' (UInt8.ofNat k) = x from e2, ho]
        exact ⟨_, by simp; rfl, Regs.set_self _ _ _, fun q hq => (Regs.set_ne _ _ (rg_ne (by omega) (by omega) (by omega))).trans (e3 q hq)⟩
      | none =>
      simp only [raw_append]
      cases eb : b.val g with
      | none => rw [eb] at ih2; simp only [Option.map_none]; rw [ih2]; rfl
      | some y =>
        rw [eb] at ih2
        obtain ⟨R2, f1, f2, f3⟩ := ih2
        simp only [Option.map_some, f1, Option.bind_some, rawRun, rawStep]
        rw [show R2 (UInt8.ofNat k) = x from (f3 k (by omega)).trans e2, show R2 (UInt8.ofNat (k + 1)) = y from f2, Bop.eval]
        refine ⟨_, by simp; rfl, Regs.set_self _ _ _, fun q hq => ?_⟩
        exact (Regs.set_ne _ _ (rg_ne (by omega) (by omega) (by omega))).trans ((f3 q (by omega)).trans (e3 q hq))

theorem known_mono {d d' : List Reg} (s : ∀ r ∈ d, r ∈ d') {r : Reg} (k : known d r = true) : known d' r = true := by
  simp only [known, Bool.and_eq_true, List.contains_iff_mem] at k ⊢
  exact ⟨k.1, s _ k.2⟩

theorem closed_mono : ∀ (is : List Insn) {d d' : List Reg}, (∀ r ∈ d, r ∈ d') → closed d is = true → closed d' is = true
  | [], _, _, _, _ => rfl
  | i :: is, d, d', s, c => by
    have s' : ∀ r, ∀ q ∈ r :: d, q ∈ r :: d' := fun r q m => by
      rcases List.mem_cons.1 m with e | m
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (s q m)
    have K : ∀ {r}, known d r = true → known d' r = true := known_mono s
    cases i <;> simp only [closed, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true] at c ⊢
    · exact ⟨⟨c.1.1, c.1.2.imp_right K⟩, closed_mono is (s' _) c.2⟩
    · exact ⟨⟨⟨⟨⟨c.1.1.1.1.1, K c.1.1.1.1.2⟩, c.1.1.1.2⟩, c.1.1.2⟩, c.1.2.imp_right K⟩, closed_mono is (s' _) c.2⟩
    all_goals first
      | exact ⟨c.1, closed_mono is (s' _) c.2⟩
      | exact ⟨⟨c.1.1, K c.1.2⟩, closed_mono is (s' _) c.2⟩
      | exact ⟨⟨K c.1.1, K c.1.2⟩, closed_mono is s c.2⟩

theorem known_head {k : Nat} (hk : k < 11) (d : List Reg) : known (rg k :: d) (rg k) = true := by
  have : rg k < 11 := by rw [UInt8.lt_iff_toNat_lt, rg_toNat hk]; exact hk
  simp [known, this]

theorem E.closed (e : E) : ∀ (k : Nat) (d : List Reg) (is : List Insn), k + e.need < 10 → Vault.closed (rg k :: d) is = true → Vault.closed d (e.code k ++ is) = true := by
  have lt : ∀ {k : Nat}, k < 11 → decide (rg k < 11) = true := fun hk => by
    rw [decide_eq_true_eq, UInt8.lt_iff_toNat_lt, rg_toNat hk]; exact hk
  induction e with
  | lit v =>
    intro k d is hk c
    show Vault.closed d (litCode (rg k) v :: is) = true
    unfold litCode
    split
    · show (decide (rg k < 11) && true && true && true && Vault.closed (rg k :: d) is) = true
      rw [lt (by omega), c]; rfl
    · show (decide (rg k < 11) && Vault.closed (rg k :: d) is) = true
      rw [lt (by omega), c]; rfl
  | ld w a o ih =>
    intro k d is hk c
    simp only [E.code, List.append_assoc]
    refine ih k d _ hk ?_
    show (decide (rg k < 11) && known (rg k :: d) (rg k) && Vault.closed (rg k :: rg k :: d) is) = true
    rw [lt (by omega), known_head (by omega), closed_mono is (fun r m => ?_) c]; · rfl
    rcases List.mem_cons.1 m with e | m
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  | bin op a b iha ihb =>
    intro k d is hk c
    simp only [E.need] at hk
    simp only [E.code, List.append_assoc]
    cases hi : op.imm? b with
    | some oi =>
      obtain ⟨o, i⟩ := oi
      refine iha k d _ (by omega) ?_
      have cc : Vault.closed (rg k :: rg k :: d) is = true := closed_mono is (fun r m => by
        rcases List.mem_cons.1 m with e | m
        · exact e ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) c
      have ho := Bop.imm?_op hi
      rw [Bool.and_eq_true] at ho
      show (decide (rg k < 11) && o != .div && o != .mod && (o == .mov || known (rg k :: d) (rg k)) && Vault.closed (rg k :: rg k :: d) is) = true
      rw [lt (by omega), ho.1, ho.2, known_head (by omega), cc, Bool.or_true]; rfl
    | none =>
    simp only [List.append_assoc]
    refine iha k d _ (by omega) (ihb (k + 1) _ _ (by omega) ?_)
    have h1 : known (rg (k + 1) :: rg k :: d) (rg k) = true := known_mono (fun r m => List.mem_cons_of_mem _ m) (known_head (by omega) d)
    have cc : Vault.closed (rg k :: rg (k + 1) :: rg k :: d) is = true := closed_mono is (fun r m => by
      rcases List.mem_cons.1 m with e | m
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) c
    show (decide (rg k < 11) && known (rg (k + 1) :: rg k :: d) (rg (k + 1)) && op.alu != .div && op.alu != .mod && (op.alu == .mov || known (rg (k + 1) :: rg k :: d) (rg k)) &&
      Vault.closed (rg k :: rg (k + 1) :: rg k :: d) is) = true
    rw [lt (by omega), known_head (by omega), h1, cc]
    cases op <;> rfl

/-! ### Straight-line statements -/

/-- Two files of registers that agree on `d`, and the memory: closed instructions leave one memory. -/
theorem closed_agree : ∀ (is : List Insn) (d : List Reg), closed d is = true → ∀ (R R' : Regs) (g : GuestMem), (∀ r, known d r = true → R r = R' r) →
    (rawRun is (R, g)).map (·.2) = (rawRun is (R', g)).map (·.2)
  | [], _, _, _, _, _, _ => rfl
  | i :: is, d, c, R, R', g, a => by
    have grow : ∀ (r : Reg) (v : UInt64) (q : Reg), known (r :: d) q = true → R.set r v q = R'.set r v q := fun r v q k => by
      simp only [Regs.set_apply]
      split
      · rfl
      · rename_i ne
        refine a q ?_
        simp only [known, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons] at k ⊢
        exact ⟨k.1, k.2.resolve_left ne⟩
    have movs : ∀ (op : AluOp) (im : Bool) (x y b : UInt64), (op == .mov) = true → evalAlu64 .v3 op im x b = evalAlu64 .v3 op im y b := fun op im x y b e => by
      have : op = .mov := by cases op <;> first | rfl | exact absurd e (by decide)
      subst this; rfl
    -- An instruction that sets `r` to the same in both.
    have sets : ∀ (r : Reg) (o o' : Option UInt64), o = o' → closed (r :: d) is = true →
        Option.map (·.2) ((o.map fun v => (R.set r v, g)).bind (rawRun is)) = Option.map (·.2) ((o'.map fun v => (R'.set r v, g)).bind (rawRun is)) := by
      intro r o o' e c
      subst e
      cases o with
      | none => rfl
      | some v => exact closed_agree is _ c _ _ g (grow r v)
    cases i with
    | alu64Imm op r im =>
      simp only [closed, Bool.and_eq_true, Bool.or_eq_true] at c
      refine sets r _ _ ?_ c.2
      rcases c.1.2 with e | e
      · exact movs op _ _ _ _ e
      · dsimp only; rw [a r e]
    | alu64Reg op r s =>
      simp only [closed, Bool.and_eq_true, Bool.or_eq_true] at c
      refine sets r _ _ ?_ c.2
      dsimp only
      rw [a s c.1.1.1.1.2]
      rcases c.1.2 with e | e
      · exact movs op _ _ _ _ e
      · rw [a r e]
    | lddw r v =>
      simp only [closed, Bool.and_eq_true] at c
      exact sets r (some v) (some v) rfl c.2
    | ldx w r s o =>
      simp only [closed, Bool.and_eq_true] at c
      refine sets r _ _ ?_ c.2
      dsimp only; rw [a s c.1.2]
    | stx w r s o =>
      simp only [closed, Bool.and_eq_true] at c
      simp only [rawRun, rawStep]
      rw [a r c.1.1, a s c.1.2]
      cases g.store w (R' r + off o) (R' s) with
      | none => rfl
      | some g' => exact closed_agree is d c.2 R R' g' a
    | _ => simp [closed] at c

theorem vals_length {g : GuestMem} : ∀ {es : List E} {vs : List UInt64}, vals g es = some vs → vs.length = es.length
  | [], _, h => by cases h; rfl
  | e :: es, vs, h => by
    simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, ws, h, rfl⟩ := h
    simp [vals_length h]

/-- The arguments come to their registers. -/
theorem args_raw (g : GuestMem) : ∀ (es : List E) (k : Nat) (R : Regs), (es.zipIdx k).all (fun (e, k) => e.ok k) = true →
    match vals g es with
    | some vs => ∃ R', rawRun (argsCode k es) (R, g) = some (R', g) ∧ (∀ i v, vs[i]? = some v → R' (rg (k + i)) = v) ∧ ∀ q, q < k → R' (rg q) = R (rg q)
    | none => rawRun (argsCode k es) (R, g) = none
  | [], k, R, _ => ⟨R, rfl, fun i v h => by simp at h, fun _ _ => rfl⟩
  | e :: es, k, R, ok => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, E.ok, decide_eq_true_eq] at ok
    have h1 := E.raw g e k R ok.1.1
    simp only [vals, argsCode, raw_append]
    cases ev : e.val g with
    | none => rw [ev] at h1; simp only [Option.bind_none]; rw [h1]; rfl
    | some v =>
      rw [ev] at h1
      obtain ⟨R1, a1, a2, a3⟩ := h1
      have h2 := args_raw g es (k + 1) R1 ok.2
      simp only [a1, Option.bind_some]
      cases es' : vals g es with
      | none => rw [es'] at h2; simpa using h2
      | some vs =>
        rw [es'] at h2
        obtain ⟨R2, b1, b2, b3⟩ := h2
        refine ⟨R2, b1, fun i w hi => ?_, fun q hq => (b3 q (by omega)).trans (a3 q hq)⟩
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact (b3 k (by omega)).trans a2
        | succ i => rw [show k + (i + 1) = k + 1 + i by omega]; exact b2 i w (by simpa using hi)

theorem args_closed : ∀ (es : List E) (k : Nat) (d : List Reg), (es.zipIdx k).all (fun (e, k) => e.ok k) = true → closed d (argsCode k es) = true
  | [], _, _, _ => rfl
  | e :: es, k, d, ok => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, E.ok, decide_eq_true_eq] at ok
    exact e.closed k d _ ok.1.1 (args_closed es (k + 1) _ ok.2)

/-- What the run from `vm` does, by the meaning `r` of what is there: `n` is how far the meaning goes. -/
def Does (prog : VerifiedProgram) (h : SyscallHandler) (n : Nat) (vm : VmState) (pc : Nat) : Res → Prop
  | .ok g => Goes prog h 0 vm fun w => To vm pc w ∧ w.mem = g
  | .no => ∀ n, Dies prog h n vm
  | .more => Dies prog h n vm

/-- Closed instructions leave the memory that `rawRun` says, whatever the registers are. -/
theorem raw_does (P : Loaded prog fs) {is : List Insn} (c : closed [] is = true) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (flat is)) (n : Nat) (R : Regs) :
    Does prog h n vm (vm.pc + (flat is).length) (.of ((rawRun is (R, vm.mem)).map (·.2))) := by
  have k := raw_goes (h := h) P is [] c sz A (regsOf vm) (fun _ _ => rfl)
  rw [closed_agree is [] c R (regsOf vm) vm.mem (fun r e => by simp [known] at e)]
  cases e : rawRun is (regsOf vm, vm.mem) with
  | none => rw [e] at k; exact k
  | some x => obtain ⟨R', g⟩ := x; rw [e] at k; exact k.weaken (Nat.le_refl _) fun w ⟨a, b, _⟩ => ⟨a, b⟩

theorem jump_goes (P : Loaded prog fs) (c : Cond) (o : Int16) {vm : VmState} (sz : vm.regs.size = 11) (hi : prog.insns[vm.pc]? = some (some (c.jump o))) :
    Goes prog h 1 vm fun w => To vm (if evalJcc64 c.op (vm.getReg c.dst) (match c.src with | .reg r => vm.getReg r | .imm i => sext32To64 i)
      then jumpTargetPc vm.pc o else vm.pc + 1) w ∧ w.mem = vm.mem := by
  refine Goes.step ((ready P.size hi).imp_right fun k => ?_)
  obtain ⟨op, d, src⟩ := c
  cases src <;>
  · simp only [Cond.jump] at k
    simp only [stepInsn, k, ite_false]
    exact ⟨_, rfl, ⟨sz, rfl, rfl⟩, rfl⟩

theorem refuse_dies (P : Loaded prog fs) (r : Nat) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (flat [const r1 (refuseAt + .ofNat r), ld64 r1 r1 0, movi r2 0, .alu64Reg .div r1 r2]))
    (n : Nat) : Dies prog h n vm := by
  -- The last of the four is no step of `rawRun`'s kind for `closed`; the first three are, and then the machine divides by zero.
  have A' : At prog vm.pc (flat [const r1 (refuseAt + .ofNat r), ld64 r1 r1 0, movi r2 0] ++ slots (.alu64Reg .div r1 r2)) := A
  have k := raw_goes (h := h) P [const r1 (refuseAt + .ofNat r), ld64 r1 r1 0, movi r2 0] [] rfl sz A'.left (regsOf vm) (fun _ _ => rfl)
  revert k
  generalize e : rawRun [const r1 (refuseAt + .ofNat r), ld64 r1 r1 0, movi r2 0] (regsOf vm, vm.mem) = x
  cases x with
  | none => exact fun k => k n
  | some x =>
    obtain ⟨R, g⟩ := x
    intro k
    refine k.dies fun w ⟨t, _, q⟩ => Dies.step ?_ _
    have hi : prog.insns[w.pc]? = some (some (.alu64Reg .div r1 r2)) := by rw [t.pc]; exact A'.right.head
    have z : w.getReg 2 = 0 := by
      rw [q 2 (by decide)]
      simp only [rawRun, const, movi, ld64, rawStep, evalAlu64, Option.map_some, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨_, ⟨_, _, rfl⟩, _, e, e'⟩ := e
      exact Regs.set_self _ _ _
    rcases ready (h := h) P.size hi with ⟨v, e⟩ | k
    · exact ⟨_, v, e, by decide⟩
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { w with cu := w.cu - 1 } r2 = 0 from z]
      exact ⟨_, _, rfl, by decide⟩

/-- A comparison: the machine is past both words, with them in its first two registers. -/
theorem test_goes (P : Loaded prog fs) {t : Test} (ok : t.a.ok 1 = true ∧ t.b.ok 2 = true) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (flat t.code)) :
    match t.val vm.mem with
    | some b => Goes prog h 0 vm fun w => To vm (vm.pc + (flat t.code).length) w ∧ w.mem = vm.mem ∧
        evalJcc64 t.cond.op (w.getReg t.cond.dst) (match t.cond.src with | .reg r => w.getReg r | .imm i => sext32To64 i) = b
    | none => ∀ n, Dies prog h n vm := by
  simp only [E.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  have c : closed [] t.code = true := by
    refine t.a.closed 1 [] _ ok.1.1 ?_
    split
    · rfl
    · have := t.b.closed 2 [rg 1] [] ok.2.1 rfl; rwa [List.append_nil] at this
  have k := raw_goes (h := h) P t.code [] c sz A (regsOf vm) (fun _ _ => rfl)
  have e1 := t.a.raw vm.mem 1 (regsOf vm) ok.1.1
  simp only [Test.val]
  simp only [Test.code, raw_append] at k
  cases ea : t.a.val vm.mem with
  | none => rw [ea] at e1; rw [e1] at k; exact k
  | some x =>
    rw [ea] at e1
    obtain ⟨R1, a1, a2, a3⟩ := e1
    have e2 := t.b.raw vm.mem 2 R1 ok.2.1
    rw [a1] at k
    simp only [Option.bind_some] at k ⊢
    cases hi : t.b.imm? with
    | some i =>
      rw [E.imm?_val hi vm.mem]
      rw [hi] at k
      refine k.weaken (Nat.le_refl _) fun w ⟨a, m, q⟩ => ⟨by simpa only [Test.code, hi] using a, m, ?_⟩
      simp only [Test.cond, hi]
      rw [q r1 (by decide), show R1 r1 = x from a2]
    | none =>
    rw [hi] at k
    simp only at k
    cases eb : t.b.val vm.mem with
    | none => rw [eb] at e2; rw [e2] at k; exact k
    | some y =>
      rw [eb] at e2
      obtain ⟨R2, b1, b2, b3⟩ := e2
      rw [b1] at k
      refine k.weaken (Nat.le_refl _) fun w ⟨a, m, q⟩ => ⟨by simpa only [Test.code, hi] using a, m, ?_⟩
      simp only [Test.cond, hi]
      rw [q r1 (by decide), q r2 (by decide), show R2 r1 = x from (b3 1 (by omega)).trans a2, show R2 r2 = y from b2]

/-! ### Statements -/

theorem Goes.does {s n p q : Nat} {vm : VmState} {Q : VmState → Prop} {r : Res} (a : Goes prog h s vm Q)
    (b : ∀ w, Q w → To vm p w ∧ Does prog h n w q r) : Does prog h (n + s) vm q r := by
  cases r with
  | ok g => exact (a.bind (t := 0) fun w k => (b w k).2.weaken (Nat.le_refl _) fun u ⟨t, m⟩ => ⟨(b w k).1.trans t, m⟩).weaken (Nat.zero_le _) fun _ x => x
  | no => exact fun n => a.dies fun w k => (b w k).2 _
  | more => exact a.dies fun w k => by have := (b w k).2; rwa [Nat.add_sub_cancel]

theorem Does.bind {n p q : Nat} {vm : VmState} {r : Res} {f : GuestMem → Res} (a : Does prog h n vm p r)
    (b : ∀ w g, r = .ok g → To vm p w → w.mem = g → Does prog h n w q (f g)) : Does prog h n vm q (r.bind f) := by
  cases r with
  | ok g => exact Goes.does (s := 0) a fun w ⟨t, m⟩ => ⟨t, b w g rfl t m⟩
  | no => exact a
  | more => exact a

theorem flat_append (a b : List Insn) : flat (a ++ b) = flat a ++ flat b := by simp [flat]

theorem At.mid {a b c : List (Option Insn)} {pc : Nat} (x : At prog pc (a ++ (b ++ c))) : At prog (pc + a.length) b := x.right.left

set_option maxHeartbeats 1000000 in
/-- **Every statement does what it means**, from any registers, in any place of the program. -/
theorem Stm.does {S : Runtime} (P : Loaded prog fs) (hS : Answers h S) : ∀ (n d : Nat) (s : Stm), s.ok = true → s.code.len < 32767 →
    ∀ {vm : VmState}, vm.regs.size = 11 → vm.frames.size = d → At prog vm.pc (s.code.emit (start (codes fs))) →
    Does prog h n vm (vm.pc + s.code.len) (s.eval S fs n d vm.mem)
  | 0, d, s, _, _, vm, _, _, _ => fun k hk v => by rw [Nat.le_zero.1 hk]; simp [runFuel]
  | n + 1, d, s, ok, short, vm, sz, fr, A => by
    have again := Stm.does P hS n
    show Does prog h (n + 1) vm _ (s.evalWith S fs (Stm.eval S fs n) d vm.mem)
    induction s generalizing vm with
    | skip => exact Goes.here ⟨⟨sz, rfl, rfl⟩, rfl⟩
    | st w a o v =>
      simp only [Stm.ok, E.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      have c : closed [] (a.code 1 ++ v.code 2 ++ [.stx w r1 r2 (.ofNat o)]) = true := by
        rw [List.append_assoc]
        exact a.closed 1 [] _ ok.1.1.1 (v.closed 2 _ _ ok.1.2.1 rfl)
      have k := raw_does (h := h) P c sz A (n + 1) (fun _ => 0)
      rw [show (rawRun (a.code 1 ++ v.code 2 ++ [.stx w r1 r2 (.ofNat o)]) (fun _ => 0, vm.mem)).map (·.2) =
        (a.val vm.mem).bind fun x => (v.val vm.mem).bind fun y => vm.mem.store w (x + off (.ofNat o)) y from ?_] at k
      · exact k
      · rw [raw_append, raw_append]
        have e1 := a.raw vm.mem 1 (fun _ => 0) ok.1.1.1
        cases ea : a.val vm.mem with
        | none => rw [ea] at e1; rw [e1]; rfl
        | some x =>
          rw [ea] at e1
          obtain ⟨R1, a1, a2, a3⟩ := e1
          have e2 := v.raw vm.mem 2 R1 ok.1.2.1
          rw [a1]
          simp only [Option.bind_some]
          cases eb : v.val vm.mem with
          | none => rw [eb] at e2; rw [e2]; rfl
          | some y =>
            rw [eb] at e2
            obtain ⟨R2, b1, b2, b3⟩ := e2
            rw [b1]
            simp only [Option.bind_some, rawRun, rawStep]
            rw [show R2 r1 = x from (b3 1 (by omega)).trans a2, show R2 r2 = y from b2]
            cases vm.mem.store w (x + off (.ofNat o)) y <;> rfl
    | raw is => exact raw_does (h := h) P ok sz A (n + 1) (fun _ => 0)
    | refuse r => exact fun m => refuse_dies P r sz A m
    | seq a b iha ihb =>
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.code, Code.len] at short
      have ka := iha ok.1 (by omega) _ sz fr A.left
      refine ka.bind fun w g _ t m => ?_
      have kb := ihb ok.2 (by omega) _ t.size (t.frames ▸ fr) (by rw [t.pc, ← Code.emit_length (start (codes fs))]; exact A.right)
      rw [m, t.pc, Nat.add_assoc] at kb
      exact kb
    | «unless» t s ih =>
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.code, Code.len] at short
      have A' : At prog vm.pc (flat t.code ++ (some (t.cond.jump (Int16.ofNat s.code.len)) :: s.code.emit (start (codes fs)))) := A
      have k := test_goes (h := h) P ok.1 sz A'.left
      simp only [Stm.evalWith]
      cases e : t.val vm.mem with
      | none => rw [e] at k; exact k
      | some b =>
        rw [e] at k
        refine Goes.does (s := 0) k (p := vm.pc + (flat t.code).length) fun w ⟨tw, m, eb⟩ => ⟨tw, ?_⟩
        have hj : prog.insns[w.pc]? = some (some (t.cond.jump (Int16.ofNat s.code.len))) := by rw [tw.pc]; exact A'.right.head
        have j := jump_goes (h := h) P t.cond _ tw.size hj
        rw [show evalJcc64 t.cond.op (w.getReg t.cond.dst) (match t.cond.src with | .reg r => w.getReg r | .imm i => sext32To64 i) = b from eb] at j
        have pe : vm.pc + (Stm.unless t s).code.len = w.pc + 1 + s.code.len := by simp only [Stm.code, Code.len, tw.pc]; omega
        rw [pe]
        cases b with
        | true =>
          rw [ite_eq_left rfl, jump_fwd _ _ (by omega)] at j
          exact j.weaken (Nat.zero_le _) fun u ⟨a, b⟩ => ⟨a, b.trans m⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at j
          refine Goes.does (s := 0) (j.weaken (Nat.zero_le _) fun _ x => x) (p := w.pc + 1) fun u ⟨a, b⟩ => ⟨a, ?_⟩
          have := ih ok.2 (by omega) _ a.size ((a.frames.trans tw.frames) ▸ fr) (by rw [a.pc, tw.pc]; exact A'.right.tail)
          rw [b, m, a.pc] at this
          exact this
    | loop s t ih =>
      have ok0 := ok
      have short0 := short
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.code, Code.len] at short
      have A' : At prog vm.pc ((s.code.emit (start (codes fs)) ++ flat t.code) ++ [some (t.cond.jump (Int16.ofInt (-((s.code.len + (flat t.code).length) + 1 : Nat))))]) := A
      have ks := ih ok.2 (by omega) _ sz fr A'.left.left
      refine ks.bind fun w g _ tw m => ?_
      have k := test_goes (h := h) P ok.1 tw.size (by rw [tw.pc, ← Code.emit_length (start (codes fs))]; exact A'.left.right)
      rw [m] at k
      cases e : t.val g with
      | none => rw [e] at k; simp only; exact k
      | some b =>
        rw [e] at k
        refine Goes.does (s := 0) k (p := w.pc + (flat t.code).length) fun u ⟨tu, mu, eb⟩ => ⟨tu, ?_⟩
        have up : u.pc = vm.pc + (s.code.len + (flat t.code).length) := by rw [tu.pc, tw.pc]; omega
        have hj : prog.insns[u.pc]? = some (some (t.cond.jump (Int16.ofInt (-((s.code.len + (flat t.code).length) + 1 : Nat))))) := by
          have := A'.right
          rw [List.length_append, Code.emit_length, ← up] at this
          exact this.head
        have j := jump_goes (h := h) P t.cond _ tu.size hj
        rw [show evalJcc64 t.cond.op (u.getReg t.cond.dst) (match t.cond.src with | .reg r => u.getReg r | .imm i => sext32To64 i) = b from eb] at j
        have pe : vm.pc + (Stm.loop s t).code.len = u.pc + 1 := by simp only [Stm.code, Code.len, up]; omega
        rw [pe]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at j
          exact j.weaken (Nat.zero_le _) fun x ⟨a, b⟩ => ⟨a, b.trans mu⟩
        | true =>
          rw [ite_eq_left rfl, up, jump_back _ _ (by omega)] at j
          -- Another round, one step of the machine later.
          refine Goes.does (s := 1) j (p := vm.pc) fun x ⟨a, b⟩ => ⟨a, ?_⟩
          have := again d (.loop s t) ok0 short0 a.size ((a.frames.trans (tu.frames.trans tw.frames)) ▸ fr) (by rw [a.pc]; exact A)
          rw [b, mu, a.pc, pe] at this
          exact this
    | sys name args =>
      simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      have A' : At prog vm.pc ((flat (argsCode 1 args) ++ [some (.callSyscall name)]) ++ (some (Cond.jump ⟨.eq, r0, .imm 0⟩ (Int16.ofNat (refuseCode 0).len)) :: (refuseCode 0).emit (start (codes fs)))) := by
        have A0 : At prog vm.pc (flat (argsCode 1 args ++ [.callSyscall name]) ++
          (some (Cond.jump ⟨.eq, r0, .imm 0⟩ (Int16.ofNat (refuseCode 0).len)) :: (refuseCode 0).emit (start (codes fs)))) := A
        rwa [flat_append] at A0
      have k := raw_goes (h := h) P (argsCode 1 args) [] (args_closed args 1 [] ok.2) sz A'.left.left (regsOf vm) (fun _ _ => rfl)
      have e1 := args_raw vm.mem args 1 (regsOf vm) ok.2
      simp only [Stm.evalWith]
      cases ev : vals vm.mem args with
      | none => rw [ev] at e1; rw [e1] at k; exact k
      | some vs =>
        rw [ev] at e1
        obtain ⟨R, b1, b2, -⟩ := e1
        rw [b1] at k
        simp only [Option.bind_some]
        refine Goes.does (s := 0) k (p := vm.pc + (flat (argsCode 1 args)).length) fun w ⟨tw, m, q⟩ => ⟨tw, ?_⟩
        have hi : prog.insns[w.pc]? = some (some (.callSyscall name)) := by rw [tw.pc]; exact A'.left.right.head
        have ll := vals_length ev
        have ans := fun (cu : Int64) => hS name vs { w with cu := cu, pc := w.pc + 1 } tw.size (by omega) (fun i v hv => by
          have hi' : i < vs.length := (List.getElem?_eq_some_iff.1 hv).1
          have : rg (1 + i) < 11 := by rw [UInt8.lt_iff_toNat_lt, rg_toNat (by omega)]; show 1 + i < 11; omega
          exact (q (rg (1 + i)) this).trans (b2 i v hv))
        have pe : vm.pc + (Stm.sys name args).code.len = w.pc + 1 + 1 + (refuseCode 0).len := by
          simp only [Stm.code, Code.len, flat_append, List.length_append, tw.pc]
          simp [flat, slots]; omega
        rw [pe]
        cases es : S name vs vm.mem with
        | none =>
          refine fun n => Dies.step ?_ n
          rcases ready (h := h) P.size hi with ⟨v, e⟩ | k'
          · exact ⟨_, v, e, by decide⟩
          · have a := ans (w.cu - 1)
            rw [show S name vs ({ w with cu := w.cu - 1, pc := w.pc + 1 } : VmState).mem = none from (congrArg _ m).trans es] at a
            obtain ⟨c, v, e, ne⟩ := a
            simp only [stepInsn, k', ite_false]
            rw [show ({ w with cu := w.cu - 1, pc := w.pc + (Insn.callSyscall name).slots } : VmState) = { w with cu := w.cu - 1, pc := w.pc + 1 } from rfl, e]
            exact ⟨_, _, rfl, ne⟩
        | some x =>
          obtain ⟨r, g⟩ := x
          have st : Goes prog h 1 w fun u => To w (w.pc + 1) u ∧ u.mem = g ∧ u.getReg 0 = r := by
            refine Goes.step ?_
            rcases ready (h := h) P.size hi with o | k'
            · exact .inl o
            · have a := ans (w.cu - 1)
              rw [show S name vs ({ w with cu := w.cu - 1, pc := w.pc + 1 } : VmState).mem = some (r, g) from (congrArg _ m).trans es] at a
              simp only [stepInsn, k', ite_false]
              rw [show ({ w with cu := w.cu - 1, pc := w.pc + (Insn.callSyscall name).slots } : VmState) = { w with cu := w.cu - 1, pc := w.pc + 1 } from rfl]
              rcases a with ⟨v, e⟩ | ⟨v, e, s1, s2, s3, s4, s5⟩
              · rw [e]; exact .inl ⟨_, rfl⟩
              · rw [e]; exact .inr ⟨v, rfl, ⟨s1, s4, s5⟩, s2, s3⟩
          refine Goes.does (s := 0) (st.weaken (Nat.zero_le _) fun _ x => x) (p := w.pc + 1) fun u ⟨tu, mu, ru⟩ => ⟨tu, ?_⟩
          have At2 : At prog u.pc (some (Cond.jump ⟨.eq, r0, .imm 0⟩ (Int16.ofNat (refuseCode 0).len)) :: (refuseCode 0).emit (start (codes fs))) := by
            have := A'.right
            rw [List.length_append, ← Nat.add_assoc, ← tw.pc] at this
            rw [tu.pc]; exact this
          have j := jump_goes (h := h) P ⟨.eq, r0, .imm 0⟩ _ tu.size At2.head
          rw [show u.getReg (Cond.mk .eq r0 (.imm 0)).dst = r from ru] at j
          simp only [Option.bind_some]
          by_cases z : r = 0
          · subst z
            rw [show evalJcc64 .eq 0 (sext32To64 0) = true from by decide, ite_eq_left rfl, jump_fwd _ _ (by decide), tu.pc] at j
            rw [ite_eq_left rfl]
            exact j.weaken (Nat.zero_le _) fun x ⟨a, b⟩ => ⟨a, b.trans mu⟩
          · rw [show evalJcc64 .eq r (sext32To64 0) = false from by
              show (r == 0) = false
              simpa using z] at j
            rw [ite_eq_right z]
            simp only [Bool.false_eq_true, ite_false] at j
            exact fun m => j.dies fun x ⟨a, _⟩ => refuse_dies P 0 a.size (by rw [a.pc]; exact At2.tail) _
    | call f =>
      simp only [Stm.evalWith]
      have hi : prog.insns[vm.pc]? = some (some (.callImm (start (codes fs) f))) := A.head
      by_cases hd : d < 63
      · rw [ite_eq_left hd]
        cases hf : fs[f]? with
        | none =>
          -- A function that is not there would start where the text ends.
          have e : start (codes fs) f = prog.numSlots := by
            have hl : fs.length ≤ f := by simpa using hf
            rw [P.slots]
            simp only [start, text, List.length_flatMap, codes]
            rw [List.take_of_length_le (by simpa using hl)]
            congr 1
            simp [Code.emit_length]
          refine fun n => Dies.step ?_ n
          rcases ready (h := h) P.size hi with ⟨v, e⟩ | k'
          · exact ⟨_, v, e, by decide⟩
          · simp only [stepInsn, k', ite_false]
            rw [ite_eq_left (by simp [e])]
            exact ⟨_, _, rfl, by decide⟩
        | some b =>
          have hc : (codes fs)[f]? = some (.seq b.code (.ops [movi r0 0])) := by simp [codes, hf]
          obtain ⟨Af, hs⟩ := P.at_ hc
          have Af' : At prog (start (codes fs) f) (b.code.emit (start (codes fs)) ++ (slots (movi r0 0) ++ [some .exit])) := by
            simp only [Code.emit, List.append_assoc] at Af
            exact Af
          have okb : b.ok = true := List.all_eq_true.mp P.ok b (List.mem_of_getElem? hf)
          have shb : b.code.len < 32767 := by
            have := of_decide_eq_true (List.all_eq_true.mp P.short _ (List.mem_of_getElem? hc))
            simp only [Code.len] at this; omega
          obtain ⟨i0, l0, h0⟩ := (Code.seq b.code (.ops [movi r0 0])).emit_head (start (codes fs)) [some .exit] ⟨_, _, rfl⟩
          have hns : prog.insns[start (codes fs) f]!.isNone = false := by
            rw [h0] at Af
            rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Af.head]; rfl
          let fr' : CallFrame := ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, vm.pc + 1⟩
          have enter : Goes prog h 1 vm fun w => w.regs.size = 11 ∧ w.pc = start (codes fs) f ∧ w.frames = vm.frames.push fr' ∧ w.mem = vm.mem := by
            refine Goes.step ((ready P.size hi).imp_right fun k' => ?_)
            simp only [stepInsn, k', ite_false]
            rw [ite_eq_right (by simp only [hns, Bool.or_false, decide_eq_true_eq]; omega),
              ite_eq_right (by rw [P.depth]; show ¬ vm.frames.size + 1 ≥ 64; omega)]
            exact ⟨_, rfl, set_size _ sz _ _, rfl, rfl, rfl⟩
          have back : ∀ w g, w.regs.size = 11 → w.pc = start (codes fs) f + b.code.len → w.frames = vm.frames.push fr' → w.mem = g →
              Goes prog h 0 w fun u => To vm (vm.pc + 1) u ∧ u.mem = g := by
            intro w g s1 s2 s3 s4
            have m1 := raw_goes (h := h) P [movi r0 0] [] rfl s1 (by rw [s2, ← Code.emit_length (start (codes fs))]; exact Af'.right.left) (regsOf w) (fun _ _ => rfl)
            refine (Goes.bind (t := 0) m1 fun u ⟨tu, mu, _⟩ => ?_)
            have hx : prog.insns[u.pc]? = some (some .exit) := by
              have := Af'.right.right
              rw [Code.emit_length, ← s2] at this
              rw [tu.pc]; exact this.head
            have fu : u.frames = vm.frames.push fr' := tu.frames.trans s3
            refine (Goes.step (Q := fun u => To vm (vm.pc + 1) u ∧ u.mem = g) ((ready P.size hx).imp_right fun k' => ?_)).weaken (Nat.zero_le _) fun _ x => x
            simp only [stepInsn, k', ite_false]
            rw [ite_eq_left (by rw [fu]; simp)]
            simp only [fu, back!_push, Array.pop_push]
            refine ⟨_, rfl, ⟨?_, rfl, rfl⟩, mu.trans s4⟩
            exact set_size _ (set_size _ (set_size _ (set_size _ (set_size _ tu.size _ _) _ _) _ _) _ _) _ _
          -- The body has one round less to go, and the call itself was a step.
          have body : ∀ w, w.regs.size = 11 → w.pc = start (codes fs) f → w.frames = vm.frames.push fr' → w.mem = vm.mem →
              Does prog h n w (start (codes fs) f + b.code.len) (b.eval S fs n (d + 1) vm.mem) := by
            intro w s1 s2 s3 s4
            have := again (d + 1) b okb shb (vm := w) s1 (by rw [s3]; simp [fr]) (by rw [s2]; exact Af'.left)
            rwa [s4, s2] at this
          show Does prog h (n + 1) vm (vm.pc + 1) (b.eval S fs n (d + 1) vm.mem)
          cases er : b.eval S fs n (d + 1) vm.mem with
          | ok g =>
            refine ((enter.bind (t := 0) fun w ⟨s1, s2, s3, s4⟩ => ?_).weaken (Nat.zero_le _) fun _ x => x)
            have := body w s1 s2 s3 s4
            rw [er] at this
            exact Goes.bind (t := 0) this fun u ⟨tu, mu⟩ => back u g tu.size tu.pc (tu.frames.trans s3) mu
          | no => exact fun m => enter.dies fun w ⟨s1, s2, s3, s4⟩ => by have := body w s1 s2 s3 s4; rw [er] at this; exact this _
          | more => exact enter.dies fun w ⟨s1, s2, s3, s4⟩ => by have := body w s1 s2 s3 s4; rw [er] at this; exact this
      · rw [ite_eq_right hd]
        refine fun n => Dies.step ?_ n
        rcases ready (h := h) P.size hi with ⟨v, e⟩ | k'
        · exact ⟨_, v, e, by decide⟩
        · simp only [stepInsn, k', ite_false]
          split
          · exact ⟨_, _, rfl, by decide⟩
          · rw [ite_eq_left (by rw [P.depth]; show vm.frames.size + 1 ≥ 64; omega)]
            exact ⟨_, _, rfl, by decide⟩

/-! ## The whole program -/

/-- The machine at the entry of the program. -/
structure Entry (vm : VmState) : Prop where
  size : vm.regs.size = 11
  pc : vm.pc = 0
  frames : vm.frames = #[]

/-- What the entry function means and how the whole run ends. -/
theorem entry_does {S : Runtime} (P : Loaded prog fs) (hS : Answers h S) {m : Stm} (hm : fs[0]? = some m) {vm : VmState} (V : Entry vm) (n : Nat) :
    match m.eval S fs n 0 vm.mem with
    | .ok g => ∀ k, (∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∨ ∃ v, runFuel prog h k vm = .halt .ok v ∧ v.mem = g
    | .no => ∀ n, Dies prog h n vm
    | .more => Dies prog h n vm := by
  have hc : (codes fs)[0]? = some (.seq m.code (.ops [movi r0 0])) := by simp [codes, hm]
  obtain ⟨A, -⟩ := P.at_ hc
  rw [show start (codes fs) 0 = vm.pc by rw [V.pc]; simp [start]] at A
  have A' : At prog vm.pc (m.code.emit (start (codes fs)) ++ (slots (movi r0 0) ++ [some .exit])) := by
    simp only [Code.emit, List.append_assoc] at A; exact A
  have sh : m.code.len < 32767 := by
    have := of_decide_eq_true (List.all_eq_true.mp P.short _ (List.mem_of_getElem? hc))
    simp only [Code.len] at this; omega
  have k := m.does P hS n 0 (List.all_eq_true.mp P.ok m (List.mem_of_getElem? hm)) sh V.size (by rw [V.frames]; rfl) A'.left
  cases e : m.eval S fs n 0 vm.mem with
  | no => rw [e] at k; exact k
  | more => rw [e] at k; exact k
  | ok g =>
    rw [e] at k
    intro j
    have last := Goes.bind (t := 0) k fun w ⟨t, mw⟩ => by
      have := raw_goes (h := h) P [movi r0 0] [] rfl t.size (by rw [t.pc, ← Code.emit_length (start (codes fs))]; exact A'.right.left) (regsOf w) (fun _ _ => rfl)
      exact this.weaken (Nat.le_refl _) (R := fun u => u.pc = vm.pc + m.code.len + 1 ∧ u.frames = #[] ∧ u.mem = g) fun u ⟨tu, mu, _⟩ =>
        ⟨by rw [tu.pc, t.pc]; rfl, by rw [tu.frames, t.frames, V.frames], mu.trans mw⟩
    rcases last j with o | ⟨i, w, _, ⟨p1, p2, p3⟩, e⟩
    · exact .inl o
    · rw [e]
      have hx : prog.insns[w.pc]? = some (some .exit) := by
        have := A'.right.right
        rw [Code.emit_length] at this
        rw [p1]; exact this.head
      cases i with
      | zero => exact .inl ⟨_, rfl⟩
      | succ i =>
        rcases ready (h := h) P.size hx with ⟨v, e⟩ | k'
        · exact .inl ⟨v, by simp only [runFuel, e]⟩
        · refine .inr ⟨{ w with cu := w.cu - 1 }, ?_, p3⟩
          simp only [runFuel, stepInsn, k', ite_false]
          rw [ite_eq_right (by rw [p2]; simp)]

/-- **Success is meaning.** When the machine ends a program of statements with success, its entry has a meaning, and that is the memory it ends with. -/
theorem accepted {S : Runtime} (P : Loaded prog fs) (hS : Answers h S) {m : Stm} (hm : fs[0]? = some m) {vm v : VmState} (V : Entry vm) {k : Nat}
    (e : runFuel prog h k vm = .halt .ok v) : m.eval S fs k 0 vm.mem = .ok v.mem := by
  have d := entry_does (h := h) P hS hm V k
  cases r : m.eval S fs k 0 vm.mem with
  | no => rw [r] at d; exact absurd e (d k k (Nat.le_refl _) v)
  | more => rw [r] at d; exact absurd e (d k (Nat.le_refl _) v)
  | ok g =>
    rw [r] at d
    rcases d k with ⟨w, o⟩ | ⟨w, o, mw⟩
    · rw [e] at o; cases o
    · rw [e] at o; cases o; rw [mw]

/-- **Meaning is success.** When the entry has a meaning, the machine ends with success in that memory, or runs out of units. -/
theorem taken {S : Runtime} (P : Loaded prog fs) (hS : Answers h S) {m : Stm} (hm : fs[0]? = some m) {vm : VmState} (V : Entry vm) {n : Nat} {g : GuestMem}
    (e : m.eval S fs n 0 vm.mem = .ok g) (k : Nat) :
    (∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∨ ∃ v, runFuel prog h k vm = .halt .ok v ∧ v.mem = g := by
  have d := entry_does (h := h) P hS hm V n
  rw [e] at d
  exact d k

#assert_std_axioms Stm.does accepted taken

end
end SolanaLift.Vault
