-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StmWords

/-!
# The machine does what a statement means

`Answers` says that a syscall handler of the machine is a `Runtime`. A program that refuses returns a number that is not zero from its entry, and Solana undoes what it did; so success is
the machine's end with zero in `r0` (`Accepts`).

* `accepted`: when the machine ends with success on a program of statements, its entry has a meaning, and it is the memory the machine ended with. So what a handler
  does, and that it did not refuse, is read off `eval`.
* `taken`: when the entry has a meaning, the machine ends with success or runs out of units, and ends in no other way.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## The machine -/

/-- The handler answers what `S` does, or finds no units left. The registers from `r6` on are the program's own. A function is asked with as many words as it reads (`arity`): a handler sees registers, and
of a shorter list it could not know that the others are not meant. Every runtime has one (`handlerOf`). -/
def Answers (h : SyscallHandler) (S : Runtime) : Prop :=
  ∀ (name : UInt32) (args : List UInt64) (vm : VmState), vm.regs.size = 11 → arity name = some args.length →
    (∀ i v, args[i]? = some v → vm.getReg (.ofNat (1 + i)) = v) →
    match S name args vm.mem with
    | some (r, g) => (∃ v, h name vm = .halt .outOfCompute v) ∨
        ∃ v, h name vm = .cont v ∧ v.regs.size = 11 ∧ v.mem = g ∧ v.getReg 0 = r ∧ v.pc = vm.pc ∧ v.frames = vm.frames ∧
          ∀ q, 6 ≤ q → q < 10 → v.getReg q = vm.getReg q
    | none => ∃ c v, h name vm = .halt c v ∧ c ≠ .ok

/-- The handler that does what `S` does, for so many units. -/
def handlerOf (S : Runtime) (cost : UInt32 → VmState → Int64) : SyscallHandler := fun name vm =>
  match S name ((List.range ((arity name).getD 0)).map fun i => vm.getReg (.ofNat (1 + i))) vm.mem with
  | none => .halt .syscallAbort vm
  | some (r, g) => if vm.cu < cost name vm then .halt .outOfCompute vm else .cont { vm.setReg 0 r with mem := g, cu := vm.cu - cost name vm }

/-- **Every runtime is answered**, whatever its functions cost. -/
theorem answers_handlerOf (S : Runtime) (cost : UInt32 → VmState → Int64) : Answers (handlerOf S cost) S := by
  intro name args vm sz len h
  have e : ((List.range ((arity name).getD 0)).map fun i => vm.getReg (.ofNat (1 + i))) = args := by
    rw [len]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range]
    exact h i _ (List.getElem?_eq_getElem h2)
  unfold handlerOf
  rw [e]
  cases S name args vm.mem with
  | none => exact ⟨_, _, rfl, by decide⟩
  | some x =>
    obtain ⟨r, g⟩ := x
    dsimp only
    split
    · exact .inl ⟨_, rfl⟩
    · refine .inr ⟨_, rfl, by simp [VmState.setReg, sz], rfl, ?_, rfl, rfl, fun q h1 h2 => ?_⟩
      · simp [VmState.getReg, VmState.setReg, sz]
      · have six : 6 ≤ q.toNat := UInt8.le_iff_toNat_le.1 h1
        show (vm.regs.set! 0 r)[q.toNat]! = vm.regs[q.toNat]!
        simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
        rw [ite_eq_right (by omega)]

/-- The machine ends with success: a program that ends with another number than zero in `r0` has failed. -/
def Accepts (prog : VerifiedProgram) (h : SyscallHandler) (k : Nat) (vm v : VmState) : Prop := runFuel prog h k vm = .halt .ok v ∧ v.getReg 0 = 0

/-- The code of function `i`, which returns zero. The first is the entry, and puts in `r9` what every function finds there. -/
def Stm.fn (i : Nat) (s : Stm) : Code := .seq (.ops (if i = 0 then [const r9 heapStart] else [])) (.seq (s.comp .start).1 (.ops [movi r0 0]))

/-- The code of a program's functions. -/
def codes (fs : List Stm) : List Code := fs.mapIdx Stm.fn

/-- `prog` is the program of the functions `fs`, under the configuration sBPF v3 has on chain. -/
structure Loaded (prog : VerifiedProgram) (fs : List Stm) : Prop where
  insns : prog.insns = (text (codes fs)).toArray
  slots : prog.numSlots = (text (codes fs)).length
  version : prog.version = .v3
  gaps : prog.cfg.enableStackFrameGaps = false
  depth : prog.cfg.maxCallDepth = 64
  ok : fs.all Stm.ok = true
  short : (codes fs).all (fun c => c.size < 32767) = true

section
variable {prog : VerifiedProgram} {h : SyscallHandler} {fs : List Stm}

theorem Loaded.size (P : Loaded prog fs) : prog.numSlots = prog.insns.size := by rw [P.slots, P.insns]; simp

theorem Loaded.at_ (P : Loaded prog fs) {f : Nat} {b : Code} (e : (codes fs)[f]? = some b) :
    At prog (start (codes fs) f) (b.emit (start (codes fs)) b.out ++ [some .exit]) ∧ b.out.There prog (start (codes fs) f) b ∧ start (codes fs) f < prog.numSlots ∧ b.size < 32767 := by
  have w := whole_at P.insns e
  have s := of_decide_eq_true (List.all_eq_true.mp P.short _ (List.mem_of_getElem? e))
  exact ⟨w.left, outs_there w (by simp only [Code.short, s, decide_true, Bool.or_true]), by rw [P.slots]; exact start_lt e, s⟩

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

/-- The run from here comes to a state with `Q`, or ends, not with success. -/
def Leads (prog : VerifiedProgram) (h : SyscallHandler) (vm : VmState) (Q : VmState → Prop) : Prop :=
  ∀ k, (∀ v, runFuel prog h k vm ≠ .halt .ok v) ∨ ∃ j w, j ≤ k ∧ Q w ∧ runFuel prog h k vm = runFuel prog h j w

theorem Goes.leads {s : Nat} {vm : VmState} {Q : VmState → Prop} (a : Goes prog h s vm Q) : Leads prog h vm Q := fun k => by
  rcases a k with ⟨v, o⟩ | ⟨j, w, hj, q, e⟩
  · exact .inl fun u e => by rw [o] at e; cases e
  · exact .inr ⟨j, w, by omega, q, e⟩

theorem Leads.bind {vm : VmState} {Q R : VmState → Prop} (a : Leads prog h vm Q) (b : ∀ w, Q w → Leads prog h w R) : Leads prog h vm R := fun k => by
  rcases a k with n | ⟨j, w, hj, q, e⟩
  · exact .inl n
  · rcases b w q j with n | ⟨i, x, hi, r, e'⟩
    · exact .inl (by rw [e]; exact n)
    · exact .inr ⟨i, x, by omega, r, e.trans e'⟩

theorem Leads.of_dies {vm : VmState} {Q : VmState → Prop} (a : ∀ n, Dies prog h n vm) : Leads prog h vm Q := fun k => .inl (a k k (Nat.le_refl _))

/-- At the end of a function that `vm` is in, which returns another number than zero. -/
def Refused (prog : VerifiedProgram) (vm w : VmState) : Prop :=
  w.regs.size = 11 ∧ w.frames = vm.frames ∧ prog.insns[w.pc]? = some (some .exit) ∧ w.getReg 0 ≠ 0

/-- The run from here refuses or fails. -/
abbrev Refuses (prog : VerifiedProgram) (h : SyscallHandler) (vm : VmState) : Prop := Leads prog h vm (Refused prog vm)

theorem Goes.refuses {s : Nat} {vm : VmState} {Q : VmState → Prop} (a : Goes prog h s vm Q) (b : ∀ w, Q w → w.frames = vm.frames ∧ Refuses prog h w) : Refuses prog h vm :=
  a.leads.bind fun w q => (b w q).2.bind fun x ⟨x1, x2, x3, x4⟩ => Goes.leads (Goes.here ⟨x1, x2.trans (b w q).1, x3, x4⟩)

/-! ### Registers -/

theorem get_set (vm : VmState) (sz : vm.regs.size = 11) (r q : Reg) (v : UInt64) (hr : r < 11) :
    (vm.setReg r v).getReg q = if q = r then v else vm.getReg q := by
  by_cases e : q = r
  · subst e
    rw [vmState_getReg_setReg_self _ _ _ (by rw [sz]; exact UInt8.lt_iff_toNat_lt.mp hr)]; simp
  · rw [vmState_getReg_setReg_ne _ _ _ _ e]; simp [e]

theorem set_size (vm : VmState) (sz : vm.regs.size = 11) (r : Reg) (v : UInt64) : (vm.setReg r v).regs.size = 11 := by
  simp only [VmState.setReg, array_set_bang_size, sz]

/-- The registers of the machine as a function. -/
def regsOf (vm : VmState) : Regs := fun r => vm.getReg r

theorem Cache.Has.machine {C : Cache} {g : GuestMem} {R : Regs} {w : VmState} (H : C.Has g R) (L : C.Low) (e : ∀ q, q < 11 → w.getReg q = R q) : C.Has g (regsOf w) := fun x hx => by
  rw [show regsOf w x.1 = R x.1 from e _ (lt11 (L x hx))]; exact H x hx

/-! ### Straight-line instructions -/

theorem raw_one (P : Loaded prog fs) {i : Insn} (c : i.plain = true) {vm : VmState} (sz : vm.regs.size = 11)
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
    simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r _ c (fun v e k => ?_) (fun e k => ?_)
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, e]
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, e]
      exact ⟨_, _, rfl, by decide⟩
  | alu64Reg op r s =>
    simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r _ c.1 (fun v e k => ?_) (fun e k => ?_)
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = regsOf vm s from rfl, e]
    · simp only [stepInsn, k, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = regsOf vm r from rfl, show VmState.getReg { vm with cu := vm.cu - 1 } s = regsOf vm s from rfl, e]
      exact ⟨_, _, rfl, by decide⟩
  | lddw r v =>
    simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r (some v) c (fun v' e k => ?_) (fun e => by cases e)
    cases e
    simp only [stepInsn, k, ite_false]
  | ldx w r s o =>
    simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
    refine sets r _ c.1 (fun v e k => ?_) (fun e k => ?_)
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
  | stImm w r o im =>
    cases e : vm.mem.store w (vm.getReg r + off o) (sext32To64 im) with
    | some g =>
      have : rawStep (.stImm w r o im) (regsOf vm, vm.mem) = some (regsOf vm, g) := by simp only [rawStep, regsOf, e, Option.map_some]
      rw [this]
      simp only [off] at e
      refine Goes.step ((ready P.size hi).imp_right fun k => ⟨{ vm with cu := vm.cu - 1, mem := g, pc := vm.pc + 1 }, ?_, ⟨sz, rfl, rfl⟩, rfl, fun q _ => rfl⟩)
      simp only [stepInsn, k, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, e]
      rfl
    | none =>
      have : rawStep (.stImm w r o im) (regsOf vm, vm.mem) = none := by simp only [rawStep, regsOf, e, Option.map_none]
      rw [this]
      simp only [off] at e
      refine fun n => Dies.step ?_ n
      rcases ready (h := h) P.size hi with ⟨v, e⟩ | k
      · exact ⟨_, v, e, by decide⟩
      · simp only [stepInsn, k, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
        rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, e]
        exact ⟨_, _, rfl, by decide⟩
  | _ => simp [Insn.plain] at c

/-- Instructions one after another, from the registers as they are. -/
theorem raw_goes (P : Loaded prog fs) : ∀ (is : List Insn), is.all Insn.plain = true → ∀ {vm : VmState}, vm.regs.size = 11 →
    At prog vm.pc (flat is) → ∀ R : Regs, (∀ q, q < 11 → vm.getReg q = R q) →
    match rawRun is (R, vm.mem) with
    | some (R', g) => Goes prog h 0 vm fun w => To vm (vm.pc + (flat is).length) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R' q
    | none => ∀ n, Dies prog h n vm
  | [], _, vm, sz, _, R, hR => .here ⟨⟨sz, rfl, rfl⟩, rfl, hR⟩
  | i :: is, c, vm, sz, A, R, hR => by
    have A' : At prog vm.pc (slots i ++ flat is) := A
    have hi : prog.insns[vm.pc]? = some (some i) := by cases i <;> exact A'.head
    simp only [List.all_cons, Bool.and_eq_true] at c
    obtain ⟨c, c'⟩ := c
    have one := raw_one (h := h) P c sz hi
    have ll : (slots i).length = i.slots := by cases i <;> rfl
    -- The registers of the machine are `R` where it has any.
    have same : (match rawStep i (R, vm.mem) with
        | some (R', g) => Goes prog h 1 vm fun w => To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R' q
        | none => ∀ n, Dies prog h n vm) := by
      have set : ∀ (r : Reg) (v : UInt64) (q : Reg), q < 11 → (regsOf vm).set r v q = R.set r v q := fun r v q hq => by
        simp only [Regs.set_apply, regsOf, hR q hq]
      cases i with
      | alu64Imm op r im =>
        simp only [Insn.plain, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c] at one ⊢
        cases e : evalAlu64 .v3 op true (R r) (sext32To64 im) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | alu64Reg op r s =>
        simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c.1, hR s c.2] at one ⊢
        cases e : evalAlu64 .v3 op false (R r) (R s) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | lddw r v => exact Goes.weaken one (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | ldx w r s o =>
        simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR s c.2] at one ⊢
        cases e : vm.mem.load w (R s + off o) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (set r v q hq)⟩
      | stx w r s o =>
        simp only [Insn.plain, Bool.and_eq_true, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c.1, hR s c.2] at one ⊢
        cases e : vm.mem.store w (R r + off o) (R s) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (hR q hq)⟩
      | stImm w r o im =>
        simp only [Insn.plain, decide_eq_true_eq] at c
        simp only [rawStep, regsOf, hR r c] at one ⊢
        cases e : vm.mem.store w (R r + off o) (sext32To64 im) with
        | none => simpa only [e, Option.map_none] using one
        | some v => simp only [e, Option.map_some] at one ⊢; exact one.weaken (Nat.le_refl _) fun w ⟨a, b, k⟩ => ⟨a, b, fun q hq => (k q hq).trans (hR q hq)⟩
      | _ => simp [Insn.plain] at c
    simp only [rawRun]
    cases e : rawStep i (R, vm.mem) with
    | none => rw [e] at same; exact same
    | some x =>
      obtain ⟨R1, g⟩ := x
      rw [e] at same
      simp only [Option.bind_some]
      have next : ∀ w, (To vm (vm.pc + i.slots) w ∧ w.mem = g ∧ ∀ q, q < 11 → w.getReg q = R1 q) → _ := fun w ⟨t, m, k⟩ =>
        raw_goes P is c' t.size (by rw [t.pc, ← ll]; exact A'.right) R1 k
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
      rw [a s c.1.1.2]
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
    | stImm w r o im =>
      simp only [closed, Bool.and_eq_true] at c
      simp only [rawRun, rawStep]
      rw [a r c.1]
      cases g.store w (R' r + off o) (sext32To64 im) with
      | none => rfl
      | some g' => exact closed_agree is d c.2 R R' g' a
    | stx w r s o =>
      simp only [closed, Bool.and_eq_true] at c
      simp only [rawRun, rawStep]
      rw [a r c.1.1, a s c.1.2]
      cases g.store w (R' r + off o) (R' s) with
      | none => rfl
      | some g' => exact closed_agree is d c.2 R R' g' a
    | _ => simp [closed] at c

theorem closed_plain : ∀ (is : List Insn) (d : List Reg), closed d is = true → is.all Insn.plain = true
  | [], _, _ => rfl
  | i :: is, d, c => by
    cases i <;> simp only [closed, known, Bool.and_eq_true, Bool.false_eq_true, decide_eq_true_eq] at c <;>
      simp only [List.all_cons, Insn.plain, Bool.and_eq_true, decide_eq_true_eq]
    · exact ⟨c.1.1, closed_plain is _ c.2⟩
    · exact ⟨⟨c.1.1.1, c.1.1.2.1⟩, closed_plain is _ c.2⟩
    · exact ⟨c.1, closed_plain is _ c.2⟩
    · exact ⟨⟨c.1.1, c.1.2.1⟩, closed_plain is _ c.2⟩
    · exact ⟨⟨c.1.1.1, c.1.2.1⟩, closed_plain is _ c.2⟩
    · exact ⟨c.1.1, closed_plain is _ c.2⟩

/-! ### Jumps and returns -/

theorem jump_goes (P : Loaded prog fs) (c : Cond) (o : Int16) {vm : VmState} (sz : vm.regs.size = 11) (hi : prog.insns[vm.pc]? = some (some (c.jump o))) :
    Goes prog h 1 vm fun w => To vm (if c.on (regsOf vm) then jumpTargetPc vm.pc o else vm.pc + 1) w ∧ w.mem = vm.mem ∧ regsOf w = regsOf vm := by
  refine Goes.step ((ready P.size hi).imp_right fun k => ?_)
  obtain ⟨op, d, src⟩ := c
  cases src <;>
  · simp only [Cond.jump] at k
    simp only [stepInsn, k, ite_false]
    exact ⟨_, rfl, ⟨sz, rfl, rfl⟩, rfl, rfl⟩

theorem refusal_ne (n : Nat) : sext32To64 (refusal n) ≠ 0 := fun e => by
  have := congrArg Int32.toInt (sext_zero e)
  unfold refusal at this
  rw [Int32.toInt_ofNat_of_lt (by omega)] at this
  simp at this; omega

/-- A refusal's two instructions. -/
theorem refuse_goes (P : Loaded prog fs) (n : Nat) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (leaving (some (refusal n)))) : Refuses prog h vm := by
  have A' : At prog vm.pc (flat [movi r0 (refusal n)] ++ [some .exit]) := A
  have k := raw_goes (h := h) P [movi r0 (refusal n)] rfl sz A'.left (regsOf vm) (fun _ _ => rfl)
  refine (k.weaken (Nat.le_refl _) (R := Refused prog vm) fun w ⟨t, _, q⟩ => ⟨t.size, t.frames, by rw [t.pc]; exact A'.right.head, ?_⟩).leads
  rw [q 0 (by decide)]
  show (regsOf vm).set r0 (sext32To64 (refusal n)) 0 ≠ 0
  rw [Regs.set_self]; exact refusal_ne n

/-- The check that comes after the runtime's or another function's answer. -/
theorem guard_goes (P : Loaded prog fs) {vm : VmState} {o : Outs} (sz : vm.regs.size = 11) (A : At prog vm.pc [some (Cond.jump ⟨.ne, r0, .imm 0⟩ (Int16.ofNat (o none)))])
    (T : o.There prog vm.pc (.guard ⟨.ne, r0, .imm 0⟩ none)) :
    (vm.getReg 0 = 0 → Goes prog h 0 vm fun w => To vm (vm.pc + 1) w ∧ w.mem = vm.mem ∧ regsOf w = regsOf vm) ∧ (vm.getReg 0 ≠ 0 → Refuses prog h vm) := by
  have j := jump_goes (h := h) P _ _ sz A.head
  have c : Cond.on ⟨.ne, r0, .imm 0⟩ (regsOf vm) = (vm.getReg 0 != 0) := rfl
  obtain ⟨T1, T2⟩ := T none List.mem_cons_self
  simp only [Code.len] at T1 T2
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [c, z] at j
    exact j.weaken (Nat.zero_le _) fun _ x => x
  · rw [c, ite_eq_left (by simpa using z), jump_fwd _ _ (by omega)] at j
    refine (j.weaken (Nat.le_refl _) (R := Refused prog vm) fun w ⟨t, _, q⟩ => ⟨t.size, t.frames, by rw [t.pc]; exact T1.head, ?_⟩).leads
    rw [show w.getReg 0 = vm.getReg 0 from congrFun q 0]; exact z

theorem ja_goes (P : Loaded prog fs) (o : Int16) {vm : VmState} (sz : vm.regs.size = 11) (hi : prog.insns[vm.pc]? = some (some (.ja o))) :
    Goes prog h 1 vm fun w => To vm (jumpTargetPc vm.pc o) w ∧ w.mem = vm.mem ∧ regsOf w = regsOf vm := by
  refine Goes.step ((ready P.size hi).imp_right fun k => ?_)
  simp only [stepInsn, k, ite_false]
  exact ⟨_, rfl, ⟨sz, rfl, rfl⟩, rfl, rfl⟩

/-! ### Statements -/

/-- What the run from `vm` does, by the meaning of what is there: `n` is how far the meaning goes, `C` what the registers have after it. -/
def Does (prog : VerifiedProgram) (h : SyscallHandler) (n : Nat) (vm : VmState) (pc : Nat) (C : Cache) : Res → Prop
  | .ok g => Goes prog h 0 vm fun w => To vm pc w ∧ w.mem = g ∧ C.Has g (regsOf w)
  | .no => Refuses prog h vm
  | .more => Dies prog h n vm

theorem Goes.does {s n p q : Nat} {vm : VmState} {C : Cache} {Q : VmState → Prop} {r : Res} (a : Goes prog h s vm Q)
    (b : ∀ w, Q w → To vm p w ∧ Does prog h n w q C r) : Does prog h (n + s) vm q C r := by
  cases r with
  | ok g => exact (a.bind (t := 0) fun w k => (b w k).2.weaken (Nat.le_refl _) fun u ⟨t, m⟩ => ⟨(b w k).1.trans t, m⟩).weaken (Nat.zero_le _) fun _ x => x
  | no => exact a.refuses fun w k => ⟨(b w k).1.frames, (b w k).2⟩
  | more => exact a.dies fun w k => by have := (b w k).2; rwa [Nat.add_sub_cancel]

theorem Does.bind {n p q : Nat} {vm : VmState} {C D : Cache} {r : Res} {f : GuestMem → Res} (a : Does prog h n vm p D r)
    (b : ∀ w g, r = .ok g → To vm p w → w.mem = g → D.Has g (regsOf w) → Does prog h n w q C (f g)) : Does prog h n vm q C (r.bind f) := by
  cases r with
  | ok g => exact Goes.does (s := 0) a fun w ⟨t, m, H⟩ => ⟨t, b w g rfl t m H⟩
  | no => exact a
  | more => exact a

theorem Does.sub {n q : Nat} {vm : VmState} {C D : Cache} {r : Res} (a : Does prog h n vm q D r) (s : ∀ g, r = .ok g → ∀ x ∈ C, x ∈ D) : Does prog h n vm q C r := by
  cases r with
  | ok g => exact Goes.weaken a (Nat.le_refl _) fun w ⟨t, m, H⟩ => ⟨t, m, H.sub (s g rfl)⟩
  | no => exact a
  | more => exact a

/-- Instructions of which `rawRun` says what they leave. -/
theorem raw_does (P : Loaded prog fs) {is : List Insn} (c : is.all Insn.plain = true) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (flat is)) (n : Nat)
    {C : Cache} (L : C.Low) (r : Option GuestMem)
    (e : match r with
      | some g => ∃ R', rawRun is (regsOf vm, vm.mem) = some (R', g) ∧ C.Has g R'
      | none => rawRun is (regsOf vm, vm.mem) = none) : Does prog h n vm (vm.pc + (flat is).length) C (.of r) := by
  have k := raw_goes (h := h) P is c sz A (regsOf vm) (fun _ _ => rfl)
  cases r with
  | none => simp only at e; rw [e] at k; exact .of_dies k
  | some g => obtain ⟨R', e, H⟩ := e; rw [e] at k; exact k.weaken (Nat.le_refl _) fun w ⟨a, b, q⟩ => ⟨a, b, H.machine L q⟩

/-- A comparison: the machine is past both words, and the jump goes by the test. -/
theorem test_goes (P : Loaded prog fs) {t : Test} (ok : t.a.ok 1 = true ∧ t.b.ok 2 = true) {C : Cache} (L : C.Low) {vm : VmState} (sz : vm.regs.size = 11)
    (A : At prog vm.pc (flat (t.comp C).1)) (H : C.Has vm.mem (regsOf vm)) :
    match t.val vm.mem with
    | some b => Goes prog h 0 vm fun w => To vm (vm.pc + (flat (t.comp C).1).length) w ∧ w.mem = vm.mem ∧ (t.comp C).2.1.Has vm.mem (regsOf w) ∧ (t.comp C).2.2.on (regsOf w) = b
    | none => ∀ n, Dies prog h n vm := by
  obtain ⟨f1, f2, f3, f4⟩ := Test.comp_fine ok.1 ok.2 L
  have k := raw_goes (h := h) P (t.comp C).1 f1 sz A (regsOf vm) (fun _ _ => rfl)
  have e := Test.comp_leaves ok.1 ok.2 L H
  cases ev : t.val vm.mem with
  | none => rw [ev] at e; simp only at e; rw [e] at k; exact k
  | some b =>
    rw [ev] at e
    obtain ⟨R', e1, e2, e3⟩ := e
    rw [e1] at k
    refine k.weaken (Nat.le_refl _) fun w ⟨a, m, q⟩ => ⟨a, m, e2.machine f2 q, ?_⟩
    rw [← e3]
    generalize (t.comp C).2.2 = c at f3 f4 ⊢
    obtain ⟨op, d, src⟩ := c
    simp only [Cond.on]
    rw [show regsOf w d = R' d from q d (lt11 f3)]
    cases src with
    | reg r => dsimp only; rw [show regsOf w r = R' r from q r (lt11 (f4 r rfl))]
    | imm i => rfl

theorem flat_append (a b : List Insn) : flat (a ++ b) = flat a ++ flat b := by simp [flat]

/-- Only a refusal is a return. -/
theorem comp_ret {s : Stm} {C : Cache} {v : Option Int32} (e : (s.comp C).1 = .ret v) : ∃ n, s = .refuse n ∧ v = some (refusal n) := by
  cases s with
  | refuse n => cases e; exact ⟨n, rfl, rfl⟩
  | loop s t => obtain ⟨L, h, -⟩ := loop_round C s t; rw [h] at e; cases e
  | _ => cases e

theorem orElse_cases (c : Cond) (s : Stm) (C : Cache) :
    (∃ n d, s = .refuse n ∧ c.not? = some d ∧ Code.orElse c (s.comp C).1 = .guard d (some (refusal n))) ∨ Code.orElse c (s.comp C).1 = .unless c (s.comp C).1 := by
  generalize e : (s.comp C).1 = b
  unfold Code.orElse
  split
  · rename_i v d h
    obtain ⟨n, rfl, rfl⟩ := comp_ret e
    exact .inl ⟨n, d, rfl, h, rfl⟩
  · exact .inr rfl

theorem heap_has {C : Cache} {g : GuestMem} {R : Regs} (e : R r9 = heapStart) (h : C = .start) : C.Has g R := by
  subst h
  intro x hx
  cases hx with
  | head => exact congrArg some e.symm
  | tail _ h => cases h

/-- What a function starts with is there again. -/
theorem renew_goes (P : Loaded prog fs) {C : Cache} {vm : VmState} (sz : vm.regs.size = 11) (H : C.Has vm.mem (regsOf vm)) (A : At prog vm.pc (flat C.renew)) :
    Goes prog h 0 vm fun w => To vm (vm.pc + (flat C.renew).length) w ∧ w.mem = vm.mem ∧ w.getReg 9 = heapStart := by
  unfold Cache.renew at A ⊢
  split at A
  · rename_i c
    rw [ite_eq_left c]
    exact .here ⟨⟨sz, rfl, rfl⟩, rfl, (Option.some.inj (H _ (List.contains_iff_mem.1 c))).symm⟩
  · rename_i c
    rw [ite_eq_right c]
    have k := raw_goes (h := h) P [const r9 heapStart] rfl sz A (regsOf vm) (fun _ _ => rfl)
    exact k.weaken (Nat.le_refl _) fun w ⟨t, m, q⟩ => ⟨t, m, (q 9 (by decide)).trans (Regs.set_self _ _ _)⟩

/-- A return to the function that called. -/
theorem exit_goes (P : Loaded prog fs) {vm w : VmState} {pc : Nat} (sz : w.regs.size = 11)
    (fr : w.frames = vm.frames.push ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, pc⟩) (hx : prog.insns[w.pc]? = some (some .exit)) :
    Goes prog h 0 w fun u => To vm pc u ∧ u.mem = w.mem ∧ u.getReg 0 = w.getReg 0 ∧ u.getReg 9 = vm.getReg 9 := by
  refine (Goes.step (Q := fun u => To vm pc u ∧ u.mem = w.mem ∧ u.getReg 0 = w.getReg 0 ∧ u.getReg 9 = vm.getReg 9) ((ready P.size hx).imp_right fun k' => ?_)).weaken (Nat.zero_le _) fun _ x => x
  have regs : ∀ (v : VmState), v.regs.size = 11 → ∀ a b c d e : UInt64, ∃ x : VmState, (((((v.setReg 6 a).setReg 7 b).setReg 8 c).setReg 9 d).setReg 10 e) = x ∧
      x.regs.size = 11 ∧ x.mem = v.mem ∧ x.getReg 0 = v.getReg 0 ∧ x.getReg 9 = d := by
    intro v sz a b c d e
    have s1 := set_size v sz 6 a
    have s2 := set_size _ s1 7 b
    have s3 := set_size _ s2 8 c
    have s4 := set_size _ s3 9 d
    refine ⟨_, rfl, set_size _ s4 10 e, rfl, ?_, ?_⟩
    · rw [get_set _ s4 10 0 _ (by decide), ite_eq_right (by decide), get_set _ s3 9 0 _ (by decide), ite_eq_right (by decide), get_set _ s2 8 0 _ (by decide),
        ite_eq_right (by decide), get_set _ s1 7 0 _ (by decide), ite_eq_right (by decide), get_set _ sz 6 0 _ (by decide), ite_eq_right (by decide)]
    · rw [get_set _ s4 10 9 _ (by decide), ite_eq_right (by decide), get_set _ s3 9 9 _ (by decide), ite_eq_left rfl]
  obtain ⟨x, hx', g1, gm, g2, g3⟩ := regs { w with cu := w.cu - 1 } sz (vm.getReg 6) (vm.getReg 7) (vm.getReg 8) (vm.getReg 9) (vm.getReg 10)
  refine ⟨{ x with frames := vm.frames, pc := pc }, ?_, ⟨g1, rfl, rfl⟩, gm, g2, g3⟩
  simp only [stepInsn, k', ite_false]
  rw [ite_eq_left (by rw [fr]; simp)]
  simp only [fr, back!_push, Array.pop_push]
  rw [← fr, hx']

/-- What the functions' code is, by their numbers. -/
theorem codes_get {f : Nat} {b : Stm} (e : fs[f]? = some b) : (codes fs)[f]? = some (b.fn f) := by simp [codes, e]

/-- What the run of a function comes to, from its first slot: its `exit` with zero in `r0`, or it refuses, or the rounds were not enough. -/
def Finishes (prog : VerifiedProgram) (h : SyscallHandler) (n : Nat) (vm : VmState) : Res → Prop
  | .ok g => Goes prog h 0 vm fun w => w.regs.size = 11 ∧ w.frames = vm.frames ∧ w.mem = g ∧ w.getReg 0 = 0 ∧ prog.insns[w.pc]? = some (some .exit)
  | .no => Refuses prog h vm
  | .more => Dies prog h n vm

/-- A whole function: from its first slot, with the heap's start in `r9` or as the entry, to its `exit` with zero in `r0`; or it refuses. -/
theorem fn_does (P : Loaded prog fs) {f n : Nat} {b : Stm} (hf : fs[f]? = some b) {vm : VmState} (sz : vm.regs.size = 11) (pc : vm.pc = start (codes fs) f)
    (nine : f = 0 ∨ vm.getReg 9 = heapStart) {r : Res}
    (body : ∀ {w : VmState} {o : Outs}, w.regs.size = 11 → w.frames = vm.frames → w.mem = vm.mem → At prog w.pc ((b.comp .start).1.emit (start (codes fs)) o) →
      o.There prog w.pc (b.comp .start).1 → Cache.start.Has w.mem (regsOf w) → Does prog h n w (w.pc + (b.comp .start).1.len) (b.comp .start).2 r) :
    Finishes prog h n vm r := by
  obtain ⟨A, T, -, -⟩ := P.at_ (codes_get hf)
  rw [← pc] at A T
  have A1 : At prog vm.pc (flat (if f = 0 then [const r9 heapStart] else []) ++ ((b.comp .start).1.emit (start (codes fs)) ((b.fn f).out.back 1) ++ (slots (movi r0 0) ++ [some .exit]))) := by
    simp only [Stm.fn, Code.emit, List.append_assoc] at A; exact A
  have pre : Goes prog h 0 vm fun w => To vm (vm.pc + (flat (if f = 0 then [const r9 heapStart] else [])).length) w ∧ w.mem = vm.mem ∧ w.getReg 9 = heapStart := by
    have A2 := A1.left
    revert A2
    split
    · intro A2
      have k := raw_goes (h := h) P [const r9 heapStart] rfl sz A2 (regsOf vm) (fun _ _ => rfl)
      exact k.weaken (Nat.le_refl _) fun w ⟨t, m, q⟩ => ⟨t, m, (q 9 (by decide)).trans (Regs.set_self _ _ _)⟩
    · rename_i nz
      intro _
      exact .here ⟨⟨sz, rfl, rfl⟩, rfl, nine.resolve_left nz⟩
  have T1 : ((b.fn f).out.back 1).There prog (vm.pc + (flat (if f = 0 then [const r9 heapStart] else [])).length) (b.comp .start).1 := There.fst (There.snd T)
  have mid : ∀ w, (To vm (vm.pc + (flat (if f = 0 then [const r9 heapStart] else [])).length) w ∧ w.mem = vm.mem ∧ w.getReg 9 = heapStart) →
      Does prog h n w (w.pc + (b.comp .start).1.len) (b.comp .start).2 r := fun w ⟨t, m, q⟩ =>
    body t.size t.frames m (by rw [t.pc]; exact A1.right.left) (by rw [t.pc]; exact T1) (heap_has q rfl)
  cases r with
  | no => exact pre.refuses fun w q => ⟨q.1.frames, mid w q⟩
  | more => exact pre.dies fun w q => mid w q
  | ok g =>
    refine Goes.bind (t := 0) pre fun w q => Goes.bind (t := 0) (mid w q) fun u ⟨tu, mu, _⟩ => ?_
    have A3 := A1.right.right
    rw [Code.emit_length, ← q.1.pc, ← tu.pc] at A3
    have k := raw_goes (h := h) P [movi r0 0] rfl tu.size A3.left (regsOf u) (fun _ _ => rfl)
    exact k.weaken (Nat.le_refl _) fun x ⟨tx, mx, qx⟩ => ⟨tx.size, tx.frames.trans (tu.frames.trans q.1.frames), mx.trans mu,
      (qx 0 (by decide)).trans (Regs.set_self _ _ _), by rw [tx.pc]; exact A3.right.head⟩

/-- The arguments, and a call of the runtime: the machine is past it, with the result in its first register, and constants where they were in the registers that are the program's own. -/
theorem sys_goes {S : Runtime} (P : Loaded prog fs) (hS : Answers h S) {name : UInt32} {args : List E} (few : arity name = some args.length) (ok : (args.zipIdx 1).all (fun (e, k) => e.ok k) = true)
    {C : Cache} (L : C.Low) {vm : VmState} (sz : vm.regs.size = 11) (A : At prog vm.pc (flat (argsComp C 1 args).1 ++ [some (.callSyscall name)])) (H : C.Has vm.mem (regsOf vm)) :
    match (vals vm.mem args).bind fun vs => S name vs vm.mem with
    | some (r, g) => Goes prog h 0 vm fun u => To vm (vm.pc + (flat (argsComp C 1 args).1).length + 1) u ∧ u.mem = g ∧ u.getReg 0 = r ∧ ((argsComp C 1 args).2.consts (6 ≤ ·)).Has g (regsOf u)
    | none => ∀ n, Dies prog h n vm := by
  obtain ⟨f1, f2⟩ := args_fine args 1 C ok L
  have k := raw_goes (h := h) P (argsComp C 1 args).1 f1 sz A.left (regsOf vm) (fun _ _ => rfl)
  have e1 := args_leaves vm.mem args 1 C (regsOf vm) ok L H
  cases ev : vals vm.mem args with
  | none => rw [ev] at e1; simp only at e1; rw [e1] at k; exact k
  | some vs =>
    rw [ev] at e1
    obtain ⟨R, b1, b0, b2, -⟩ := e1
    rw [b1] at k
    simp only [Option.bind_some]
    have ll := vals_length ev
    -- From where the arguments are, whatever the runtime answers.
    have step : ∀ w, (To vm (vm.pc + (flat (argsComp C 1 args).1).length) w ∧ w.mem = vm.mem ∧ ∀ q, q < 11 → w.getReg q = R q) →
        match S name vs vm.mem with
        | some (r, g) => Goes prog h 1 w fun u => To w (w.pc + 1) u ∧ u.mem = g ∧ u.getReg 0 = r ∧ ∀ q, 6 ≤ q → q < 10 → u.getReg q = w.getReg q
        | none => ∀ n, Dies prog h n w := fun w ⟨tw, m, q⟩ => by
      have hi : prog.insns[w.pc]? = some (some (.callSyscall name)) := by rw [tw.pc]; exact A.right.head
      have ans := fun (cu : Int64) => hS name vs { w with cu := cu, pc := w.pc + 1 } tw.size (few.trans (congrArg some ll.symm)) (fun i v hv => by
        have hi' : i < vs.length := (List.getElem?_eq_some_iff.1 hv).1
        have := arity_few few
        exact (q (rg (1 + i)) (rg_lt11 (by omega))).trans (b2 i v hv))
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
        refine Goes.step ?_
        rcases ready (h := h) P.size hi with o | k'
        · exact .inl o
        · have a := ans (w.cu - 1)
          rw [show S name vs ({ w with cu := w.cu - 1, pc := w.pc + 1 } : VmState).mem = some (r, g) from (congrArg _ m).trans es] at a
          simp only [stepInsn, k', ite_false]
          rw [show ({ w with cu := w.cu - 1, pc := w.pc + (Insn.callSyscall name).slots } : VmState) = { w with cu := w.cu - 1, pc := w.pc + 1 } from rfl]
          rcases a with ⟨v, e⟩ | ⟨v, e, s1, s2, s3, s4, s5, s6⟩
          · rw [e]; exact .inl ⟨_, rfl⟩
          · rw [e]; exact .inr ⟨v, rfl, ⟨s1, s4, s5⟩, s2, s3, s6⟩
    cases es : S name vs vm.mem with
    | none => exact fun n => k.dies fun w q => by have := step w q; rw [es] at this; exact this _
    | some x =>
      obtain ⟨r, g⟩ := x
      refine (k.bind (t := 0) fun w q => ?_).weaken (Nat.zero_le _) fun _ x => x
      have := step w q
      rw [es] at this
      refine this.weaken (Nat.zero_le _) fun u ⟨t, m, e, own⟩ => ⟨?_, m, e, fun y hy => ?_⟩
      · have := q.1.trans t
        rwa [q.1.pc] at this
      · obtain ⟨m', six, v, hv⟩ := Cache.mem_consts (p := (6 ≤ ·)) hy
        have := b0 y m'
        rw [hv] at this ⊢
        exact this.trans (congrArg some ((own y.1 (of_decide_eq_true six) (f2 y m')).trans (q.2.2 y.1 (lt11 (f2 y m')))).symm)

set_option maxHeartbeats 1000000 in
/-- **Every statement does what it means**, from registers that have what the compiler's account says, in any place of the program. -/
theorem Stm.does {S : Runtime} (P : Loaded prog fs) (hS : Answers h S) : ∀ (n d : Nat) (s : Stm) (C : Cache), s.ok = true → (s.comp C).1.len < 32767 → C.Low →
    ∀ {vm : VmState} {o : Outs}, vm.regs.size = 11 → vm.frames.size = d → At prog vm.pc ((s.comp C).1.emit (start (codes fs)) o) → o.There prog vm.pc (s.comp C).1 →
    C.Has vm.mem (regsOf vm) → Does prog h n vm (vm.pc + (s.comp C).1.len) (s.comp C).2 (s.eval S fs n d vm.mem)
  | 0, d, s, C, _, _, _, vm, _, _, _, _, _, _ => fun k hk v => by rw [Nat.le_zero.1 hk]; simp [runFuel]
  | n + 1, d, s, C, ok, short, L, vm, o, sz, fr, A, T, H => by
    have again := Stm.does P hS n
    show Does prog h (n + 1) vm _ _ (s.evalWith S fs (Stm.eval S fs n) d vm.mem)
    induction s generalizing vm C o with
    | skip => exact Goes.here ⟨⟨sz, rfl, rfl⟩, rfl, H⟩
    | st w a k v =>
      simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨f1, f2⟩ := store_fine (w := w) ok.1.2 ok.1.1 ok.2 L
      exact raw_does P f1 sz A _ f2 _ (store_leaves ok.1.2 ok.1.1 ok.2 L H)
    | raw is =>
      have p := closed_plain is [] ok
      refine raw_does P p sz A _ (Stm.comp_low (.raw is) C ok L) _ ?_
      rw [closed_agree is [] ok (fun _ => 0) (regsOf vm) vm.mem (fun r e => by simp [known] at e)]
      cases e : rawRun is (regsOf vm, vm.mem) with
      | none => rfl
      | some x =>
        obtain ⟨R', g⟩ := x
        refine ⟨R', rfl, fun z hz => ?_⟩
        obtain ⟨m, w, v, hv⟩ := Cache.mem_consts (p := fun r => !is.any (·.writes r)) hz
        have := H z m
        rw [hv] at this ⊢
        rw [raw_keeps is (by simpa using w) e]
        exact this
    | refuse r => exact refuse_goes P r sz A
    | seq a b iha ihb =>
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.comp, Code.len] at short
      have ka := iha C ok.1 (by omega) L _ _ sz fr A.left (There.fst T) H
      refine ka.bind fun w g _ t m Hw => ?_
      have kb := ihb (a.comp C).2 ok.2 (by omega) (Stm.comp_low a C ok.1 L) w _ t.size (t.frames ▸ fr)
        (by rw [t.pc, ← Code.emit_length (start (codes fs))]; exact A.right) (by rw [t.pc]; exact There.snd T) (by rw [m]; exact Hw)
      rw [m, t.pc, Nat.add_assoc] at kb
      exact kb
    | «unless» t s ih =>
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.comp, Code.len] at short
      have A' : At prog vm.pc (flat (t.comp C).1 ++ (Code.orElse (t.comp C).2.2 (s.comp (t.comp C).2.1).1).emit (start (codes fs)) o) := A
      have T' := There.snd (a := .ops (t.comp C).1) T
      have k := test_goes (h := h) P ok.1 L sz A'.left H
      have L1 := (Test.comp_fine ok.1.1 ok.1.2 L).2.1
      show Does prog h (n + 1) vm (vm.pc + ((flat (t.comp C).1).length + (Code.orElse (t.comp C).2.2 (s.comp (t.comp C).2.1).1).len)) (if s.stops then (t.comp C).2.1 else (t.comp C).2.1.both (s.comp (t.comp C).2.1).2) _
      have sub1 : ∀ x ∈ (if s.stops then (t.comp C).2.1 else (t.comp C).2.1.both (s.comp (t.comp C).2.1).2), x ∈ (t.comp C).2.1 := by
        split
        · exact fun _ x => x
        · exact fun _ x => (Cache.mem_both x).1
      simp only [Stm.evalWith]
      cases e : t.val vm.mem with
      | none => rw [e] at k; exact .of_dies k
      | some b =>
        rw [e] at k
        refine Goes.does (s := 0) k (p := vm.pc + (flat (t.comp C).1).length) fun w ⟨tw, m, Hw, eb⟩ => ⟨tw, ?_⟩
        have A2 := A'.right
        have T2 : o.There prog (vm.pc + (flat (t.comp C).1).length) (Code.orElse (t.comp C).2.2 (s.comp (t.comp C).2.1).1) := T'
        rw [← tw.pc] at A2 T2
        rw [← Nat.add_assoc, ← tw.pc]
        rcases orElse_cases (t.comp C).2.2 s (t.comp C).2.1 with ⟨r, c, rfl, hc, eq⟩ | eq
        · -- The check of a refusal: one jump.
          rw [eq] at A2 T2 ⊢
          have j := jump_goes (h := h) P c _ tw.size A2.head
          rw [Cond.not?_on hc, eb] at j
          cases b with
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ite_false] at j
            exact j.weaken (Nat.zero_le _) fun u ⟨a, b, q⟩ => ⟨a, b.trans m, by rw [q]; exact Hw.sub sub1⟩
          | false =>
            obtain ⟨T3, T4⟩ := T2 _ List.mem_cons_self
            simp only [Code.len] at T3 T4
            simp only [Bool.not_false, ite_true] at j
            rw [jump_fwd _ _ (by omega)] at j
            exact j.refuses fun u ⟨a, _⟩ => ⟨a.frames, refuse_goes P r a.size (by rw [a.pc]; exact T3)⟩
        · rw [eq] at A2 T2 ⊢ short
          simp only [Code.len] at short
          have A3 : At prog w.pc (some ((t.comp C).2.2.jump (Int16.ofNat (s.comp (t.comp C).2.1).1.len)) :: (s.comp (t.comp C).2.1).1.emit (start (codes fs)) o) := A2
          have j := jump_goes (h := h) P (t.comp C).2.2 _ tw.size A3.head
          rw [eb] at j
          cases b with
          | true =>
            rw [ite_eq_left rfl, jump_fwd _ _ (by omega)] at j
            exact j.weaken (Nat.zero_le _) fun u ⟨a, b, q⟩ => ⟨by rwa [Nat.add_assoc] at a, b.trans m, by rw [q]; exact Hw.sub sub1⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false] at j
            refine Goes.does (s := 0) (j.weaken (Nat.zero_le _) fun _ x => x) (p := w.pc + 1) fun u ⟨a, b, q⟩ => ⟨a, ?_⟩
            have := ih (t.comp C).2.1 ok.2 (by omega) L1 u _ a.size ((a.frames.trans tw.frames) ▸ fr) (by rw [a.pc]; exact A3.tail) (by rw [a.pc]; exact There.inner T2)
              (by rw [b, m, q]; exact Hw)
            rw [b, m, a.pc, Nat.add_assoc] at this
            refine Does.sub this fun g hg x hx => ?_
            cases st : s.stops with
            | true =>
              cases s with
              | refuse r => cases hg
              | _ => cases st
            | false => rw [st] at hx; exact (Cache.mem_both hx).2
    | ite t a b iha ihb =>
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [Stm.comp, Code.len] at short
      have ot := ok.1.1
      have k := test_goes (h := h) P ot L sz (At.left (b := (Code.ite (t.comp C).2.2 (a.comp (t.comp C).2.1).1 (b.comp (t.comp C).2.1).1).emit (start (codes fs)) o) A) H
      have L1 := (Test.comp_fine ot.1 ot.2 L).2.1
      have A' : At prog (vm.pc + (flat (t.comp C).1).length) ((some ((t.comp C).2.2.jump (Int16.ofNat ((b.comp (t.comp C).2.1).1.len + 1))) ::
          (b.comp (t.comp C).2.1).1.emit (start (codes fs)) (o.back (1 + (a.comp (t.comp C).2.1).1.len))) ++
          (some (.ja (Int16.ofNat (a.comp (t.comp C).2.1).1.len)) :: (a.comp (t.comp C).2.1).1.emit (start (codes fs)) o)) := At.right (a := flat (t.comp C).1) A
      have T' : o.There prog (vm.pc + (flat (t.comp C).1).length) (.ite (t.comp C).2.2 (a.comp (t.comp C).2.1).1 (b.comp (t.comp C).2.1).1) := There.snd (a := .ops (t.comp C).1) T
      show Does prog h (n + 1) vm (vm.pc + ((flat (t.comp C).1).length + (1 + (b.comp (t.comp C).2.1).1.len + (1 + (a.comp (t.comp C).2.1).1.len))))
        (if a.stops then (b.comp (t.comp C).2.1).2 else if b.stops then (a.comp (t.comp C).2.1).2 else (a.comp (t.comp C).2.1).2.both (b.comp (t.comp C).2.1).2) _
      have stopped : ∀ {s : Stm} {g g' : GuestMem}, s.stops = true → s.evalWith S fs (Stm.eval S fs n) d g ≠ .ok g' := fun {s g g'} st e => by
        cases s with
        | refuse r => cases e
        | _ => cases st
      simp only [Stm.evalWith]
      cases e : t.val vm.mem with
      | none => rw [e] at k; exact .of_dies k
      | some v =>
        rw [e] at k
        refine Goes.does (s := 0) k (p := vm.pc + (flat (t.comp C).1).length) fun w ⟨tw, m, Hw, eb⟩ => ⟨tw, ?_⟩
        rw [← tw.pc] at A' T'
        have j := jump_goes (h := h) P (t.comp C).2.2 _ tw.size A'.left.head
        rw [eb] at j
        have A2 := A'.right
        simp only [List.length_cons, Code.emit_length] at A2
        have pe : vm.pc + ((flat (t.comp C).1).length + (1 + (b.comp (t.comp C).2.1).1.len + (1 + (a.comp (t.comp C).2.1).1.len))) =
          w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1) + (a.comp (t.comp C).2.1).1.len := by rw [tw.pc]; omega
        rw [pe]
        cases v with
        | true =>
          rw [ite_eq_left rfl, jump_fwd _ _ (by omega)] at j
          refine Goes.does (s := 0) (j.weaken (Nat.zero_le _) fun _ x => x) (p := w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1)) fun u ⟨x, y, q⟩ => ⟨x, ?_⟩
          have := iha (t.comp C).2.1 ok.1.2 (by omega) L1 u o x.size ((x.frames.trans tw.frames) ▸ fr)
            (by rw [x.pc, show w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1) = w.pc + ((b.comp (t.comp C).2.1).1.len + 1) + 1 by omega]; exact A2.tail)
            (by rw [x.pc]; exact There.left T') (by rw [y, m, q]; exact Hw)
          rw [y, m, x.pc] at this
          refine Does.sub this fun g hg z hz => ?_
          split at hz
          · exact absurd hg (stopped ‹_›)
          · split at hz
            · exact hz
            · exact (Cache.mem_both hz).1
        | false =>
          simp only [Bool.false_eq_true, ite_false] at j
          refine Goes.does (s := 0) (j.weaken (Nat.zero_le _) fun _ x => x) (p := w.pc + 1) fun u ⟨x, y, q⟩ => ⟨x, ?_⟩
          have := ihb (t.comp C).2.1 ok.2 (by omega) L1 u _ x.size ((x.frames.trans tw.frames) ▸ fr) (by rw [x.pc]; exact A'.left.tail)
            (by rw [x.pc]; exact There.right T') (by rw [y, m, q]; exact Hw)
          rw [y, m, x.pc] at this
          have over : ∀ {v : VmState} {g : GuestMem} {D : Cache}, To u (w.pc + 1 + (b.comp (t.comp C).2.1).1.len) v → v.mem = g → D.Has g (regsOf v) →
              Goes prog h 0 v fun r => To v (w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1) + (a.comp (t.comp C).2.1).1.len) r ∧ r.mem = g ∧ D.Has g (regsOf r) := fun {v g D} tv mv Hv => by
            have l := ja_goes (h := h) P _ tv.size (by rw [tv.pc, show w.pc + 1 + (b.comp (t.comp C).2.1).1.len = w.pc + ((b.comp (t.comp C).2.1).1.len + 1) by omega]; exact A2.head)
            rw [tv.pc, jump_fwd _ _ (by omega)] at l
            exact l.weaken (Nat.zero_le _) fun r ⟨r1, r2, r3⟩ => ⟨by rwa [show w.pc + 1 + (b.comp (t.comp C).2.1).1.len + 1 = w.pc + 1 + ((b.comp (t.comp C).2.1).1.len + 1) by omega] at r1,
              r2.trans mv, by rw [r3]; exact Hv⟩
          cases er : b.evalWith S fs (Stm.eval S fs n) d vm.mem with
          | no => rw [er] at this; exact this
          | more => rw [er] at this; exact this
          | ok g =>
            rw [er] at this
            refine Goes.bind (t := 0) this fun v ⟨tv, mv, Hv⟩ => (over tv mv Hv).weaken (Nat.le_refl _) fun r ⟨r1, r2, r3⟩ => ⟨tv.trans r1, r2, r3.sub fun z hz => ?_⟩
            split at hz
            · exact hz
            · split at hz
              · exact absurd er (stopped ‹_›)
              · exact (Cache.mem_both hz).2
    | loop s t ih =>
      have ok0 := ok
      obtain ⟨M, e1, e2, e3, e4⟩ := loop_round C s t
      have short0 := short
      rw [e1] at A T short ⊢
      simp only [Stm.ok, Bool.and_eq_true] at ok
      simp only [round, Code.len] at short
      have LM : M.Low := L.sub e3
      have A' : At prog vm.pc (((s.comp M).1.emit (start (codes fs)) ((o.back 1).back (flat (t.comp (s.comp M).2).1).length) ++ flat (t.comp (s.comp M).2).1) ++
        [some ((t.comp (s.comp M).2).2.2.jump (Int16.ofInt (-(((s.comp M).1.len + (flat (t.comp (s.comp M).2).1).length) + 1 : Nat))))]) := A
      have ks := ih M ok.2 (by omega) LM _ _ sz fr A'.left.left (There.fst (There.body T)) (H.sub e3)
      refine ks.bind fun w g _ tw m Hw => ?_
      have Ls := Stm.comp_low s M ok.2 LM
      have k := test_goes (h := h) P ok.1 Ls tw.size (by rw [tw.pc, ← Code.emit_length (start (codes fs))]; exact A'.left.right) (by rw [m]; exact Hw)
      rw [m] at k
      cases e : t.val g with
      | none => rw [e] at k; exact .of_dies k
      | some b =>
        rw [e] at k
        refine Goes.does (s := 0) k (p := w.pc + (flat (t.comp (s.comp M).2).1).length) fun u ⟨tu, mu, Hu, eb⟩ => ⟨tu, ?_⟩
        have up : u.pc = vm.pc + ((s.comp M).1.len + (flat (t.comp (s.comp M).2).1).length) := by rw [tu.pc, tw.pc]; omega
        have hj : prog.insns[u.pc]? = some (some ((t.comp (s.comp M).2).2.2.jump (Int16.ofInt (-(((s.comp M).1.len + (flat (t.comp (s.comp M).2).1).length) + 1 : Nat))))) := by
          have := A'.right
          rw [List.length_append, Code.emit_length, ← up] at this
          exact this.head
        have j := jump_goes (h := h) P _ _ tu.size hj
        rw [eb] at j
        have pe : vm.pc + (round s t M).1.len = u.pc + 1 := by simp only [round, Code.len, up]; omega
        cases b with
        | false =>
          rw [pe]
          simp only [Bool.false_eq_true, ite_false] at j
          exact j.weaken (Nat.zero_le _) fun x ⟨a, b, q⟩ => ⟨a, b.trans mu, by rw [q]; exact Hu⟩
        | true =>
          rw [ite_eq_left rfl, up, jump_back _ _ (by omega)] at j
          -- Another round, one step of the machine later.
          refine Goes.does (s := 1) j (p := vm.pc) fun x ⟨a, b, q⟩ => ⟨a, ?_⟩
          have := again d (.loop s t) M ok0 (by rw [e2, ← e1]; exact short0) LM (vm := x) (o := o) a.size ((a.frames.trans (tu.frames.trans tw.frames)) ▸ fr)
            (by rw [a.pc, e2]; exact A) (by rw [a.pc, e2]; exact T) (by rw [b, mu, q]; exact Hu.sub e4)
          rw [b, mu, a.pc, e2] at this
          exact this
    | sys name args =>
      simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      have A' : At prog vm.pc ((flat (argsComp C 1 args).1 ++ [some (.callSyscall name)]) ++ [some (Cond.jump ⟨.ne, r0, .imm 0⟩ (Int16.ofNat (o none)))]) := by
        have A0 : At prog vm.pc (flat ((argsComp C 1 args).1 ++ [.callSyscall name]) ++ [some (Cond.jump ⟨.ne, r0, .imm 0⟩ (Int16.ofNat (o none)))]) := A
        rwa [flat_append] at A0
      have T' := There.snd T
      have k := sys_goes (h := h) P hS ok.1 ok.2 L sz A'.left H
      simp only [Stm.evalWith]
      cases es : (vals vm.mem args).bind fun vs => S name vs vm.mem with
      | none =>
        rw [es] at k
        rw [show ((vals vm.mem args).bind fun vs => (S name vs vm.mem).bind fun (r, g') => if r = 0 then some g' else none) = none by rw [← Option.bind_assoc, es]; rfl]
        exact .of_dies k
      | some x =>
        obtain ⟨r, g⟩ := x
        rw [es] at k
        rw [show ((vals vm.mem args).bind fun vs => (S name vs vm.mem).bind fun (r, g') => if r = 0 then some g' else none) = if r = 0 then some g else none by rw [← Option.bind_assoc, es]; rfl]
        have pe : vm.pc + ((Stm.sys name args).comp C).1.len = vm.pc + (flat (argsComp C 1 args).1).length + 1 + 1 := by
          simp only [Stm.comp, Code.len, flat_append, List.length_append]
          simp [flat, slots]; omega
        rw [pe]
        refine Goes.does (s := 0) k (p := vm.pc + (flat (argsComp C 1 args).1).length + 1) fun u ⟨tu, mu, ru, Hu⟩ => ⟨tu, ?_⟩
        have place : vm.pc + (Code.ops ((argsComp C 1 args).1 ++ [.callSyscall name])).len = u.pc := by
          simp only [Code.len, flat_append, List.length_append, tu.pc]; simp [flat, slots]; omega
        rw [place] at T'
        obtain ⟨g1, g2⟩ := guard_goes (h := h) P tu.size (by
          have := A'.right
          rw [List.length_append, ← Nat.add_assoc] at this
          rw [tu.pc]; exact this) T'
        by_cases z : r = 0
        · rw [ite_eq_left z]
          exact (g1 (ru.trans z)).weaken (Nat.le_refl _) fun x ⟨a, b, q'⟩ => ⟨by rw [← tu.pc]; exact a, b.trans mu, by rw [q']; exact Hu⟩
        · rw [ite_eq_right z]
          exact g2 (by rw [ru]; exact z)
    | ask name args out =>
      simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      have fl : flat ((argsComp C 1 args).1 ++ .callSyscall name :: storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out) =
          (flat (argsComp C 1 args).1 ++ [some (.callSyscall name)]) ++ flat (storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out) := by
        rw [flat_append, List.append_assoc]; rfl
      have A' : At prog vm.pc ((flat (argsComp C 1 args).1 ++ [some (.callSyscall name)]) ++ flat (storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)) := by
        have A0 : At prog vm.pc (flat ((argsComp C 1 args).1 ++ .callSyscall name :: storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)) := A
        rwa [fl] at A0
      have Lo : ((argsComp C 1 args).2.consts (6 ≤ ·)).Low := Stm.comp_low (.ask name args out) C (by simp only [Stm.ok, Bool.and_eq_true, decide_eq_true_eq]; exact ok) L
      have k := sys_goes (h := h) P hS ok.1 ok.2 L sz A'.left H
      simp only [Stm.evalWith]
      cases es : (vals vm.mem args).bind fun vs => S name vs vm.mem with
      | none =>
        rw [es] at k
        rw [show ((vals vm.mem args).bind fun vs => (S name vs vm.mem).bind fun (r, g') => g'.store .b8 (.ofNat out) r) = none by rw [← Option.bind_assoc, es]; rfl]
        exact .of_dies k
      | some x =>
        obtain ⟨r, g⟩ := x
        rw [es] at k
        rw [show ((vals vm.mem args).bind fun vs => (S name vs vm.mem).bind fun (r, g') => g'.store .b8 (.ofNat out) r) = g.store .b8 (.ofNat out) r by rw [← Option.bind_assoc, es]; rfl]
        have pe : vm.pc + ((Stm.ask name args out).comp C).1.len = vm.pc + (flat (argsComp C 1 args).1).length + 1 + (flat (storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)).length := by
          show vm.pc + (flat ((argsComp C 1 args).1 ++ .callSyscall name :: storeResult ((argsComp C 1 args).2.consts (6 ≤ ·)) out)).length = _
          rw [fl]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [pe]
        refine Goes.does (s := 0) k (p := vm.pc + (flat (argsComp C 1 args).1).length + 1) fun u ⟨tu, mu, ru, Hu⟩ => ⟨tu, ?_⟩
        rw [← tu.pc]
        have e := storeResult_leaves (R := regsOf u) Hu out
        rw [show regsOf u r0 = r from ru, ← mu] at e
        rw [← mu]
        refine raw_does P (storeResult_plain Lo out) tu.size (by
          have := A'.right
          rw [List.length_append, ← Nat.add_assoc] at this
          rw [tu.pc]; exact this) _ Lo _ ?_
        cases es' : u.mem.store .b8 (.ofNat out) r with
        | none => rw [es'] at e; exact e
        | some g' =>
          rw [es'] at e
          obtain ⟨R', e1, e2⟩ := e
          refine ⟨R', e1, fun y hy => ?_⟩
          obtain ⟨-, six, v, hv⟩ := Cache.mem_consts (p := (6 ≤ ·)) hy
          have := Hu y hy
          rw [hv] at this ⊢
          rw [e2 y.1 (of_decide_eq_true six)]; exact this
    | call f =>
      simp only [Stm.evalWith]
      have A' : At prog vm.pc (flat C.renew ++ (some (.callImm (start (codes fs) f)) :: [some (Cond.jump ⟨.ne, r0, .imm 0⟩ (Int16.ofNat (o none)))])) := A
      have T' := There.snd (There.snd T)
      have k := renew_goes (h := h) P sz H A'.left
      refine Goes.does (s := 0) k (p := vm.pc + (flat C.renew).length) fun w ⟨tw, m, nine⟩ => ⟨tw, ?_⟩
      have A2 := A'.right
      rw [← tw.pc] at A2
      have hi : prog.insns[w.pc]? = some (some (.callImm (start (codes fs) f))) := A2.head
      have pe : vm.pc + ((Stm.call f).comp C).1.len = w.pc + 1 + 1 := by simp only [Stm.comp, Code.len, tw.pc]; omega
      have place : vm.pc + (Code.ops C.renew).len + (Code.call f).len = w.pc + 1 := by simp only [Code.len, tw.pc]
      rw [place] at T'
      rw [pe]
      have frw : w.frames.size = d := by rw [tw.frames]; exact fr
      by_cases hd : d < 63
      · rw [ite_eq_left hd]
        cases hf : fs[f]? with
        | none =>
          -- A function that is not there would start where the text ends.
          have e : start (codes fs) f = prog.numSlots := by
            have hl : fs.length ≤ f := by simpa using hf
            rw [P.slots]
            simp only [start, text, List.length_flatMap]
            rw [List.take_of_length_le (by simpa [codes] using hl)]
            congr 1
            exact List.map_congr_left fun c _ => (Code.whole_length _ c).symm
          refine .of_dies fun n => Dies.step ?_ n
          rcases ready (h := h) P.size hi with ⟨v, e⟩ | k'
          · exact ⟨_, v, e, by decide⟩
          · simp only [stepInsn, k', ite_false]
            rw [ite_eq_left (by simp [e])]
            exact ⟨_, _, rfl, by decide⟩
        | some b =>
          obtain ⟨Af, -, hs, shb⟩ := P.at_ (codes_get hf)
          have okb : b.ok = true := List.all_eq_true.mp P.ok b (List.mem_of_getElem? hf)
          have shb : (b.comp .start).1.len < 32767 := by simp only [Code.size, Stm.fn, Code.len] at shb; omega
          obtain ⟨i0, l0, h0⟩ := (b.fn f).emit_head (start (codes fs)) (b.fn f).out [some .exit] ⟨_, _, rfl⟩
          have hns : prog.insns[start (codes fs) f]!.isNone = false := by
            rw [h0] at Af
            rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Af.head]; rfl
          have enter : Goes prog h 1 w fun x => x.regs.size = 11 ∧ x.pc = start (codes fs) f ∧
              x.frames = w.frames.push ⟨w.getReg 6, w.getReg 7, w.getReg 8, w.getReg 9, w.getReg 10, w.pc + 1⟩ ∧ x.mem = w.mem ∧ x.getReg 9 = heapStart := by
            refine Goes.step ((ready P.size hi).imp_right fun k' => ?_)
            simp only [stepInsn, k', ite_false]
            rw [ite_eq_right (by simp only [hns, Bool.or_false, decide_eq_true_eq]; omega),
              ite_eq_right (by rw [P.depth]; show ¬ w.frames.size + 1 ≥ 64; omega)]
            refine ⟨_, rfl, set_size _ tw.size _ _, rfl, rfl, rfl, ?_⟩
            refine (get_set _ tw.size 10 9 _ (by decide)).trans ?_
            rw [ite_eq_right (by decide)]; exact nine
          -- The body has one round less to go, and the call itself was a step.
          have body := fun (x : VmState) (q : x.regs.size = 11 ∧ x.pc = start (codes fs) f ∧
              x.frames = w.frames.push ⟨w.getReg 6, w.getReg 7, w.getReg 8, w.getReg 9, w.getReg 10, w.pc + 1⟩ ∧ x.mem = w.mem ∧ x.getReg 9 = heapStart) =>
            fn_does (h := h) (n := n) (r := b.eval S fs n (d + 1) vm.mem) P hf q.1 q.2.1 (.inr q.2.2.2.2) fun {y o'} y1 y2 y3 y4 y5 y6 => by
              have := again (d + 1) b .start okb shb .start (vm := y) (o := o') y1 (by rw [y2, q.2.2.1]; simp [frw]) y4 y5 y6
              rwa [y3, q.2.2.2.1, m] at this
          have after := fun (u : VmState) (tu : To w (w.pc + 1) u) => guard_goes (h := h) P (vm := u) (o := o) tu.size (by rw [tu.pc]; exact A2.tail) (by rw [tu.pc]; exact T')
          show Does prog h (n + 1) w (w.pc + 1 + 1) .start (b.eval S fs n (d + 1) vm.mem)
          cases er : b.eval S fs n (d + 1) vm.mem with
          | ok g =>
            simp only [er] at body
            refine (Goes.bind (t := 0) enter fun x q => Goes.bind (t := 0) (body x q) fun y ⟨y1, y2, y3, y4, y5⟩ =>
              Goes.bind (t := 0) (exit_goes P y1 (y2.trans q.2.2.1) y5) fun u ⟨tu, mu, zu, nu⟩ => ?_).weaken (Nat.zero_le _) fun _ x => x
            exact ((after u tu).1 (zu.trans y4)).weaken (Nat.le_refl _) fun v ⟨tv, mv, qv⟩ => ⟨by rw [← tu.pc]; exact tu.trans tv, mv.trans (mu.trans y3),
              heap_has (by rw [qv]; exact nu.trans nine) rfl⟩
          | no =>
            simp only [er] at body
            exact enter.leads.bind fun x q => (body x q).bind fun y ⟨y1, y2, y5, y4⟩ =>
              (exit_goes P y1 (y2.trans q.2.2.1) y5).leads.bind fun u ⟨tu, _, zu, _⟩ =>
                ((after u tu).2 (by rw [zu]; exact y4)).bind fun v ⟨v1, v2, v3, v4⟩ => Goes.leads (Goes.here ⟨v1, v2.trans tu.frames, v3, v4⟩)
          | more =>
            simp only [er] at body
            exact enter.dies fun x q => by rw [Nat.add_sub_cancel]; exact body x q
      · rw [ite_eq_right hd]
        refine .of_dies fun n => Dies.step ?_ n
        rcases ready (h := h) P.size hi with ⟨v, e⟩ | k'
        · exact ⟨_, v, e, by decide⟩
        · simp only [stepInsn, k', ite_false]
          split
          · exact ⟨_, _, rfl, by decide⟩
          · rw [ite_eq_left (by rw [P.depth]; show w.frames.size + 1 ≥ 64; omega)]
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
    | .ok g => ∀ k, (∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∨ ∃ v, Accepts prog h k vm v ∧ v.mem = g
    | .no => ∀ k v, ¬ Accepts prog h k vm v
    | .more => Dies prog h n vm := by
  have s0 : vm.pc = start (codes fs) 0 := by rw [V.pc]; simp [start]
  have okm := List.all_eq_true.mp P.ok m (List.mem_of_getElem? hm)
  have sh : (m.comp .start).1.len < 32767 := by have := (P.at_ (codes_get hm)).2.2.2; simp only [Code.size, Stm.fn, Code.len] at this; omega
  have k := fn_does (h := h) (n := n) (r := m.eval S fs n 0 vm.mem) P hm V.size s0 (.inl rfl) fun {y o'} y1 y2 y3 y4 y5 y6 => by
    have := m.does P hS n 0 .start okm sh .start (vm := y) (o := o') y1 (by rw [y2, V.frames]; rfl) y4 y5 y6
    rwa [y3] at this
  -- The `exit` of the entry ends the run.
  have last : ∀ {w : VmState}, w.frames = #[] → prog.insns[w.pc]? = some (some .exit) → ∀ i, (∃ v, runFuel prog h i w = .halt .outOfCompute v) ∨
      ∃ v, runFuel prog h i w = .halt .ok v ∧ v.mem = w.mem ∧ v.getReg 0 = w.getReg 0 := fun {w} f hx i => by
    cases i with
    | zero => exact .inl ⟨_, rfl⟩
    | succ i =>
      rcases ready (h := h) P.size hx with ⟨v, e⟩ | k'
      · exact .inl ⟨v, by simp only [runFuel, e]⟩
      · refine .inr ⟨{ w with cu := w.cu - 1 }, ?_, rfl, rfl⟩
        simp only [runFuel, stepInsn, k', ite_false]
        rw [ite_eq_right (by rw [f]; simp)]
  cases e : m.eval S fs n 0 vm.mem with
  | more => rw [e] at k; exact k
  | no =>
    rw [e] at k
    intro j v ⟨a, z⟩
    rcases k j with n | ⟨i, w, _, ⟨_, w2, w3, w4⟩, e⟩
    · exact n v a
    · rw [e] at a
      rcases last (w2.trans V.frames) w3 i with ⟨u, o⟩ | ⟨u, o, _, q⟩
      · rw [o] at a; cases a
      · rw [o] at a; cases a; exact w4 (q.symm.trans z)
  | ok g =>
    rw [e] at k
    intro j
    rcases k j with o | ⟨i, w, _, ⟨_, w2, w3, w4, w5⟩, e⟩
    · exact .inl o
    · rcases last (w2.trans V.frames) w5 i with ⟨u, o⟩ | ⟨u, o, mu, q⟩
      · exact .inl ⟨u, e.trans o⟩
      · exact .inr ⟨u, ⟨e.trans o, q.trans w4⟩, mu.trans w3⟩

/-- **Success is meaning.** When the machine ends a program of statements with success, its entry has a meaning, and that is the memory it ends with. -/
theorem accepted {S : Runtime} (P : Loaded prog fs) (hS : Answers h S) {m : Stm} (hm : fs[0]? = some m) {vm v : VmState} (V : Entry vm) {k : Nat}
    (e : Accepts prog h k vm v) : m.eval S fs k 0 vm.mem = .ok v.mem := by
  have d := entry_does (h := h) P hS hm V k
  cases r : m.eval S fs k 0 vm.mem with
  | no => rw [r] at d; exact absurd e (d k v)
  | more => rw [r] at d; exact absurd e.1 (d k (Nat.le_refl _) v)
  | ok g =>
    rw [r] at d
    rcases d k with ⟨w, o⟩ | ⟨w, o, mw⟩
    · rw [e.1] at o; cases o
    · have := e.1.symm.trans o.1; cases this; rw [mw]

/-- **Meaning is success.** When the entry has a meaning, the machine ends with success in that memory, or runs out of units. -/
theorem taken {S : Runtime} (P : Loaded prog fs) (hS : Answers h S) {m : Stm} (hm : fs[0]? = some m) {vm : VmState} (V : Entry vm) {n : Nat} {g : GuestMem}
    (e : m.eval S fs n 0 vm.mem = .ok g) (k : Nat) :
    (∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∨ ∃ v, Accepts prog h k vm v ∧ v.mem = g := by
  have d := entry_does (h := h) P hS hm V n
  rw [e] at d
  exact d k

#assert_std_axioms Stm.does accepted taken

end
end SolanaLift.Vault
