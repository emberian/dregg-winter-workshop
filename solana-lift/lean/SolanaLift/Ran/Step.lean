-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Memory
import SolanaLift.Refine.Run
import SolanaLift.Cpi.Layout
import SolanaLift.Vault.Progress

/-!
# A step of the specification is a step of trjitt's machine

`SolanaLift.Refine.Step` shows that what trjitt's machine does, the specification's does. Here is the other way, for memories with the accounts in one copied buffer: when `Svm.step` goes on, exits or comes to a call of
the runtime, so does trjitt's machine, from any state that is the same but for more units (`SameVm`), and the states stay the same (`step_back`).

The forward direction says nothing where trjitt's machine stops at an access or at the target of a call. `stops` shows that the specification stops there too: what `Svm.Memory.translate` lets through is in a region, where
trjitt loads and stores as well. For the instructions themselves two things have to be known of the program beside `ProgRel`, which speaks only of the slots that trjitt decoded: `Whole`, that the second half of an `lddw` is
no instruction for the specification either, and that each call within the program goes to an instruction.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt

set_option autoImplicit false

/-- **The text has no slot that the machines read differently**: where trjitt has no instruction the specification has none, and a call within the program is of an instruction. -/
structure Whole (prog : Sbpf.VerifiedProgram) (p : Svm.Program) : Prop where
  tails : ∀ pc : Nat, prog.insns[pc]? = some none → p.instrAt pc = none
  calls : ∀ pc tgt : Nat, prog.insns[pc]? = some (some (.callImm tgt)) → ∃ i, prog.insns[tgt]? = some (some i)

/-- `Whole` as a function to `Bool`. -/
def wholeB (prog : Sbpf.VerifiedProgram) (p : Svm.Program) : Bool :=
  (List.range prog.insns.size).all fun pc => match prog.insns[pc]? with
    | some none => (p.instrAt pc).isNone
    | some (some (.callImm tgt)) => match prog.insns[tgt]? with
      | some (some _) => true
      | _ => false
    | _ => true

theorem wholeB_sound {prog : Sbpf.VerifiedProgram} {p : Svm.Program} (h : wholeB prog p = true) : Whole prog p := by
  have at_ : ∀ (pc : Nat) x, prog.insns[pc]? = some x → _ := fun pc x e => List.all_eq_true.mp h pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp e).1)
  constructor
  · intro pc e
    have k := at_ pc _ e
    simp only [e, Option.isNone_iff_eq_none] at k
    exact k
  · intro pc tgt e
    have k := at_ pc _ e
    simp only [e] at k
    split at k
    · exact ⟨_, ‹_›⟩
    · cases k

/-! ## Memories -/

section
variable {m m' : Svm.Memory} {c : Svm.MemCfg}

theorem guest_rel (o : One m) (l : Lower c) : Refine.MemRel c (guest m) m := by
  have s1 := o.roSize; have s2 := o.stackSize; have s3 := o.heapSize; have s4 := o.inputSize
  have w : ∀ (v : UInt64) (b : ByteArray) (x : Bool), b.size + 8 ≤ 2 ^ 32 → Refine.Window ⟨v, b, x⟩ v 0 b := fun v b x h =>
    ⟨by simp, by simp, by omega, fun i _ => by simp⟩
  have s2' : m.stack.size = 262144 := s2
  refine .single ⟨0, ?_⟩ (w _ _ _ (by omega)) rfl (by omega) (w _ _ _ s3) rfl rfl o.region rfl rfl rfl (Nat.le_refl _) rfl (by show (inputOf_ m).size ≤ _; omega)
  rw [l.ro]; exact w _ _ _ s1

theorem One.of_shape (o : One m) (h : Cpi.Shape m' m) : One m' := by
  obtain ⟨b, e⟩ := o.input
  have k := h.input
  rw [e] at k
  have n : m'.input.size = 1 := by simpa using congrArg Array.size k
  obtain ⟨r, hr⟩ : ∃ r, m'.input = #[r] := Array.size_eq_one_iff.mp n
  rw [hr] at k
  obtain ⟨v, d, a, w, hb⟩ := r
  simp only [List.map_toArray, List.map_cons, List.map_nil, Cpi.meta_, Array.mk.injEq, List.cons.injEq, and_true, Prod.mk.injEq] at k
  have hi : (inputOf_ m').size = (inputOf_ m).size := by
    unfold inputOf_; rw [hr, e]; simp; simp_all
  refine ⟨⟨d, by rw [hr]; simp_all⟩, by rw [h.rodata]; exact o.roSize, by rw [h.stack]; exact o.stackSize, by rw [h.heap]; exact o.heapSize, by rw [hi]; exact o.inputSize⟩

/-- The input of a memory of the same shape is as long. -/
theorem One.input_size (o : One m) (h : Cpi.Shape m' m) : (inputOf_ m').size = (inputOf_ m).size := by
  have k := h.input
  rw [o.region, (o.of_shape h).region] at k
  simp only [List.map_toArray, List.map_cons, List.map_nil, Cpi.meta_, Array.mk.injEq, List.cons.injEq, and_true, Prod.mk.injEq] at k
  exact k.2.1

theorem same_bytes {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  simp only [ByteArray.get!] at this
  rwa [getElem!_pos a.data i h1, getElem!_pos b.data i h2] at this

/-- A memory of trjitt's that is related to `m'` and laid out as before is `guest m'`. -/
theorem guest_of {g : Sbpf.GuestMem} (o : One m) (h : Cpi.Shape m' m) (r : Refine.MemRel c g m') (y : Sbpf.ExtMemLayoutEq (guest m) g) : g = guest m' := by
  have o' := o.of_shape h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, -⟩ := y
  have one : ∀ {x : Sbpf.MemRegion} {v : UInt64} {k : Nat} {b : ByteArray}, Refine.Window x v k b → x.data.size = b.size → x.data = b := fun {x v k b} w e => by
    have f := w.fits
    obtain rfl : k = 0 := by omega
    exact same_bytes e fun i hi => by rw [w.bytes i hi, Nat.zero_add]
  obtain ⟨k, ro⟩ := r.rodata
  have e1 : g.rodata.data = m'.rodata := one ro (a11.symm.trans h.rodata.symm)
  have e2 : g.stack.data = m'.stack := one r.stack (a2.symm.trans h.stack.symm)
  have e3 : g.heap.data = m'.heap := one r.heap (a8.symm.trans h.heap.symm)
  have n : m'.input.size = 1 := by rw [o'.region]; rfl
  have e4 : g.input.data = inputOf_ m' := by
    have q := (r.input 0 (by omega)).data
    rw [Refine.inputAt_zero] at q
    rw [q]; simp only [inputOf_, Array.getElem?_eq_getElem (show 0 < m'.input.size by omega)]; rfl
  have e5 : g.extRegions = #[] := Array.size_eq_zero_iff.mp (by have := r.count; omega)
  obtain ⟨⟨v1, d1, w1⟩, ⟨v2, d2, w2⟩, ⟨v3, d3, w3⟩, ⟨v4, d4, w4⟩, x⟩ := g
  simp only [guest] at *
  subst a1 a3 a4 a6 a7 a9 a10 a12 e1 e2 e3 e4 e5
  rfl

theorem sz_eq (w : Sbpf.MemWidth) : (Refine.memSz w).bytes = size w := by cases w <;> rfl

theorem load_there (o : One m) (l : Lower c) {w : Sbpf.MemWidth} {a : UInt64} {q : Svm.Loc} (h : m.translate c a (Refine.memSz w).bytes false = some q) : ∃ v, (guest m).load w a = some v := by
  rw [sz_eq] at h
  exact ⟨_, load_word (guest_flat o) (translate_reads o l h (size_pos w).1).1⟩

theorem store_there (o : One m) (l : Lower c) {w : Sbpf.MemWidth} {a : UInt64} {q : Svm.Loc} (h : m.translate c a (Refine.memSz w).bytes true = some q) (v : UInt64) : ∃ g, (guest m).store w a v = some g := by
  rw [sz_eq] at h
  refine store_some (guest_flat o) v (translate_reads o l h (size_pos w).1).1 ?_
  obtain ⟨r, e, -, k, -⟩ := translate_there o l h (size_pos w).1
  have k := k rfl
  rw [e]
  cases hq : q.region <;> rw [hq] at r k <;> simp only [baseOf]
  · exact absurd rfl r
  · exact absurd rfl k
  all_goals omega
end

/-! ## Units -/

/-- What a step leaves, with `u` units. -/
def withUnits (u : Int64) : Sbpf.StepOutcome → Sbpf.StepOutcome
  | .cont v => .cont { v with cu := u }
  | .halt c v => .halt c { v with cu := u }

/-- **What a step does depends on the units only in whether there are any**, away from a call of the runtime. -/
theorem stepInsn_units {prog : Sbpf.VerifiedProgram} (h : Sbpf.SyscallHandler) {j : Sbpf.VmState} {u : Int64} (h1 : ¬ j.cu ≤ 0) (h2 : ¬ u ≤ 0) (ns : ∀ key, ¬ Refine.AtSyscall prog j key) :
    Sbpf.stepInsn prog h j = withUnits (j.cu - 1) (Sbpf.stepInsn prog h { j with cu := u }) := by
  unfold Sbpf.stepInsn
  rw [ite_eq_right h1, ite_eq_right (show ¬ ({ j with cu := u } : Sbpf.VmState).cu ≤ 0 from h2)]
  dsimp only
  by_cases o : j.pc ≥ prog.numSlots
  · rw [ite_eq_left o, ite_eq_left o]; rfl
  rw [ite_eq_right o, ite_eq_right o]
  cases hi : prog.insns[j.pc]! with
  | none => rfl
  | some i =>
    have gr : ∀ (x : Int64) r, ({ j with cu := x } : Sbpf.VmState).getReg r = j.getReg r := fun _ _ => rfl
    cases i <;> simp only [gr]
    case callSyscall key =>
      refine absurd ?_ (ns key)
      unfold Refine.AtSyscall
      rw [getElem!_def] at hi
      cases e : prog.insns[j.pc]? with
      | none => rw [e] at hi; cases hi
      | some y => rw [e] at hi; exact congrArg some hi
    all_goals first
      | rfl
      | (repeat' split) <;> rfl

/-! ## Where trjitt's machine stops -/

/-- The target of a call through a register that trjitt refuses, the specification refuses. -/
theorem callx_refused {prog : Sbpf.VerifiedProgram} {p : Svm.Program} (P : Refine.ProgRel prog p) {v : UInt64} (h : v < prog.cfg.textVaddr ∨ (v - prog.cfg.textVaddr).toNat / 8 ≥ prog.numSlots) :
    (v >>> 32).toNat ≠ 1 ∨ ((v &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8 ≥ p.text.size := by
  have hE := P.textEnd
  rw [P.slots]
  rw [P.textVaddr] at h
  obtain ⟨hi, lo⟩ := low_part v
  have hV := v.toNat_lt
  have hT : (UInt64.ofNat p.textOff).toNat = p.textOff := by rw [UInt64.toNat_ofNat']; omega
  have hB : (0x100000000 + UInt64.ofNat p.textOff).toNat = 2 ^ 32 + p.textOff := by
    rw [UInt64.toNat_add, hT, show (0x100000000 : UInt64).toNat = 2 ^ 32 from rfl]; omega
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, hB] at h
  rw [hi, UInt64.toNat_sub, lo, hT]
  omega

section
variable {prog : Sbpf.VerifiedProgram} {p : Svm.Program}

theorem gapless (P : Refine.ProgRel prog p) (L : Lower p.memCfg) : prog.cfg.enableStackFrameGaps = false := P.gaps.trans L.gaps

/-- **Where trjitt's machine stops at an access or a call, so does the specification's.** -/
theorem stops (P : Refine.ProgRel prog p) (W : Whole prog p) (L : Lower p.memCfg) {h : Sbpf.SyscallHandler} {j v : Sbpf.VmState} {s : Svm.VmState} (one : One s.mem) (rel : Refine.StateRel p j s)
    (mem : j.mem = guest s.mem) (ns : ∀ key, ¬ Refine.AtSyscall prog j key) {c : Sbpf.ExitCode} (e : Sbpf.stepInsn prog h j = .halt c v)
    (bad : c = .accessViolation ∨ c = .invalidCallTarget ∨ c = .syscallAbort) : ∃ f s', Svm.step p s = .fault f s' := by
  have good : ∀ {x : Sbpf.ExitCode} {a b : Sbpf.VmState}, Sbpf.StepOutcome.halt x a = .halt c b → x ≠ .accessViolation → x ≠ .invalidCallTarget → x ≠ .syscallAbort → False := fun e a b d => by
    cases e; exact bad.elim a fun k => k.elim b d
  rcases hcu : s.cu with _ | n
  · exact ⟨.exceededMaxInstructions, s, by unfold Svm.step; rw [hcu]⟩
  have hpos : ¬ j.cu ≤ 0 := fun h => by rw [rel.cu_le_zero] at h; omega
  have h1 := rel.charge hcu
  by_cases hover : j.pc ≥ prog.numSlots
  · simp only [Sbpf.stepInsn, hpos, hover, ite_true, ite_false] at e
    exact (good e nofun nofun nofun).elim
  have hlt : j.pc < prog.insns.size := by rw [P.size]; omega
  cases ho : prog.insns[j.pc]? with
  | none => exact absurd ho (by simp [hlt])
  | some o =>
  cases o with
  | none =>
    have t := W.tails _ ho
    rw [rel.pc] at t
    unfold Svm.step; rw [hcu]
    dsimp only
    unfold Svm.Program.instrAt at t
    cases hw : p.text[s.pc]? with
    | none => exact ⟨_, _, rfl⟩
    | some w => rw [hw] at t; simp only [Option.bind_some] at t; simp only [t]; exact ⟨_, _, rfl⟩
  | some i =>
  obtain ⟨x, hx, hl⟩ := P.lifts j.pc i ho
  rw [rel.pc] at hx
  rw [Refine.svm_step_instr hcu hx]
  suffices k : ∃ f, Svm.exec p s.toMachine x = .fault f by
    obtain ⟨f, k⟩ := k; rw [k]; exact ⟨_, _, rfl⟩
  have gl := gapless P L
  have ld : ∀ w a, (guest s.mem).loadWithCfg prog.cfg w a = (guest s.mem).load w a := fun w a => by simp [Sbpf.GuestMem.loadWithCfg, gl]
  have st : ∀ w a v, (guest s.mem).storeWithCfg prog.cfg w a v = (guest s.mem).store w a v := fun w a v => by simp [Sbpf.GuestMem.storeWithCfg, gl]
  cases i <;> simp only [Sbpf.stepInsn, hpos, hover, ite_false, Refine.getElem!_of_getElem? ho, Sbpf.Insn.slots] at e
  case ldx w dst src off =>
    obtain ⟨d', s', hd, hs', rfl⟩ := hl
    rw [h1.getReg hs', Refine.sx16_off, mem, ld] at e
    split at e
    · rename_i no
      simp only [Svm.exec]
      split
      · exact ⟨_, rfl⟩
      · rename_i q t
        obtain ⟨v, k⟩ := load_there one L t
        rw [k] at no; cases no
    · cases e
  case stx w dst src off =>
    obtain ⟨d', s', hd, hs', rfl⟩ := hl
    rw [h1.getReg hd, Refine.sx16_off, mem, st] at e
    split at e
    · rename_i no
      simp only [Svm.exec, Cpi.growForWrite_flat _ L.vas]
      split
      · exact ⟨_, rfl⟩
      · rename_i q t
        obtain ⟨v, k⟩ := store_there one L t _
        rw [k] at no; cases no
    · cases e
  case stImm w dst off imm =>
    obtain ⟨d', hd, rfl⟩ := hl
    rw [h1.getReg hd, Refine.sx16_off, mem, st] at e
    split at e
    · rename_i no
      simp only [Svm.exec, Cpi.growForWrite_flat _ L.vas]
      split
      · exact ⟨_, rfl⟩
      · rename_i q t
        obtain ⟨v, k⟩ := store_there one L t _
        rw [k] at no; cases no
    · cases e
  case callSyscall key => exact absurd ho (ns key)
  case callImm tgt =>
    obtain ⟨i, hi⟩ := W.calls _ _ ho
    have lt : ¬ tgt ≥ prog.numSlots := by rw [← P.size]; have := (Array.getElem?_eq_some_iff.mp hi).1; omega
    simp only [lt, decide_false, Refine.getElem!_of_getElem? hi, Option.isNone_some, Bool.or_self, Bool.false_eq_true, ite_false] at e
    split at e
    · exact (good e nofun nofun nofun).elim
    · cases e
  case callReg r =>
    obtain ⟨d, sr, imm, rfl, hr10, hrv⟩ := hl
    have hv := fun (q : Svm.Reg) (hq : q.val = r.toNat) => (h1.getReg (Refine.reg_of_val (q := q) hq (by omega))).symm
    split at e
    · exact (good e nofun nofun nofun).elim
    simp only [Svm.exec, Refine.pushFrame_eq]
    by_cases full : s.frames.length + 1 ≥ Svm.maxCallDepth
    · rw [ite_eq_left full]; exact ⟨_, rfl⟩
    rw [ite_eq_right full]
    generalize hw : Sbpf.VmState.getReg _ r = w at e hv
    have no : w < prog.cfg.textVaddr ∨ (w - prog.cfg.textVaddr).toNat / 8 ≥ prog.numSlots := by
      split at e
      · exact .inl ‹_›
      · split at e
        · exact .inr ‹_›
        · cases e
    have k := callx_refused P no
    dsimp only
    by_cases f1 : p.version.callxUsesSrcReg = true
    · simp only [f1, ite_true] at hrv ⊢
      rw [hv sr hrv.symm, ite_eq_left k]; exact ⟨_, rfl⟩
    · by_cases f2 : p.version.callxUsesDstReg = true
      · simp only [f1, f2, ite_true, ite_false, Bool.false_eq_true] at hrv ⊢
        rw [Refine.getReg_pushed _ _ _ (by omega), hv d hrv.symm, ite_eq_left k]; exact ⟨_, rfl⟩
      · simp only [f1, f2, ite_false, Bool.false_eq_true] at hrv ⊢
        rw [Refine.getReg_pushed _ _ _ (by simp; omega), hv ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩ hrv.symm, ite_eq_left k]; exact ⟨_, rfl⟩
  all_goals
    (repeat' split at e) <;> first | cases e; done | exact (good e nofun nofun nofun).elim

/-! ## The layout -/

/-- The state after a step has its regions where `g` has them. -/
def LaidAs (g : Sbpf.GuestMem) : Sbpf.StepOutcome → Prop
  | .cont v | .halt _ v => Sbpf.ExtMemLayoutEq g v.mem

/-- A step of trjitt's machine leaves the regions where they are. -/
theorem stepInsn_layout {h : Sbpf.SyscallHandler} {j : Sbpf.VmState} (ns : ∀ key, ¬ Refine.AtSyscall prog j key) :
    (∀ j', Sbpf.stepInsn prog h j = .cont j' → Sbpf.ExtMemLayoutEq j.mem j'.mem) ∧ ∀ c j', Sbpf.stepInsn prog h j = .halt c j' → Sbpf.ExtMemLayoutEq j.mem j'.mem := by
  suffices k : LaidAs j.mem (Sbpf.stepInsn prog h j) by
    constructor
    · intro j' e; rw [e] at k; exact k
    · intro c j' e; rw [e] at k; exact k
  have r := Sbpf.extMemLayoutEq_refl j.mem
  unfold Sbpf.stepInsn
  split
  · exact r
  split
  · exact r
  cases hi : prog.insns[j.pc]! with
  | none => exact r
  | some i =>
    cases i <;> dsimp only
    case callSyscall key =>
      refine absurd ?_ (ns key)
      unfold Refine.AtSyscall
      rw [getElem!_def] at hi
      cases e : prog.insns[j.pc]? with
      | none => rw [e] at hi; cases hi
      | some y => rw [e] at hi; exact congrArg some hi
    case stx w dst src off =>
      split
      · exact r
      · exact Sbpf.extMemLayoutEq_guestMem_storeWithCfg ‹_›
    case stImm w dst off imm =>
      split
      · exact r
      · exact Sbpf.extMemLayoutEq_guestMem_storeWithCfg ‹_›
    all_goals first
      | exact r
      | (repeat' split) <;> exact r

/-! ## The step -/

theorem units_left {u : Int64} {n : Nat} (h : ((n + 1 : Nat) : Int) ≤ u.toInt) : ¬ u ≤ 0 ∧ (n : Int) ≤ (u - 1).toInt := by
  have b := u.toInt_lt
  constructor
  · rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
  · rw [Int64.toInt_sub, Int64.toInt_one, Int.bmod_eq_of_le (by omega) (by omega)]; omega

/-- The states as `Refine` has them, once trjitt's has the specification's units. -/
theorem SameVm.rel {j : Sbpf.VmState} {s : Svm.VmState} (h : SameVm j s) (L : Lower p.memCfg) (one : One s.mem) : Refine.StateRel p { j with cu := Int64.ofInt s.cu } s where
  regs := h.regs
  reg := h.reg
  pc := h.pc
  cuSmall := by have := h.cu; have := j.cu.toInt_lt; omega
  cu := rfl
  frames := h.frames
  mem := by show Refine.MemRel _ j.mem _; rw [h.mem]; exact guest_rel one L

theorem SameVm.of_rel {v : Sbpf.VmState} {s : Svm.VmState} (r : Refine.StateRel p v s) (m : v.mem = guest s.mem) {u : Int64} (c : (s.cu : Int) ≤ u.toInt) : SameVm { v with cu := u } s :=
  ⟨r.regs, r.reg, r.pc, r.frames, m, c⟩

/-- **A step of the specification is a step of trjitt's machine**, with the same state after it and an input as long as before. Where the specification comes to a call of the runtime, trjitt's machine hands its handler the same state, one unit less and
the program counter past the call. -/
theorem step_back (P : Refine.ProgRel prog p) (W : Whole prog p) (L : Lower p.memCfg) (h : Sbpf.SyscallHandler) {j : Sbpf.VmState} {s : Svm.VmState} (one : One s.mem) (same : SameVm j s) :
    match Svm.step p s with
    | .next s' => One s'.mem ∧ (inputOf_ s'.mem).size = (inputOf_ s.mem).size ∧ ∃ j', Sbpf.stepInsn prog h j = .cont j' ∧ SameVm j' s'
    | .exit s' => One s'.mem ∧ (inputOf_ s'.mem).size = (inputOf_ s.mem).size ∧ ∃ j', Sbpf.stepInsn prog h j = .halt .ok j' ∧ SameVm j' s'
    | .syscall key s' => prog.insns[j.pc]? = some (some (.callSyscall key)) ∧ s'.mem = s.mem ∧ SameVm { j with cu := j.cu - 1, pc := j.pc + 1 } s' ∧
        Sbpf.stepInsn prog h j = match h key { j with cu := j.cu - 1, pc := j.pc + 1 } with
          | .cont v => .cont v
          | .halt c v => .halt c { v with pc := j.pc }
    | .fault _ _ => True := by
  have rel := same.rel L one
  have lay := Cpi.step_layout p L.vas (S := s) rfl
  have units := Refine.step_cu (p := p) (s := s) rfl
  rcases hcu : s.cu with _ | n
  · have : Svm.step p s = .fault .exceededMaxInstructions s := by unfold Svm.step; rw [hcu]
    rw [this]; trivial
  have sc := same.cu
  rw [hcu] at sc
  obtain ⟨h1, h1'⟩ := units_left sc
  have h2 : ¬ Int64.ofInt s.cu ≤ 0 := fun k => by
    have := rel.cu_le_zero.mp k; omega
  by_cases at_ : ∃ key, Refine.AtSyscall prog { j with cu := Int64.ofInt s.cu } key
  · obtain ⟨key, at_⟩ := at_
    obtain ⟨s', e, r, -⟩ := Refine.syscallRefines prog p _ s key P rel at_ (by omega)
    have m : s'.mem = s.mem := by
      obtain ⟨x, hx, src, rfl, -⟩ := P.lifts _ _ at_
      rw [show ({ j with cu := Int64.ofInt s.cu } : Sbpf.VmState).pc = s.pc from same.pc] at hx
      rw [Refine.svm_step_instr hcu hx] at e
      simp only [Svm.exec] at e
      (repeat' split at e) <;> cases e <;> rfl
    have c := units.2 key s' e
    rw [e]
    have at_ : prog.insns[j.pc]? = some (some (.callSyscall key)) := at_
    refine ⟨at_, m, ⟨r.regs, r.reg, r.pc, r.frames, ?_, ?_⟩, ?_⟩
    · show j.mem = _; rw [m, same.mem]
    · show (s'.cu : Int) ≤ (j.cu - 1).toInt; rw [show s'.cu = n by omega]; exact h1'
    · have lt : ¬ j.pc ≥ prog.numSlots := by rw [← P.size]; have := (Array.getElem?_eq_some_iff.mp at_).1; omega
      simp only [Sbpf.stepInsn, h1, lt, ite_false, Refine.getElem!_of_getElem? at_, Sbpf.Insn.slots]
      cases h key _ <;> rfl
  · have ns : ∀ key, ¬ Refine.AtSyscall prog { j with cu := Int64.ofInt s.cu } key := fun key k => at_ ⟨key, k⟩
    have ag := Refine.step_agrees prog p h _ s P rel ns
    have st := fun c v e => stops P W L (h := h) (c := c) (v := v) one rel same.mem ns e
    have ly := stepInsn_layout (h := h) ns
    rw [stepInsn_units h h1 h2 ns]
    generalize Sbpf.stepInsn prog h { j with cu := Int64.ofInt s.cu } = o at ag st ly
    cases o with
    | cont v =>
      obtain ⟨s', e, r, -⟩ := ag
      have c := units.1 s' e
      rw [e] at lay ⊢
      have ly := ly.1 v rfl
      rw [show ({ j with cu := Int64.ofInt s.cu } : Sbpf.VmState).mem = guest s.mem from same.mem] at ly
      exact ⟨one.of_shape lay, one.input_size lay, _, rfl, .of_rel r (guest_of one lay r.mem ly) (by rw [show s'.cu = n by omega]; exact h1')⟩
    | halt c v =>
      cases c with
      | ok =>
        obtain ⟨s', e, r, -⟩ := ag
        have c : s'.cu = n := by
          unfold Svm.step at e
          rw [hcu] at e
          dsimp only at e
          split at e
          · cases e
          split at e
          · cases e
          revert e
          cases Svm.exec p s.toMachine _ <;> intro e <;> cases e
          rfl
        rw [e] at lay ⊢
        have ly := ly.2 _ v rfl
        rw [show ({ j with cu := Int64.ofInt s.cu } : Sbpf.VmState).mem = guest s.mem from same.mem] at ly
        exact ⟨one.of_shape lay, one.input_size lay, _, rfl, .of_rel r (guest_of one lay r.mem ly) (by rw [c]; exact h1')⟩
      | outOfCompute => rw [show Svm.step p s = _ from ag]; trivial
      | executionOverrun => obtain ⟨s', e, -⟩ := ag; rw [e]; trivial
      | divByZeroOrOverflow => obtain ⟨s', f, e, -⟩ := ag; rw [e]; trivial
      | callDepthExceeded => obtain ⟨s', e, -⟩ := ag; rw [e]; trivial
      | accessViolation => obtain ⟨f, s', e⟩ := st _ v rfl (by simp); rw [e]; trivial
      | invalidCallTarget => obtain ⟨f, s', e⟩ := st _ v rfl (by simp); rw [e]; trivial
      | syscallAbort => obtain ⟨f, s', e⟩ := st _ v rfl (by simp); rw [e]; trivial
end

#assert_std_axioms wholeB_sound stepInsn_units stops step_back
end SolanaLift.Ran
