-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Layout
import SolanaLift.Asm.Run

/-!
# The machine runs a tree of code as its meaning says

`A.run` is the meaning of an `A`, on registers and memory. `A.emit_good`: where the slots of a program are those
`A.emit` lays out, trjitt's machine goes from the first of them as `A.run` says (`Good`).
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (flat slots At step_at)

set_option autoImplicit false

/-! ## Meaning -/

abbrev Regs := Reg → UInt64

def Regs.set (R : Regs) (r : Reg) (v : UInt64) : Regs := fun q => if q = r then v else R q

@[simp] theorem Regs.set_self (R : Regs) (r : Reg) (v : UInt64) : R.set r v r = v := by simp [Regs.set]
theorem Regs.set_ne (R : Regs) {r q : Reg} (v : UInt64) (h : q ≠ r) : R.set r v q = R q := by simp [Regs.set, h]

/-- An instruction's offset as the machine adds it. -/
abbrev off (o : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt o.toInt)

/-- One instruction that goes on at the next. -/
def stepR (i : Insn) (R : Regs) (m : GuestMem) : Option (Regs × GuestMem) :=
  match i with
  | .alu64Imm op d c => (evalAlu64 .v3 op true (R d) (sext32To64 c)).map fun v => (R.set d v, m)
  | .alu64Reg op d r => (evalAlu64 .v3 op false (R d) (R r)).map fun v => (R.set d v, m)
  | .alu32Imm op d c => (evalAlu32 .v3 op true (R d) (sext32To64 c)).map fun v => (R.set d v, m)
  | .lddw d v => some (R.set d v, m)
  | .ldx w d r o => (m.load w (R r + off o)).map fun v => (R.set d v, m)
  | .stx w d r o => (m.store w (R d + off o) (R r)).map fun m' => (R, m')
  | .stImm w d o c => (m.store w (R d + off o) (sext32To64 c)).map fun m' => (R, m')
  | _ => none

def stepsR : List Insn → Regs → GuestMem → Option (Regs × GuestMem)
  | [], R, m => some (R, m)
  | i :: is, R, m => (stepR i R m).bind fun (R, m) => stepsR is R m

theorem stepsR_append (is js : List Insn) (R : Regs) (m : GuestMem) :
    stepsR (is ++ js) R m = (stepsR is R m).bind fun (R, m) => stepsR js R m := by
  induction is generalizing R m with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, stepsR]
    cases stepR i R m with
    | none => rfl
    | some p => simp only [Option.bind_some]; exact ih _ _

def Src.val (R : Regs) : Src → UInt64
  | .reg r => R r
  | .imm i => sext32To64 i

abbrev DenA := Regs → GuestMem → Res

def argRegs (R : Regs) (n : Nat) : List UInt64 := (List.range n).map fun i => R (.ofNat (i + 1))

def A.run (S : Runtime) (N : Nat) : A → List DenA → DenA
  | .ops is k, D => fun R m => match stepsR is R m with
    | some (R', m') => k.run S N D R' m'
    | none => .fail
  | .jcc op r s t e, D => fun R m => if evalJcc64 op (R r) (s.val R) then t.run S N D R m else e.run S N D R m
  | .jmp j, D => D.getD j fun _ _ => .fail
  | .join b k, D => k.run S N (b.run S N D :: D)
  | .loop b, D => rounds (fun x => b.run S N (x :: D)) N
  | .fail _, _ => fun _ _ => .fail
  | .exit, _ => fun R m => if R 0 = 0 then .ok m else .fail
  | .sys f n k, D => fun R m => match S f (argRegs R n) m with
    | some (v, m') => k.run S N D (R.set 0 v) m'
    | none => .fail

/-- The runs of a loop's cost, `n` rounds of it. -/
def costs (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f (costs f n)

/-- No run of the code takes more instructions, where those of the labels take `C`. -/
def A.cost (N : Nat) : A → List Nat → Nat
  | .ops is k, C => is.length + k.cost N C
  | .jcc _ _ _ t e, C => 1 + max (t.cost N C) (e.cost N C)
  | .jmp j, C => 1 + C.getD j 0
  | .join b k, C => k.cost N (b.cost N C :: C)
  | .loop b, C => costs (fun c => b.cost N (c :: C)) N
  | .fail _, _ => 3
  | .exit, _ => 1
  | .sys _ _ k, C => 1 + k.cost N C

/-- The code calls no function of the runtime. -/
def A.free : A → Bool
  | .ops _ k => k.free
  | .jcc _ _ _ t e => t.free && e.free
  | .join b k => b.free && k.free
  | .loop b => b.free
  | .sys .. => false
  | _ => true

/-! ## The machine -/

section
variable {prog : VerifiedProgram} {h : SyscallHandler} {S : Runtime}

/-- The machine is at the start of a frame that nobody called, with these registers and this memory. -/
structure Same (vm : VmState) (R : Regs) (m : GuestMem) : Prop where
  size : vm.regs.size = 11
  reg : ∀ r : Reg, r < 11 → vm.getReg r = R r
  mem : vm.mem = m
  frames : vm.frames = #[]

/-- The handler answers what `S` says and changes nothing but `r0` and the memory, or finds no units left. -/
def Answers (h : SyscallHandler) (S : Runtime) : Prop :=
  ∀ (f : UInt32) (n : Nat) (vm : VmState) (R : Regs) (m : GuestMem), n ≤ 5 → Same vm R m →
    match S f (argRegs R n) m with
    | some (v, m') => (∃ w, h f vm = .halt .outOfCompute w) ∨ ∃ w, h f vm = .cont w ∧ Same w (R.set 0 v) m' ∧ w.pc = vm.pc
    | none => ∃ c w, h f vm = .halt c w ∧ c ≠ .ok

/-- What the machine does from here on, for any number `k` of steps and any units it has: it ends as the result says, or
its units or steps were not enough. When `q` holds, `B` of both are enough. A loop that is not at its end after its
rounds has taken `M` steps. -/
def Good (prog : VerifiedProgram) (h : SyscallHandler) (q : Prop) (M B : Nat) (vm : VmState) : Res → Prop
  | .ok m => ∀ k, (∃ v, runFuel prog h k vm = .halt .ok v ∧ v.mem = m ∧ v.getReg 0 = 0) ∨
      ((∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∧ (q → k < B ∨ vm.cu.toInt < B))
  | .fail => ∀ k, (∃ c v, runFuel prog h k vm = .halt c v ∧ c ≠ .outOfCompute ∧ (c = .ok → v.getReg 0 ≠ 0)) ∨
      ((∃ v, runFuel prog h k vm = .halt .outOfCompute v) ∧ (q → k < B ∨ vm.cu.toInt < B))
  | .more => ∀ k, k ≤ M → ∃ v, runFuel prog h k vm = .halt .outOfCompute v
  | .stuck => True

variable {q : Prop}

theorem Good.mono {M M' B B' : Nat} {vm : VmState} {r : Res} (g : Good prog h q M B vm r) (hM : M' ≤ M) (hB : B ≤ B') :
    Good prog h q M' B' vm r := by
  cases r with
  | ok m => intro k; rcases g k with a | ⟨a, b⟩
            · exact .inl a
            · exact .inr ⟨a, fun x => by rcases b x with c | c <;> omega⟩
  | fail => intro k; rcases g k with a | ⟨a, b⟩
            · exact .inl a
            · exact .inr ⟨a, fun x => by rcases b x with c | c <;> omega⟩
  | more => exact fun k hk => g k (by omega)
  | stuck => trivial

theorem empty_out {vm : VmState} (hc : vm.cu ≤ 0) (k : Nat) : ∃ v, runFuel prog h k vm = .halt .outOfCompute v := by
  cases k with
  | zero => exact ⟨vm, rfl⟩
  | succ k => exact ⟨vm, by simp [runFuel, stepInsn, hc]⟩

/-- One step. -/
theorem Good.step {M B : Nat} {vm : VmState} {r : Res}
    (s : ¬ vm.cu ≤ 0 → ∃ w, stepInsn prog h vm = .cont w ∧ (vm.cu.toInt ≤ w.cu.toInt + 1) ∧ Good prog h q M B w r) :
    Good prog h q (M + 1) (B + 1) vm r := by
  have low : vm.cu ≤ 0 → vm.cu.toInt < (B + 1 : Nat) := fun hc => by
    have := Int64.le_iff_toInt_le.mp hc
    rw [show (0 : Int64).toInt = 0 from rfl] at this; omega
  by_cases hc : vm.cu ≤ 0
  · have o := empty_out (prog := prog) (h := h) hc
    cases r with
    | ok m => exact fun k => .inr ⟨o k, fun _ => .inr (low hc)⟩
    | fail => exact fun k => .inr ⟨o k, fun _ => .inr (low hc)⟩
    | more => exact fun k _ => o k
    | stuck => trivial
  · obtain ⟨w, e, hu, g⟩ := s hc
    cases r with
    | ok m =>
      intro k
      cases k with
      | zero => exact .inr ⟨⟨vm, rfl⟩, fun _ => .inl (by omega)⟩
      | succ k =>
        simp only [runFuel, e]
        rcases g k with a | ⟨a, b⟩
        · exact .inl a
        · exact .inr ⟨a, fun x => by rcases b x with c | c <;> omega⟩
    | fail =>
      intro k
      cases k with
      | zero => exact .inr ⟨⟨vm, rfl⟩, fun _ => .inl (by omega)⟩
      | succ k =>
        simp only [runFuel, e]
        rcases g k with a | ⟨a, b⟩
        · exact .inl a
        · exact .inr ⟨a, fun x => by rcases b x with c | c <;> omega⟩
    | more =>
      intro k hk
      cases k with
      | zero => exact ⟨vm, rfl⟩
      | succ k => simp only [runFuel, e]; exact g k (by omega)
    | stuck => trivial

/-- A step that ends the program. -/
theorem Good.halt {M B : Nat} {vm : VmState} {r : Res}
    (s : ¬ vm.cu ≤ 0 → ∃ c w, stepInsn prog h vm = .halt c w ∧
      match r with
      | .ok m => (c = .ok ∧ w.mem = m ∧ w.getReg 0 = 0) ∨ (c = .outOfCompute ∧ ¬ q)
      | .fail => (c ≠ .outOfCompute ∧ (c = .ok → w.getReg 0 ≠ 0)) ∨ (c = .outOfCompute ∧ ¬ q)
      | .more => c = .outOfCompute
      | .stuck => True) :
    Good prog h q M (B + 1) vm r := by
  have low : vm.cu ≤ 0 → vm.cu.toInt < (B + 1 : Nat) := fun hc => by
    have := Int64.le_iff_toInt_le.mp hc
    rw [show (0 : Int64).toInt = 0 from rfl] at this; omega
  by_cases hc : vm.cu ≤ 0
  · have o := empty_out (prog := prog) (h := h) hc
    cases r with
    | ok m => exact fun k => .inr ⟨o k, fun _ => .inr (low hc)⟩
    | fail => exact fun k => .inr ⟨o k, fun _ => .inr (low hc)⟩
    | more => exact fun k _ => o k
    | stuck => trivial
  · obtain ⟨c, w, e, g⟩ := s hc
    cases r with
    | ok m =>
      intro k
      cases k with
      | zero => exact .inr ⟨⟨vm, rfl⟩, fun _ => .inl (by omega)⟩
      | succ k =>
        simp only [runFuel, e]
        rcases g with ⟨rfl, a, b⟩ | ⟨rfl, a⟩
        · exact .inl ⟨w, rfl, a, b⟩
        · exact .inr ⟨⟨w, rfl⟩, fun x => absurd x a⟩
    | fail =>
      intro k
      cases k with
      | zero => exact .inr ⟨⟨vm, rfl⟩, fun _ => .inl (by omega)⟩
      | succ k =>
        simp only [runFuel, e]
        rcases g with ⟨a, b⟩ | ⟨rfl, a⟩
        · exact .inl ⟨c, w, rfl, a, b⟩
        · exact .inr ⟨⟨w, rfl⟩, fun x => absurd x a⟩
    | more =>
      intro k _
      cases k with
      | zero => exact ⟨vm, rfl⟩
      | succ k => simp only [runFuel, e]; exact ⟨w, by rw [show c = .outOfCompute from g]⟩
    | stuck => trivial

/-! ### Instructions -/

/-- The program is these slots, under the configuration sBPF v3 has on chain. -/
structure Loaded (prog : VerifiedProgram) (l : List (Option Insn)) : Prop where
  insns : prog.insns = l.toArray
  slots : prog.numSlots = l.length
  version : prog.version = .v3
  gaps : prog.cfg.enableStackFrameGaps = false

theorem Loaded.size {l : List (Option Insn)} (L : Loaded prog l) : prog.numSlots = prog.insns.size := by
  rw [L.slots, L.insns]; simp

theorem Same.set {vm : VmState} {R : Regs} {m : GuestMem} (s : Same vm R m) (r : Reg) (v : UInt64) (hr : r < 11) :
    Same (vm.setReg r v) (R.set r v) m where
  size := by simp only [VmState.setReg, array_set_bang_size, s.size]
  reg p hp := by
    have hn : r.toNat < 11 := UInt8.lt_iff_toNat_lt.mp hr
    by_cases e : p = r
    · subst e; rw [vmState_getReg_setReg_self _ _ _ (by rw [s.size]; exact hn)]; simp
    · rw [vmState_getReg_setReg_ne _ _ _ _ e, s.reg p hp, Regs.set_ne _ _ e]
  mem := s.mem
  frames := s.frames

theorem Same.of_eq {vm w : VmState} {R : Regs} {m : GuestMem} (s : Same vm R m) (hr : w.regs = vm.regs) (hm : w.mem = m)
    (hf : w.frames = vm.frames) : Same w R m := by
  refine ⟨by rw [hr]; exact s.size, fun r k => ?_, hm, hf.trans s.frames⟩
  rw [← s.reg r k]; simp only [VmState.getReg, hr]

/-- A straight instruction: the machine makes the step that `stepR` says, or ends with an error where it says nothing. -/
theorem stepR_good {l : List (Option Insn)} (L : Loaded prog l) {i : Insn} (ok : insnOk i = true) {vm : VmState} {R : Regs} {m : GuestMem}
    (s : Same vm R m) (hi : prog.insns[vm.pc]? = some (some i)) (hc : ¬ vm.cu ≤ 0) :
    match stepR i R m with
    | some (R', m') => ∃ w, stepInsn prog h vm = .cont w ∧ vm.cu.toInt = w.cu.toInt + 1 ∧ Same w R' m' ∧ w.pc = vm.pc + (slots i).length
    | none => ∃ c w, stepInsn prog h vm = .halt c w ∧ c ≠ .ok ∧ c ≠ .outOfCompute := by
  have hc' : 0 < vm.cu.toInt := by
    rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at hc; omega
  obtain ⟨c0, c1, c2, c3⟩ := step_at L.size hi hc'
  have rg : ∀ r : Reg, r < 11 → VmState.getReg { vm with cu := vm.cu - 1 } r = R r := s.reg
  obtain rfl : vm.mem = m := s.mem
  have cu : vm.cu.toInt = (vm.cu - 1).toInt + 1 := by rw [c3]; omega
  cases i with
  | alu64Imm op d c =>
    simp only [insnOk, decide_eq_true_eq] at ok
    simp only [stepR, stepInsn, c0, c1, c2, ite_false, L.version, rg d ok]
    cases evalAlu64 .v3 op true (R d) (sext32To64 c) with
    | none => exact ⟨_, _, rfl, by simp, by simp⟩
    | some v => exact ⟨_, rfl, cu, (s.set d v ok).of_eq rfl rfl rfl, rfl⟩
  | alu64Reg op d r =>
    simp only [insnOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [stepR, stepInsn, c0, c1, c2, ite_false, L.version, rg d ok.1, rg r ok.2]
    cases evalAlu64 .v3 op false (R d) (R r) with
    | none => exact ⟨_, _, rfl, by simp, by simp⟩
    | some v => exact ⟨_, rfl, cu, (s.set d v ok.1).of_eq rfl rfl rfl, rfl⟩
  | alu32Imm op d c =>
    simp only [insnOk, decide_eq_true_eq] at ok
    simp only [stepR, stepInsn, c0, c1, c2, ite_false, L.version, rg d ok]
    cases evalAlu32 .v3 op true (R d) (sext32To64 c) with
    | none => exact ⟨_, _, rfl, by simp, by simp⟩
    | some v => exact ⟨_, rfl, cu, (s.set d v ok).of_eq rfl rfl rfl, rfl⟩
  | lddw d v =>
    simp only [insnOk, decide_eq_true_eq] at ok
    simp only [stepR, stepInsn, c0, c1, c2, ite_false]
    exact ⟨_, rfl, cu, (s.set d v ok).of_eq rfl rfl rfl, rfl⟩
  | ldx w d r o =>
    simp only [insnOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [stepR, stepInsn, c0, c1, c2, ite_false, GuestMem.loadWithCfg, L.gaps, Bool.not_false, ite_true, rg r ok.2]
    cases vm.mem.load w (R r + off o) with
    | none => exact ⟨_, _, rfl, by simp, by simp⟩
    | some v => exact ⟨_, rfl, cu, (s.set d v ok.1).of_eq rfl rfl rfl, rfl⟩
  | stx w d r o =>
    simp only [insnOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [stepR, stepInsn, c0, c1, c2, ite_false, GuestMem.storeWithCfg, L.gaps, Bool.not_false, ite_true, rg r ok.2, rg d ok.1]
    cases vm.mem.store w (R d + off o) (R r) with
    | none => exact ⟨_, _, rfl, by simp, by simp⟩
    | some m' => exact ⟨_, rfl, cu, ⟨s.size, s.reg, rfl, s.frames⟩, rfl⟩
  | stImm w d o c =>
    simp only [insnOk, decide_eq_true_eq] at ok
    simp only [stepR, stepInsn, c0, c1, c2, ite_false, GuestMem.storeWithCfg, L.gaps, Bool.not_false, ite_true, rg d ok]
    cases vm.mem.store w (R d + off o) (sext32To64 c) with
    | none => exact ⟨_, _, rfl, by simp, by simp⟩
    | some m' => exact ⟨_, rfl, cu, ⟨s.size, s.reg, rfl, s.frames⟩, rfl⟩
  | _ => simp [insnOk] at ok

/-- Straight code, and what comes after it. -/
theorem stepsR_good {l : List (Option Insn)} (L : Loaded prog l) {M B : Nat} {r : Res} (is : List Insn) (ok : is.all insnOk = true) :
    ∀ {vm : VmState} {R : Regs} {m : GuestMem}, Same vm R m → At prog vm.pc (flat is) →
    (match stepsR is R m with
      | some (R', m') => ∀ w, Same w R' m' → w.pc = vm.pc + (flat is).length → Good prog h q M B w r
      | none => r = .fail) →
    Good prog h q M (is.length + B) vm r := by
  induction is with
  | nil => intro vm R m s _ k; simpa using k vm s rfl
  | cons i is ih =>
    intro vm R m s A k
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have A' : At prog vm.pc (slots i ++ flat is) := A
    have hi : prog.insns[vm.pc]? = some (some i) := by cases i <;> exact A'.head
    have st := fun hc => stepR_good (h := h) L ok.1 s hi hc
    rw [show (i :: is).length + B = is.length + B + 1 by simp; omega]
    simp only [stepsR] at k
    cases e : stepR i R m with
    | none =>
      simp only [e] at st k
      simp only [Option.bind_none] at k; subst k
      refine Good.halt fun hc => ?_
      obtain ⟨c, w, e, a, b⟩ := st hc
      exact ⟨c, w, e, .inl ⟨b, fun x => absurd x a⟩⟩
    | some p =>
      obtain ⟨R', m'⟩ := p
      simp only [e, Option.bind_some] at st k
      refine (Good.step fun hc => ?_).mono (Nat.le_succ M) (Nat.le_refl _)
      obtain ⟨w, e, u, sw, pc⟩ := st hc
      refine ⟨w, e, by omega, ih ok.2 sw (by rw [pc]; exact A'.right) ?_⟩
      revert k
      cases stepsR is R' m' with
      | none => exact id
      | some p =>
        intro k w' s' pc'
        refine k w' s' ?_
        rw [pc', pc, show flat (i :: is) = slots i ++ flat is from rfl, List.length_append, Nat.add_assoc]

/-- A conditional jump to `to`. -/
theorem jump_good {l : List (Option Insn)} (L : Loaded prog l) {M B : Nat} {r : Res} {op : JmpCond} {d : Reg} {x : Src} {to : Nat}
    (hd : d < 11) (hx : ∀ p, x = .reg p → p < 11) {vm : VmState} {R : Regs} {m : GuestMem} (s : Same vm R m)
    (hi : prog.insns[vm.pc]? = some (some (jumpTo op d x vm.pc to))) (hto : to < 32768) (hpc : vm.pc < 32768)
    (k : ∀ w, Same w R m → w.pc = (if evalJcc64 op (R d) (x.val R) then to else vm.pc + 1) → Good prog h q M B w r) :
    Good prog h q (M + 1) (B + 1) vm r := by
  refine Good.step fun hc => ?_
  have hc' : 0 < vm.cu.toInt := by
    rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at hc; omega
  obtain ⟨c0, c1, c2, c3⟩ := step_at L.size hi hc'
  have rg : ∀ r : Reg, r < 11 → VmState.getReg { vm with cu := vm.cu - 1 } r = R r := s.reg
  have jt : jumpTargetPc vm.pc (Int16.ofInt ((to : Int) - (vm.pc + 1 : Nat))) = to := by
    unfold jumpTargetPc
    rw [Int16.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int16.size]; omega) (by simp [Int16.size]; omega)]
    omega
  refine ⟨{ vm with cu := vm.cu - 1, pc := if evalJcc64 op (R d) (x.val R) then to else vm.pc + 1 }, ?_, by simp only [c3]; omega,
    k _ (s.of_eq rfl s.mem rfl) rfl⟩
  cases x with
  | reg p =>
    simp only [jumpTo] at c2
    simp only [stepInsn, c0, c1, c2, ite_false, rg d hd, rg p (hx p rfl), Src.val, jt]
    rfl
  | imm i =>
    simp only [jumpTo] at c2
    simp only [stepInsn, c0, c1, c2, ite_false, rg d hd, Src.val, jt]
    rfl

theorem ja_good {l : List (Option Insn)} (L : Loaded prog l) {M B : Nat} {r : Res} {to : Nat}
    {vm : VmState} {R : Regs} {m : GuestMem} (s : Same vm R m)
    (hi : prog.insns[vm.pc]? = some (some (.ja (.ofInt ((to : Int) - (vm.pc + 1 : Nat)))))) (hto : to < 32768) (hpc : vm.pc < 32768)
    (k : ∀ w, Same w R m → w.pc = to → Good prog h q M B w r) : Good prog h q (M + 1) (B + 1) vm r := by
  refine Good.step fun hc => ?_
  have hc' : 0 < vm.cu.toInt := by
    rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at hc; omega
  obtain ⟨c0, c1, c2, c3⟩ := step_at L.size hi hc'
  have jt : jumpTargetPc vm.pc (Int16.ofInt ((to : Int) - (vm.pc + 1 : Nat))) = to := by
    unfold jumpTargetPc
    rw [Int16.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int16.size]; omega) (by simp [Int16.size]; omega)]
    omega
  refine ⟨{ vm with cu := vm.cu - 1, pc := to }, ?_, by simp only [c3]; omega, k _ (s.of_eq rfl s.mem rfl) rfl⟩
  simp only [stepInsn, c0, c1, c2, ite_false, jt]

theorem exit_good {l : List (Option Insn)} (L : Loaded prog l) {M B : Nat} {vm : VmState} {R : Regs} {m : GuestMem} (s : Same vm R m)
    (hi : prog.insns[vm.pc]? = some (some .exit)) :
    Good prog h q M (B + 1) vm (if R 0 = 0 then .ok m else .fail) := by
  refine Good.halt fun hc => ?_
  have hc' : 0 < vm.cu.toInt := by
    rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at hc; omega
  obtain ⟨c0, c1, c2, c3⟩ := step_at L.size hi hc'
  have r0 : VmState.getReg { vm with cu := vm.cu - 1 } 0 = R 0 := s.reg 0 (by decide)
  refine ⟨.ok, { vm with cu := vm.cu - 1 }, ?_, ?_⟩
  · simp only [stepInsn, c0, c1, c2, ite_false, s.frames]
    simp
  · by_cases z : R 0 = 0
    · simp only [z, ite_true]; exact .inl ⟨by trivial, s.mem, by rw [r0, z]⟩
    · simp only [z, ite_false]; exact .inl ⟨by simp, fun _ => by rw [r0]; exact z⟩

/-- A function of the runtime. -/
theorem sys_good {l : List (Option Insn)} (L : Loaded prog l) (hA : Answers h S) (nq : ¬ q) {M B : Nat} {f : UInt32} {n : Nat} (hn : n ≤ 5)
    {k : DenA} {vm : VmState} {R : Regs} {m : GuestMem} (s : Same vm R m) (hi : prog.insns[vm.pc]? = some (some (.callSyscall f)))
    (g : ∀ w R m, Same w R m → w.pc = vm.pc + 1 → Good prog h q M B w (k R m)) :
    Good prog h q (M + 1) (B + 1) vm (match S f (argRegs R n) m with | some (v, m') => k (R.set 0 v) m' | none => .fail) := by
  -- With no units left there is nothing to show; otherwise the handler says what happens.
  by_cases hc : vm.cu ≤ 0
  · have o := empty_out (prog := prog) (h := h) hc
    generalize (match S f (argRegs R n) m with | some (v, m') => k (R.set 0 v) m' | none => Res.fail) = r
    cases r with
    | ok m => exact fun k => .inr ⟨o k, fun x => absurd x nq⟩
    | fail => exact fun k => .inr ⟨o k, fun x => absurd x nq⟩
    | more => exact fun k _ => o k
    | stuck => trivial
  have hc' : 0 < vm.cu.toInt := by
    rw [Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl] at hc; omega
  obtain ⟨c0, c1, c2, c3⟩ := step_at L.size hi hc'
  have a := hA f n { vm with cu := vm.cu - 1, pc := vm.pc + 1 } R m hn (s.of_eq rfl s.mem rfl)
  have st : stepInsn prog h vm = match h f { vm with cu := vm.cu - 1, pc := vm.pc + 1 } with
      | .cont w => .cont w | .halt c w => .halt c { w with pc := vm.pc } := by
    simp only [stepInsn, c0, c1, c2, ite_false]; rfl
  cases e : S f (argRegs R n) m with
  | none =>
    simp only [e] at a ⊢
    obtain ⟨c, w, e', ne⟩ := a
    refine Good.halt fun _ => ⟨c, _, by rw [st, e'], ?_⟩
    by_cases o : c = .outOfCompute
    · exact .inr ⟨o, nq⟩
    · exact .inl ⟨o, fun x => absurd x ne⟩
  | some p =>
    obtain ⟨v, m'⟩ := p
    simp only [e] at a ⊢
    rcases a with ⟨w, e'⟩ | ⟨w, e', sw, pc⟩
    · refine Good.halt fun _ => ⟨.outOfCompute, _, by rw [st, e'], ?_⟩
      cases k (R.set 0 v) m' with
      | ok m => exact .inr ⟨rfl, nq⟩
      | fail => exact .inr ⟨rfl, nq⟩
      | more => rfl
      | stuck => trivial
    · -- the units a handler takes do not matter, for `q` does not hold
      have G := g w _ _ sw (by rw [pc])
      have e2 : stepInsn prog h vm = .cont w := by rw [st, e']
      generalize k (R.set 0 v) m' = r at G ⊢
      cases r with
      | ok m =>
        intro j
        cases j with
        | zero => exact .inr ⟨⟨vm, rfl⟩, fun x => absurd x nq⟩
        | succ j => simp only [runFuel, e2]; exact (G j).imp_right fun a => ⟨a.1, fun x => absurd x nq⟩
      | fail =>
        intro j
        cases j with
        | zero => exact .inr ⟨⟨vm, rfl⟩, fun x => absurd x nq⟩
        | succ j => simp only [runFuel, e2]; exact (G j).imp_right fun a => ⟨a.1, fun x => absurd x nq⟩
      | more =>
        intro j hj
        cases j with
        | zero => exact ⟨vm, rfl⟩
        | succ j => simp only [runFuel, e2]; exact G j (by omega)
      | stuck => trivial

end

end SolanaLift.Surface
