-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Run
import SolanaLift.Asm.Step
import Trjitt.Lcnf.Elf

/-!
# Programs of words, and exactly when the machine accepts one

An `Act` is a statement over 64-bit words: a register from `r6` to `r9` set, a word of memory written, a comparison that has to hold,
a block that is skipped, a loop that counts a register down, a call. `Act.eval` says what it leaves of a state, or `none` where it
refuses: a comparison fails, or a word is read or written where the program may not. `Act.code` is its sBPF, which works in `r0` to `r5`.

`accepts_iff`: the machine, started on the program with some units, ends with success if and only if `eval` gives a state and the
units are at least `cost`, and then its memory is that state's. Both directions are of the same run, so what a program made of these
does, and what it refuses, is read off `eval` alone.
-/

namespace SolanaLift.Asm
open Trjitt Trjitt.Sbpf Trjitt.Lcnf

set_option autoImplicit false

/-! ## The language -/

inductive Bin where
  | add | sub | xor | or | and
  deriving Repr, DecidableEq

def Bin.val : Bin → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .xor, a, b => a ^^^ b
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b

def Bin.op : Bin → AluOp
  | .add => .add | .sub => .sub | .xor => .xor | .or => .or | .and => .and

/-- With a constant. -/
inductive Imm where
  | add | xor | and | lsh | rsh | mul
  deriving Repr, DecidableEq

def Imm.val : Imm → UInt64 → Int32 → UInt64
  | .add, a, i => a + sext32To64 i
  | .xor, a, i => a ^^^ sext32To64 i
  | .and, a, i => a &&& sext32To64 i
  | .lsh, a, i => a <<< (sext32To64 i &&& 63)
  | .rsh, a, i => a >>> (sext32To64 i &&& 63)
  | .mul, a, i => a * sext32To64 i

def Imm.op : Imm → AluOp
  | .add => .add | .xor => .xor | .and => .and | .lsh => .lsh | .rsh => .rsh | .mul => .mul

inductive Ex where
  | lit (v : UInt64)
  /-- One of `r6` to `r10`. -/
  | reg (r : Nat)
  /-- The word at an address. -/
  | ld (a : Ex)
  /-- The word at a register and an offset. -/
  | at_ (r : Nat) (o : Int16)
  | bin (b : Bin) (x y : Ex)
  | imm (b : Imm) (x : Ex) (i : Int32)
  deriving Repr

open Classical in
/-- The word at `a`, where it may be read. -/
noncomputable def St.word (s : St) (a : UInt64) : Option UInt64 :=
  if s.mem.reads a 8 then some (get64 s.mem.byte a) else none

open Classical in
/-- The state with the word `v` at `a`, where it may be written. -/
noncomputable def St.wrote (s : St) (a v : UInt64) : Option St :=
  if s.mem.writes a 8 then some { s with mem := { s.mem with byte := put64 s.mem.byte a v } } else none

/-- A register by number. -/
def rg (n : Nat) : Reg := UInt8.ofNat n

noncomputable def Ex.val (s : St) : Ex → Option UInt64
  | .lit v => some v
  | .reg r => some (s.reg (rg r))
  | .ld a => (a.val s).bind s.word
  | .at_ r o => s.word (s.reg (rg r) + off o)
  | .bin b x y => (x.val s).bind fun a => (y.val s).map fun c => b.val a c
  | .imm b x i => (x.val s).map fun a => b.val a i

/-- The value to register `d`, with those from `d` to `r5` to work in. -/
def Ex.code (d : Nat) : Ex → List Insn
  | .lit v => [.lddw (rg d) v]
  | .reg r => [.alu64Reg .mov (rg d) (rg r)]
  | .ld a => a.code d ++ [.ldx .b8 (rg d) (rg d) 0]
  | .at_ r o => [.ldx .b8 (rg d) (rg r) o]
  | .bin b x y => x.code d ++ (y.code (d + 1) ++ [.alu64Reg b.op (rg d) (rg (d + 1))])
  | .imm b x i => x.code d ++ [.alu64Imm b.op (rg d) i]

def Ex.ok (d : Nat) : Ex → Bool
  | .lit _ => d < 6
  | .reg r | .at_ r _ => d < 6 && 6 ≤ r && r < 11
  | .ld a | .imm _ a _ => a.ok d
  | .bin _ x y => x.ok d && y.ok (d + 1)

inductive Act where
  | nop
  | seq (a b : Act)
  /-- One of `r6` to `r9`. -/
  | set (r : Nat) (e : Ex)
  | put (a v : Ex)
  | putAt (r : Nat) (o : Int16) (v : Ex)
  /-- Go on only where this holds. -/
  | need (op : JmpCond) (x y : Ex)
  /-- The block, unless this holds. -/
  | unless (op : JmpCond) (x y : Ex) (b : Act)
  /-- The block as many times as the register says, which counts down to zero. -/
  | loop (r : Nat) (b : Act)
  | call (f : Nat)
  deriving Repr, Inhabited

def Act.all : List Act → Act
  | [] => .nop
  | [a] => a
  | a :: as => .seq a (.all as)

def times (f : St → Option St) (r : Reg) : Nat → St → Option St
  | 0, s => some s
  | n + 1, s => (f s).bind fun t => times f r n (t.set r (t.reg r - 1))

/-- What an act leaves, `callee` saying what a function does. -/
noncomputable def Act.evalWith (callee : Nat → St → Option St) : Act → St → Option St
  | .nop, s => some s
  | .seq a b, s => (a.evalWith callee s).bind (b.evalWith callee)
  | .set r e, s => (e.val s).map fun v => s.set (rg r) v
  | .put a v, s => (a.val s).bind fun a => (v.val s).bind fun v => s.wrote a v
  | .putAt r o v, s => (v.val s).bind fun v => s.wrote (s.reg (rg r) + off o) v
  | .need op x y, s => (x.val s).bind fun a => (y.val s).bind fun b => if evalJcc64 op a b then some s else none
  | .unless op x y b, s => (x.val s).bind fun a => (y.val s).bind fun c => if evalJcc64 op a c then some s else b.evalWith callee s
  | .loop r b, s => times (b.evalWith callee) (rg r) (s.reg (rg r)).toNat s
  | .call f, s => callee f s

/-- What a call of function `f` leaves; `d` is how deep calls go. -/
noncomputable def calls (fs : List Act) : Nat → Nat → St → Option St
  | 0, _, _ => none
  | d + 1, f, s => (fs[f]?).bind fun b => (b.evalWith (calls fs d) s.enter).map s.leave

def refuse : List Insn := [.lddw 0 0xdead00000000, .ldx .b8 0 0 0]

def Act.code : Act → Code
  | .nop => .ops []
  | .seq a b => .seq a.code b.code
  | .set r e => .ops (e.code 0 ++ [.alu64Reg .mov (rg r) (rg 0)])
  | .put a v => .ops (a.code 0 ++ (v.code 1 ++ [.stx .b8 (rg 0) (rg 1) 0]))
  | .putAt r o v => .ops (v.code 0 ++ [.stx .b8 (rg r) (rg 0) o])
  | .need op x y => .seq (.ops (x.code 0 ++ y.code 1)) (.unless ⟨op, rg 0, .reg (rg 1)⟩ (.ops refuse))
  | .unless op x y b => .seq (.ops (x.code 0 ++ y.code 1)) (.unless ⟨op, rg 0, .reg (rg 1)⟩ b.code)
  | .loop r b => .unless ⟨.eq, rg r, .imm 0⟩ (.loop (.seq b.code (.ops [.alu64Imm .add (rg r) (-1)])) ⟨.ne, rg r, .imm 0⟩)
  | .call f => .call f

/-- A function returns zero, which is a program's word for success. -/
def Act.fn (a : Act) : Code := .seq a.code (.ops [.alu64Imm .mov 0 0])

/-- Nothing in it sets the register `r`. -/
def Act.keeps (r : Nat) : Act → Bool
  | .seq a b => a.keeps r && b.keeps r
  | .set q _ => q != r
  | .unless _ _ _ b => b.keeps r
  | .loop q b => q != r && b.keeps r
  | _ => true

/-- What `code` asks of an act of function `f` among `n`: it calls later functions only. -/
def Act.ok (n f : Nat) : Act → Bool
  | .nop => true
  | .seq a b => a.ok n f && b.ok n f
  | .set r e => 6 ≤ r && r < 10 && e.ok 0
  | .put a v => a.ok 0 && v.ok 1
  | .putAt r _ v => 6 ≤ r && r < 11 && v.ok 0
  | .need _ x y => x.ok 0 && y.ok 1
  | .unless _ x y b => x.ok 0 && y.ok 1 && b.ok n f
  | .loop r b => 6 ≤ r && r < 10 && b.ok n f && b.keeps r
  | .call g => f < g && g < n

def fine (fs : List Act) : Bool := (List.range fs.length).all fun f => (fs[f]?).all (Act.ok fs.length f)

/-! ## What it costs -/

def timesCost (f : St → Option St) (c : St → Nat) (r : Reg) : Nat → St → Nat
  | 0, _ => 0
  | n + 1, s => c s + 2 + match f s with
    | some t => timesCost f c r n (t.set r (t.reg r - 1))
    | none => 0

noncomputable def Act.costWith (callee : Nat → St → Option St) (cost : Nat → St → Nat) : Act → St → Nat
  | .nop, _ => 0
  | .seq a b, s => a.costWith callee cost s + ((a.evalWith callee s).map (b.costWith callee cost)).getD 0
  | .set _ e, _ => (e.code 0).length + 1
  | .put a v, _ => (a.code 0).length + ((v.code 1).length + 1)
  | .putAt _ _ v, _ => (v.code 0).length + 1
  | .need _ x y, _ => (x.code 0).length + (y.code 1).length + 1
  | .unless op x y b, s => (x.code 0).length + (y.code 1).length + 1 +
      if ((x.val s).bind fun a => (y.val s).map fun c => evalJcc64 op a c) = some false then b.costWith callee cost s else 0
  | .loop r b, s => 1 + timesCost (b.evalWith callee) (b.costWith callee cost) (rg r) (s.reg (rg r)).toNat s
  | .call f, s => cost f s

/-- The units of a call, with the return's zero. -/
noncomputable def callCost (fs : List Act) : Nat → Nat → St → Nat
  | 0, _, _ => 0
  | d + 1, f, s => match fs[f]? with
    | some b => b.costWith (calls fs d) (callCost fs d) s.enter + 3
    | none => 0

/-! ## Runs that do not end with success -/

section
variable {prog : VerifiedProgram}

/-- Whatever the fuel, the run from here does not end with success. -/
def Never (prog : VerifiedProgram) (vm : VmState) : Prop :=
  ∀ k v, runFuel prog defaultSyscallHandler k vm ≠ .halt .ok v

theorem Never.back {n : Nat} {vm vm' : VmState} (h : Steps prog n vm vm') (k : Never prog vm') : Never prog vm := fun j v e => by
  have := runFuel_halt_mono prog _ j vm _ _ e (by decide) (n + j) (by omega)
  rw [h] at this
  exact k j v this

theorem never_poor {vm : VmState} (h : vm.cu.toInt ≤ 0) : Never prog vm := fun k v => by
  cases k with
  | zero => simp [runFuel]
  | succ k => simp [runFuel, stepInsn, Int64.le_iff_toInt_le.mpr (show vm.cu.toInt ≤ (0 : Int64).toInt from h)]

theorem never_halt {vm : VmState} {c : ExitCode} (h : ∃ v, stepInsn prog defaultSyscallHandler vm = .halt c v) (hc : c ≠ .ok) : Never prog vm :=
  fun k w => by
    obtain ⟨v, h⟩ := h
    cases k with
    | zero => simp [runFuel]
    | succ k => simp only [runFuel, h, ne_eq, StepOutcome.halt.injEq, not_and]; exact fun e => absurd e hc

/-- From `vm`, `n` units on, the machine stands at `pc` with the same frames, in a state with `Q`; with fewer it ends without success. -/
def Goes (prog : VerifiedProgram) (vm : VmState) (n pc : Nat) (Q : VmState → Prop) : Prop :=
  ((n : Int) ≤ vm.cu.toInt → ∃ vm', Steps prog n vm vm' ∧ vm'.pc = pc ∧ vm'.cu.toInt = vm.cu.toInt - n ∧ vm'.frames = vm.frames ∧ Q vm') ∧
  (vm.cu.toInt < n → Never prog vm)

theorem Goes.bind {vm : VmState} {n m p q : Nat} {Q R : VmState → Prop} (h : Goes prog vm n p Q)
    (k : ∀ vm', Q vm' → vm'.pc = p → vm'.frames = vm.frames → Goes prog vm' m q R) : Goes prog vm (n + m) q R := by
  constructor
  · intro hc
    obtain ⟨v, s, hp, c, f, hq⟩ := h.1 (by omega)
    obtain ⟨w, s', hp', c', f', hr⟩ := (k v hq hp f).1 (by omega)
    exact ⟨w, s.trans s', hp', by omega, f'.trans f, hr⟩
  · intro hc
    by_cases e : vm.cu.toInt < n
    · exact h.2 e
    · obtain ⟨v, s, hp, c, f, hq⟩ := h.1 (by omega)
      exact ((k v hq hp f).2 (by omega)).back s

theorem Goes.never {vm : VmState} {n p : Nat} {Q : VmState → Prop} (h : Goes prog vm n p Q)
    (k : ∀ vm', Q vm' → vm'.pc = p → vm'.frames = vm.frames → Never prog vm') : Never prog vm := by
  by_cases e : vm.cu.toInt < n
  · exact h.2 e
  · obtain ⟨v, s, hp, -, f, hq⟩ := h.1 (by omega)
    exact (k v hq hp f).back s

theorem Goes.mono {vm : VmState} {n p : Nat} {Q R : VmState → Prop} (h : Goes prog vm n p Q) (k : ∀ v, Q v → R v) : Goes prog vm n p R :=
  ⟨fun hc => by obtain ⟨v, a, b, c, d, e⟩ := h.1 hc; exact ⟨v, a, b, c, d, k v e⟩, h.2⟩

theorem Goes.nil {vm : VmState} {Q : VmState → Prop} (h : Q vm) : Goes prog vm 0 vm.pc Q :=
  ⟨fun _ => ⟨vm, Steps.zero _ _, rfl, by simp, rfl, h⟩, fun c => never_poor (by omega)⟩

/-! ## One instruction -/

/-- The machine stands for the state `s`: `r6` to `r10` and the memory. -/
structure Sim (vm : VmState) (s : St) : Prop where
  size : vm.regs.size = 11
  reg : ∀ r, 6 ≤ r → r < 11 → vm.getReg (rg r) = s.reg (rg r)
  flat : Flat vm.mem
  mem : memOf vm.mem = s.mem

theorem rg_ne {a b : Nat} (ha : a < 11) (hb : b < 11) (h : a ≠ b) : rg a ≠ rg b := fun e => h (by
  have := congrArg UInt8.toNat e
  simpa [rg, Nat.mod_eq_of_lt (show a < 256 by omega), Nat.mod_eq_of_lt (show b < 256 by omega)] using this)

theorem rg_lt {a : Nat} (ha : a < 11) : rg a < 11 := by
  rw [UInt8.lt_iff_toNat_lt]; simp [rg, Nat.mod_eq_of_lt (show a < 256 by omega), ha]

theorem Sim.rel {vm : VmState} {s : St} (h : Sim vm s) : VRel vm (stOf vm) := ⟨h.size, fun _ _ => rfl, h.flat, rfl⟩

theorem insn_goes {cs : List Code} (P : Is prog cs) {i : Insn} (hr : Insn.regsOk i = true) {vm : VmState} (R : VRel vm (stOf vm))
    (hi : prog.insns[vm.pc]? = some (some i)) (hs : safe i (stOf vm)) :
    Goes prog vm 1 (vm.pc + (slots i).length) fun v => VRel v (step i (stOf vm)) :=
  ⟨fun hc => by
    obtain ⟨v, e⟩ := (Op.ofSafe hs).run P hr R hi (by omega)
    exact ⟨v, e.steps, e.pc, e.cu, e.frames, e.rel⟩, fun hc => never_poor (by omega)⟩

/-- An instruction that writes `v` to register `d`. -/
theorem sets_goes {cs : List Code} (P : Is prog cs) {i : Insn} (hr : Insn.regsOk i = true) {vm : VmState} {s : St} (S : Sim vm s)
    (hi : prog.insns[vm.pc]? = some (some i)) (hs : safe i (stOf vm)) {d : Nat} {v : UInt64} (hd : d < 11)
    (e : step i (stOf vm) = (stOf vm).set (rg d) v) :
    Goes prog vm 1 (vm.pc + (slots i).length) fun w => w.regs.size = 11 ∧ Flat w.mem ∧ memOf w.mem = s.mem ∧ w.getReg (rg d) = v ∧
      ∀ q, q < 11 → q ≠ d → w.getReg (rg q) = vm.getReg (rg q) :=
  (insn_goes P hr S.rel hi hs).mono fun w R => by
    rw [e] at R
    refine ⟨R.size, R.flat, by rw [R.mem]; exact S.mem, by rw [R.reg _ (rg_lt hd)]; simp, fun q hq ne => ?_⟩
    rw [R.reg _ (rg_lt hq), St.set_reg, Regs.set_ne _ _ (rg_ne hq hd ne)]; rfl

theorem not_reads {g : GuestMem} (F : Flat g) {a : UInt64} (h : ¬ (memOf g).reads a 8) : g.load .b8 a = none := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := a.toNat_lt
  have no : ∀ lo hi : Nat, hi ≤ 2 ^ 40 → (∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → (memOf g).rd x) → ¬ (lo ≤ a.toNat ∧ a.toNat + 8 ≤ hi) := fun lo hi hb k ⟨h1, h2⟩ =>
    h fun i hi' => k _ (by
      have := UInt64.lt_iff_toNat_lt.mp hi'; simp only [UInt64.reduceToNat] at this
      rw [UInt64.toNat_add]; have := a.toNat_lt; omega) (by
      have := UInt64.lt_iff_toNat_lt.mp hi'; simp only [UInt64.reduceToNat] at this
      rw [UInt64.toNat_add]; omega)
  have n1 := no 0x200000000 (0x200000000 + g.stack.data.size) (by omega) fun x a b => .inl ⟨a, b⟩
  have n2 := no 0x400000000 (0x400000000 + g.input.data.size) (by omega) fun x a b => .inr (.inl ⟨a, b⟩)
  have n3 := no 0x300000000 (0x300000000 + g.heap.data.size) (by omega) fun x a b => .inr (.inr (.inl ⟨a, b⟩))
  have n4 := no 0 g.rodata.data.size (by omega) fun x _ b => .inr (.inr (.inr b))
  unfold GuestMem.load
  simp only [offsetOf_eq, F.ro, F.stack, F.heap, F.input, F.ext, UInt64.reduceToNat, show (MemWidth.b8.bytes).toNat = 8 from rfl]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem not_writes {g : GuestMem} (F : Flat g) {a v : UInt64} (h : ¬ (memOf g).writes a 8) : g.store .b8 a v = none := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := a.toNat_lt
  have no : ∀ lo hi : Nat, hi ≤ 2 ^ 40 → (∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → (memOf g).wr x) → ¬ (lo ≤ a.toNat ∧ a.toNat + 8 ≤ hi) := fun lo hi hb k ⟨h1, h2⟩ =>
    h fun i hi' => k _ (by
      have := UInt64.lt_iff_toNat_lt.mp hi'; simp only [UInt64.reduceToNat] at this
      rw [UInt64.toNat_add]; have := a.toNat_lt; omega) (by
      have := UInt64.lt_iff_toNat_lt.mp hi'; simp only [UInt64.reduceToNat] at this
      rw [UInt64.toNat_add]; omega)
  have n1 := no 0x200000000 (0x200000000 + g.stack.data.size) (by omega) fun x a b => .inl ⟨a, b⟩
  have n2 := no 0x400000000 (0x400000000 + g.input.data.size) (by omega) fun x a b => .inr (.inl ⟨a, b⟩)
  have n3 := no 0x300000000 (0x300000000 + g.heap.data.size) (by omega) fun x a b => .inr (.inr ⟨a, b⟩)
  unfold GuestMem.store
  simp only [offsetOf_eq, F.stack, F.heap, F.input, F.ext, UInt64.reduceToNat, show (MemWidth.b8.bytes).toNat = 8 from rfl]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem never_load {cs : List Code} (P : Is prog cs) {vm : VmState} (F : Flat vm.mem) {d r : Reg} {o : Int16}
    (hi : prog.insns[vm.pc]? = some (some (.ldx .b8 d r o))) (h : ¬ (memOf vm.mem).reads (vm.getReg r + off o) 8) : Never prog vm := by
  by_cases hc : vm.cu.toInt ≤ 0
  · exact never_poor hc
  obtain ⟨c0, c1, c2, -⟩ := step_at P.size hi (by omega)
  have e := not_reads F h
  simp only [off] at e
  refine never_halt (c := .accessViolation) ?_ (by decide)
  · simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, e]
    exact ⟨_, rfl⟩

theorem never_store {cs : List Code} (P : Is prog cs) {vm : VmState} (F : Flat vm.mem) {d r : Reg} {o : Int16}
    (hi : prog.insns[vm.pc]? = some (some (.stx .b8 d r o))) (h : ¬ (memOf vm.mem).writes (vm.getReg d + off o) 8) : Never prog vm := by
  by_cases hc : vm.cu.toInt ≤ 0
  · exact never_poor hc
  obtain ⟨c0, c1, c2, -⟩ := step_at P.size hi (by omega)
  have e := not_writes F (v := vm.getReg r) h
  simp only [off] at e
  refine never_halt (c := .accessViolation) ?_ (by decide)
  · simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
    rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = vm.getReg d from rfl,
      show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, e]
    exact ⟨_, rfl⟩

/-! ## Expressions -/

theorem flat_append (a b : List Insn) : flat (a ++ b) = flat a ++ flat b := by simp [flat]

theorem flat_one (i : Insn) : flat [i] = slots i := by simp [flat]

theorem at_slot {pc : Nat} {i : Insn} (h : At prog pc (slots i)) : prog.insns[pc]? = some (some i) := by cases i <;> exact h.head

theorem Sim.keep {vm w : VmState} {s : St} (S : Sim vm s) (h1 : w.regs.size = 11) (h2 : Flat w.mem) (h3 : memOf w.mem = s.mem)
    (h4 : ∀ q, 6 ≤ q → q < 11 → w.getReg (rg q) = vm.getReg (rg q)) : Sim w s :=
  ⟨h1, fun r a b => (h4 r a b).trans (S.reg r a b), h2, h3⟩

theorem word_some {s : St} {a v : UInt64} (h : s.word a = some v) : s.mem.reads a 8 ∧ v = get64 s.mem.byte a := by
  unfold St.word at h; split at h
  · rename_i k; exact ⟨k, (Option.some.inj h).symm⟩
  · cases h

theorem word_none {s : St} {a : UInt64} (h : s.word a = none) : ¬ s.mem.reads a 8 := by
  unfold St.word at h; split at h
  · cases h
  · assumption

theorem off_zero : off 0 = 0 := by decide

/-- What the code of an expression does. -/
theorem Ex.goes {cs : List Code} (P : Is prog cs) {s : St} : ∀ (e : Ex) (d : Nat), e.ok d = true → ∀ {vm : VmState}, Sim vm s →
    At prog vm.pc (flat (e.code d)) →
    (∀ v, e.val s = some v → Goes prog vm (e.code d).length (vm.pc + (flat (e.code d)).length) fun w =>
      Sim w s ∧ w.getReg (rg d) = v ∧ ∀ q, q < d → w.getReg (rg q) = vm.getReg (rg q)) ∧
    (e.val s = none → Never prog vm) := by
  have hd : ∀ (e : Ex) (d : Nat), e.ok d = true → d < 6 := by
    intro e
    induction e with
    | lit | reg | at_ => intro d h; simp only [Ex.ok, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    | ld a ih | imm _ a _ ih => intro d h; exact ih d h
    | bin b x y ih _ => intro d h; simp only [Ex.ok, Bool.and_eq_true] at h; exact ih d h.1
  -- one instruction that writes `v` to `d`
  have one : ∀ {i : Insn} {d : Nat} {vm : VmState} {v : UInt64}, d < 6 → Insn.regsOk i = true → Sim vm s → At prog vm.pc (slots i) →
      safe i (stOf vm) → step i (stOf vm) = (stOf vm).set (rg d) v → Goes prog vm 1 (vm.pc + (slots i).length) fun w =>
      Sim w s ∧ w.getReg (rg d) = v ∧ ∀ q, q < d → w.getReg (rg q) = vm.getReg (rg q) := fun hd hr S A hs e =>
    (sets_goes P hr S (at_slot A) hs (by omega) e).mono fun w ⟨a, b, c, e, f⟩ =>
      ⟨S.keep a b c fun q h1 h2 => f q h2 (by omega), e, fun q hq => f q (by omega) (by omega)⟩
  intro e
  induction e with
  | lit v =>
    intro d ok vm S A
    have h := hd _ _ ok
    refine ⟨fun v' e => ?_, fun e => by cases e⟩
    cases e
    simp only [Ex.code, flat_one] at A ⊢
    exact one h (by simp [Insn.regsOk, rg_lt (show d < 11 by omega)]) S A trivial rfl
  | reg r =>
    intro d ok vm S A
    simp only [Ex.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨fun v' e => ?_, fun e => by cases e⟩
    cases e
    simp only [Ex.code, flat_one] at A ⊢
    refine one ok.1.1 (by simp [Insn.regsOk, rg_lt (show d < 11 by omega), rg_lt ok.2]) S A rfl ?_
    rw [← S.reg r ok.1.2 ok.2]; rfl
  | at_ r o =>
    intro d ok vm S A
    simp only [Ex.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have er : (stOf vm).reg (rg r) = s.reg (rg r) := S.reg r ok.1.2 ok.2
    simp only [Ex.code, flat_one] at A ⊢
    constructor
    · intro v e
      obtain ⟨h, rfl⟩ := word_some e
      refine one ok.1.1 (by simp [Insn.regsOk, rg_lt (show d < 11 by omega), rg_lt ok.2]) S A ?_ ?_
      · show (memOf vm.mem).reads ((stOf vm).reg (rg r) + off o) 8
        rw [er, S.mem]; exact h
      · show (stOf vm).set _ (get64 (memOf vm.mem).byte ((stOf vm).reg (rg r) + off o)) = _
        rw [er, S.mem]
    · intro e
      refine never_load P S.flat (at_slot A) ?_
      rw [S.reg r ok.1.2 ok.2, S.mem]; exact word_none e
  | ld a ih =>
    intro d ok vm S A
    have h := hd _ _ ok
    simp only [Ex.code, flat_append, flat_one] at A ⊢
    obtain ⟨i1, i2⟩ := ih d ok S A.left
    cases ea : a.val s with
    | none => exact ⟨fun v e => by simp [Ex.val, ea] at e, fun _ => i2 ea⟩
    | some x =>
      have g := i1 x ea
      constructor
      · intro v e
        simp only [Ex.val, ea, Option.bind_some] at e
        obtain ⟨hr, rfl⟩ := word_some e
        rw [List.length_append, List.length_append, ← Nat.add_assoc]
        refine g.bind fun w ⟨S', e1, e2⟩ hp _ => ?_
        rw [← hp]
        have := one h (i := .ldx .b8 (rg d) (rg d) 0) (v := get64 s.mem.byte x) (by simp [Insn.regsOk, rg_lt (show d < 11 by omega)]) S'
          (by rw [hp]; exact A.right) (by
            show (memOf w.mem).reads (w.getReg (rg d) + off 0) 8
            rw [e1, off_zero, UInt64.add_zero, S'.mem]; exact hr) (by
            show (stOf w).set _ (get64 (memOf w.mem).byte (w.getReg (rg d) + off 0)) = _
            rw [e1, off_zero, UInt64.add_zero, S'.mem])
        exact this.mono fun u ⟨a, b, c⟩ => ⟨a, b, fun q hq => (c q hq).trans (e2 q hq)⟩
      · intro e
        simp only [Ex.val, ea, Option.bind_some] at e
        refine g.never fun w ⟨S', e1, _⟩ hp _ => ?_
        refine never_load P S'.flat (d := rg d) (r := rg d) (o := 0) (at_slot (by rw [hp]; exact A.right)) ?_
        rw [e1, off_zero, UInt64.add_zero, S'.mem]; exact word_none e
  | imm b a i ih =>
    intro d ok vm S A
    have h := hd _ _ ok
    simp only [Ex.code, flat_append, flat_one] at A ⊢
    obtain ⟨i1, i2⟩ := ih d ok S A.left
    cases ea : a.val s with
    | none => exact ⟨fun v e => by simp [Ex.val, ea] at e, fun _ => i2 ea⟩
    | some x =>
      refine ⟨fun v e => ?_, fun e => by simp [Ex.val, ea] at e⟩
      simp only [Ex.val, ea, Option.map_some, Option.some.injEq] at e
      subst e
      rw [List.length_append, List.length_append, ← Nat.add_assoc]
      refine (i1 x ea).bind fun w ⟨S', e1, e2⟩ hp _ => ?_
      rw [← hp]
      have := one h (i := .alu64Imm b.op (rg d) i) (v := b.val x i) (by simp [Insn.regsOk, rg_lt (show d < 11 by omega)]) S'
        (by rw [hp]; exact A.right) (by cases b <;> rfl) (by
          rw [← e1]; cases b <;> rfl)
      exact this.mono fun u ⟨a, b, c⟩ => ⟨a, b, fun q hq => (c q hq).trans (e2 q hq)⟩
  | bin b x y ihx ihy =>
    intro d ok vm S A
    have h := hd _ _ ok
    simp only [Ex.ok, Bool.and_eq_true] at ok
    have h' := hd _ _ ok.2
    simp only [Ex.code, flat_append, flat_one] at A ⊢
    obtain ⟨i1, i2⟩ := ihx d ok.1 S A.left
    cases ex : x.val s with
    | none => exact ⟨fun v e => by simp [Ex.val, ex] at e, fun _ => i2 ex⟩
    | some a =>
      have g := i1 a ex
      cases ey : y.val s with
      | none =>
        refine ⟨fun v e => by simp [Ex.val, ex, ey] at e, fun _ => g.never fun w ⟨S', _, _⟩ hp _ => ?_⟩
        exact (ihy (d + 1) ok.2 S' (by rw [hp]; exact A.right.left)).2 ey
      | some c =>
        refine ⟨fun v e => ?_, fun e => by simp [Ex.val, ex, ey] at e⟩
        simp only [Ex.val, ex, ey, Option.map_some, Option.bind_some, Option.some.injEq] at e
        subst e
        simp only [List.length_append]
        rw [← Nat.add_assoc vm.pc]
        refine g.bind fun w ⟨S', e1, e2⟩ hp _ => ?_
        rw [← hp, ← Nat.add_assoc w.pc]
        have A' := A.right
        rw [← hp] at A'
        refine ((ihy (d + 1) ok.2 S' A'.left).1 c ey).bind fun u ⟨S'', f1, f2⟩ hq _ => ?_
        rw [← hq]
        have := one h (i := .alu64Reg b.op (rg d) (rg (d + 1))) (v := b.val a c)
          (by simp [Insn.regsOk, rg_lt (show d < 11 by omega), rg_lt (show d + 1 < 11 by omega)]) S''
          (by rw [hq]; exact A'.right) (by cases b <;> rfl) (by
            rw [← e1, ← f2 d (by omega), ← f1]; cases b <;> rfl)
        exact this.mono fun z ⟨a, b, c⟩ => ⟨a, b, fun q hq => (c q hq).trans ((f2 q (by omega)).trans (e2 q hq))⟩


/-! ## Acts -/

/-- Both ways at once: what an act leaves, or that it refuses. -/
def Does (prog : VerifiedProgram) (vm : VmState) (n pc : Nat) (o : Option St) : Prop :=
  (∀ t, o = some t → Goes prog vm n pc fun w => Sim w t) ∧ (o = none → Never prog vm)

theorem cond_goes {cs : List Code} (P : Is prog cs) (c : Cond) (hr : c.ok = true) (o : Int16) {vm : VmState} {s : St} (S : Sim vm s)
    (hi : prog.insns[vm.pc]? = some (some (c.jump o))) :
    Goes prog vm 1 (if c.holds (stOf vm) then jumpTargetPc vm.pc o else vm.pc + 1) fun w => Sim w s ∧ ∀ q, q < 11 → w.getReg (rg q) = vm.getReg (rg q) :=
  ⟨fun hc => by
    obtain ⟨v, e⟩ := c.run P hr o S.rel hi (by omega)
    refine ⟨v, e.steps, e.pc, e.cu, e.frames, ?_, fun q hq => e.rel.reg _ (rg_lt hq)⟩
    exact S.keep e.rel.size e.rel.flat (e.rel.mem.trans S.mem) fun q _ h => e.rel.reg _ (rg_lt h), fun hc => never_poor (by omega)⟩

/-- Two expressions, to `r0` and `r1`. -/
theorem two_goes {cs : List Code} (P : Is prog cs) {s : St} {x y : Ex} (hx : x.ok 0 = true) (hy : y.ok 1 = true) {vm : VmState} (S : Sim vm s)
    (A : At prog vm.pc (flat (x.code 0 ++ y.code 1))) :
    (∀ a b, x.val s = some a → y.val s = some b →
      Goes prog vm ((x.code 0).length + (y.code 1).length) (vm.pc + (flat (x.code 0 ++ y.code 1)).length) fun w =>
        Sim w s ∧ w.getReg (rg 0) = a ∧ w.getReg (rg 1) = b) ∧
    (x.val s = none ∨ y.val s = none → Never prog vm) := by
  simp only [flat_append] at A ⊢
  obtain ⟨i1, i2⟩ := x.goes P 0 hx S A.left
  cases ex : x.val s with
  | none => exact ⟨fun _ _ h => (by cases h), fun _ => i2 ex⟩
  | some a =>
    have g := i1 a ex
    have k : ∀ w : VmState, w.pc = vm.pc + (flat (x.code 0)).length → At prog w.pc (flat (y.code 1)) := fun w h => by rw [h]; exact A.right
    refine ⟨fun a' b h1 h2 => ?_, fun h => ?_⟩
    · cases h1
      rw [List.length_append, ← Nat.add_assoc]
      refine g.bind fun w ⟨S', e1, _⟩ hp _ => ?_
      rw [← hp]
      exact ((y.goes P 1 hy S' (k w hp)).1 b h2).mono fun u ⟨a, b, c⟩ => ⟨a, (c 0 (by omega)).trans e1, b⟩
    · rcases h with h | h
      · cases h
      · exact g.never fun w ⟨S', _, _⟩ hp _ => (y.goes P 1 hy S' (k w hp)).2 h

theorem refuse_never {cs : List Code} (P : Is prog cs) {vm : VmState} {s : St} (S : Sim vm s) (A : At prog vm.pc (flat refuse)) : Never prog vm := by
  have A' : At prog vm.pc (flat ((Ex.lit 0xdead00000000).code 0) ++ slots (.ldx .b8 (rg 0) (rg 0) 0)) := A
  refine (((Ex.lit 0xdead00000000).goes P 0 rfl S A'.left).1 _ rfl).never fun w ⟨S', e, _⟩ hp _ => ?_
  refine never_load P S'.flat (at_slot (by rw [hp]; exact A'.right)) fun h => ?_
  have := h 0 (by decide)
  rw [e, off_zero, UInt64.add_zero, UInt64.add_zero] at this
  have := S'.flat.roSize; have := S'.flat.stackSize; have := S'.flat.heapSize; have := S'.flat.inputSize
  simp only [memOf, inStack, inInput, inHeap, inRo, UInt64.reduceToNat] at *
  omega

/-- What is asked of the calls: `callee` leaves the caller's registers, and the machine does what it says at `cost`. -/
structure Callee (prog : VerifiedProgram) (cs : List Code) (n f k : Nat) (callee : Nat → St → Option St) (cost : Nat → St → Nat) : Prop where
  does : ∀ g, f < g → g < n → ∀ {vm : VmState} {s : St}, Sim vm s → vm.frames.size = k → prog.insns[vm.pc]? = some (some (.callImm (start cs g))) →
    Does prog vm (cost g s) (vm.pc + 1) (callee g s)
  keeps : ∀ g s t, callee g s = some t → ∀ r, 6 ≤ r → r < 11 → t.reg (rg r) = s.reg (rg r)

theorem times_keeps {f : St → Option St} {r q : Reg} (hq : q ≠ r) (h : ∀ s t, f s = some t → t.reg q = s.reg q) :
    ∀ (n : Nat) (s t : St), times f r n s = some t → t.reg q = s.reg q
  | 0, s, t, e => by cases e; rfl
  | n + 1, s, t, e => by
    simp only [times, Option.bind_eq_some_iff] at e
    obtain ⟨u, e1, e2⟩ := e
    rw [times_keeps hq h n _ _ e2, St.set_reg, Regs.set_ne _ _ hq, h s u e1]

theorem wrote_reg {s t : St} {a v : UInt64} (h : s.wrote a v = some t) : t.reg = s.reg := by
  unfold St.wrote at h; split at h
  · cases h; rfl
  · cases h

theorem Act.keeps_reg {n f k : Nat} {cs : List Code} {callee cost} (C : Callee prog cs n f k callee cost) {r : Nat} (h6 : 6 ≤ r) (h11 : r < 11) :
    ∀ (a : Act), a.ok n f = true → a.keeps r = true → ∀ {s t : St}, a.evalWith callee s = some t → t.reg (rg r) = s.reg (rg r) := by
  intro a
  induction a with
  | nop => intro _ _ s t e; cases e; rfl
  | seq a b iha ihb =>
    intro ok h s t e
    simp only [Act.ok, Act.keeps, Bool.and_eq_true] at ok h
    simp only [Act.evalWith, Option.bind_eq_some_iff] at e
    obtain ⟨u, e1, e2⟩ := e
    rw [ihb ok.2 h.2 e2, iha ok.1 h.1 e1]
  | set q e =>
    intro ok h s t e
    simp only [Act.keeps, bne_iff_ne, Act.ok, Bool.and_eq_true, decide_eq_true_eq] at h ok
    simp only [Act.evalWith, Option.map_eq_some_iff] at e
    obtain ⟨u, _, rfl⟩ := e
    rw [St.set_reg, Regs.set_ne _ _ (rg_ne h11 (by omega) (Ne.symm h))]
  | put a v =>
    intro _ _ s t e
    simp only [Act.evalWith, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, _, _, e⟩ := e
    rw [wrote_reg e]
  | putAt q o v =>
    intro _ _ s t e
    simp only [Act.evalWith, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, e⟩ := e
    rw [wrote_reg e]
  | need op x y =>
    intro _ _ s t e
    simp only [Act.evalWith, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, _, _, e⟩ := e
    split at e <;> cases e; rfl
  | «unless» op x y b ih =>
    intro ok h s t e
    simp only [Act.ok, Bool.and_eq_true] at ok
    simp only [Act.evalWith, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, _, _, e⟩ := e
    split at e
    · cases e; rfl
    · exact ih ok.2 h e
  | loop q b ih =>
    intro ok h s t e
    simp only [Act.keeps, bne_iff_ne, Act.ok, Bool.and_eq_true, decide_eq_true_eq] at h ok
    exact times_keeps (rg_ne h11 (by omega) (Ne.symm h.1)) (fun s t e => ih ok.1.2 h.2 e) _ _ _ e
  | call g => intro _ _ s t e; exact C.keeps g s t e r h6 h11

theorem ne_zero_iff {a : UInt64} {n : Nat} (h : a.toNat = n + 1) : (a - 1).toNat = n := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))]
  simp only [UInt64.reduceToNat]; omega

/-- What the code of an act does. -/
theorem Act.goes {cs : List Code} (P : Is prog cs) {n f k : Nat} {callee cost} (C : Callee prog cs n f k callee cost) :
    ∀ (a : Act), a.ok n f = true → a.code.ok = true → ∀ {vm : VmState} {s : St} {o : Outs}, Sim vm s → vm.frames.size = k →
      At prog vm.pc (a.code.emit (start cs) o) → Does prog vm (a.costWith callee cost s) (vm.pc + a.code.len) (a.evalWith callee s) := by
  intro a
  induction a with
  | nop => intro _ _ vm s q S _ _; exact ⟨fun t e => by cases e; exact Goes.nil S, fun e => by cases e⟩
  | seq a b iha ihb =>
    intro ok ok' vm s q S hk A
    simp only [Act.ok, Bool.and_eq_true] at ok
    simp only [Act.code, Code.ok, Bool.and_eq_true] at ok'
    have A : At prog vm.pc (a.code.emit (start cs) _ ++ b.code.emit (start cs) _) := A
    obtain ⟨i1, i2⟩ := iha ok.1 ok'.1 S hk A.left
    have A2 := A.right
    rw [Code.emit_length] at A2
    show Does prog vm (a.costWith callee cost s + ((a.evalWith callee s).map (b.costWith callee cost)).getD 0) (vm.pc + (a.code.len + b.code.len))
      ((a.evalWith callee s).bind (b.evalWith callee))
    cases ea : a.evalWith callee s with
    | none => exact ⟨fun t e => (by cases e), fun _ => i2 ea⟩
    | some u =>
      simp only [Option.bind_some, Option.map_some, Option.getD_some]
      refine ⟨fun t e => (i1 u ea).bind fun w S' hp hf => ?_, fun e => (i1 u ea).never fun w S' hp hf => ?_⟩
      · rw [← Nat.add_assoc, ← hp]; exact (ihb ok.2 ok'.2 S' (by rw [hf]; exact hk) (by rw [hp]; exact A2)).1 t e
      · exact (ihb ok.2 ok'.2 S' (by rw [hf]; exact hk) (by rw [hp]; exact A2)).2 e
  | set r e =>
    intro ok _ vm s q S _ A
    simp only [Act.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have A : At prog vm.pc (flat (e.code 0 ++ [.alu64Reg .mov (rg r) (rg 0)])) := A
    simp only [flat_append, flat_one] at A
    obtain ⟨i1, i2⟩ := e.goes P 0 ok.2 S A.left
    refine ⟨fun t h => ?_, fun h => i2 (by simpa [Act.evalWith] using h)⟩
    simp only [Act.evalWith, Option.map_eq_some_iff] at h
    obtain ⟨v, h, rfl⟩ := h
    show Goes prog vm ((e.code 0).length + 1) (vm.pc + (flat (e.code 0 ++ [.alu64Reg .mov (rg r) (rg 0)])).length) _
    rw [flat_append, flat_one, List.length_append, ← Nat.add_assoc]
    refine (i1 v h).bind fun w ⟨S', e1, _⟩ hp _ => ?_
    rw [← hp]
    refine (sets_goes P (i := .alu64Reg .mov (rg r) (rg 0)) (d := r) (v := v) (by simp [Insn.regsOk, rg_lt (show r < 11 by omega), rg_lt (show 0 < 11 by omega)])
      S' (at_slot (by rw [hp]; exact A.right)) rfl (by omega) (by rw [← e1]; rfl)).mono fun u ⟨a, b, c, d, g⟩ => ⟨a, fun q h1 h2 => ?_, b, c⟩
    by_cases h : q = r
    · subst h; rw [d]; simp
    · rw [g q h2 h, S'.reg q h1 h2, St.set_reg, Regs.set_ne _ _ (rg_ne h2 (by omega) h)]
  | put a v =>
    intro ok _ vm s q S _ A
    simp only [Act.ok, Bool.and_eq_true] at ok
    have A : At prog vm.pc (flat (a.code 0 ++ (v.code 1 ++ [.stx .b8 (rg 0) (rg 1) 0]))) := A
    rw [← List.append_assoc, flat_append, flat_one] at A
    obtain ⟨i1, i2⟩ := two_goes P ok.1 ok.2 S A.left
    have el : (Act.put a v).code.len = (flat (a.code 0 ++ v.code 1)).length + 1 := by
      show (flat (a.code 0 ++ (v.code 1 ++ [.stx .b8 (rg 0) (rg 1) 0]))).length = _
      rw [← List.append_assoc, flat_append, flat_one]; simp [slots]
    simp only [Act.evalWith]
    cases ea : a.val s with
    | none => exact ⟨fun t e => (by cases e), fun _ => i2 (.inl ea)⟩
    | some x =>
      cases ev : v.val s with
      | none => exact ⟨fun t e => (by cases e), fun _ => i2 (.inr ev)⟩
      | some y =>
        simp only [Option.bind_some]
        have g := i1 x y ea ev
        refine ⟨fun t e => ?_, fun e => g.never fun w ⟨S', e1, _⟩ hp _ => ?_⟩
        · unfold St.wrote at e; split at e
          · rename_i hw
            cases e
            show Goes prog vm ((a.code 0).length + ((v.code 1).length + 1)) _ _
            rw [el, ← Nat.add_assoc, ← Nat.add_assoc]
            refine g.bind fun w ⟨S', e1, e2⟩ hp _ => ?_
            rw [← hp]
            refine (insn_goes P (i := .stx .b8 (rg 0) (rg 1) 0) (by decide) S'.rel (at_slot (by rw [hp]; exact A.right)) ?_).mono fun u R => ?_
            · show (memOf w.mem).writes (w.getReg (rg 0) + off 0) 8
              rw [e1, off_zero, UInt64.add_zero, S'.mem]; exact hw
            · refine ⟨R.size, fun r h1 h2 => (R.reg _ (rg_lt h2)).trans (S'.reg r h1 h2), R.flat, R.mem.trans ?_⟩
              show ({ memOf w.mem with byte := put64 (memOf w.mem).byte (w.getReg (rg 0) + off 0) (w.getReg (rg 1)) } : Mem) = _
              rw [e1, e2, off_zero, UInt64.add_zero, S'.mem]
          · cases e
        · refine never_store P S'.flat (at_slot (i := .stx .b8 (rg 0) (rg 1) 0) (by rw [hp]; exact A.right)) fun h => ?_
          rw [e1, off_zero, UInt64.add_zero, S'.mem] at h
          simp [St.wrote, h] at e
  | putAt r o v =>
    intro ok _ vm s q S _ A
    simp only [Act.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have A : At prog vm.pc (flat (v.code 0 ++ [.stx .b8 (rg r) (rg 0) o])) := A
    simp only [flat_append, flat_one] at A
    obtain ⟨i1, i2⟩ := v.goes P 0 ok.2 S A.left
    simp only [Act.evalWith]
    cases ev : v.val s with
    | none => exact ⟨fun t e => (by cases e), fun _ => i2 ev⟩
    | some y =>
      simp only [Option.bind_some]
      have g := i1 y ev
      refine ⟨fun t e => ?_, fun e => g.never fun w ⟨S', _, _⟩ hp _ => ?_⟩
      · unfold St.wrote at e; split at e
        · rename_i hw
          cases e
          show Goes prog vm ((v.code 0).length + 1) (vm.pc + (flat (v.code 0 ++ [.stx .b8 (rg r) (rg 0) o])).length) _
          rw [flat_append, flat_one, List.length_append, ← Nat.add_assoc]
          refine g.bind fun w ⟨S', e1, _⟩ hp _ => ?_
          rw [← hp]
          have er := S'.reg r ok.1.1 ok.1.2
          refine (insn_goes P (i := .stx .b8 (rg r) (rg 0) o) (by simp [Insn.regsOk, rg_lt ok.1.2, rg_lt (show 0 < 11 by omega)]) S'.rel
            (at_slot (by rw [hp]; exact A.right)) ?_).mono fun u R => ?_
          · show (memOf w.mem).writes (w.getReg (rg r) + off o) 8
            rw [er, S'.mem]; exact hw
          · refine ⟨R.size, fun r h1 h2 => (R.reg _ (rg_lt h2)).trans (S'.reg r h1 h2), R.flat, R.mem.trans ?_⟩
            show ({ memOf w.mem with byte := put64 (memOf w.mem).byte (w.getReg (rg r) + off o) (w.getReg (rg 0)) } : Mem) = _
            rw [e1, er, S'.mem]
        · cases e
      · refine never_store P S'.flat (at_slot (i := .stx .b8 (rg r) (rg 0) o) (by rw [hp]; exact A.right)) fun h => ?_
        rw [S'.reg r ok.1.1 ok.1.2, S'.mem] at h
        simp [St.wrote, h] at e
  | need op x y =>
    intro ok _ vm s q S _ A
    simp only [Act.ok, Bool.and_eq_true] at ok
    have A : At prog vm.pc (flat (x.code 0 ++ y.code 1) ++ (some ((⟨op, rg 0, .reg (rg 1)⟩ : Cond).jump (Int16.ofNat (Code.ops refuse).len)) :: flat refuse)) := A
    obtain ⟨i1, i2⟩ := two_goes P ok.1 ok.2 S A.left
    simp only [Act.evalWith]
    cases ex : x.val s with
    | none => exact ⟨fun t e => (by cases e), fun _ => i2 (.inl ex)⟩
    | some a =>
      cases ey : y.val s with
      | none => exact ⟨fun t e => (by cases e), fun _ => i2 (.inr ey)⟩
      | some b =>
        simp only [Option.bind_some]
        have g := i1 a b ex ey
        have j : ∀ w : VmState, Sim w s → w.getReg (rg 0) = a → w.getReg (rg 1) = b → (⟨op, rg 0, .reg (rg 1)⟩ : Cond).holds (stOf w) = evalJcc64 op a b :=
          fun w _ e1 e2 => by rw [← e1, ← e2]; rfl
        by_cases h : evalJcc64 op a b = true
        · rw [ite_eq_left h]
          refine ⟨fun t e => ?_, fun e => by cases e⟩
          cases e
          show Goes prog vm ((x.code 0).length + (y.code 1).length + 1) (vm.pc + ((flat (x.code 0 ++ y.code 1)).length + (1 + (Code.ops refuse).len))) _
          refine g.bind fun w ⟨S', e1, e2⟩ hp _ => ?_
          have := cond_goes P ⟨op, rg 0, .reg (rg 1)⟩ (by simp [Cond.ok, rg]) _ S' (by rw [hp]; exact A.right.head)
          rw [j w S' e1 e2, ite_eq_left h, jump_fwd _ _ (by decide), hp] at this
          rw [← Nat.add_assoc, ← Nat.add_assoc]
          exact this.mono fun _ k => k.1
        · rw [ite_eq_right h]
          refine ⟨fun t e => (by cases e), fun _ => g.never fun w ⟨S', e1, e2⟩ hp _ => ?_⟩
          have := cond_goes P ⟨op, rg 0, .reg (rg 1)⟩ (by simp [Cond.ok, rg]) _ S' (by rw [hp]; exact A.right.head)
          rw [j w S' e1 e2, ite_eq_right h, hp] at this
          exact this.never fun u ⟨S'', _⟩ hq _ => refuse_never P S'' (by rw [hq]; exact A.right.tail)
  | «unless» op x y b ih =>
    intro ok ok' vm s q S hk A
    simp only [Act.ok, Bool.and_eq_true] at ok
    simp only [Act.code, Code.ok, Bool.and_eq_true, decide_eq_true_eq] at ok'
    have A : At prog vm.pc (flat (x.code 0 ++ y.code 1) ++ (some ((⟨op, rg 0, .reg (rg 1)⟩ : Cond).jump (Int16.ofNat b.code.len)) :: b.code.emit (start cs) _)) := A
    obtain ⟨i1, i2⟩ := two_goes P ok.1.1 ok.1.2 S A.left
    simp only [Act.evalWith]
    cases ex : x.val s with
    | none => exact ⟨fun t e => (by cases e), fun _ => i2 (.inl ex)⟩
    | some a =>
      cases ey : y.val s with
      | none => exact ⟨fun t e => (by cases e), fun _ => i2 (.inr ey)⟩
      | some c =>
        simp only [Option.bind_some, Act.costWith, ex, ey, Option.map_some]
        have g := i1 a c ex ey
        have j : ∀ w : VmState, w.getReg (rg 0) = a → w.getReg (rg 1) = c → (⟨op, rg 0, .reg (rg 1)⟩ : Cond).holds (stOf w) = evalJcc64 op a c :=
          fun w e1 e2 => by rw [← e1, ← e2]; rfl
        show Does prog vm _ (vm.pc + ((flat (x.code 0 ++ y.code 1)).length + (1 + b.code.len))) _
        have hop := fun (w : VmState) (S' : Sim w s) (hp : w.pc = vm.pc + (flat (x.code 0 ++ y.code 1)).length) =>
          cond_goes P ⟨op, rg 0, .reg (rg 1)⟩ (by simp [Cond.ok, rg]) _ S' (by rw [hp]; exact A.right.head)
        by_cases h : evalJcc64 op a c = true
        · rw [ite_eq_left h, ite_eq_right (by simp [h]), Nat.add_zero]
          refine ⟨fun t e => ?_, fun e => by cases e⟩
          cases e
          refine g.bind fun w ⟨S', e1, e2⟩ hp _ => ?_
          have := hop w S' hp
          rw [j w e1 e2, ite_eq_left h, jump_fwd _ _ ok'.2.2, hp] at this
          rw [← Nat.add_assoc, ← Nat.add_assoc]
          exact this.mono fun _ k => k.1
        · rw [ite_eq_right h, ite_eq_left (by simp [h])]
          have g' : Goes prog vm ((x.code 0).length + (y.code 1).length + 1) (vm.pc + (flat (x.code 0 ++ y.code 1)).length + 1) fun w => Sim w s := by
            refine g.bind fun w ⟨S', e1, e2⟩ hp _ => ?_
            have := hop w S' hp
            rw [j w e1 e2, ite_eq_right h, hp] at this
            exact this.mono fun _ k => k.1
          have i := fun (w : VmState) (S' : Sim w s) (hp : w.pc = vm.pc + (flat (x.code 0 ++ y.code 1)).length + 1) (hf : w.frames = vm.frames) =>
            ih ok.2 ok'.2.1.2 S' (by rw [hf]; exact hk) (by rw [hp]; exact A.right.tail)
          refine ⟨fun t e => g'.bind fun w S' hp hf => ?_, fun e => g'.never fun w S' hp hf => (i w S' hp hf).2 e⟩
          have := (i w S' hp hf).1 t e
          rwa [hp, Nat.add_assoc (vm.pc + _), Nat.add_assoc vm.pc] at this
  | loop r b ih =>
    intro ok ok' vm s q S hk A
    simp only [Act.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [Act.code, Code.ok, Bool.and_eq_true, decide_eq_true_eq] at ok'
    have hr := rg_lt (show r < 11 by omega)
    let L := b.code.len + 1 + 1
    have A : At prog vm.pc (some ((⟨.eq, rg r, .imm 0⟩ : Cond).jump (Int16.ofNat (b.code.len + 1 + 1))) :: ((b.code.emit (start cs) _ ++ slots (.alu64Imm .add (rg r) (-1))) ++
      [some ((⟨.ne, rg r, .imm 0⟩ : Cond).jump (Int16.ofInt (-(b.code.len + 1 + 1 : Nat))))])) := A
    have z : sext32To64 0 = 0 := by decide
    have m : sext32To64 (-1) = (0 : UInt64) - 1 := by decide
    -- the loop itself, begun with the register at `n + 1`
    have inner : ∀ (n : Nat) {vm' : VmState} {s : St}, Sim vm' s → vm'.frames.size = k → vm'.pc = vm.pc + 1 → (s.reg (rg r)).toNat = n + 1 →
        Does prog vm' (timesCost (b.evalWith callee) (b.costWith callee cost) (rg r) (n + 1) s) (vm.pc + 1 + (b.code.len + 1 + 1))
          (times (b.evalWith callee) (rg r) (n + 1) s) := by
      intro n
      induction n with
      | zero | succ n ihn =>
        intro v s S hk hp hn
        have AB := A.tail
        obtain ⟨i1, i2⟩ := ih ok.1.2 ok'.1.2.1.2.1 S hk (by rw [hp]; exact AB.left.left)
        simp only [times, timesCost]
        cases eb : b.evalWith callee s with
        | none => exact ⟨fun t e => (by simp at e), fun _ => i2 eb⟩
        | some u =>
          have kr := b.keeps_reg C ok.1.1.1 (by omega) ok.1.2 ok.2 eb
          have A3 := AB.left.right
          rw [Code.emit_length] at A3
          have A4 := AB.right
          rw [List.length_append, Code.emit_length] at A4
          have hu := ne_zero_iff (kr ▸ hn : (u.reg (rg r)).toNat = _)
          -- once round, to after the jump back's test
          have round : Goes prog v (b.costWith callee cost s + 1) (vm.pc + 1 + b.code.len + 1) fun w => Sim w (u.set (rg r) (u.reg (rg r) - 1)) := by
            refine (i1 u eb).bind fun w S' hq _ => ?_
            rw [hp] at hq
            rw [← hq]
            refine (sets_goes P (i := addi (rg r) (-1)) (d := r) (v := u.reg (rg r) - 1) (decide_eq_true hr) S'
              (at_slot (by rw [hq]; exact A3)) (of_eq_true (addi_safe _ _ _)) (by omega) ?_).mono fun x ⟨a, b, c, d, g⟩ => ⟨a, fun q h1 h2 => ?_, b, c⟩
            · show (stOf w).set _ (w.getReg (rg r) + sext32To64 (-1)) = _
              rw [S'.reg r ok.1.1.1 (by omega), m, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg (u.reg (rg r)), UInt64.zero_add]
            · by_cases h : q = r
              · subst h; rw [d]; simp
              · rw [g q h2 h, S'.reg q h1 h2, St.set_reg, Regs.set_ne _ _ (rg_ne h2 (by omega) h)]
          have test : ∀ w : VmState, Sim w (u.set (rg r) (u.reg (rg r) - 1)) → (⟨.ne, rg r, .imm 0⟩ : Cond).holds (stOf w) = decide (u.reg (rg r) - 1 ≠ 0) :=
            fun w S' => by
              show (w.getReg (rg r) != sext32To64 0) = _
              rw [S'.reg r ok.1.1.1 (by omega), z]; simp [bne, BEq.beq]
          have jump := fun (w : VmState) (S' : Sim w (u.set (rg r) (u.reg (rg r) - 1))) (hq : w.pc = vm.pc + 1 + b.code.len + 1) =>
            cond_goes P ⟨.ne, rg r, .imm 0⟩ (by simp [Cond.ok, hr]) _ S' (by rw [hq]; exact A4.head)
          simp only [Option.bind_some]
          first
          | -- the last time
            have hz : ¬ (u.reg (rg r) - 1 ≠ 0) := fun h => h (UInt64.toNat_inj.mp (hu.trans rfl))
            refine ⟨fun t e => ?_, fun e => by simp at e⟩
            simp only [Option.some.injEq] at e
            subst e
            have := round.bind fun w S' hq _ => by
              have := jump w S' hq
              rw [test w S', ite_eq_right (by simpa using hz), hq] at this
              exact this.mono fun _ k => k.1
            simpa only [timesCost, Nat.add_zero, Nat.add_assoc] using this
          | have hz : u.reg (rg r) - 1 ≠ 0 := fun h => by rw [h] at hu; simp at hu
            have back : Goes prog v (b.costWith callee cost s + 1 + 1) (vm.pc + 1) fun w => Sim w (u.set (rg r) (u.reg (rg r) - 1)) :=
              round.bind fun w S' hq _ => by
                have := jump w S' hq
                rw [test w S', ite_eq_left (by simpa using hz), hq, show vm.pc + 1 + b.code.len + 1 = (vm.pc + 1) + (b.code.len + 1) by omega,
                  jump_back _ _ (by have := ok'.1.2.2; simp only [Code.len] at this; exact this)] at this
                exact this.mono fun _ k => k.1
            have again := fun (w : VmState) (S' : Sim w (u.set (rg r) (u.reg (rg r) - 1))) (hq : w.pc = vm.pc + 1) (hf : w.frames = v.frames) =>
              ihn S' (by rw [hf]; exact hk) hq (by simpa using hu)
            exact ⟨fun t e => back.bind fun w S' hq hf => (again w S' hq hf).1 t e, fun e => back.never fun w S' hq hf => (again w S' hq hf).2 e⟩
    have first := cond_goes P ⟨.eq, rg r, .imm 0⟩ (by simp [Cond.ok, hr]) _ S A.head
    have test : (⟨.eq, rg r, .imm 0⟩ : Cond).holds (stOf vm) = decide (s.reg (rg r) = 0) := by
      show (vm.getReg (rg r) == sext32To64 0) = _
      rw [S.reg r ok.1.1.1 (by omega), z]; simp [BEq.beq]
    rw [test] at first
    show Does prog vm (1 + timesCost (b.evalWith callee) (b.costWith callee cost) (rg r) (s.reg (rg r)).toNat s) (vm.pc + (1 + (b.code.len + 1 + 1)))
      (times (b.evalWith callee) (rg r) (s.reg (rg r)).toNat s)
    by_cases h : s.reg (rg r) = 0
    · rw [ite_eq_left (by simpa using h), jump_fwd _ _ (by have := ok'.2; simp only [Code.len] at this; exact this)] at first
      rw [h]
      refine ⟨fun t e => ?_, fun e => by simp [times] at e⟩
      simp only [UInt64.toNat_zero, times, Option.some.injEq] at e
      subst e
      simp only [UInt64.toNat_zero, timesCost, Nat.add_zero]
      rw [← Nat.add_assoc vm.pc]
      exact first.mono fun _ k => k.1
    · rw [ite_eq_right (by simpa using h)] at first
      obtain ⟨n, hn⟩ : ∃ n, (s.reg (rg r)).toNat = n + 1 := ⟨(s.reg (rg r)).toNat - 1, by
        have : (s.reg (rg r)).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (e.trans rfl))
        omega⟩
      rw [hn, ← Nat.add_assoc vm.pc]
      refine ⟨fun t e => first.bind fun w ⟨S', _⟩ hq hf => ?_, fun e => first.never fun w ⟨S', _⟩ hq hf => ?_⟩
      · exact (inner n S' (by rw [hf]; exact hk) hq hn).1 t e
      · exact (inner n S' (by rw [hf]; exact hk) hq hn).2 e
  | call g =>
    intro ok _ vm s q S hk A
    simp only [Act.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact C.does g ok.1 ok.2 S hk A.head

/-! ## Calls, and the whole program -/

theorem Sim.enter {vm : VmState} {s : St} (S : Sim vm s) (c : Int64) (fr : Array CallFrame) (pc : Nat) :
    Sim { (vm.setReg 10 (vm.getReg 10 + 4096)) with cu := c, frames := fr, pc } s.enter := by
  have R := (S.rel.set 10 (vm.getReg 10 + 4096) (by decide)).of_eq (vm' := { (vm.setReg 10 (vm.getReg 10 + 4096)) with cu := c, frames := fr, pc }) rfl rfl
  refine ⟨R.size, fun r h1 h2 => ?_, R.flat, R.mem.trans S.mem⟩
  rw [R.reg _ (rg_lt h2)]
  show (if rg r = 10 then vm.getReg 10 + 4096 else vm.getReg (rg r)) = (if rg r = fp then s.reg fp + 4096 else s.reg (rg r))
  by_cases h : rg r = 10
  · rw [ite_eq_left h, ite_eq_left h]; exact congrArg (· + 4096) (S.reg 10 (by omega) (by omega))
  · rw [ite_eq_right h, ite_eq_right h]; exact S.reg r h1 h2

/-- After the body of a function, its zero: the machine is at its `exit`. -/
theorem fn_goes {cs : List Code} (P : Is prog cs) {n f k : Nat} {callee cost} (C : Callee prog cs n f k callee cost) {b : Act}
    (ok : b.ok n f = true) (hf : cs[f]? = some b.fn) {vm : VmState} {s : St} (S : Sim vm s) (hk : vm.frames.size = k) (hp : vm.pc = start cs f) :
    (∀ t, b.evalWith callee s = some t → Goes prog vm (b.costWith callee cost s + 1) (start cs f + b.code.len + 1) fun w => Sim w t ∧ w.getReg (rg 0) = 0) ∧
    (b.evalWith callee s = none → Never prog vm) ∧ prog.insns[start cs f + b.code.len + 1]? = some (some .exit) := by
  obtain ⟨A, -⟩ := P.at_ hf
  have hb : b.fn.ok = true := List.all_eq_true.mp P.ok _ (List.mem_of_getElem? hf)
  simp only [Act.fn, Code.ok, Bool.and_eq_true] at hb
  have A : At prog (start cs f) ((b.code.emit (start cs) _ ++ slots (.alu64Imm .mov 0 0)) ++ [some .exit]) := A
  have A2 := A.left.right
  have A3 := A.right
  rw [Code.emit_length] at A2
  rw [List.length_append, Code.emit_length] at A3
  obtain ⟨i1, i2⟩ := b.goes P C ok hb.1 S hk (by rw [hp]; exact A.left.left)
  refine ⟨fun t e => (i1 t e).bind fun w S' hq _ => ?_, i2, A3.head⟩
  rw [hp] at hq
  rw [← hq]
  exact (sets_goes P (i := .alu64Imm .mov 0 0) (d := 0) (v := 0) (by decide) S' (at_slot (by rw [hq]; exact A2)) rfl (by omega) rfl).mono
    fun x ⟨a, b, c, d, g⟩ => ⟨S'.keep a b c fun q _ h2 => g q h2 (by omega), d⟩

theorem fine_at {fs : List Act} (h : fine fs = true) {f : Nat} {b : Act} (e : fs[f]? = some b) : b.ok fs.length f = true := by
  have hf := (List.getElem?_eq_some_iff.1 e).1
  have := List.all_eq_true.mp h f (List.mem_range.2 hf)
  simpa [e] using this

theorem calls_keeps (fs : List Act) (d f : Nat) (s t : St) (h : calls fs d f s = some t) (r : Nat) (h6 : 6 ≤ r) (h11 : r < 11) :
    t.reg (rg r) = s.reg (rg r) := by
  cases d with
  | zero => cases h
  | succ d =>
    simp only [calls, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, u, _, rfl⟩ := h
    refine leave_hi s u _ ⟨?_, ?_⟩ <;> rw [UInt8.le_iff_toNat_le] <;> simp [rg, Nat.mod_eq_of_lt (show r < 256 by omega)] <;> omega

theorem calls_goes {fs : List Act} (P : Is prog (fs.map Act.fn)) (ok : fine fs = true) :
    ∀ (d f k : Nat), fs.length ≤ f + d → f < fs.length → k + d < 63 → ∀ {vm : VmState} {s : St}, Sim vm s → vm.frames.size = k →
      prog.insns[vm.pc]? = some (some (.callImm (start (fs.map Act.fn) f))) → Does prog vm (callCost fs d f s) (vm.pc + 1) (calls fs d f s)
  | 0, f, _, h1, h2, _, _, _, _, _, _ => by omega
  | d + 1, f, k, h1, h2, h3, vm, s, S, hk, hi => by
    have C : Callee prog (fs.map Act.fn) fs.length f (k + 1) (calls fs d) (callCost fs d) :=
      ⟨fun g h h' _ _ S hk hi => calls_goes P ok d g (k + 1) (by omega) h' (by omega) S hk hi, calls_keeps fs d⟩
    obtain ⟨b, hb⟩ : ∃ b, fs[f]? = some b := ⟨_, List.getElem?_eq_getElem h2⟩
    have hc : (fs.map Act.fn)[f]? = some b.fn := by simp [hb]
    simp only [calls, callCost, hb, Option.bind_some]
    by_cases poor : vm.cu.toInt ≤ 0
    · exact ⟨fun t e => ⟨fun h => by omega, fun _ => never_poor poor⟩, fun _ => never_poor poor⟩
    obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi (by omega)
    obtain ⟨Af, hs⟩ := P.at_ hc
    obtain ⟨i0, l0, h0⟩ := b.fn.emit_head (start (fs.map Act.fn)) b.fn.out [some .exit] ⟨_, _, rfl⟩
    have hns : prog.insns[start (fs.map Act.fn) f]!.isNone = false := by
      rw [h0] at Af
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Af.head]; rfl
    let fr : CallFrame := ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, vm.pc + 1⟩
    let v1 : VmState := { (vm.setReg 10 (vm.getReg 10 + 4096)) with
      cu := vm.cu - 1, frames := vm.frames.push fr, pc := start (fs.map Act.fn) f }
    have s1 : stepInsn prog defaultSyscallHandler vm = .cont v1 := by
      simp only [stepInsn, c0, c1, c2, ite_false]
      rw [ite_eq_right (by simp only [hns, Bool.or_false, decide_eq_true_eq]; omega),
        ite_eq_right (by rw [P.depth]; show ¬ vm.frames.size + 1 ≥ 64; omega)]
      simp only [callFrameBump, P.version, P.gaps, P.frame]
      rfl
    have S1 : Sim v1 s.enter := S.enter _ _ _
    obtain ⟨g1, g2, hx⟩ := fn_goes P C (fine_at ok hb) hc S1 (by show (vm.frames.push fr).size = _; simp [hk]) rfl
    have back := Steps.one s1
    have fin : ∀ (u : St) (v2 : VmState), Sim v2 u → v2.pc = start (fs.map Act.fn) f + b.code.len + 1 → v2.frames = vm.frames.push fr →
        0 < v2.cu.toInt → ∃ v3, Steps prog 1 v2 v3 ∧ v3.pc = vm.pc + 1 ∧ v3.cu.toInt = v2.cu.toInt - 1 ∧ v3.frames = vm.frames ∧ Sim v3 (s.leave u) := fun u v2 S2 p2 f2 h => by
      obtain ⟨k0, k1, k2, k3⟩ := step_at (vm := v2) P.size (by rw [p2]; exact hx) h
      let v3 : VmState := { (((((v2.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10
        fr.savedR10) with cu := v2.cu - 1, frames := vm.frames, pc := vm.pc + 1 }
      have s3 : stepInsn prog defaultSyscallHandler v2 = .cont v3 := by
        simp only [stepInsn, k0, k1, k2, ite_false]
        rw [ite_eq_left (by rw [f2]; simp)]
        simp only [f2, back!_push, Array.pop_push]
        rfl
      refine ⟨v3, Steps.one s3, rfl, k3, rfl, ?_⟩
      have R3 : VRel v3 _ := ((((S2.rel.set 6 fr.savedR6 (by decide)).set 7 fr.savedR7 (by decide)).set 8 fr.savedR8 (by decide)).set 9
        fr.savedR9 (by decide)).set 10 fr.savedR10 (by decide) |>.of_eq rfl rfl
      refine ⟨R3.size, fun r h6 h11 => ?_, R3.flat, R3.mem.trans S2.mem⟩
      rw [R3.reg _ (rg_lt h11), leave_hi s u (rg r) (by
        constructor <;> rw [UInt8.le_iff_toNat_le] <;> simp [rg, Nat.mod_eq_of_lt (show r < 256 by omega)] <;> omega)]
      simp only [St.set_reg, Regs.set_apply]
      rw [← S.reg r h6 h11]
      rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10) with rfl | rfl | rfl | rfl | rfl <;> rfl
    have c1' : v1.cu.toInt = vm.cu.toInt - 1 := c3
    refine ⟨fun t e => ?_, fun e => (g2 (by simpa using e)).back back⟩
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨u, e, rfl⟩ := e
    have g := g1 u e
    constructor
    · intro hc
      obtain ⟨v2, s2, p2, q2, f2, S2, -⟩ := g.1 (by omega)
      obtain ⟨v3, s3, p3, q3, f3, S3⟩ := fin u v2 S2 p2 f2 (by omega)
      refine ⟨v3, ?_, p3, by omega, f3, S3⟩
      have := back.trans (s2.trans s3)
      rwa [show ∀ x : Nat, 1 + (x + 1 + 1) = x + 3 from fun x => by omega] at this
    · intro hc
      by_cases h : v1.cu.toInt < ((b.costWith (calls fs d) (callCost fs d) s.enter + 1 : Nat) : Int)
      · exact (g.2 h).back back
      · obtain ⟨v2, s2, _, q2, _⟩ := g.1 (by omega)
        exact (Never.back s2 (never_poor (by omega))).back back

/-- What a program does with its input: its first function, with the others to call. -/
noncomputable def evalMain (fs : List Act) (s : St) : Option St := (fs[0]?).bind fun b => b.evalWith (calls fs fs.length) s

/-- The units it takes. -/
noncomputable def costMain (fs : List Act) (s : St) : Nat :=
  match fs[0]? with
  | some b => b.costWith (calls fs fs.length) (callCost fs fs.length) s + 2
  | none => 0

/-- **When the machine accepts, and what it leaves.** From a program's entry, in the state `s`: a run that ends with success ends in the state
`evalMain` gives, with zero in `r0`, and had the units; and where `evalMain` gives a state and the units are there, the run ends with success. -/
theorem accepts_iff {fs : List Act} (P : Is prog (fs.map Act.fn)) (ok : fine fs = true) (few : fs.length < 62) {vm : VmState} {s : St} (S : Sim vm s)
    (hp : vm.pc = 0) (hf : vm.frames = #[]) :
    (∀ k v, runFuel prog defaultSyscallHandler k vm = .halt .ok v →
      ∃ t, evalMain fs s = some t ∧ (costMain fs s : Int) ≤ vm.cu.toInt ∧ Sim v t ∧ v.getReg (rg 0) = 0) ∧
    (∀ t, evalMain fs s = some t → (costMain fs s : Int) ≤ vm.cu.toInt →
      ∃ v, runFuel prog defaultSyscallHandler (costMain fs s) vm = .halt .ok v ∧ Sim v t ∧ v.getReg (rg 0) = 0 ∧
        v.cu.toInt = vm.cu.toInt - costMain fs s) := by
  unfold evalMain costMain
  cases hb : fs[0]? with
  | none =>
    refine ⟨fun k v h => ?_, fun t e => by cases e⟩
    have : fs = [] := by simpa using hb
    subst this
    have hn : prog.numSlots = 0 := by rw [P.slots]; rfl
    exact absurd h (by
      by_cases hc : vm.cu.toInt ≤ 0
      · exact never_poor hc k v
      · refine never_halt (c := .executionOverrun) ?_ (by decide) k v
        have hc' : ¬ vm.cu ≤ 0 := fun h => hc (Int64.le_iff_toInt_le.mp h)
        simp only [stepInsn, hc', ite_false]
        rw [ite_eq_left (by omega)]
        exact ⟨_, rfl⟩)
  | some b =>
    simp only [Option.bind_some]
    have hl := (List.getElem?_eq_some_iff.1 hb).1
    have C : Callee prog (fs.map Act.fn) fs.length 0 0 (calls fs fs.length) (callCost fs fs.length) :=
      ⟨fun g h h' _ _ S hk hi => calls_goes P ok _ g 0 (by omega) h' (by omega) S hk hi, calls_keeps fs _⟩
    obtain ⟨g1, g2, hx⟩ := fn_goes P C (fine_at ok hb) (by simp [hb]) S (by simp [hf]) (by simp [hp, start])
    have done : ∀ t, b.evalWith (calls fs fs.length) s = some t → (b.costWith (calls fs fs.length) (callCost fs fs.length) s + 2 : Nat) ≤ vm.cu.toInt →
        ∃ v, runFuel prog defaultSyscallHandler (b.costWith (calls fs fs.length) (callCost fs fs.length) s + 2) vm = .halt .ok v ∧ Sim v t ∧
          v.getReg (rg 0) = 0 ∧ v.cu.toInt = vm.cu.toInt - (b.costWith (calls fs fs.length) (callCost fs fs.length) s + 2 : Nat) := fun t e hc => by
      obtain ⟨v, s2, p2, q2, f2, S2, z⟩ := (g1 t e).1 (by omega)
      obtain ⟨k0, k1, k2, k3⟩ := step_at (vm := v) P.size (by rw [p2]; exact hx) (by omega)
      refine ⟨{ v with cu := v.cu - 1 }, ?_, S2.keep S2.size S2.flat S2.mem fun _ _ _ => rfl, z, by show (v.cu - 1).toInt = _; omega⟩
      rw [show b.costWith (calls fs fs.length) (callCost fs fs.length) s + 2 = b.costWith (calls fs fs.length) (callCost fs fs.length) s + 1 + 1 by omega, s2 1]
      simp only [runFuel, stepInsn, k0, k1, k2, ite_false]
      rw [ite_eq_right (by rw [f2, hf]; simp)]
    refine ⟨fun k v h => ?_, done⟩
    cases e : b.evalWith (calls fs fs.length) s with
    | none => exact absurd h (g2 e k v)
    | some t =>
      by_cases hc : ((b.costWith (calls fs fs.length) (callCost fs fs.length) s + 2 : Nat) : Int) ≤ vm.cu.toInt
      · obtain ⟨v', h', S', z, -⟩ := done t e hc
        have a := runFuel_halt_mono prog _ _ _ _ _ h (by decide) _ (Nat.le_max_left _ (b.costWith (calls fs fs.length) (callCost fs fs.length) s + 2))
        have a' := runFuel_halt_mono prog _ _ _ _ _ h' (by decide) _ (Nat.le_max_right k _)
        rw [a] at a'
        cases a'
        exact ⟨t, rfl, hc, S', z⟩
      · refine absurd h ?_
        by_cases h1 : vm.cu.toInt < ((b.costWith (calls fs fs.length) (callCost fs fs.length) s + 1 : Nat) : Int)
        · exact (g1 t e).2 h1 k v
        · obtain ⟨w, s2, _, q2, _⟩ := (g1 t e).1 (by omega)
          exact Never.back s2 (never_poor (by omega)) k v

#assert_std_axioms accepts_iff

end
end SolanaLift.Asm
