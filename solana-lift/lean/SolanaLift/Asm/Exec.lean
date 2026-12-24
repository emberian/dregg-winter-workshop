-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Code
import Dsig.Emit.Sha256Bytes

/-!
# What a `Code` does

A state is the registers, a function of their number, and the memory, a function of the address: the byte there, and
whether a program may read and write it. `Runs fs d c s n o` says that `c`, a piece of the program `fs`, takes `s`
to `o` in `n` compute units, calling at most `d` deep: `o` is a state and whether the function goes on there or returns.
`Exec fs d c s n s'` is that it goes on. `SolanaLift.Asm.Run` proves that the machine does so.

A program may make four system calls (`Sys`): `sol_sha256`, whose digest is `Dsig.Sha256.sha256` of the bytes of its
slices, `sol_memcpy_`, `sol_memset_` and `sol_log_compute_units_`, each with the units the runtime charges for it and
the conditions under which it does not fault. `SolanaLift.Asm.System` proves that trjitt's machine makes them so.
-/

namespace SolanaLift.Asm
open Trjitt.Sbpf

set_option autoImplicit false

abbrev Regs := Reg → UInt64

def Regs.set (R : Regs) (r : Reg) (v : UInt64) : Regs := fun q => if q = r then v else R q

@[simp] theorem Regs.set_self (R : Regs) (r : Reg) (v : UInt64) : R.set r v r = v := by simp [Regs.set]
theorem Regs.set_ne (R : Regs) {r q : Reg} (v : UInt64) (h : q ≠ r) : R.set r v q = R q := by simp [Regs.set, h]
theorem Regs.set_apply (R : Regs) (r q : Reg) (v : UInt64) : R.set r v q = if q = r then v else R q := rfl

/-- The memory: `rd a` and `wr a` do not change as a program runs. -/
structure Mem where
  byte : UInt64 → UInt8
  rd : UInt64 → Prop
  wr : UInt64 → Prop

def get16 (b : UInt64 → UInt8) (a : UInt64) : UInt64 := (b a).toUInt64 ||| (b (a + 1)).toUInt64 <<< 8

def get64 (b : UInt64 → UInt8) (a : UInt64) : UInt64 :=
  (b a).toUInt64 ||| (b (a + 1)).toUInt64 <<< 8 ||| (b (a + 2)).toUInt64 <<< 16 ||| (b (a + 3)).toUInt64 <<< 24 |||
  (b (a + 4)).toUInt64 <<< 32 ||| (b (a + 5)).toUInt64 <<< 40 ||| (b (a + 6)).toUInt64 <<< 48 |||
  (b (a + 7)).toUInt64 <<< 56

def get32 (b : UInt64 → UInt8) (a : UInt64) : UInt64 :=
  (b a).toUInt64 ||| (b (a + 1)).toUInt64 <<< 8 ||| (b (a + 2)).toUInt64 <<< 16 ||| (b (a + 3)).toUInt64 <<< 24

/-- The bytes with the low half of `v` at `a`. -/
def put32 (b : UInt64 → UInt8) (a v : UInt64) : UInt64 → UInt8 := fun x =>
  if x - a < 4 then (v >>> (8 * (x - a))).toUInt8 else b x

/-- The bytes with the word `v` at `a`. -/
def put64 (b : UInt64 → UInt8) (a v : UInt64) : UInt64 → UInt8 := fun x =>
  if x - a < 8 then (v >>> (8 * (x - a))).toUInt8 else b x

def Mem.reads (m : Mem) (a : UInt64) (n : UInt64) : Prop := ∀ i, i < n → m.rd (a + i)
def Mem.writes (m : Mem) (a : UInt64) (n : UInt64) : Prop := ∀ i, i < n → m.wr (a + i)

structure St where
  reg : Regs
  mem : Mem

def St.set (s : St) (r : Reg) (v : UInt64) : St := { s with reg := s.reg.set r v }

@[simp] theorem St.set_mem (s : St) (r : Reg) (v : UInt64) : (s.set r v).mem = s.mem := rfl
@[simp] theorem St.set_reg (s : St) (r : Reg) (v : UInt64) : (s.set r v).reg = s.reg.set r v := rfl

def off (o : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt o.toInt)

/-- One instruction that goes on at the next. The others, and any this development does not use, do nothing here. -/
inductive Op : Insn → St → St → Prop where
  | aluImm (op d i s v) : evalAlu64 .v3 op true (s.reg d) (sext32To64 i) = some v → Op (.alu64Imm op d i) s (s.set d v)
  | aluReg (op d r s v) : evalAlu64 .v3 op false (s.reg d) (s.reg r) = some v → Op (.alu64Reg op d r) s (s.set d v)
  | const (d v s) : Op (.lddw d v) s (s.set d v)
  | ld64 (d r o s) : s.mem.reads (s.reg r + off o) 8 → Op (.ldx .b8 d r o) s (s.set d (get64 s.mem.byte (s.reg r + off o)))
  | ld16 (d r o s) : s.mem.reads (s.reg r + off o) 2 → Op (.ldx .b2 d r o) s (s.set d (get16 s.mem.byte (s.reg r + off o)))
  | st64 (d r o s) : s.mem.writes (s.reg d + off o) 8 →
      Op (.stx .b8 d r o) s { s with mem := { s.mem with byte := put64 s.mem.byte (s.reg d + off o) (s.reg r) } }
  /-- A byte, zero-extended. -/
  | ld8 (d r o s) : s.mem.reads (s.reg r + off o) 1 →
      Op (.ldx .b1 d r o) s (s.set d (s.mem.byte (s.reg r + off o)).toUInt64)
  /-- Four bytes, zero-extended. -/
  | ld32 (d r o s) : s.mem.reads (s.reg r + off o) 4 → Op (.ldx .b4 d r o) s (s.set d (get32 s.mem.byte (s.reg r + off o)))
  /-- The low half of a register. -/
  | st32 (d r o s) : s.mem.writes (s.reg d + off o) 4 →
      Op (.stx .b4 d r o) s { s with mem := { s.mem with byte := put32 s.mem.byte (s.reg d + off o) (s.reg r) } }

inductive Ops : List Insn → St → St → Prop where
  | nil (s) : Ops [] s s
  | cons {i is s t u} : Op i s t → Ops is t u → Ops (i :: is) s u

theorem Ops.append {a b : List Insn} {s t u : St} (h : Ops a s t) (k : Ops b t u) : Ops (a ++ b) s u := by
  induction h with
  | nil => exact k
  | cons o _ ih => exact .cons o (ih k)

def Src.val (x : Src) (s : St) : UInt64 :=
  match x with
  | .reg r => s.reg r
  | .imm i => sext32To64 i

def Cond.holds (c : Cond) (s : St) : Bool := evalJcc64 c.op (s.reg c.dst) (c.src.val s)

/-- What a function starts with: the frame after its caller's. -/
def St.enter (s : St) : St := s.set fp (s.reg fp + 4096)

/-- What its caller has after it returned `t`: its own `r6` to `r10`. -/
def St.leave (s t : St) : St :=
  { t with reg := fun q => if 6 ≤ q ∧ q ≤ 10 then s.reg q else t.reg q }

/-! ## System calls -/

/-- The system calls a program may make, by the numbers the runtime knows them by (murmur3 of their names). -/
abbrev sysSha256 : UInt32 := 0x11f49d86
abbrev sysMemcpy : UInt32 := 0x717cc4a3
abbrev sysMemset : UInt32 := 0x3770fb22
abbrev sysLogUnits : UInt32 := 0x52ba5096

def sysKeys : List UInt32 := [sysSha256, sysMemcpy, sysMemset, sysLogUnits]

/-- The `n` bytes from `a` on. -/
def bytesAt (b : UInt64 → UInt8) (a : UInt64) (n : Nat) : List UInt8 := (List.range n).map fun i => b (a + UInt64.ofNat i)

/-- The bytes with `l` written from `a` on. -/
def putBytes (b : UInt64 → UInt8) (a : UInt64) (l : List UInt8) : UInt64 → UInt8 := fun x =>
  if (x - a).toNat < l.length then l.getD (x - a).toNat 0 else b x

/-- The state with `l` written from `a` on. -/
def St.put (s : St) (a : UInt64) (l : List UInt8) : St := { s with mem := { s.mem with byte := putBytes s.mem.byte a l } }

/-- Slice `i` of an array of slices at `a`, two words: its address and its length. -/
def slicePtr (b : UInt64 → UInt8) (a : UInt64) (i : Nat) : UInt64 := get64 b (a + UInt64.ofNat (16 * i))
def sliceLen (b : UInt64 → UInt8) (a : UInt64) (i : Nat) : UInt64 := get64 b (a + UInt64.ofNat (16 * i + 8))

/-- What `sol_sha256` hashes: the `n` slices of the array at `a`, one after another. -/
def hashInput (b : UInt64 → UInt8) (a : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i => bytesAt b (slicePtr b a i) (sliceLen b a i).toNat

/-- The units of `sol_sha256`: 85, and for each slice the larger of 10 and half its length. -/
def hashUnits (b : UInt64 → UInt8) (a : UInt64) (n : Nat) : Nat :=
  85 + ((List.range n).map fun i => max 10 ((sliceLen b a i).toNat / 2)).sum

/-- The units `sol_memcpy_` and `sol_memset_` charge for `len` bytes. -/
def memUnits (len : UInt64) : Nat := max 10 (len.toNat / 250)

def absDiff (a b : UInt64) : UInt64 := if b ≤ a then a - b else b - a

/-- What one system call does, and the units it charges besides those of its instruction. -/
inductive Sys : UInt32 → St → Nat → St → Prop where
  /-- The digest of the `r2` slices of the array at `r1`, to the 32 bytes at `r3`. There are at most 20,000 slices, and
  their array is on a multiple of 8 and below the input region (on the stack, the heap or the read-only data). -/
  | sha256 (s : St) :
      s.reg r2 ≤ 20000 →
      s.mem.reads (s.reg r1) (s.reg r2 * 16) →
      (s.reg r2 ≠ 0 → s.reg r1 % 8 = 0 ∧ s.reg r1 < 0x400000000) →
      (∀ i, i < (s.reg r2).toNat →
        s.mem.reads (slicePtr s.mem.byte (s.reg r1) i) (sliceLen s.mem.byte (s.reg r1) i)) →
      s.mem.writes (s.reg r3) 32 →
      Sys sysSha256 s (hashUnits s.mem.byte (s.reg r1) (s.reg r2).toNat)
        ((s.put (s.reg r3) (Dsig.Sha256.sha256 (hashInput s.mem.byte (s.reg r1) (s.reg r2).toNat))).set r0 0)
  /-- The `r3` bytes at `r2`, to `r1`; the two do not overlap. -/
  | memcpy (s : St) :
      s.mem.writes (s.reg r1) (s.reg r3) → s.mem.reads (s.reg r2) (s.reg r3) →
      (s.reg r3 = 0 ∨ s.reg r3 ≤ absDiff (s.reg r1) (s.reg r2)) →
      Sys sysMemcpy s (memUnits (s.reg r3))
        ((s.put (s.reg r1) (bytesAt s.mem.byte (s.reg r2) (s.reg r3).toNat)).set r0 0)
  /-- The `r3` bytes at `r1`, set to the low byte of `r2`. -/
  | memset (s : St) :
      s.mem.writes (s.reg r1) (s.reg r3) →
      Sys sysMemset s (memUnits (s.reg r3))
        ((s.put (s.reg r1) (List.replicate (s.reg r3).toNat (s.reg r2).toUInt8)).set r0 0)
  | logUnits (s : St) : Sys sysLogUnits s 100 (s.set r0 0)

/-- Where a piece of code leaves the machine: at what comes after it, or returning from the function. -/
inductive Out where
  | on (s : St)
  | ret (s : St)

def Out.st : Out → St
  | .on s | .ret s => s

/-- What a return leaves in `r0`, and the units of that. The `exit` is the function's. -/
def St.leaving (s : St) : Option Int32 → St
  | none => s
  | some v => s.set r0 (sext32To64 v)
def leavingUnits : Option Int32 → Nat
  | none => 0
  | some _ => 1

/-- `c`, a piece of the program `fs`, takes `s` in `n` units to where `Out` says, calling at most `d` deep. -/
inductive Runs (fs : List Code) : Nat → Code → St → Nat → Out → Prop where
  | ops {d is s t} : Ops is s t → Runs fs d (.ops is) s is.length (.on t)
  | seq {d a b s t n m o} : Runs fs d a s n (.on t) → Runs fs d b t m o → Runs fs d (.seq a b) s (n + m) o
  | seqRet {d a b s t n} : Runs fs d a s n (.ret t) → Runs fs d (.seq a b) s n (.ret t)
  | skip {d c b s} : c.holds s = true → Runs fs d (.unless c b) s 1 (.on s)
  | enter {d c b s n o} : c.holds s = false → Runs fs d b s n o → Runs fs d (.unless c b) s (n + 1) o
  | done {d c b s t n} : Runs fs d b s n (.on t) → c.holds t = false → Runs fs d (.loop b c) s (n + 1) (.on t)
  | again {d c b s t n m o} : Runs fs d b s n (.on t) → c.holds t = true → Runs fs d (.loop b c) t m o →
      Runs fs d (.loop b c) s (n + 1 + m) o
  | loopRet {d c b s t n} : Runs fs d b s n (.ret t) → Runs fs d (.loop b c) s n (.ret t)
  /-- However the function returns, its caller goes on. -/
  | call {d f b s n o} : fs[f]? = some b → Runs fs d b s.enter n o → Runs fs (d + 1) (.call f) s (n + 2) (.on (s.leave o.st))
  /-- A system call: its units and the instruction's. -/
  | sys {d k s n t} : Sys k s n t → Runs fs d (.ops [.callSyscall k]) s (n + 1) (.on t)
  | left {d c a b s n o} : c.holds s = true → Runs fs d a s n o → Runs fs d (.ite c a b) s (n + 1) o
  | right {d c a b s t n} : c.holds s = false → Runs fs d b s n (.on t) → Runs fs d (.ite c a b) s (n + 2) (.on t)
  | rightRet {d c a b s t n} : c.holds s = false → Runs fs d b s n (.ret t) → Runs fs d (.ite c a b) s (n + 1) (.ret t)
  | ret {d v s} : Runs fs d (.ret v) s (leavingUnits v) (.ret (s.leaving v))
  | out {d c v s} : c.holds s = true → Runs fs d (.guard c v) s (1 + leavingUnits v) (.ret (s.leaving v))
  | pass {d c v s} : c.holds s = false → Runs fs d (.guard c v) s 1 (.on s)

/-- A run may be allowed to call deeper than it does. -/
theorem Runs.mono {fs : List Code} {d : Nat} {c : Code} {s : St} {n : Nat} {o : Out} (r : Runs fs d c s n o) : ∀ {d' : Nat}, d ≤ d' → Runs fs d' c s n o := by
  induction r with
  | ops h => intro _ _; exact .ops h
  | seq _ _ iha ihb => intro _ l; exact .seq (iha l) (ihb l)
  | seqRet _ ih => intro _ l; exact .seqRet (ih l)
  | skip e => intro _ _; exact .skip e
  | enter e _ ih => intro _ l; exact .enter e (ih l)
  | done _ e ih => intro _ l; exact .done (ih l) e
  | again _ e _ ih ih' => intro _ l; exact .again (ih l) e (ih' l)
  | loopRet _ ih => intro _ l; exact .loopRet (ih l)
  | call h _ ih =>
    intro d' l
    cases d' with
    | zero => omega
    | succ d' => exact .call h (ih (by omega))
  | sys h => intro _ _; exact .sys h
  | left e _ ih => intro _ l; exact .left e (ih l)
  | right e _ ih => intro _ l; exact .right e (ih l)
  | rightRet e _ ih => intro _ l; exact .rightRet e (ih l)
  | ret => intro _ _; exact .ret
  | out e => intro _ _; exact .out e
  | pass e => intro _ _; exact .pass e

/-- The system call that the instructions are. -/
def sysOf : List Insn → Option UInt32
  | [.callSyscall k] => some k
  | _ => none

theorem sysOf_some {is : List Insn} {k : UInt32} (h : sysOf is = some k) : is = [.callSyscall k] := by
  unfold sysOf at h
  split at h
  · cases h; rfl
  · cases h

/-- It has no return of its own. -/
def Code.straight : Code → Bool
  | .ops _ | .call _ => true
  | .seq a b | .ite _ a b => a.straight && b.straight
  | .unless _ b | .loop b _ => b.straight
  | .ret _ | .guard _ _ => false

/-- And so it goes on. -/
theorem Runs.straight {fs : List Code} {d : Nat} {c : Code} {s : St} {n : Nat} {o : Out} (r : Runs fs d c s n o) : c.straight = true → ∃ t, o = .on t := by
  induction r with
  | ops | skip | sys | pass | call | done => intro _; exact ⟨_, rfl⟩
  | seq _ _ _ ih => intro h; simp only [Code.straight, Bool.and_eq_true] at h; exact ih h.2
  | seqRet _ ih => intro h; simp only [Code.straight, Bool.and_eq_true] at h; exact ih h.1
  | enter _ _ ih => intro h; exact ih h
  | again _ _ _ _ ih => intro h; exact ih h
  | loopRet _ ih => intro h; exact ih h
  | left _ _ ih => intro h; simp only [Code.straight, Bool.and_eq_true] at h; exact ih h.1
  | right => intro _; exact ⟨_, rfl⟩
  | rightRet _ _ ih => intro h; simp only [Code.straight, Bool.and_eq_true] at h; exact ih h.2
  | ret | out => intro h; cases h

/-- `c` goes on from `s` at `t`, in `n` units. -/
abbrev Exec (fs : List Code) (d : Nat) (c : Code) (s : St) (n : Nat) (t : St) : Prop := Runs fs d c s n (.on t)

namespace Exec
variable {fs : List Code}
theorem ops {d is s t} (h : Ops is s t) : Exec fs d (.ops is) s is.length t := Runs.ops h
theorem seq {d a b s t u n m} (h : Exec fs d a s n t) (k : Exec fs d b t m u) : Exec fs d (.seq a b) s (n + m) u := Runs.seq h k
theorem skip {d c b s} (h : c.holds s = true) : Exec fs d (.unless c b) s 1 s := Runs.skip h
theorem enter {d c b s t n} (h : c.holds s = false) (k : Exec fs d b s n t) : Exec fs d (.unless c b) s (n + 1) t := Runs.enter h k
theorem done {d c b s t n} (h : Exec fs d b s n t) (k : c.holds t = false) : Exec fs d (.loop b c) s (n + 1) t := Runs.done h k
theorem again {d c b s t u n m} (h : Exec fs d b s n t) (k : c.holds t = true) (l : Exec fs d (.loop b c) t m u) :
    Exec fs d (.loop b c) s (n + 1 + m) u := Runs.again h k l
theorem call {d f b s t n} (h : fs[f]? = some b) (k : Exec fs d b s.enter n t) : Exec fs (d + 1) (.call f) s (n + 2) (s.leave t) := Runs.call h k
theorem sys {d k s n t} (h : Sys k s n t) : Exec fs d (.ops [.callSyscall k]) s (n + 1) t := Runs.sys h
end Exec

/-! ## Reading what was written -/

/-- Words with the same bits are one. -/
theorem bits64 {x y : UInt64} (h : ∀ i, i < 64 → x.toBitVec.getLsbD i = y.toBitVec.getLsbD i) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

/-- Bit `i` of a byte moved up by `k`. -/
theorem byte_shift_bit (x : UInt8) (k i : Nat) (hk : k < 64) :
    (x.toUInt64 <<< UInt64.ofNat k).toBitVec.getLsbD i = (decide (i < 64) && decide (k ≤ i) && x.toBitVec.getLsbD (i - k)) := by
  have e : (UInt64.ofNat k).toBitVec.toNat = k := by
    show (UInt64.ofNat k).toNat = k
    rw [UInt64.toNat_ofNat']; omega
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, BitVec.toNat_umod, e,
    show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt hk, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases h1 : i < 64
  · by_cases h2 : k ≤ i
    · simp [h1, h2, show ¬ i < k by omega, show i - k < 64 by omega]
    · simp [h2, show i < k by omega]
  · simp [h1]

/-- A word is its bytes put together. -/
theorem word_of_bytes (v : UInt64) : (v.toUInt8.toUInt64 ||| (v >>> 8).toUInt8.toUInt64 <<< 8 ||| (v >>> 16).toUInt8.toUInt64 <<< 16 |||
  (v >>> 24).toUInt8.toUInt64 <<< 24 ||| (v >>> 32).toUInt8.toUInt64 <<< 32 ||| (v >>> 40).toUInt8.toUInt64 <<< 40 |||
  (v >>> 48).toUInt8.toUInt64 <<< 48 ||| (v >>> 56).toUInt8.toUInt64 <<< 56) = v := by
  have z (x : UInt8) (i : Nat) (hi : i < 64) : x.toUInt64.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
    rw [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]; simp [hi]
  have b (k i : Nat) (hk : k < 64) : ((v >>> UInt64.ofNat k).toUInt8).toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD (k + i)) := by
    have e : (UInt64.ofNat k).toBitVec.toNat = k := by
      show (UInt64.ofNat k).toNat = k
      rw [UInt64.toNat_ofNat']; omega
    rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
      BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, e, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt hk]
  apply bits64
  intro i hi
  have b0 : v.toUInt8.toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD i) := by
    rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, z _ _ hi, b0]
  rw [show (8:UInt64) = UInt64.ofNat 8 from rfl, show (16:UInt64) = UInt64.ofNat 16 from rfl, show (24:UInt64) = UInt64.ofNat 24 from rfl,
    show (32:UInt64) = UInt64.ofNat 32 from rfl, show (40:UInt64) = UInt64.ofNat 40 from rfl, show (48:UInt64) = UInt64.ofNat 48 from rfl,
    show (56:UInt64) = UInt64.ofNat 56 from rfl]
  simp only [byte_shift_bit _ _ _ (show 8 < 64 by decide), byte_shift_bit _ _ _ (show 16 < 64 by decide), byte_shift_bit _ _ _ (show 24 < 64 by decide),
    byte_shift_bit _ _ _ (show 32 < 64 by decide), byte_shift_bit _ _ _ (show 40 < 64 by decide), byte_shift_bit _ _ _ (show 48 < 64 by decide),
    byte_shift_bit _ _ _ (show 56 < 64 by decide), b _ _ (show 8 < 64 by decide), b _ _ (show 16 < 64 by decide), b _ _ (show 24 < 64 by decide),
    b _ _ (show 32 < 64 by decide), b _ _ (show 40 < 64 by decide), b _ _ (show 48 < 64 by decide), b _ _ (show 56 < 64 by decide), hi,
    decide_true, Bool.true_and]
  have k (n : Nat) : (decide (n ≤ i) && (decide (i - n < 8) && v.toBitVec.getLsbD (n + (i - n)))) =
      (decide (n ≤ i ∧ i < n + 8) && v.toBitVec.getLsbD i) := by
    by_cases h : n ≤ i
    · rw [Nat.add_sub_cancel' h]; simp [h, show (i - n < 8) ↔ (i < n + 8) by omega]
    · simp [h]
  simp only [k, ← Bool.and_or_distrib_right]
  have : (decide (i < 8) || decide (8 ≤ i ∧ i < 8 + 8) || decide (16 ≤ i ∧ i < 16 + 8) || decide (24 ≤ i ∧ i < 24 + 8) ||
      decide (32 ≤ i ∧ i < 32 + 8) || decide (40 ≤ i ∧ i < 40 + 8) || decide (48 ≤ i ∧ i < 48 + 8) || decide (56 ≤ i ∧ i < 56 + 8)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  rw [this, Bool.true_and]

theorem get64_put64 (b : UInt64 → UInt8) (a v : UInt64) : get64 (put64 b a v) a = v := by
  simp only [get64, put64]
  have h : ∀ i : UInt64, a + i - a = i := fun i => by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  simp only [h, UInt64.sub_self]
  simp only [show (0:UInt64) < 8 from by decide, show (1:UInt64) < 8 from by decide, show (2:UInt64) < 8 from by decide,
    show (3:UInt64) < 8 from by decide, show (4:UInt64) < 8 from by decide, show (5:UInt64) < 8 from by decide,
    show (6:UInt64) < 8 from by decide, show (7:UInt64) < 8 from by decide, ite_true, UInt64.mul_zero]
  exact word_of_bytes v

/-- Bytes that a change at `a` leaves are read as before. -/
theorem get64_congr {b b' : UInt64 → UInt8} {a : UInt64} (h : ∀ i, i < 8 → b (a + i) = b' (a + i)) :
    get64 b a = get64 b' a := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero] at h0
  simp only [get64, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

theorem get16_congr {b b' : UInt64 → UInt8} {a : UInt64} (h : ∀ i, i < 2 → b (a + i) = b' (a + i)) :
    get16 b a = get16 b' a := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero] at h0
  simp only [get16, h0, h 1 (by decide)]

theorem put64_apart (b : UInt64 → UInt8) {a v x : UInt64} (h : ¬ x - a < 8) : put64 b a v x = b x := by
  simp [put64, h]

theorem put32_apart (b : UInt64 → UInt8) {a v x : UInt64} (h : ¬ x - a < 4) : put32 b a v x = b x := by
  simp [put32, h]

theorem get32_congr {b b' : UInt64 → UInt8} {a : UInt64} (h : ∀ i, i < 4 → b (a + i) = b' (a + i)) :
    get32 b a = get32 b' a := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero] at h0
  simp only [get32, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- The low half of a word is its four low bytes put together. -/
theorem half_of_bytes (v : UInt64) : (v.toUInt8.toUInt64 ||| (v >>> 8).toUInt8.toUInt64 <<< 8 |||
    (v >>> 16).toUInt8.toUInt64 <<< 16 ||| (v >>> 24).toUInt8.toUInt64 <<< 24) = v &&& 0xffffffff := by
  have z (x : UInt8) (i : Nat) (hi : i < 64) : x.toUInt64.toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
    rw [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]; simp [hi]
  have b (k i : Nat) (hk : k < 64) : ((v >>> UInt64.ofNat k).toUInt8).toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD (k + i)) := by
    have e : (UInt64.ofNat k).toBitVec.toNat = k := by
      show (UInt64.ofNat k).toNat = k
      rw [UInt64.toNat_ofNat']; omega
    rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
      BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, e, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt hk]
  apply bits64
  intro i hi
  have b0 : v.toUInt8.toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD i) := by
    rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
  have m : (0xffffffff : UInt64).toBitVec.getLsbD i = decide (i < 32) := by
    show (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD _ = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and, m, z _ _ hi, b0]
  rw [show (8:UInt64) = UInt64.ofNat 8 from rfl, show (16:UInt64) = UInt64.ofNat 16 from rfl,
    show (24:UInt64) = UInt64.ofNat 24 from rfl]
  simp only [byte_shift_bit _ _ _ (show 8 < 64 by decide), byte_shift_bit _ _ _ (show 16 < 64 by decide),
    byte_shift_bit _ _ _ (show 24 < 64 by decide), b _ _ (show 8 < 64 by decide), b _ _ (show 16 < 64 by decide),
    b _ _ (show 24 < 64 by decide), hi, decide_true, Bool.true_and]
  have k (n : Nat) : (decide (n ≤ i) && (decide (i - n < 8) && v.toBitVec.getLsbD (n + (i - n)))) =
      (decide (n ≤ i ∧ i < n + 8) && v.toBitVec.getLsbD i) := by
    by_cases h : n ≤ i
    · rw [Nat.add_sub_cancel' h]; simp [h, show (i - n < 8) ↔ (i < n + 8) by omega]
    · simp [h]
  simp only [k, ← Bool.and_or_distrib_right]
  have : (decide (i < 8) || decide (8 ≤ i ∧ i < 8 + 8) || decide (16 ≤ i ∧ i < 16 + 8) ||
      decide (24 ≤ i ∧ i < 24 + 8)) = decide (i < 32) := by
    by_cases h1 : i < 8 <;> by_cases h2 : i < 16 <;> by_cases h3 : i < 24 <;> by_cases h4 : i < 32 <;>
      simp [h1, h2, h3, h4] <;> omega
  rw [this, Bool.and_comm]

/-- A 4-byte store read back is the low half of what was stored. -/
theorem get32_put32 (b : UInt64 → UInt8) (a v : UInt64) : get32 (put32 b a v) a = v &&& 0xffffffff := by
  simp only [get32, put32]
  have h : ∀ i : UInt64, a + i - a = i := fun i => by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  simp only [h, UInt64.sub_self]
  simp only [show (0:UInt64) < 4 from by decide, show (1:UInt64) < 4 from by decide, show (2:UInt64) < 4 from by decide,
    show (3:UInt64) < 4 from by decide, ite_true, UInt64.mul_zero]
  exact half_of_bytes v

/-- Bit `i` of byte `j` moved to its place in a word, read at bit `i` of byte `k`. -/
theorem byte_at (x : UInt8) {j k i : Nat} (hj : j < 8) (hk : k < 8) (hi : i < 8) :
    (x.toUInt64 <<< UInt64.ofNat (8 * j)).toBitVec.getLsbD (8 * k + i) = (decide (j = k) && x.toBitVec.getLsbD i) := by
  rw [byte_shift_bit _ _ _ (by omega)]
  by_cases e : j = k
  · subst e; simp [show 8 * j + i < 64 by omega]
  · by_cases l : j < k
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [e]
    · simp [e, show ¬ 8 * j ≤ 8 * k + i by omega]

theorem get64_bit (b : UInt64 → UInt8) (a : UInt64) {k i : Nat} (hk : k < 8) (hi : i < 8) :
    (get64 b a).toBitVec.getLsbD (8 * k + i) = (b (a + UInt64.ofNat k)).toBitVec.getLsbD i := by
  have z : (b a).toUInt64 = (b a).toUInt64 <<< UInt64.ofNat (8 * 0) := by simp
  have e0 := byte_at (b a) (show 0 < 8 by decide) hk hi
  have e1 : ((b (a + 1)).toUInt64 <<< (8 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (1 = k) && (b (a + 1)).toBitVec.getLsbD i) := byte_at _ (j := 1) (by decide) hk hi
  have e2 : ((b (a + 2)).toUInt64 <<< (16 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (2 = k) && (b (a + 2)).toBitVec.getLsbD i) := byte_at _ (j := 2) (by decide) hk hi
  have e3 : ((b (a + 3)).toUInt64 <<< (24 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (3 = k) && (b (a + 3)).toBitVec.getLsbD i) := byte_at _ (j := 3) (by decide) hk hi
  have e4 : ((b (a + 4)).toUInt64 <<< (32 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (4 = k) && (b (a + 4)).toBitVec.getLsbD i) := byte_at _ (j := 4) (by decide) hk hi
  have e5 : ((b (a + 5)).toUInt64 <<< (40 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (5 = k) && (b (a + 5)).toBitVec.getLsbD i) := byte_at _ (j := 5) (by decide) hk hi
  have e6 : ((b (a + 6)).toUInt64 <<< (48 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (6 = k) && (b (a + 6)).toBitVec.getLsbD i) := byte_at _ (j := 6) (by decide) hk hi
  have e7 : ((b (a + 7)).toUInt64 <<< (56 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (7 = k) && (b (a + 7)).toBitVec.getLsbD i) := byte_at _ (j := 7) (by decide) hk hi
  simp only [get64]
  rw [z]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, e0, e1, e2, e3, e4, e5, e6, e7]
  clear e0 e1 e2 e3 e4 e5 e6 e7 z
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem get16_bit (b : UInt64 → UInt8) (a : UInt64) {k i : Nat} (hk : k < 8) (hi : i < 8) :
    (get16 b a).toBitVec.getLsbD (8 * k + i) = (decide (k < 2) && (b (a + UInt64.ofNat k)).toBitVec.getLsbD i) := by
  have z : (b a).toUInt64 = (b a).toUInt64 <<< UInt64.ofNat (8 * 0) := by simp
  have e0 := byte_at (b a) (show 0 < 8 by decide) hk hi
  have e1 : ((b (a + 1)).toUInt64 <<< (8 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (1 = k) && (b (a + 1)).toBitVec.getLsbD i) := byte_at _ (j := 1) (by decide) hk hi
  simp only [get16]
  rw [z]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, e0, e1]
  rcases (by omega : k = 0 ∨ k = 1 ∨ (¬ 0 = k ∧ ¬ 1 = k ∧ ¬ k < 2)) with rfl | rfl | ⟨h0, h1, h2⟩
  · simp
  · simp
  · simp [h0, h1, h2]

/-- Limb `j` of a word in memory. -/
theorem get16_of_word (b : UInt64 → UInt8) (a : UInt64) {j : Nat} (hj : j < 4) :
    get16 b (a + UInt64.ofNat (2 * j)) = (get64 b a >>> UInt64.ofNat (16 * j)) &&& 0xffff := by
  apply bits64
  intro i hi
  obtain ⟨k, l, hk, hl, rfl⟩ : ∃ k l, k < 8 ∧ l < 8 ∧ i = 8 * k + l := ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  have s : (UInt64.ofNat (16 * j)).toBitVec.toNat = 16 * j := by
    show (UInt64.ofNat (16 * j)).toNat = _
    rw [UInt64.toNat_ofNat']; omega
  have m : (0xffff : UInt64).toBitVec.getLsbD (8 * k + l) = decide (k < 2) := by
    show (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD _ = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : k < 2
    · simp [h, hi]; omega
    · simp [h]; omega
  rw [get16_bit _ _ hk hl, UInt64.toBitVec_and, BitVec.getLsbD_and, m, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, s, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  by_cases h : k < 2
  · rw [show 16 * j + (8 * k + l) = 8 * (2 * j + k) + l by omega, get64_bit _ _ (by omega) hl, UInt64.ofNat_add, ← UInt64.add_assoc,
      Bool.and_comm]
  · simp [h]

/-- The four limbs of a word in memory. -/
theorem get16_limb (b : UInt64 → UInt8) (a : UInt64) :
    get16 b a = get64 b a &&& 0xffff ∧ get16 b (a + 2) = (get64 b a >>> 16) &&& 0xffff ∧
    get16 b (a + 4) = (get64 b a >>> 32) &&& 0xffff ∧ get16 b (a + 6) = get64 b a >>> 48 := by
  have h0 := get16_of_word b a (j := 0) (by decide)
  have h3 := get16_of_word b a (j := 3) (by decide)
  refine ⟨by simpa using h0, get16_of_word b a (j := 1) (by decide), get16_of_word b a (j := 2) (by decide), ?_⟩
  refine h3.trans ?_
  apply UInt64.toNat_inj.mp
  have := (get64 b a).toNat_lt
  rw [UInt64.toNat_and, show (0xffff : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight,
    show (UInt64.ofNat (16 * 3)).toNat % 64 = 48 from rfl, Nat.shiftRight_eq_div_pow, UInt64.toNat_shiftRight,
    show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.shiftRight_eq_div_pow]
  omega

end SolanaLift.Asm
