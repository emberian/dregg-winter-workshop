-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Exec
import Lean.Meta.Tactic.Simp.BuiltinSimprocs

/-!
# Running a list of instructions on a state that is not known

`run is s` is the state a list of instructions leaves, and `Safe is s` what its loads and stores need of the memory;
where `Safe` holds, `Ops is s (run is s)`. Both unfold by rewriting: `asm` is `simp` with what the instructions that
`Code.lean` names do, the registers told apart, and offsets and immediates as words. After it a block of a program is
its registers and bytes as expressions in those it started with.

Then the bytes: a word read where another was written (`get64_put64_far`), and slots of one frame (`slot_far`).
-/

namespace SolanaLift.Asm
open Trjitt.Sbpf

set_option autoImplicit false

/-- What an instruction leaves. -/
def step (i : Insn) (s : St) : St :=
  match i with
  | .alu64Imm op d im => s.set d ((evalAlu64 .v3 op true (s.reg d) (sext32To64 im)).getD 0)
  | .alu64Reg op d r => s.set d ((evalAlu64 .v3 op false (s.reg d) (s.reg r)).getD 0)
  | .lddw d v => s.set d v
  | .ldx .b8 d r o => s.set d (get64 s.mem.byte (s.reg r + off o))
  | .ldx .b2 d r o => s.set d (get16 s.mem.byte (s.reg r + off o))
  | .stx .b8 d r o => { s with mem := { s.mem with byte := put64 s.mem.byte (s.reg d + off o) (s.reg r) } }
  | .ldx .b1 d r o => s.set d (s.mem.byte (s.reg r + off o)).toUInt64
  | .ldx .b4 d r o => s.set d (get32 s.mem.byte (s.reg r + off o))
  | .stx .b4 d r o => { s with mem := { s.mem with byte := put32 s.mem.byte (s.reg d + off o) (s.reg r) } }
  | _ => s

/-- What it needs. -/
def safe (i : Insn) (s : St) : Prop :=
  match i with
  | .alu64Imm op d im => (evalAlu64 .v3 op true (s.reg d) (sext32To64 im)).isSome = true
  | .alu64Reg op d r => (evalAlu64 .v3 op false (s.reg d) (s.reg r)).isSome = true
  | .lddw _ _ => True
  | .ldx .b8 _ r o => s.mem.reads (s.reg r + off o) 8
  | .ldx .b2 _ r o => s.mem.reads (s.reg r + off o) 2
  | .stx .b8 d _ o => s.mem.writes (s.reg d + off o) 8
  | .ldx .b1 _ r o => s.mem.reads (s.reg r + off o) 1
  | .ldx .b4 _ r o => s.mem.reads (s.reg r + off o) 4
  | .stx .b4 d _ o => s.mem.writes (s.reg d + off o) 4
  | _ => False

theorem Op.ofSafe {i : Insn} {s : St} (h : safe i s) : Op i s (step i s) := by
  cases i with
  | alu64Imm op d im =>
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp (h : (evalAlu64 .v3 op true (s.reg d) (sext32To64 im)).isSome = true)
    have : step (Insn.alu64Imm op d im) s = s.set d v := by
      show s.set d ((evalAlu64 .v3 op true (s.reg d) (sext32To64 im)).getD 0) = _
      rw [e]; rfl
    rw [this]
    exact .aluImm _ _ _ _ _ e
  | alu64Reg op d r =>
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp (h : (evalAlu64 .v3 op false (s.reg d) (s.reg r)).isSome = true)
    have : step (Insn.alu64Reg op d r) s = s.set d v := by
      show s.set d ((evalAlu64 .v3 op false (s.reg d) (s.reg r)).getD 0) = _
      rw [e]; rfl
    rw [this]
    exact .aluReg _ _ _ _ _ e
  | lddw d v => exact .const _ _ _
  | ldx w d r o =>
    cases w with
    | b8 => exact .ld64 _ _ _ _ h
    | b2 => exact .ld16 _ _ _ _ h
    | b1 => exact .ld8 _ _ _ _ h
    | b4 => exact .ld32 _ _ _ _ h
  | stx w d r o =>
    cases w with
    | b8 => exact .st64 _ _ _ _ h
    | b4 => exact .st32 _ _ _ _ h
    | _ => exact h.elim
  | _ => exact h.elim

def run : List Insn → St → St
  | [], s => s
  | i :: is, s => run is (step i s)

def Safe : List Insn → St → Prop
  | [], _ => True
  | i :: is, s => safe i s ∧ Safe is (step i s)

theorem Ops.ofSafe : ∀ {is : List Insn} {s : St}, Safe is s → Ops is s (run is s)
  | [], s, _ => .nil s
  | _ :: _, _, h => .cons (Op.ofSafe h.1) (Ops.ofSafe h.2)

theorem run_append : ∀ (a b : List Insn) (s : St), run (a ++ b) s = run b (run a s)
  | [], _, _ => rfl
  | _ :: a, b, _ => run_append a b _

theorem Safe_append : ∀ (a b : List Insn) (s : St), Safe (a ++ b) s ↔ Safe a s ∧ Safe b (run a s)
  | [], _, _ => by simp [Safe, run]
  | i :: a, b, s => by simp [Safe, run, Safe_append a b, and_assoc]

theorem run_nil (s : St) : run [] s = s := (rfl)
theorem run_cons (i : Insn) (is : List Insn) (s : St) : run (i :: is) s = run is (step i s) := (rfl)
theorem Safe_nil (s : St) : Safe [] s = True := (rfl)
theorem Safe_cons (i : Insn) (is : List Insn) (s : St) : Safe (i :: is) s = (safe i s ∧ Safe is (step i s)) := (rfl)

/-! ## The instructions by name

Stated with `(rfl)`, so that `simp` rewrites by them with a proof and the kernel is not left to find the unfolding. -/

section
variable (d r : Reg) (i : Int32) (o : Int16) (v : UInt64) (s : St)

theorem mov_next : step (mov d r) s = s.set d (s.reg r) := (rfl)
theorem movi_next : step (movi d i) s = s.set d (sext32To64 i) := (rfl)
theorem add_next : step (add d r) s = s.set d (s.reg d + s.reg r) := (rfl)
theorem addi_next : step (addi d i) s = s.set d (s.reg d + sext32To64 i) := (rfl)
theorem xor_next : step (xor d r) s = s.set d (s.reg d ^^^ s.reg r) := (rfl)
theorem and_next : step (and d r) s = s.set d (s.reg d &&& s.reg r) := (rfl)
theorem lsh_next : step (lsh d i) s = s.set d (s.reg d <<< (sext32To64 i &&& 63)) := (rfl)
theorem rsh_next : step (rsh d i) s = s.set d (s.reg d >>> (sext32To64 i &&& 63)) := (rfl)
theorem const_next : step (const d v) s = s.set d v := (rfl)
theorem ld64_next : step (ld64 d r o) s = s.set d (get64 s.mem.byte (s.reg r + off o)) := (rfl)
theorem ld16_next : step (ld16 d r o) s = s.set d (get16 s.mem.byte (s.reg r + off o)) := (rfl)
theorem st64_next : step (st64 d o r) s =
    { s with mem := { s.mem with byte := put64 s.mem.byte (s.reg d + off o) (s.reg r) } } := (rfl)
theorem ldx1_next : step (.ldx .b1 d r o) s = s.set d (s.mem.byte (s.reg r + off o)).toUInt64 := (rfl)
theorem ldx4_next : step (.ldx .b4 d r o) s = s.set d (get32 s.mem.byte (s.reg r + off o)) := (rfl)
theorem stx4_next : step (.stx .b4 d r o) s =
    { s with mem := { s.mem with byte := put32 s.mem.byte (s.reg d + off o) (s.reg r) } } := (rfl)

theorem mov_safe : safe (mov d r) s = True := eq_true (rfl)
theorem movi_safe : safe (movi d i) s = True := eq_true (rfl)
theorem add_safe : safe (add d r) s = True := eq_true (rfl)
theorem addi_safe : safe (addi d i) s = True := eq_true (rfl)
theorem xor_safe : safe (xor d r) s = True := eq_true (rfl)
theorem and_safe : safe (and d r) s = True := eq_true (rfl)
theorem lsh_safe : safe (lsh d i) s = True := eq_true (rfl)
theorem rsh_safe : safe (rsh d i) s = True := eq_true (rfl)
theorem const_safe : safe (const d v) s = True := (rfl)
theorem ld64_safe : safe (ld64 d r o) s = s.mem.reads (s.reg r + off o) 8 := (rfl)
theorem ld16_safe : safe (ld16 d r o) s = s.mem.reads (s.reg r + off o) 2 := (rfl)
theorem st64_safe : safe (st64 d o r) s = s.mem.writes (s.reg d + off o) 8 := (rfl)
theorem ldx1_safe : safe (.ldx .b1 d r o) s = s.mem.reads (s.reg r + off o) 1 := (rfl)
theorem ldx4_safe : safe (.ldx .b4 d r o) s = s.mem.reads (s.reg r + off o) 4 := (rfl)
theorem stx4_safe : safe (.stx .b4 d r o) s = s.mem.writes (s.reg d + off o) 4 := (rfl)

theorem set_byte_reg (b : UInt64 → UInt8) : ({ s with mem := { s.mem with byte := b } } : St).reg = s.reg := (rfl)
theorem set_byte_byte (b : UInt64 → UInt8) : ({ s with mem := { s.mem with byte := b } } : St).mem.byte = b := (rfl)
theorem set_byte_reads (b : UInt64 → UInt8) (a n : UInt64) :
    ({ s with mem := { s.mem with byte := b } } : St).mem.reads a n = s.mem.reads a n := (rfl)
theorem set_byte_writes (b : UInt64 → UInt8) (a n : UInt64) :
    ({ s with mem := { s.mem with byte := b } } : St).mem.writes a n = s.mem.writes a n := (rfl)
theorem mk_reads (m : Mem) (b : UInt64 → UInt8) (a n : UInt64) :
    ({ byte := b, rd := m.rd, wr := m.wr } : Mem).reads a n = m.reads a n := (rfl)
theorem mk_writes (m : Mem) (b : UInt64 → UInt8) (a n : UInt64) :
    ({ byte := b, rd := m.rd, wr := m.wr } : Mem).writes a n = m.writes a n := (rfl)
theorem set_reads (a n : UInt64) : (s.set d v).mem.reads a n = s.mem.reads a n := (rfl)
theorem set_writes (a n : UInt64) : (s.set d v).mem.writes a n = s.mem.writes a n := (rfl)
theorem set_byte : (s.set d v).mem.byte = s.mem.byte := (rfl)
theorem set_mem : (s.set d v).mem = s.mem := (rfl)
theorem set_reg : (s.set d v).reg r = if r = d then v else s.reg r := (rfl)

end

open Lean Meta Simp in
/-- A literal of a signed type. -/
def litInt? (e : Expr) (ty : Name) : SimpM (Option Int) := do
  if let some (n, _) ← getOfNatValue? e ty then return some n
  let_expr Neg.neg _ _ a ← e | return none
  let some (n, _) ← getOfNatValue? a ty | return none
  return some (- (n : Int))

open Lean Meta Simp in
/-- `e` is the word `v`, which the kernel finds by evaluating the test of their equality. (That they are the same
by definition is true as well, but the kernel may count a word down from `2^64` to see it.) -/
def wordStep (e : Expr) (v : UInt64) : SimpM Step := do
  let r := toExpr v
  let p ← mkEq e r
  let d ← mkDecide p
  return .done { expr := r, proof? := mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (← mkEqRefl (mkConst ``true)) }

open Lean Meta Simp in
/-- A literal offset as a word. -/
simproc offLit (off _) := fun e => do
  let_expr off x ← e | return .continue
  let some v ← litInt? x ``Int16 | return .continue
  wordStep e (off (Int16.ofInt v))

open Lean Meta Simp in
/-- A literal immediate as a word. -/
simproc sextLit (sext32To64 _) := fun e => do
  let_expr sext32To64 x ← e | return .continue
  let some v ← litInt? x ``Int32 | return .continue
  wordStep e (sext32To64 (Int32.ofInt v))

open Lean Meta Simp in
/-- Whether two registers given by number are one. -/
simproc regEq ((_ : Reg) = _) := fun e => do
  let_expr Eq _ a b ← e | return .continue
  let lit? (x : Expr) : Option Nat := if x.isAppOfArity ``OfNat.ofNat 3 then x.appFn!.appArg!.rawNatLit? else none
  let some x := lit? a | return .continue
  let some y := lit? b | return .continue
  evalPropStep e (x == y)

/-- Run the instructions of the goal. -/
macro "asm" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [run_nil, run_cons, Safe_nil, Safe_cons, List.cons_append,
    List.nil_append, List.append_nil, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true,
    mov_next, movi_next, add_next, addi_next, xor_next, and_next, lsh_next, rsh_next, const_next, ld64_next, ld16_next,
    st64_next, ldx1_next, ldx4_next, stx4_next, mov_safe, movi_safe, add_safe, addi_safe, xor_safe, and_safe, lsh_safe, rsh_safe, const_safe, ld64_safe,
    ld16_safe, st64_safe, ldx1_safe, ldx4_safe, stx4_safe, set_byte_reg, set_byte_byte, set_byte_reads, set_byte_writes, set_reads, set_writes,
    set_byte, set_mem, set_reg, mk_reads, mk_writes, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, fp, regEq,
    ite_true, ite_false, reduceIte, true_and, and_true, offLit, sextLit,
    Int16.reduceAdd, Int16.reduceMul, Int16.reduceOfNat, Int32.reduceOfNat,
    Nat.reduceMul, Nat.reduceAdd, UInt64.reduceAnd, UInt64.reduceAdd, UInt64.add_zero, $ls,*] $[$loc]?)

/-! ## Calls -/

theorem enter_mem (s : St) : s.enter.mem = s.mem := (rfl)
theorem enter_fp (s : St) : s.enter.reg fp = s.reg fp + 4096 := by
  show (if fp = fp then s.reg fp + 4096 else s.reg fp) = _
  rw [ite_eq_left rfl]
theorem enter_reg (s : St) (q : Reg) (h : q ≠ fp) : s.enter.reg q = s.reg q := by
  show (if q = fp then s.reg fp + 4096 else s.reg q) = s.reg q
  rw [ite_eq_right h]
theorem leave_mem (s t : St) : (s.leave t).mem = t.mem := (rfl)
theorem leave_lo (s t : St) (q : Reg) (h : ¬ (6 ≤ q ∧ q ≤ 10)) : (s.leave t).reg q = t.reg q := by
  show (if 6 ≤ q ∧ q ≤ 10 then s.reg q else t.reg q) = _
  rw [ite_eq_right h]
theorem leave_hi (s t : St) (q : Reg) (h : 6 ≤ q ∧ q ≤ 10) : (s.leave t).reg q = s.reg q := by
  show (if 6 ≤ q ∧ q ≤ 10 then s.reg q else t.reg q) = _
  rw [ite_eq_left h]

/-! ## Pieces one after another -/

/-- Pieces of code that each keep an invariant, one after another. -/
theorem all_exec {fs : List Code} {d : Nat} (B : Nat) : ∀ (cs : List Code) (Inv : Nat → St → Prop),
    (∀ m c, cs[m]? = some c → ∀ u, Inv m u → ∃ n t, Exec fs d c u n t ∧ n ≤ B ∧ Inv (m + 1) t) →
    ∀ u, Inv 0 u → ∃ n t, Exec fs d (Code.all cs) u n t ∧ n ≤ B * cs.length ∧ Inv cs.length t
  | [], _, _, u, h => ⟨0, u, .ops (.nil u), by simp, h⟩
  | [c], _, step, u, h => by
    obtain ⟨n, t, X, b, i⟩ := step 0 c rfl u h
    exact ⟨n, t, X, by simpa using b, i⟩
  | c :: c' :: cs, Inv, step, u, h => by
    obtain ⟨n, t, X, b, i⟩ := step 0 c rfl u h
    obtain ⟨n', t', X', b', i'⟩ := all_exec B (c' :: cs) (fun m => Inv (m + 1))
      (fun m e hm v hv => step (m + 1) e (by simpa using hm) v hv) t i
    refine ⟨n + n', t', .seq X X', ?_, i'⟩
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at b' ⊢
    omega

/-! ## Words in memory -/

/-- A word read away from where one was written. -/
theorem get64_put64_far {b : UInt64 → UInt8} {a a' v : UInt64} (h : ∀ i, i < 8 → ¬ (a' + i - a < 8)) :
    get64 (put64 b a v) a' = get64 b a' :=
  get64_congr fun i hi => put64_apart b (h i hi)

theorem get16_put64_far {b : UInt64 → UInt8} {a a' v : UInt64} (h : ∀ i, i < 2 → ¬ (a' + i - a < 8)) :
    get16 (put64 b a v) a' = get16 b a' :=
  get16_congr fun i hi => put64_apart b (h i hi)

/-- Two slots at different offsets from one address do not meet. -/
theorem slot_far (f c c' : UInt64) (h : 8 ≤ (c' - c).toNat ∧ (c' - c).toNat ≤ 18446744073709551608) (i : UInt64) (hi : i < 8) :
    ¬ (f + c' + i - (f + c) < 8) := by
  have e : f + c' + i - (f + c) = (c' - c) + i := by grind
  have := UInt64.lt_iff_toNat_lt.mp hi
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  simp only [UInt64.reduceToNat] at *
  omega

theorem get64_put64_slot (b : UInt64 → UInt8) (f c c' v : UInt64)
    (h : 8 ≤ (c' - c).toNat ∧ (c' - c).toNat ≤ 18446744073709551608) : get64 (put64 b (f + c) v) (f + c') = get64 b (f + c') :=
  get64_put64_far (slot_far f c c' h)

/-- A byte of a slot is in the frame the slot is in. -/
theorem slot_in {f c n x : UInt64} (h : x - (f + c) < 8) (hc : c.toNat + 8 ≤ n.toNat) : x - f < n := by
  have e : x - f = (x - (f + c)) + c := by grind
  have := UInt64.lt_iff_toNat_lt.mp h
  have := n.toNat_lt
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  simp only [UInt64.reduceToNat] at *
  omega

end SolanaLift.Asm
