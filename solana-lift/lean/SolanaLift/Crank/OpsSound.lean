-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Products
import SolanaLift.Asm.Wp
import SolanaLift.Asm.Layout
import SolanaLift.Vault.Checks

/-!
# What operations do to the registers

Each operation of `SolanaLift.Crank.Ops` is a piece of code, and `wp` is what has to hold before one. `Stand` says where the machine stands at an operation: its units, the registers of the check and the
numbers of the call that it reads. `add_does`, `mul_does` and `mulAdd_does`: the operation leaves in its register the sum or the product of what its operands had, takes its price from the units left, and
changes no other word of the check.
-/

namespace SolanaLift.Crank
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Dsig.BinField Dsig.Piop

set_option autoImplicit false

/-! ## Pieces -/

section
variable {Γ : Calling} {s : St} {Q : Post}

theorem ops_wp {is : List Insn} (ns : sysOf is = none) (sf : Safe is s) (q : Q is.length (.on (Asm.run is s))) : wp Γ (.ops is) s Q := by
  show (match sysOf is with | some k => _ | none => _)
  rw [ns]; exact ⟨sf, q⟩

/-- The check holds, and costs a unit. -/
theorem guard_wp {c : Cond} {v : Option Int32} (h : c.holds s = false) (q : Q 1 (.on s)) : wp Γ (.guard c v) s Q := ⟨fun e => absurd (h.symm.trans e) (by decide), fun _ => q⟩
theorem skip_wp {c : Cond} {b : Code} (h : c.holds s = true) (q : Q 1 (.on s)) : wp Γ (.unless c b) s Q := ⟨fun _ => q, fun e => absurd (h.symm.trans e) (by decide)⟩
theorem enter_wp {c : Cond} {b : Code} (h : c.holds s = false) (q : wp Γ b s fun n o => Q (n + 1) o) : wp Γ (.unless c b) s Q := ⟨fun e => absurd (h.symm.trans e) (by decide), fun _ => q⟩
/-- One after another, when the first goes on. -/
theorem seq_wp {a b : Code} (h : wp Γ a s fun n o => match o with | .on t => wp Γ b t fun m o => Q (n + m) o | .ret t => Q n (.ret t)) : wp Γ (.seq a b) s Q := h
end

/-- The word at an address. -/
def at8 (s : St) (a : Nat) : UInt64 := get64 s.mem.byte (.ofNat a)
/-- The value of three words. -/
def valAt (b : UInt64 → UInt8) (a : UInt64) : K192 := val3 (get64 b a) (get64 b (a + 8)) (get64 b (a + 16))

/-- The machine stands at an operation: its units begin at `O`, the program ends at `E`, the check has `N` registers from `R` on, and `L` units are left. -/
structure Stand (s : St) (O E R N L : Nat) : Prop where
  start : s.reg r9 = heapStart
  op : s.reg r7 = .ofNat O
  last : s.reg r8 = .ofNat E
  left : at8 s mLeft = .ofNat L
  regs : at8 s mRegs = .ofNat R
  nregs : at8 s mNregs = .ofNat N
  /-- What is read and written. -/
  numbers : ∀ x, x < 64 → s.mem.reads (.ofNat (M + 8 * x)) 8 ∧ s.mem.writes (.ofNat (M + 8 * x)) 8
  units : ∀ i, O + 2 * i < E → s.mem.reads (.ofNat (O + 2 * i)) 2
  words : ∀ i, i < 3 * N → s.mem.reads (.ofNat (R + 8 * i)) 8 ∧ s.mem.writes (.ofNat (R + 8 * i)) 8
  /-- The heap is before the accounts, and those before the end of the addresses. -/
  low : Vault.input ≤ R ∧ R + 24 * N < 2 ^ 40 ∧ Vault.input ≤ O ∧ O ≤ E ∧ E < 2 ^ 40
  few : N ≤ none_ ∧ L < 2 ^ 62

/-- Unit `i` of the operation. -/
def unitAt (s : St) (O i : Nat) : UInt64 := get16 s.mem.byte (.ofNat (O + 2 * i))
def regAt (R u : Nat) : Nat := R + 24 * u

/-! ## Where things are -/

theorem num_at {x : Nat} (h : x < 64) : heapStart + off (i16 (M + 8 * x - heap)) = .ofNat (M + 8 * x) := by
  have : ∀ x < 64, heapStart + off (i16 (M + 8 * x - heap)) = .ofNat (M + 8 * x) := by decide +kernel
  exact this x h
theorem left_at : heapStart + off (i16 (mLeft - heap)) = .ofNat mLeft := num_at (x := 20) (by decide)
theorem regs_at : heapStart + off (i16 (mRegs - heap)) = .ofNat mRegs := num_at (x := 8) (by decide)
theorem nregs_at : heapStart + off (i16 (mNregs - heap)) = .ofNat mNregs := num_at (x := 9) (by decide)

theorem unit_at {O i : Nat} (h : i < 16) : UInt64.ofNat O + off (i16 (2 * i)) = .ofNat (O + 2 * i) := by
  rw [show off (i16 (2 * i)) = .ofNat (2 * i) from off_nat (by omega), UInt64.ofNat_add]
theorem reg_at (R u : Nat) : UInt64.ofNat u * 24 + UInt64.ofNat R = .ofNat (regAt R u) := by
  rw [regAt, Nat.add_comm, Nat.mul_comm, UInt64.ofNat_add, UInt64.ofNat_mul]; rfl

theorem muli_next (d : Reg) (i : Int32) (s : St) : step (muli d i) s = s.set d (s.reg d * sext32To64 i) := (rfl)
theorem muli_safe (d : Reg) (i : Int32) (s : St) : safe (muli d i) s = True := eq_true (rfl)

theorem lt_holds (d : Reg) (x : Src) (s : St) : Cond.holds ⟨.lt, d, x⟩ s = decide (s.reg d < x.val s) := rfl
theorem ge_holds (d : Reg) (x : Src) (s : St) : Cond.holds ⟨.ge, d, x⟩ s = decide (s.reg d ≥ x.val s) := rfl
theorem le_holds (d : Reg) (x : Src) (s : St) : Cond.holds ⟨.le, d, x⟩ s = decide (s.reg d ≤ x.val s) := rfl
theorem gt_holds (d : Reg) (x : Src) (s : St) : Cond.holds ⟨.gt, d, x⟩ s = decide (s.reg d > x.val s) := rfl
theorem ne_holds (d : Reg) (x : Src) (s : St) : Cond.holds ⟨.ne, d, x⟩ s = (s.reg d != x.val s) := rfl
theorem lt_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (UInt64.ofNat a < UInt64.ofNat b) ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, lit_toNat ha, lit_toNat hb]
theorem le_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (UInt64.ofNat a ≤ UInt64.ofNat b) ↔ a ≤ b := by
  rw [UInt64.le_iff_toNat_le, lit_toNat ha, lit_toNat hb]
theorem const_val (s : St) : (Src.imm (i32 constFrom)).val s = .ofNat constFrom := by show sext32To64 (i32 constFrom) = _; decide

set_option hygiene false in
/-- An operand that is a register, into `d`, with `r4` free: 8 units. -/
macro "operand_tac" d:term:max k:term:max : tactic => `(tactic| (
  have cf : constFrom = 49152 := rfl
  have nn : none_ = 49151 := rfl
  have few := H.few; have low := H.low
  unfold opnd operand
  refine seq_wp (ops_wp rfl (by asm [unit]; rw [show s.reg 7 = _ from H.op, unit_at (O := O) (i := $k) (by decide)]; exact H.units _ fit) ?_)
  obtain ⟨a, ea, ma, da, oa⟩ : ∃ a, Asm.run [unit $d $k] s = a ∧ a.mem = s.mem ∧ a.reg $d = UInt64.ofNat u ∧ ∀ z, z ≠ $d → a.reg z = s.reg z := ⟨_, rfl, by asm [unit], by
    asm [unit]; rw [show s.reg 7 = _ from H.op, unit_at (O := O) (i := $k) (by decide)]; exact hu, fun z hz => by simp only [unit, run_cons, run_nil, ld16_next, set_reg, hz, ite_false]⟩
  rw [ea]; clear ea
  refine seq_wp (skip_wp (by rw [lt_holds, const_val, da, decide_eq_true_eq, lt_nat (by omega) (by omega)]; omega) ?_)
  refine enter_wp (by rw [ge_holds, const_val, da, decide_eq_false_iff_not, ge_iff_le, le_nat (by omega) (by omega)]; omega) ?_
  have ha : a.reg 9 = heapStart := (oa _ (by decide)).trans H.start
  have rn := H.numbers 9 (by decide); have rr := H.numbers 8 (by decide)
  refine seq_wp (ops_wp rfl (by asm [ldm]; rw [ha, ma, nregs_at]; exact rn.1) ?_)
  obtain ⟨b, eb, mb, d4, d1, ob⟩ : ∃ b, Asm.run [ldm r4 mNregs] a = b ∧ b.mem = s.mem ∧ b.reg 4 = UInt64.ofNat N ∧ b.reg $d = UInt64.ofNat u ∧ ∀ z, z ≠ 4 → b.reg z = a.reg z := ⟨_, rfl, by asm [ldm]; exact ma, by
    asm [ldm]; rw [ha, ma, nregs_at]; exact H.nregs, by asm [ldm]; exact da, fun z hz => by simp only [ldm, run_cons, run_nil, ld64_next, set_reg, hz, ite_false]⟩
  rw [eb]; clear eb
  refine seq_wp (guard_wp (by rw [ge_holds, show b.reg _ = _ from d1, show (Src.reg r4).val b = _ from d4, decide_eq_false_iff_not, ge_iff_le, le_nat (by omega) (by omega)]; omega) ?_)
  have hb : b.reg 9 = heapStart := (ob _ (by decide)).trans ha
  refine ops_wp rfl (by asm [ldm, muli_safe, muli_next]; rw [hb, mb, regs_at]; exact rr.1) (q _ ?_ ?_ ?_)
  · asm [ldm, muli_next]; exact mb
  · asm [ldm, muli_next]; rw [d1, hb, mb, regs_at, show get64 _ _ = _ from H.regs, reg_at]
  · intro z h1 h4
    have h1 : ¬ z = $d := h1
    have h4 : ¬ z = 4 := h4
    asm [ldm, muli_next, h1, h4]
    rw [ob z h4, oa z h1]))

theorem opnd1 {Γ : Calling} {s : St} {Q : Post} {O E R N L u : Nat} (H : Stand s O E R N L) (hu : unitAt s O 2 = .ofNat u) (lu : u < N) (fit : O + 2 * 2 < E)
    (q : ∀ t, t.mem = s.mem → t.reg r1 = .ofNat (regAt R u) → (∀ z, z ≠ r1 → z ≠ r4 → t.reg z = s.reg z) → Q 8 (.on t)) : wp Γ (opnd r1 r4 2) s Q := by
  operand_tac 1 2

theorem opnd2 {Γ : Calling} {s : St} {Q : Post} {O E R N L u : Nat} (H : Stand s O E R N L) (hu : unitAt s O 3 = .ofNat u) (lu : u < N) (fit : O + 2 * 3 < E)
    (q : ∀ t, t.mem = s.mem → t.reg r2 = .ofNat (regAt R u) → (∀ z, z ≠ r2 → z ≠ r4 → t.reg z = s.reg z) → Q 8 (.on t)) : wp Γ (opnd r2 r4 3) s Q := by
  operand_tac 2 3

/-- The machine stands there still. -/
theorem Stand.same {s t : St} {O E R N L : Nat} (H : Stand s O E R N L) (m : t.mem = s.mem) (h7 : t.reg r7 = s.reg r7) (h8 : t.reg r8 = s.reg r8) (h9 : t.reg r9 = s.reg r9) : Stand t O E R N L :=
  ⟨h9.trans H.start, h7.trans H.op, h8.trans H.last, by unfold at8; rw [m]; exact H.left, by unfold at8; rw [m]; exact H.regs, by unfold at8; rw [m]; exact H.nregs, by rw [m]; exact H.numbers, by rw [m]; exact H.units,
    by rw [m]; exact H.words, H.low, H.few⟩

/-- Bytes that lie apart, by their numbers. -/
theorem far_nat {x y i n : Nat} (hx : x + 8 ≤ 2 ^ 63) (hy : y + n ≤ 2 ^ 63) (h : x + 8 ≤ y ∨ y + n ≤ x) (hi : i < n) : ¬ (UInt64.ofNat (y + i) - UInt64.ofNat x < 8) := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, lit_toNat (by omega), lit_toNat (by omega)]
  show ¬ (_ < 8); omega
theorem far8 {b : UInt64 → UInt8} {x y : Nat} {v : UInt64} (hx : x + 8 ≤ 2 ^ 63) (hy : y + 8 ≤ 2 ^ 63) (h : x + 8 ≤ y ∨ y + 8 ≤ x) : get64 (put64 b (.ofNat x) v) (.ofNat y) = get64 b (.ofNat y) :=
  get64_put64_far fun i hi => by
    have hi : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    rw [show UInt64.ofNat y + i = .ofNat (y + i.toNat) by rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]; exact far_nat hx hy h hi
theorem far2 {b : UInt64 → UInt8} {x y : Nat} {v : UInt64} (hx : x + 8 ≤ 2 ^ 63) (hy : y + 2 ≤ 2 ^ 63) (h : x + 8 ≤ y ∨ y + 2 ≤ x) : get16 (put64 b (.ofNat x) v) (.ofNat y) = get16 b (.ofNat y) :=
  get16_put64_far fun i hi => by
    have hi : i.toNat < 2 := UInt64.lt_iff_toNat_lt.mp hi
    rw [show UInt64.ofNat y + i = .ofNat (y + i.toNat) by rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]; exact far_nat hx hy h hi

/-- What became of the memory: the units left, `n` fewer, and nothing else yet. -/
structure Spent (s t : St) (O E R N L n : Nat) : Prop where
  stand : Stand t O E R N (L - n)
  bytes : t.mem.byte = put64 s.mem.byte (.ofNat mLeft) (.ofNat (L - n))
  rd : t.mem.rd = s.mem.rd
  wr : t.mem.wr = s.mem.wr
  unit : ∀ i, i < 16 → unitAt t O i = unitAt s O i
  frame : t.reg Asm.fp = s.reg Asm.fp

/-- **The price is taken**, when there is as much. -/
theorem take_wp {Γ : Calling} {s : St} {Q : Post} {O E R N L n : Nat} {body : Code} (H : Stand s O E R N L) (hn : n ≤ L) (nn : n < 2 ^ 31) (h0 : sext32To64 (i32 n) = .ofNat n)
    (h1 : ∀ x : UInt64, x + sext32To64 (-(i32 n)) = x - .ofNat n)
    (q : ∀ t, Spent s t O E R N L n → wp Γ body t fun m o => Q (m + 5) o) : wp Γ (takeC (.imm (i32 n)) body) s Q := by
  have few := H.few; have low := H.low
  have rl := H.numbers 20 (by decide)
  have i0 : input = 17179869184 := rfl
  have ml : mLeft = 12884904416 := rfl
  have m0 : ∀ x, M + 8 * x = 12884904256 + 8 * x := fun x => rfl
  unfold takeC
  refine seq_wp (ops_wp rfl (by asm [ldm]; rw [show s.reg 9 = _ from H.start, left_at]; exact rl.1) ?_)
  obtain ⟨a, ea, ma, a0, oa⟩ : ∃ a, Asm.run [ldm r0 mLeft, movi r1 0] s = a ∧ a.mem = s.mem ∧ a.reg 0 = UInt64.ofNat L ∧ ∀ z, z ≠ 0 → z ≠ 1 → a.reg z = s.reg z := ⟨_, rfl, by asm [ldm], by
    asm [ldm]; rw [show s.reg 9 = _ from H.start, left_at]; exact H.left, fun z h0 h1 => by asm [ldm, h0, h1]⟩
  rw [ea]; clear ea
  refine enter_wp (by rw [lt_holds, show a.reg r0 = _ from a0, show (Src.imm (i32 n)).val a = _ from h0, decide_eq_false_iff_not, lt_nat (by omega) (by omega)]; omega) ?_
  have ha : a.reg 9 = heapStart := (oa _ (by decide) (by decide)).trans H.start
  have sub_ : UInt64.ofNat L - .ofNat n = .ofNat (L - n) := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_sub_of_le _ _ ((le_nat (by omega) (by omega)).2 hn), lit_toNat (by omega), lit_toNat (by omega), lit_toNat (by omega)]
  refine seq_wp (ops_wp rfl (by asm [stm]; rw [ha, ma, left_at]; exact rl.2) ?_)
  obtain ⟨t, et, bt, rt, wt, ot⟩ : ∃ t, Asm.run [addi r0 (-(i32 n)), stm mLeft r0] a = t ∧ t.mem.byte = put64 s.mem.byte (.ofNat mLeft) (.ofNat (L - n)) ∧ t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧
      ∀ z, z ≠ 0 → z ≠ 1 → t.reg z = s.reg z := ⟨_, rfl, by asm [stm]; rw [ha, ma, left_at, a0, h1, sub_], by rw [← ma]; rfl, by rw [← ma]; rfl, fun z h0 h1 => by asm [stm, h0]; exact oa z h0 h1⟩
  rw [et]; clear et
  have far {y : Nat} (hy : y + 8 ≤ 2 ^ 63) (h : mLeft + 8 ≤ y ∨ y + 8 ≤ mLeft) : at8 t y = at8 s y := by unfold at8; rw [bt]; exact far8 (by omega) hy h
  have reads_ : ∀ x k, t.mem.reads x k = s.mem.reads x k := fun x k => by unfold Mem.reads; rw [rt]
  have writes_ : ∀ x k, t.mem.writes x k = s.mem.writes x k := fun x k => by unfold Mem.writes; rw [wt]
  have S : Spent s t O E R N L n := by
    refine ⟨⟨(ot _ (by decide) (by decide)).trans H.start, (ot _ (by decide) (by decide)).trans H.op, (ot _ (by decide) (by decide)).trans H.last, ?_, (far (by decide) (by decide)).trans H.regs,
      (far (by decide) (by decide)).trans H.nregs, fun x hx => ?_, fun i hi => ?_, fun i hi => ?_, H.low, ⟨few.1, by omega⟩⟩, bt, rt, wt, fun i hi => ?_, ot _ (by decide) (by decide)⟩
    · unfold at8; rw [bt]; exact get64_put64 _ _ _
    · rw [reads_, writes_]; exact H.numbers x hx
    · rw [reads_]; exact H.units i hi
    · rw [reads_, writes_]; exact H.words i hi
    · unfold unitAt; rw [bt]; exact far2 (by omega) (by omega) (by omega)
  have := q t S
  show wp Γ body t fun m o => Q (2 + (2 + m + 1)) o
  simpa only [show ∀ m, 2 + (2 + m + 1) = m + 5 from fun m => by omega] using this

/-- **Where a value goes**, a register: 6 units. -/
theorem target_wp {Γ : Calling} {s : St} {Q : Post} {O E R N L u : Nat} (H : Stand s O E R N L) (hu : s.reg r6 = .ofNat u) (lu : u < N)
    (q : ∀ t, t.mem = s.mem → t.reg r6 = .ofNat (regAt R u) → (∀ z, z ≠ r6 → z ≠ r4 → t.reg z = s.reg z) → Q 6 (.on t)) : wp Γ (target r6 r4) s Q := by
  have few := H.few; have low := H.low
  have nn : none_ = 49151 := rfl
  have i0 : input = 17179869184 := rfl
  have rn := H.numbers 9 (by decide); have rr := H.numbers 8 (by decide)
  unfold target
  refine seq_wp (ops_wp rfl (by asm [ldm]; rw [show s.reg 9 = _ from H.start, nregs_at]; exact rn.1) ?_)
  obtain ⟨a, ea, ma, a4, oa⟩ : ∃ a, Asm.run [ldm r4 mNregs] s = a ∧ a.mem = s.mem ∧ a.reg 4 = UInt64.ofNat N ∧ ∀ z, z ≠ 4 → a.reg z = s.reg z := ⟨_, rfl, by asm [ldm], by
    asm [ldm]; rw [show s.reg 9 = _ from H.start, nregs_at]; exact H.nregs, fun z hz => by asm [ldm, hz]⟩
  rw [ea]; clear ea
  have a6 : a.reg 6 = .ofNat u := (oa 6 (by decide)).trans hu
  have a9 : a.reg 9 = heapStart := (oa 9 (by decide)).trans H.start
  refine seq_wp (enter_wp (by rw [ge_holds, show a.reg r6 = _ from a6, show (Src.reg r4).val a = _ from a4, decide_eq_false_iff_not, ge_iff_le, le_nat (by omega) (by omega)]; omega) ?_)
  refine ops_wp rfl (by asm [ldm, muli_safe, muli_next]; rw [a9, ma, regs_at]; exact rr.1) ?_
  obtain ⟨t, et, mt, t6, ot⟩ : ∃ t, Asm.run [muli r6 24, ldm r4 mRegs, add r6 r4] a = t ∧ t.mem = s.mem ∧ t.reg 6 = UInt64.ofNat (regAt R u) ∧ ∀ z, z ≠ 6 → z ≠ 4 → t.reg z = s.reg z := ⟨_, rfl, by
    asm [ldm, muli_next]; exact ma, by asm [ldm, muli_next]; rw [a6, a9, ma, regs_at, show get64 _ _ = _ from H.regs, reg_at], fun z h6 h4 => by asm [ldm, muli_next, h6, h4]; exact oa z h4⟩
  rw [et]; clear et
  refine skip_wp ?_ (q t mt t6 ot)
  rw [gt_holds, show t.reg r6 = _ from t6, show (Src.imm (i32 none_)).val t = .ofNat none_ by show sext32To64 (i32 none_) = _; decide, decide_eq_true_eq, gt_iff_lt, lt_nat (by omega) (by unfold regAt; omega)]
  unfold regAt; omega

/-- **The end of an operation** of `n` units whose value went to a register: 5 units. -/
theorem tail_wp {Γ : Calling} {s : St} {Q : Post} {O E C n : Nat} (h7 : s.reg r7 = .ofNat O) (h8 : s.reg r8 = .ofNat E) (hE : E < 2 ^ 40) (h6 : s.reg r6 = .ofNat C) (hC : input ≤ C ∧ C < 2 ^ 41) (fit : O + 2 * n ≤ E)
    (hn : sext32To64 (i32 (2 * n)) = .ofNat (2 * n)) (q : ∀ t, t.mem = s.mem → t.reg r1 = .ofNat (O + 2 * n) → Q 5 (.on t)) : wp Γ (.seq (zeroed r6) (nextC n)) s Q := by
  have i0 : input = 17179869184 := rfl
  have nl : nil_ = 12884904192 := rfl
  unfold zeroed nextC
  refine seq_wp (seq_wp (ops_wp rfl (by asm []) ?_))
  refine skip_wp ?_ ?_
  · rw [ne_holds]
    show (s.reg 6 != UInt64.ofNat nil_) = true
    rw [show s.reg 6 = _ from h6, bne_iff_ne]
    intro e
    have := congrArg UInt64.toNat e
    rw [lit_toNat (by omega), lit_toNat (by omega)] at this; omega
  · obtain ⟨t, et, mt, t1, t8⟩ : ∃ t, Asm.run [mov r1 r7, addi r1 (i32 (2 * n))] (Asm.run [const r0 (.ofNat nil_)] s) = t ∧ t.mem = s.mem ∧ t.reg 1 = UInt64.ofNat (O + 2 * n) ∧ t.reg 8 = UInt64.ofNat E :=
      ⟨_, rfl, by asm [], by asm []; rw [show s.reg 7 = _ from h7, hn, ← UInt64.ofNat_add], by asm []; exact h8⟩
    refine seq_wp (ops_wp rfl (by asm []) ?_)
    rw [et]; clear et
    refine guard_wp ?_ (q t mt t1)
    rw [gt_holds, show t.reg r1 = _ from t1, show (Src.reg r8).val t = _ from t8, decide_eq_false_iff_not, gt_iff_lt, lt_nat (by omega) (by omega)]; omega

/-- The three words of a register, and that two registers are one or apart. -/
theorem three (b : UInt64 → UInt8) (a : Nat) : valAt b (.ofNat a) = val3 (get64 b (.ofNat a)) (get64 b (.ofNat (a + 8))) (get64 b (.ofNat (a + 16))) := by
  unfold valAt; rw [UInt64.ofNat_add, UInt64.ofNat_add]; rfl
theorem val3_xor (a b c x y z : UInt64) : val3 (a ^^^ x) (b ^^^ y) (c ^^^ z) = CommRingOps.add (val3 a b c) (val3 x y z) := by
  unfold val3; rw [phi_xor, phi_xor, phi_xor]; rfl

/-- Three words written at a register, and what they leave. -/
def put3 (b : UInt64 → UInt8) (C : Nat) (x y z : UInt64) : UInt64 → UInt8 := put64 (put64 (put64 b (.ofNat C) x) (.ofNat (C + 8)) y) (.ofNat (C + 16)) z

theorem put3_val (b : UInt64 → UInt8) {C : Nat} (hC : C + 24 ≤ 2 ^ 62) (x y z : UInt64) : valAt (put3 b C x y z) (.ofNat C) = val3 x y z := by
  rw [three]; unfold put3
  rw [far8 (by omega) (by omega) (by omega), far8 (by omega) (by omega) (by omega), get64_put64, far8 (by omega) (by omega) (by omega), get64_put64, get64_put64]

theorem put3_rest (b : UInt64 → UInt8) {C : Nat} (hC : C + 24 ≤ 2 ^ 62) (x y z p : UInt64) (h : ¬ (p - .ofNat C < 24)) : put3 b C x y z p = b p := by
  have e : ∀ k, k ≤ 16 → ¬ (p - .ofNat (C + k) < 8) := fun k hk => by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, lit_toNat (by omega)] at h ⊢
    have := p.toNat_lt
    change ¬ (_ < 24) at h
    show ¬ (_ < 8); omega
  unfold put3
  rw [put64_apart _ (e 16 (by omega)), put64_apart _ (e 8 (by omega)), put64_apart _ (show ¬ (p - .ofNat C < 8) from e 0 (by omega))]

/-- Two registers are one, or apart. -/
theorem regs_apart (R u v : Nat) : regAt R u = regAt R v ∨ regAt R u + 24 ≤ regAt R v ∨ regAt R v + 24 ≤ regAt R u := by unfold regAt; omega

/-- What an operation leaves that had `u` for its value's register: its price is taken, the value is `v`, the operation after it is next, and every other byte past the stack is as it was. -/
structure Left (s t : St) (O R L n price u : Nat) (v : K192) : Prop where
  next : t.reg r1 = .ofNat (O + 2 * n)
  fine : t.reg r0 = 0
  left : at8 t mLeft = .ofNat (L - price)
  value : valAt t.mem.byte (.ofNat (regAt R u)) = v
  rest : ∀ x : UInt64, heap ≤ x.toNat → ¬ (x - .ofNat mLeft < 8) → ¬ (x - .ofNat (regAt R u) < 24) → t.mem.byte x = s.mem.byte x
  rd : t.mem.rd = s.mem.rd
  wr : t.mem.wr = s.mem.wr

/-- A register's value, of the check that the operation found. -/
def val (s : St) (R u : Nat) : K192 := valAt s.mem.byte (.ofNat (regAt R u))

/-- What is left of an operation once its value is in the register: the state before that is `t`, which only paid; the value's words are `x`, `y` and `z`. -/
theorem left_of {s t v : St} {O E R N L n price u : Nat} (S : Spent s t O E R N L price) (hu : u < N) (hn : v.reg r1 = .ofNat (O + 2 * n)) (h0 : v.reg r0 = 0) {x y z : UInt64}
    (hb : v.mem.byte = put3 t.mem.byte (regAt R u) x y z) (rd : v.mem.rd = t.mem.rd) (wr : v.mem.wr = t.mem.wr) : Left s v O R L n price u (val3 x y z) := by
  have few := S.stand.few; have low := S.stand.low
  have i0 : input = 17179869184 := rfl
  have ml : mLeft = 12884904416 := rfl
  have hr : input ≤ regAt R u ∧ regAt R u + 24 < 2 ^ 41 := by unfold regAt; omega
  refine ⟨hn, h0, ?_, by rw [hb]; exact put3_val _ (by omega) _ _ _, fun p _ h1 h2 => ?_, rd.trans S.rd, wr.trans S.wr⟩
  · refine (get64_congr fun i hi => ?_).trans S.stand.left
    rw [hb]
    refine put3_rest _ (by omega) _ _ _ _ ?_
    have hi : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    rw [show UInt64.ofNat mLeft + i = .ofNat (mLeft + i.toNat) by rw [UInt64.ofNat_add, UInt64.ofNat_toNat], UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, lit_toNat (by omega), lit_toNat (by omega)]
    show ¬ (_ < 24); omega
  · rw [hb, put3_rest _ (by omega) _ _ _ _ h2, S.bytes, put64_apart _ h1]

/-- A register's value is what it was before the price was taken. -/
theorem val_of {s t : St} {O E R N L price u : Nat} (S : Spent s t O E R N L price) (hu : u < N) : val t R u = val s R u := by
  have few := S.stand.few; have low := S.stand.low
  have i0 : input = 17179869184 := rfl
  have ml : mLeft = 12884904416 := rfl
  have hr : input ≤ regAt R u ∧ regAt R u + 24 < 2 ^ 41 := by unfold regAt; omega
  unfold val
  rw [three, three, S.bytes, far8 (by omega) (by omega) (by omega), far8 (by omega) (by omega) (by omega), far8 (by omega) (by omega) (by omega)]

/-- **`ADD`: the register `c` is the sum of `a` and `b`**, in 46 units of the 110 that it charges. -/
theorem add_does {Γ : Calling} {s : St} {Q : Post} {O E R N L a b c : Nat} (H : Stand s O E R N L) (ha : unitAt s O 2 = .ofNat a) (hb : unitAt s O 3 = .ofNat b) (hc : unitAt s O 1 = .ofNat c)
    (la : a < N) (lb : b < N) (lc : c < N) (fit : O + 2 * 4 ≤ E) (enough : pAdd ≤ L)
    (q : ∀ t, Left s t O R L 4 pAdd c (CommRingOps.add (val s R a) (val s R b)) → Q 46 (.on t)) : wp Γ (ended addH) s Q := by
  have few := H.few; have low := H.low
  have i0 : input = 17179869184 := rfl
  have ml : mLeft = 12884904416 := rfl
  unfold ended addH
  refine seq_wp (take_wp H enough (by decide) (by decide) (fun x => by rw [show sext32To64 (-(i32 pAdd)) = 0 - UInt64.ofNat pAdd by decide]; grind) fun t0 S0 => ?_)
  refine seq_wp (opnd1 S0.stand ((S0.unit 2 (by decide)).trans ha) la (by omega) fun t1 m1 r1_ o1 => ?_)
  have S1 := S0.stand.same m1 (o1 _ (by decide) (by decide)) (o1 _ (by decide) (by decide)) (o1 _ (by decide) (by decide))
  have un {t : St} (m : t.mem = t0.mem) (i : Nat) (hi : i < 16) : unitAt t O i = unitAt s O i := by rw [← S0.unit i hi]; unfold unitAt; rw [m]
  refine seq_wp (opnd2 S1 ((un m1 3 (by decide)).trans hb) lb (by omega) fun t2 m2 r2_ o2 => ?_)
  have S2 := S1.same m2 (o2 _ (by decide) (by decide)) (o2 _ (by decide) (by decide)) (o2 _ (by decide) (by decide))
  refine seq_wp (ops_wp rfl (by asm [unit]; rw [show t2.reg 7 = _ from S2.op, unit_at (O := O) (i := 1) (by decide)]; exact S2.units _ (by omega)) ?_)
  obtain ⟨t3, e3, m3, r6_, o3⟩ : ∃ t, Asm.run [unit r6 1] t2 = t ∧ t.mem = t2.mem ∧ t.reg 6 = UInt64.ofNat c ∧ ∀ z, z ≠ 6 → t.reg z = t2.reg z := ⟨_, rfl, by asm [unit], by
    asm [unit]; rw [show t2.reg 7 = _ from S2.op, unit_at (O := O) (i := 1) (by decide)]; exact (un (m2.trans m1) 1 (by decide)).trans hc, fun z hz => by asm [unit, hz]⟩
  rw [e3]; clear e3
  have S3 := S2.same m3 (o3 _ (by decide)) (o3 _ (by decide)) (o3 _ (by decide))
  refine seq_wp (target_wp S3 r6_ lc fun t4 m4 r6' o4 => ?_)
  have S4 := S3.same m4 (o4 _ (by decide) (by decide)) (o4 _ (by decide) (by decide)) (o4 _ (by decide) (by decide))
  have ma : t4.mem = t0.mem := m4.trans (m3.trans (m2.trans m1))
  have A1 : t4.reg 1 = .ofNat (regAt R a) := ((o4 1 (by decide) (by decide)).trans (o3 1 (by decide))).trans ((o2 1 (by decide) (by decide)).trans r1_)
  have A2 : t4.reg 2 = .ofNat (regAt R b) := ((o4 2 (by decide) (by decide)).trans (o3 2 (by decide))).trans r2_
  have A6 : t4.reg 6 = .ofNat (regAt R c) := r6'
  -- The three words.
  have cl : ∀ {u}, u < N → input ≤ regAt R u ∧ regAt R u + 24 < 2 ^ 41 := fun h => by unfold regAt; omega
  have ka := cl la; have kb := cl lb; have kc := cl lc
  have o8 : ∀ u, UInt64.ofNat (regAt R u) + off 8 = .ofNat (regAt R u + 8) := fun u => by rw [UInt64.ofNat_add]; rfl
  have o16 : ∀ u, UInt64.ofNat (regAt R u) + off 16 = .ofNat (regAt R u + 16) := fun u => by rw [UInt64.ofNat_add]; rfl
  have can (u : Nat) (hu : u < N) : (∀ k, k < 3 → t4.mem.reads (.ofNat (regAt R u + 8 * k)) 8 ∧ t4.mem.writes (.ofNat (regAt R u + 8 * k)) 8) := fun k hk => by
    have := S4.words (3 * u + k) (by omega)
    rwa [show R + 8 * (3 * u + k) = regAt R u + 8 * k by unfold regAt; omega] at this
  have ca := can a la; have cb := can b lb; have cc := can c lc
  have xs : xor3 r6 r1 r2 r0 r3 = [ld64 r0 r1 0, ld64 r3 r2 0, xor r0 r3, st64 r6 0 r0, ld64 r0 r1 8, ld64 r3 r2 8, xor r0 r3, st64 r6 8 r0, ld64 r0 r1 16, ld64 r3 r2 16, xor r0 r3, st64 r6 16 r0] := rfl
  rw [xs]
  have o8' : ∀ u, UInt64.ofNat (regAt R u) + 8 = .ofNat (regAt R u + 8) := fun u => by rw [UInt64.ofNat_add]; rfl
  have o16' : ∀ u, UInt64.ofNat (regAt R u) + 16 = .ofNat (regAt R u + 16) := fun u => by rw [UInt64.ofNat_add]; rfl
  refine seq_wp (ops_wp rfl ?_ ?_)
  · asm [A1, A2, A6, o8', o16']
    exact ⟨(ca 0 (by decide)).1, (cb 0 (by decide)).1, (cc 0 (by decide)).2, (ca 1 (by decide)).1, (cb 1 (by decide)).1, (cc 1 (by decide)).2, (ca 2 (by decide)).1, (cb 2 (by decide)).1, (cc 2 (by decide)).2⟩
  obtain ⟨t5, e5, b5, d5, w5, o5⟩ : ∃ t, Asm.run [ld64 r0 r1 0, ld64 r3 r2 0, xor r0 r3, st64 r6 0 r0, ld64 r0 r1 8, ld64 r3 r2 8, xor r0 r3, st64 r6 8 r0, ld64 r0 r1 16, ld64 r3 r2 16, xor r0 r3, st64 r6 16 r0] t4 = t ∧
      t.mem.byte = put3 t4.mem.byte (regAt R c) (get64 t4.mem.byte (.ofNat (regAt R a)) ^^^ get64 t4.mem.byte (.ofNat (regAt R b))) (get64 t4.mem.byte (.ofNat (regAt R a + 8)) ^^^ get64 t4.mem.byte (.ofNat (regAt R b + 8)))
        (get64 t4.mem.byte (.ofNat (regAt R a + 16)) ^^^ get64 t4.mem.byte (.ofNat (regAt R b + 16))) ∧ t.mem.rd = t4.mem.rd ∧ t.mem.wr = t4.mem.wr ∧ ∀ z, z ≠ 0 → z ≠ 3 → t.reg z = t4.reg z := by
    refine ⟨_, rfl, ?_, rfl, rfl, fun z h0 h3 => by asm [h0, h3]⟩
    asm [A1, A2, A6, o8', o16']
    have pa := regs_apart R a c; have pb := regs_apart R b c
    unfold put3
    rw [far8 (x := regAt R c) (y := regAt R a + 8) (by omega) (by omega) (by omega), far8 (x := regAt R c) (y := regAt R b + 8) (by omega) (by omega) (by omega),
      far8 (x := regAt R c + 8) (y := regAt R a + 16) (by omega) (by omega) (by omega), far8 (x := regAt R c + 8) (y := regAt R b + 16) (by omega) (by omega) (by omega),
      far8 (x := regAt R c) (y := regAt R a + 16) (by omega) (by omega) (by omega), far8 (x := regAt R c) (y := regAt R b + 16) (by omega) (by omega) (by omega)]
  rw [e5]; clear e5
  refine tail_wp ((o5 7 (by decide) (by decide)).trans S4.op) ((o5 8 (by decide) (by decide)).trans S4.last) low.2.2.2.2 ((o5 6 (by decide) (by decide)).trans A6) (by omega) fit (by decide) fun t6 m6 r1' => ?_
  refine ops_wp rfl (by unfold fine; asm []) (q _ ?_)
  have e : CommRingOps.add (val s R a) (val s R b) = val3 (get64 t0.mem.byte (.ofNat (regAt R a)) ^^^ get64 t0.mem.byte (.ofNat (regAt R b))) (get64 t0.mem.byte (.ofNat (regAt R a + 8)) ^^^
      get64 t0.mem.byte (.ofNat (regAt R b + 8))) (get64 t0.mem.byte (.ofNat (regAt R a + 16)) ^^^ get64 t0.mem.byte (.ofNat (regAt R b + 16))) := by
    rw [val3_xor, ← three, ← three]; exact congr (congrArg _ (val_of S0 la).symm) (val_of S0 lb).symm
  rw [e]
  refine left_of S0 lc (by unfold fine; asm []; exact r1') (by unfold fine; asm []) (v := Asm.run fine t6) ?_ ?_ ?_
  · show t6.mem.byte = _; rw [m6, b5, ma]
  · show t6.mem.rd = _; rw [m6, d5, ma]
  · show t6.mem.wr = _; rw [m6, w5, ma]

/-! ## Products -/

/-- The stack of a run: the frame of the function that runs ends at `F`, with room for those of a product; past the frames it is zero; and the tables are the product's. -/
structure Stack (s : St) (F : Nat) : Prop where
  fp : s.reg fp = .ofNat F
  room : 0x200000000 ≤ F ∧ F + 8192 ≤ 0x20001E000
  tables : Tower.TablesOk s.mem.byte
  zeros : Tower.ZerosOk s.mem.byte
  read : ∀ a, Tower.InTables a → s.mem.reads a 2
  frames : ∀ a : UInt64, 0x200000000 ≤ a.toNat → a.toNat < 0x20001E000 → s.mem.rd a ∧ s.mem.wr a

/-- A byte of the tables or of the zeros is before the heap, and in no frame. -/
theorem table_byte {a : UInt64} (h : Tower.InTables a) {i : UInt64} (hi : i < 2) : (a + i).toNat < 401376 ∨ (0x20001E000 ≤ (a + i).toNat ∧ (a + i).toNat < 0x200040000) := by
  have hz : (UInt64.ofNat Tower.zeros).toNat = 0x20001E000 := rfl
  have hi := UInt64.lt_iff_toNat_lt.mp hi
  change i.toNat < 2 at hi
  rcases h with h | ⟨h1, h2⟩
  · have h := UInt64.lt_iff_toNat_lt.mp h
    change a.toNat < 401375 at h
    left; rw [UInt64.toNat_add]; omega
  · have h1 := UInt64.le_iff_toNat_le.mp h1
    have h2 := UInt64.lt_iff_toNat_lt.mp h2
    rw [hz] at h1
    rw [show (UInt64.ofNat Tower.zeros + 139263).toNat = 0x20001E000 + 139263 from rfl] at h2
    right; rw [UInt64.toNat_add]; omega

/-- A change past the stack leaves it. -/
theorem Stack.keep {s t : St} {F : Nat} (K : Stack s F) (f : t.reg Asm.fp = s.reg Asm.fp) (b : ∀ x : UInt64, x.toNat < heap → t.mem.byte x = s.mem.byte x) (rd : t.mem.rd = s.mem.rd) (wr : t.mem.wr = s.mem.wr) : Stack t F := by
  have h0 : heap = 0x300000000 := rfl
  refine ⟨f.trans K.fp, K.room, K.tables.congr fun a ha => get16_congr fun i hi => b _ ?_, fun i hi => ?_, fun a ha => by unfold Mem.reads; rw [rd]; exact K.read a ha, fun a h1 h2 => by rw [rd, wr]; exact K.frames a h1 h2⟩
  · have := table_byte ha hi; omega
  · obtain ⟨a, j, ha, hj, e⟩ := Tower.zeros_in i hi
    rw [b _ (by rw [e]; have := table_byte ha hj; omega)]; exact K.zeros i hi

/-- **The product is called**: at `C` comes the product of the values at `A` and `B`, all past the stack, in at most 789 units. -/
theorem prod_call {d F A B C : Nat} {t : St} {Q : Nat → St → Prop} (K : Stack t F) (h1 : t.reg r1 = .ofNat A) (h2 : t.reg r2 = .ofNat B) (h3 : t.reg r3 = .ofNat C)
    (pa : heap ≤ A ∧ A + 24 < 2 ^ 41 ∧ t.mem.reads (.ofNat A) 24) (pb : heap ≤ B ∧ B + 24 < 2 ^ 41 ∧ t.mem.reads (.ofNat B) 24) (pc : heap ≤ C ∧ C + 24 < 2 ^ 41 ∧ t.mem.writes (.ofNat C) 24)
    (q : ∀ n v, n ≤ 789 → valAt v.mem.byte (.ofNat C) = CommRingOps.mul (valAt t.mem.byte (.ofNat A)) (valAt t.mem.byte (.ofNat B)) → (∀ x : UInt64, heap ≤ x.toNat → ¬ (x - .ofNat C < 24) → v.mem.byte x = t.mem.byte x) →
      v.mem.rd = t.mem.rd → v.mem.wr = t.mem.wr → (∀ z, 6 ≤ z ∧ z ≤ 10 → v.reg z = t.reg z) → Q n v) : callsOf Vault.Node.codes (d + 2) fProd t Q := by
  have room := K.room
  have h0 : heap = 0x300000000 := rfl
  have ef : (t.enter.reg Asm.fp).toNat = F + 4096 := by rw [enter_fp, K.fp, UInt64.toNat_add, lit_toNat (by omega)]; show (F + 4096) % _ = _; omega
  have e1 : t.enter.reg r1 = .ofNat A := (enter_reg t r1 (by decide)).trans h1
  have e2 : t.enter.reg r2 = .ofNat B := (enter_reg t r2 (by decide)).trans h2
  have e3 : t.enter.reg r3 = .ofNat C := (enter_reg t r3 (by decide)).trans h3
  have em : t.enter.mem = t.mem := enter_mem t
  have e160 : (t.enter.reg Asm.fp - 160).toNat = F + 3936 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ef]; show 160 ≤ _; omega), ef]; show F + 4096 - 160 = _; omega
  have e4040 : (t.enter.reg Asm.fp + 4040).toNat = F + 8136 := by rw [UInt64.toNat_add, ef]; show (F + 4096 + 4040) % _ = _; omega
  have w1 : (t.enter.reg Asm.fp - 160).toNat + (160 : UInt64).toNat ≤ 2 ^ 64 := by rw [e160]; show _ + 160 ≤ _; omega
  have w2 : (t.enter.reg Asm.fp + 4040).toNat + (56 : UInt64).toNat ≤ 2 ^ 64 := by rw [e4040]; show _ + 56 ≤ _; omega
  have out1 : ∀ {x : UInt64}, x.toNat < F + 3936 ∨ F + 4096 ≤ x.toNat → ¬ (x - (t.enter.reg Asm.fp - 160) < 160) := fun h => not_in w1 (by rw [e160]; show _ ∨ F + 3936 + 160 ≤ _; omega)
  have out2 : ∀ {x : UInt64}, x.toNat < F + 8136 ∨ F + 8192 ≤ x.toNat → ¬ (x - (t.enter.reg Asm.fp + 4040) < 56) := fun h => not_in w2 (by rw [e4040]; show _ ∨ F + 8136 + 56 ≤ _; omega)
  have adds : ∀ {a i : UInt64} {n : Nat}, a.toNat + n < 2 ^ 63 → i.toNat < n → (a + i).toNat = a.toNat + i.toNat := fun h k => by rw [UInt64.toNat_add]; omega
  have l24 : ∀ {i : UInt64}, i < 24 → i.toNat < 24 := fun h => UInt64.lt_iff_toNat_lt.mp h
  have P : Tower.ProdPre t.enter := by
    refine ⟨by rw [em]; exact K.tables, by rw [em]; exact K.zeros, by rw [em]; exact K.read, by rw [em, e1]; exact pa.2.2, by rw [em, e2]; exact pb.2.2, by rw [em, e3]; exact pc.2.2, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun a ha i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have hi : i.toNat < 160 := UInt64.lt_iff_toNat_lt.mp hi
      have := adds (n := 160) (by rw [e160]; omega) hi
      rw [em]; exact (K.frames _ (by omega) (by omega)).1
    · have hi : i.toNat < 160 := UInt64.lt_iff_toNat_lt.mp hi
      have := adds (n := 160) (by rw [e160]; omega) hi
      rw [em]; exact (K.frames _ (by omega) (by omega)).2
    · have hi : i.toNat < 56 := UInt64.lt_iff_toNat_lt.mp hi
      have := adds (n := 56) (by rw [e4040]; omega) hi
      rw [em]; exact (K.frames _ (by omega) (by omega)).1
    · have hi : i.toNat < 56 := UInt64.lt_iff_toNat_lt.mp hi
      have := adds (n := 56) (by rw [e4040]; omega) hi
      rw [em]; exact (K.frames _ (by omega) (by omega)).2
    · have := table_byte ha hi; exact ⟨out1 (by omega), out2 (by omega)⟩
    · have := adds (a := t.enter.reg r1) (n := 24) (by rw [e1, lit_toNat (by omega)]; omega) (l24 hi); rw [e1, lit_toNat (by omega)] at this
      rw [e1]; exact ⟨out1 (by omega), out2 (by omega)⟩
    · have := adds (a := t.enter.reg r2) (n := 24) (by rw [e2, lit_toNat (by omega)]; omega) (l24 hi); rw [e2, lit_toNat (by omega)] at this
      rw [e2]; exact ⟨out1 (by omega), out2 (by omega)⟩
  obtain ⟨n, v, X, b, hv, rd, wr, kept, -⟩ := Tower.prod_exec Vault.Node.codes d fCook fMul at_cook at_mul t.enter P
  rw [e1, e2, e3, em] at hv
  rw [e3, em] at kept
  refine ⟨n + 2, t.leave v, .call at_prod X, q _ _ (by omega) (by rw [leave_mem]; exact hv) (fun x hx nc => by rw [leave_mem]; exact kept x (out1 (by omega)) (out2 (by omega)) nc) (by rw [leave_mem, rd, em]) (by rw [leave_mem, wr, em])
    fun z hz => leave_hi t v z hz⟩

/-- 24 bytes that are three words. -/
theorem reads_three {m : Mem} {A : Nat} (hA : A + 24 < 2 ^ 63) (h : ∀ k, k < 3 → m.reads (.ofNat (A + 8 * k)) 8) : m.reads (.ofNat A) 24 := fun i hi => by
  have hi : i.toNat < 24 := UInt64.lt_iff_toNat_lt.mp hi
  have := h (i.toNat / 8) (by omega) (.ofNat (i.toNat % 8)) (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega)]; show _ < 8; omega)
  rwa [← UInt64.ofNat_add, show A + 8 * (i.toNat / 8) + i.toNat % 8 = A + i.toNat by omega, UInt64.ofNat_add, UInt64.ofNat_toNat] at this
theorem writes_three {m : Mem} {A : Nat} (hA : A + 24 < 2 ^ 63) (h : ∀ k, k < 3 → m.writes (.ofNat (A + 8 * k)) 8) : m.writes (.ofNat A) 24 := fun i hi => by
  have hi : i.toNat < 24 := UInt64.lt_iff_toNat_lt.mp hi
  have := h (i.toNat / 8) (by omega) (.ofNat (i.toNat % 8)) (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega)]; show _ < 8; omega)
  rwa [← UInt64.ofNat_add, show A + 8 * (i.toNat / 8) + i.toNat % 8 = A + i.toNat by omega, UInt64.ofNat_add, UInt64.ofNat_toNat] at this

/-- **`MUL`: the register `c` is the product of `a` and `b`**, in at most 826 units of the 1,300 that it charges. -/
theorem mul_does {d F : Nat} {s : St} {Q : Post} {O E R N L a b c : Nat} (H : Stand s O E R N L) (K : Stack s F) (ha : unitAt s O 2 = .ofNat a) (hb : unitAt s O 3 = .ofNat b) (hc : unitAt s O 1 = .ofNat c)
    (la : a < N) (lb : b < N) (lc : c < N) (fit : O + 2 * 4 ≤ E) (enough : pMul ≤ L)
    (q : ∀ n t, n ≤ 826 → Left s t O R L 4 pMul c (CommRingOps.mul (val s R a) (val s R b)) → Q n (.on t)) : wp (callsOf Vault.Node.codes (d + 2)) (ended mulH) s Q := by
  have few := H.few; have low := H.low
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have ml : mLeft = 12884904416 := rfl
  unfold ended mulH
  refine seq_wp (take_wp H enough (by decide) (by decide) (fun x => by rw [show sext32To64 (-(i32 pMul)) = 0 - UInt64.ofNat pMul by decide]; grind) fun t0 S0 => ?_)
  refine seq_wp (opnd1 S0.stand ((S0.unit 2 (by decide)).trans ha) la (by omega) fun t1 m1 r1_ o1 => ?_)
  have S1 := S0.stand.same m1 (o1 _ (by decide) (by decide)) (o1 _ (by decide) (by decide)) (o1 _ (by decide) (by decide))
  have un {t : St} (m : t.mem = t0.mem) (i : Nat) (hi : i < 16) : unitAt t O i = unitAt s O i := by rw [← S0.unit i hi]; unfold unitAt; rw [m]
  refine seq_wp (opnd2 S1 ((un m1 3 (by decide)).trans hb) lb (by omega) fun t2 m2 r2_ o2 => ?_)
  have S2 := S1.same m2 (o2 _ (by decide) (by decide)) (o2 _ (by decide) (by decide)) (o2 _ (by decide) (by decide))
  refine seq_wp (ops_wp rfl (by asm [unit]; rw [show t2.reg 7 = _ from S2.op, unit_at (O := O) (i := 1) (by decide)]; exact S2.units _ (by omega)) ?_)
  obtain ⟨t3, e3, m3, r6_, o3⟩ : ∃ t, Asm.run [unit r6 1] t2 = t ∧ t.mem = t2.mem ∧ t.reg 6 = UInt64.ofNat c ∧ ∀ z, z ≠ 6 → t.reg z = t2.reg z := ⟨_, rfl, by asm [unit], by
    asm [unit]; rw [show t2.reg 7 = _ from S2.op, unit_at (O := O) (i := 1) (by decide)]; exact (un (m2.trans m1) 1 (by decide)).trans hc, fun z hz => by asm [unit, hz]⟩
  rw [e3]; clear e3
  have S3 := S2.same m3 (o3 _ (by decide)) (o3 _ (by decide)) (o3 _ (by decide))
  refine seq_wp (target_wp S3 r6_ lc fun t4 m4 r6' o4 => ?_)
  have S4 := S3.same m4 (o4 _ (by decide) (by decide)) (o4 _ (by decide) (by decide)) (o4 _ (by decide) (by decide))
  refine seq_wp (ops_wp rfl (by asm []) ?_)
  obtain ⟨t5, e5, m5, d3, o5⟩ : ∃ t, Asm.run [mov r3 r6] t4 = t ∧ t.mem = t0.mem ∧ t.reg 3 = UInt64.ofNat (regAt R c) ∧ ∀ z, z ≠ 3 → t.reg z = t4.reg z := ⟨_, rfl, by asm []; exact m4.trans (m3.trans (m2.trans m1)),
    by asm []; exact r6', fun z hz => by asm [hz]⟩
  rw [e5]; clear e5
  have cl : ∀ {u}, u < N → input ≤ regAt R u ∧ regAt R u + 24 < 2 ^ 41 := fun h => by unfold regAt; omega
  have ka := cl la; have kb := cl lb; have kc := cl lc
  have can (u : Nat) (hu : u < N) : (∀ k, k < 3 → t5.mem.reads (.ofNat (regAt R u + 8 * k)) 8 ∧ t5.mem.writes (.ofNat (regAt R u + 8 * k)) 8) := fun k hk => by
    have := S0.stand.words (3 * u + k) (by omega)
    rw [m5]; rwa [show R + 8 * (3 * u + k) = regAt R u + 8 * k by unfold regAt; omega] at this
  have K5 : Stack t5 F := K.keep (by
      rw [o5 _ (by decide), o4 _ (by decide) (by decide), o3 _ (by decide), o2 _ (by decide) (by decide), o1 _ (by decide) (by decide)]; exact S0.frame)
    (fun x hx => by
      rw [m5, S0.bytes, put64_apart]
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, lit_toNat (by omega)]; show ¬ (_ < 8); omega) (by rw [m5]; exact S0.rd) (by rw [m5]; exact S0.wr)
  refine seq_wp (prod_call K5 (((o5 1 (by decide)).trans (o4 1 (by decide) (by decide))).trans ((o3 1 (by decide)).trans ((o2 1 (by decide) (by decide)).trans r1_)))
    (((o5 2 (by decide)).trans (o4 2 (by decide) (by decide))).trans ((o3 2 (by decide)).trans r2_)) d3 ⟨by omega, ka.2, reads_three (by omega) fun k hk => (can a la k hk).1⟩
    ⟨by omega, kb.2, reads_three (by omega) fun k hk => (can b lb k hk).1⟩ ⟨by omega, kc.2, writes_three (by omega) fun k hk => (can c lc k hk).2⟩ fun n v hn hv kept rd wr hi => ?_)
  refine tail_wp ((hi 7 (by decide)).trans ((o5 7 (by decide)).trans S4.op)) ((hi 8 (by decide)).trans ((o5 8 (by decide)).trans S4.last)) low.2.2.2.2 ((hi 6 (by decide)).trans ((o5 6 (by decide)).trans r6')) (by omega) fit
    (by decide) fun t6 m6 r1' => ?_
  refine ops_wp rfl (by unfold fine; asm []) (q _ _ (by simp only [List.length_cons, List.length_nil, fine]; omega) ?_)
  refine ⟨by unfold fine; asm []; exact r1', by unfold fine; asm [], ?_, ?_, fun x hx h1 h2 => ?_, ?_, ?_⟩
  · show get64 t6.mem.byte (.ofNat mLeft) = _
    rw [m6]
    refine (get64_congr fun i hi => ?_).trans ((congrArg (fun m : Mem => get64 m.byte (.ofNat mLeft)) m5).trans S0.stand.left)
    have hi : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    have ei : UInt64.ofNat mLeft + i = .ofNat (mLeft + i.toNat) := by rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    refine kept _ (by rw [ei, lit_toNat (by omega)]; omega) ?_
    rw [ei, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, lit_toNat (by omega), lit_toNat (by omega)]
    show ¬ (_ < 24); omega
  · show valAt t6.mem.byte _ = _
    rw [m6, hv, m5]; exact congr (congrArg _ (val_of S0 la)) (val_of S0 lb)
  · show t6.mem.byte x = _
    rw [m6, kept x hx h2, m5, S0.bytes, put64_apart _ h1]
  · show t6.mem.rd = _; rw [m6, rd, m5]; exact S0.rd
  · show t6.mem.wr = _; rw [m6, wr, m5]; exact S0.wr

#assert_std_axioms add_does mul_does

end SolanaLift.Crank
