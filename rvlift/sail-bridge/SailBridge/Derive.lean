import SailBridge.Pc

/-!
# The table, derived from Sail's `execute` (probe)

`derive_sem n (operands) : run table e` takes one decoded instruction form, `run`, a Sail
`execute_<class>` applied to symbolic operands, and

1. normalises `run σ` for a Sail state `σ` holding a specification state `s` (`Agrees σ s`,
   `PcAgrees σ s`, `ZcaOff σ`, `LandingPadsOff σ`) with one fixed simp recipe (`recipe`) to
   `.ok RETIRE_SUCCESS σ'`;
2. reads `σ'` and reifies it into a `Sem`: an integer-register write `setX σ rd v` becomes
   `write := some (rd, t)`, where `t : Term` is found by matching `v` against the normal forms of
   the table's own operator codes (`Op1`, `Op2`, every constructor, enumeration arguments
   expanded, other arguments holes that must not depend on the state), registers `s.reg r`,
   the pc, and state-free constants;
3. declares `n.sem : operands → Sem`, the theorem `n.retires : RetiresPc run σ ((n.sem ..).run s)`
   (checked by the kernel), and `n.table : n.sem .. = e` by `rfl` against the hand table.

A memory access normalises in passes (`withLeaves`): each pass brings the access checks left in
the last normal form (`accessLeaves`: alignment, PMP/PMA, MMIO, the top of memory) into scope as
hypotheses with their admitted outcome and normalises that normal form again. The theorem then
has two groups of hypotheses beyond the four: once per region, `MemRegion σ s m` (machine mode,
`mstatus.MPRV = 0`, Sail's byte map holds `s.mem`); per access, the checks, in Sail's terms.
A store (`memWrite` in the normal form) is the fifth shape: its theorem concludes `RetiresMem`,
Sail's byte map after the write holding the memory after `SWidth.store` (`memWrite_agrees`).

The only coupling to Sail is the recipe's constant names (`opLaws`, `sailDefs`, `memPath`,
`accessLeaves`, the per-command base) and the state shapes read in step 2.
-/

open Sail LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

theorem setReg_pc' (s : State) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  unfold State.setReg; split <;> rfl

/-- A meaning that writes `rd := t`, stores nothing and falls through, against a Sail run that
writes `x_rd := t.eval s` and retires. -/
theorem retiresPc_write {run : SailM ExecutionResult} {σ : SState} {s : State} {m : Sem} {rd : Reg}
    {t : Term} (hw : m.write = some (rd, t)) (hst : m.store = none) (hn : m.next = .fall)
    (h : Agrees σ s) (hpc : PcAgrees σ s)
    (hrun : run σ = .ok RETIRE_SUCCESS (setX σ rd (t.eval s))) : RetiresPc run σ (m.run s) := by
  have e : m.run s = (s.setReg rd (t.eval s)).nextPc := by
    unfold Sem.run Sem.apply; rw [hn, hst, hw]
  rw [e]
  exact retiresPc_of_retires ⟨_, hrun, retire_agrees h rd _ _ rfl⟩ hpc
    (by simp only [State.nextPc, setReg_pc'])

theorem sail_shl {n m : Nat} (a : BitVec n) (b : BitVec m) : Sail.shift_bits_left a b = a <<< b.toNat :=
  BitVec.shiftLeft_eq' ..

theorem sail_shr {n m : Nat} (a : BitVec n) (b : BitVec m) : Sail.shift_bits_right a b = a >>> b.toNat :=
  BitVec.ushiftRight_eq' ..

theorem sail_sar {n m : Nat} (a : BitVec n) (b : BitVec m) :
    shift_bits_right_arith a b = a.sshiftRight b.toNat := by
  simp [shift_bits_right_arith, BitVec.toNatInt]

theorem sail_extractLsb_zero {w : Nat} (x : BitVec w) (hi : Nat) :
    Sail.BitVec.extractLsb x hi 0 = x.setWidth (hi - 0 + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat]

theorem setWidth_signExtend_of_le {w : Nat} (x : BitVec w) {u v : Nat} (h : u ≤ v) :
    (x.signExtend v).setWidth u = x.signExtend u := by
  ext i hi
  have hv : i < v := Nat.lt_of_lt_of_le hi h
  simp [BitVec.getElem_signExtend, BitVec.getElem_setWidth, hv]

/-- A value of width `w` is its own residue modulo any `m ≥ 2 ^ w`. -/
theorem toNat_mod_of_le {w : Nat} (x : BitVec w) (m : Nat) (h : 2 ^ w ≤ m) : x.toNat % m = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt h)

theorem sail_extractLsb_toNat {w : Nat} (x : BitVec w) (hi lo : Nat) :
    (Sail.BitVec.extractLsb x hi lo).toNat = (x.toNat >>> lo) % 2 ^ (hi - lo + 1) :=
  BitVec.extractLsb_toNat ..

/-- Sail's state after a jump to `t`: `nextPC := t`. -/
abbrev nextPcState (σ : SState) (t : BitVec 64) : SState :=
  { σ with regs := σ.regs.insert Register.nextPC t }

/-- A meaning that links `rd := l` and jumps to an aligned `tt`, against a Sail run that sets
`nextPC := tt.eval s`, writes `x_rd := l.eval s` and retires. -/
theorem retiresPc_jump {run : SailM ExecutionResult} {σ : SState} {s : State} {m : Sem} {rd : Reg}
    {l tt : Term} (hw : m.write = some (rd, l)) (hst : m.store = none) (hn : m.next = .jump tt)
    (ha : aligned4 (tt.eval s) = true) (h : Agrees σ s)
    (hrun : run σ = .ok RETIRE_SUCCESS (jumpState σ rd (l.eval s) (tt.eval s))) :
    RetiresPc run σ (m.run s) := by
  have e : m.run s = (s.setReg rd (l.eval s)).setPc (tt.eval s) := by
    simp only [Sem.run, Sem.jumpTo, Sem.apply, hn, hst, hw, ha, ite_true]
  rw [e]
  exact ⟨_, hrun, jumpState_agrees h rd _ _ _ rfl rfl⟩

/-- A meaning that branches on `op.cond a b` to an aligned `tt` (when taken), against a Sail
run that, on the proposition `P` the condition normalises to, sets `nextPC := tt.eval s` and
retires, and otherwise retires unchanged. -/
theorem retiresPc_branch {run : SailM ExecutionResult} {σ : SState} {s : State} {m : Sem}
    {op : BOp} {a b tt : Term} {P : Prop} [Decidable P]
    (hw : m.write = none) (hst : m.store = none) (hn : m.next = .branch op a b tt)
    (hP : (op.cond (a.eval s) (b.eval s) = true) = P)
    (ha : op.cond (a.eval s) (b.eval s) = true → aligned4 (tt.eval s) = true)
    (h : Agrees σ s) (hpc : PcAgrees σ s)
    (hrun : run σ = if P then .ok RETIRE_SUCCESS
        (nextPcState σ (tt.eval s))
      else .ok RETIRE_SUCCESS σ) :
    RetiresPc run σ (m.run s) := by
  subst hP
  by_cases hc : op.cond (a.eval s) (b.eval s) = true
  · have e : m.run s = s.setPc (tt.eval s) := by
      simp only [Sem.run, Sem.jumpTo, Sem.apply, hn, hst, hw, hc, ha hc, ite_true]
    rw [e]; rw [if_pos hc] at hrun
    exact ⟨_, hrun, agrees_insert_other h nextPC_ne_xreg _, by simp [State.setPc], rfl⟩
  · have e : m.run s = s.nextPc := by
      simp only [Sem.run, Sem.apply, hn, hst, hw, hc, Bool.false_eq_true, ite_false]
    rw [e]; rw [if_neg hc] at hrun
    exact ⟨σ, hrun, h, hpc.2, rfl⟩

/-- The same, for a normal form whose `if` is on the negation of the condition. -/
theorem retiresPc_branch_neg {run : SailM ExecutionResult} {σ : SState} {s : State} {m : Sem}
    {op : BOp} {a b tt : Term} {P : Prop} [Decidable P]
    (hw : m.write = none) (hst : m.store = none) (hn : m.next = .branch op a b tt)
    (hP : (op.cond (a.eval s) (b.eval s) = true) = ¬P)
    (ha : op.cond (a.eval s) (b.eval s) = true → aligned4 (tt.eval s) = true)
    (h : Agrees σ s) (hpc : PcAgrees σ s)
    (hrun : run σ = if P then .ok RETIRE_SUCCESS σ
      else .ok RETIRE_SUCCESS (nextPcState σ (tt.eval s))) :
    RetiresPc run σ (m.run s) :=
  retiresPc_branch hw hst hn hP ha h hpc (by rw [ite_not]; exact hrun)

theorem ite_run {ε σ α : Type} (P : Prop) [Decidable P] (f g : EStateM ε σ α) (x : σ) :
    (if P then f else g) x = if P then f x else g x := by
  split <;> rfl

theorem sail_bool_to_bit (c : Bool) : (bool_to_bit c).setWidth 64 = Isa.bit c := by
  cases c <;> rfl

theorem sail_lt_s (a b : BitVec 64) : zopz0zI_s a b = a.slt b := by
  simp only [zopz0zI_s, BitVec.slt]

theorem sail_ge_s (a b : BitVec 64) : zopz0zKzJ_s a b = !a.slt b := by
  simp only [zopz0zKzJ_s, BitVec.slt]; exact Bool.eq_iff_iff.2 (by simp [Int.not_lt])

theorem sail_lt_u (a b : BitVec 64) : zopz0zI_u a b = a.ult b := by
  simp only [zopz0zI_u, BitVec.ult, BitVec.toNatInt]; simp

theorem sail_ge_u (a b : BitVec 64) : zopz0zKzJ_u a b = !a.ult b := by
  simp only [zopz0zKzJ_u, BitVec.ult, BitVec.toNatInt]; exact Bool.eq_iff_iff.2 (by simp [Nat.not_lt])

/-- Sail's update of a whole vector is the new value. -/
theorem sail_updateSubrange_full {n : Nat} (x : BitVec (n + 1)) (y : BitVec (n - 0 + 1)) :
    Sail.BitVec.updateSubrange x n 0 y = y := by
  ext i hi
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

/-! ## An access of `n` bytes at a physical address

Sail's memory is a map from natural-number addresses to bytes, read by `PreSail.readBytes n a`,
which assembles the `n` bytes from `a` with the byte at `a` least significant (`memLE`). `MemAgrees`
says the map holds the specification's memory; `readBytes_eq` is then the read, for a range that
does not pass the top of the 64-bit address space (`NoWrap`). `memLE_1` ... `memLE_8` are the byte
orders of `Mem.read8` ... `Mem.read64`. -/

/-- Sail's byte map holds the specification's memory at every 64-bit address. -/
def MemAgrees (σ : SState) (s : State) : Prop := ∀ a : Word, σ.mem[a.toNat]? = some (s.mem a)

/-- The `n` bytes from `a` lie below `2 ^ 64`. -/
def NoWrap (a : Word) (n : Nat) : Prop := a.toNat + n ≤ 2 ^ 64

/-- The `n` bytes of `m` from `a`, the byte at `a` least significant. -/
def memLE (m : Mem) (a : Word) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => (memLE m (a + 1) n ++ m a).cast (by omega)

theorem toNat_append_eq {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem readByte_eq {σ : SState} {s : State} (hm : MemAgrees σ s) (a : Word) :
    (PreSail.readByte a.toNat : SailM (BitVec 8)) σ = .ok (s.mem a) σ := by
  simp [PreSail.readByte, hm a, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure]

/-- **The read.** From a Sail state whose byte map holds `s`'s memory, `readBytes n` at `a`
returns the `n` bytes of `s.mem` from `a` and leaves the state as it was. -/
theorem readBytes_eq {σ : SState} {s : State} (hm : MemAgrees σ s) :
    ∀ (n : Nat) (a : Word), NoWrap a n →
      (PreSail.readBytes n a.toNat : SailM _) σ = .ok (memLE s.mem a n, none) σ
  | 0, a, _ => rfl
  | 1, a, _ => by
    simp only [PreSail.readBytes, bind, EStateM.bind, readByte_eq hm, pure, EStateM.pure]
    congr 2
    all_goals (apply BitVec.eq_of_toNat_eq
               simp only [memLE, BitVec.toNat_cast, toNat_append_eq, BitVec.toNat_ofNat]; omega)
  | n + 2, a, hn => by
    simp only [NoWrap] at hn
    have h1 : (a + 1).toNat = a.toNat + 1 := by
      simp [BitVec.toNat_add]; omega
    have ih := readBytes_eq hm (n + 1) (a + 1) (by simp only [NoWrap]; omega)
    rw [h1] at ih
    simp only [PreSail.readBytes, bind, EStateM.bind, readByte_eq hm, ih, pure, EStateM.pure]
    congr 2
    all_goals (apply BitVec.eq_of_toNat_eq
               simp only [memLE, BitVec.toNat_cast, toNat_append_eq, BitVec.toNat_ofNat]; omega)

/-- The byte order of `Mem.read*` is `memLE`'s: one proof for the four widths. -/
macro "memLE_tac" : tactic => `(tactic| (
  apply BitVec.eq_of_toNat_eq
  all_goals simp only [memLE, Mem.read64, Mem.read32, Mem.read16, Mem.read8, BitVec.toNat_cast, toNat_append_eq,
    BitVec.toNat_ofNat, BitVec.add_assoc]
  all_goals simp only [BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceAdd, Nat.zero_mod,
    Nat.zero_mul, Nat.zero_add]
  all_goals omega))

theorem memLE_1 (m : Mem) (a : Word) : memLE m a 1 = m.read8 a := by memLE_tac
theorem memLE_2 (m : Mem) (a : Word) : memLE m a 2 = m.read16 a := by memLE_tac
theorem memLE_4 (m : Mem) (a : Word) : memLE m a 4 = m.read32 a := by memLE_tac
theorem memLE_8 (m : Mem) (a : Word) : memLE m a 8 = m.read64 a := by memLE_tac

/-- Sail's state after writing the `n` bytes of `v` from address `k`, the byte at `k` least
significant (as Sail's `writeBytes` writes them). -/
def memWrite (σ : SState) (k n : Nat) (v : BitVec (8 * n)) : SState :=
  let l := List.ofFn fun i : Fin n => (k + i.val, v.extractLsb' (8 * i.val) 8)
  { σ with mem := l.foldl (fun m p => m.insert p.1 p.2) σ.mem }

theorem forM_writeByte (l : List (Nat × BitVec 8)) (σ : SState) :
    (List.forM l (fun p => (PreSail.writeByte p.1 p.2 : SailM PUnit))) σ =
      .ok () { σ with mem := l.foldl (fun m p => m.insert p.1 p.2) σ.mem } := by
  induction l generalizing σ with
  | nil => rfl
  | cons p l ih =>
    simp only [List.forM, bind, EStateM.bind, PreSail.writeByte, modify, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, List.foldl_cons]
    exact ih _

/-- **The write.** Sail's `writeBytes` writes the `n` bytes of `v` and returns `true`. -/
theorem writeBytes_eq {n : Nat} (σ : SState) (k : Nat) (v : BitVec (8 * n)) :
    (PreSail.writeBytes k v : SailM Bool) σ = .ok true (memWrite σ k n v) := by
  simp only [PreSail.writeBytes, bind, EStateM.bind, pure, EStateM.pure]
  rw [forM_writeByte]
  rfl

theorem agree_insert {M : Std.ExtHashMap Nat (BitVec 8)} {m : Mem} (h : ∀ y : Word, M[y.toNat]? = some (m y))
    {j : Nat} {a : Word} {b b' : BitVec 8} (hj : j = a.toNat) (hb : b = b') :
    ∀ y : Word, (M.insert j b)[y.toNat]? = some (m.write8 a b' y) := by
  intro y
  subst hj hb
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases hy : y = a
  · subst hy; simp [Mem.write8]
  · have : (a.toNat == y.toNat) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun e => hy (BitVec.eq_of_toNat_eq e).symm
    simp [this, Mem.write8, hy, h y]

/-- **A store keeps the memory relation**: after Sail writes the low `w.bytes` bytes of `x` at
`a` (in range), its byte map holds the specification's memory after `w.store`. -/
theorem memWrite_agrees {σ : SState} {s : State} (hm : MemAgrees σ s) (w : SWidth) (a x : Word)
    (hn : NoWrap a w.bytes) :
    MemAgrees (memWrite σ a.toNat w.bytes (x.setWidth (8 * w.bytes))) { s with mem := w.store s.mem a x } := by
  simp only [NoWrap] at hn
  have hk : ∀ c : Nat, c < w.bytes → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
    intro c hc
    have : c < 2 ^ 64 := by omega
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt this]; omega
  cases w <;> simp only [SWidth.bytes] at hn hk <;>
    simp only [MemAgrees, memWrite, SWidth.bytes, SWidth.store, Mem.write64, Mem.write32, Mem.write16,
      List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] <;>
    repeat (first
      | exact hm
      | apply agree_insert
      | (simp [BitVec.toNat_add] <;> omega)
      | (simp only [Fin.val_succ, Fin.val_zero, Nat.reduceAdd, Nat.reduceMul]
         apply BitVec.eq_of_getLsbD_eq; intro i hi
         simp +arith (disch := omega)))


/-- What a region of lifted code fixes once for its memory accesses: the hart runs in machine
mode with `mstatus.MPRV = 0`, so Sail translates no data address (`translationMode` is `Bare`),
and Sail's byte map holds the specification's memory. Discharged by the region's configuration
(the mode and `mstatus` are constants of a region) and by the memory relation of the lifter's
memory port (`MemAgrees` is the relation between Sail's byte map and the memory the port argues
about). -/
structure MemRegion (σ : SState) (s : State) (m : BitVec 64) : Prop where
  priv : σ.regs.get? Register.cur_privilege = some Privilege.Machine
  mstatus : σ.regs.get? Register.mstatus = some m
  mprv : _get_Mstatus_MPRV m = 0#1
  mem : MemAgrees σ s

/-- Sail's state after a store of width `w` of the word `x` at `a`. -/
abbrev storeState (σ : SState) (w : SWidth) (a x : Word) : SState :=
  memWrite σ a.toNat w.bytes (x.setWidth (8 * w.bytes))

/-- Sail retires into a state holding `t`'s registers with `nextPC = t.pc`, and its byte map
holds `t`'s memory. -/
def RetiresMem (run : SailM ExecutionResult) (σ : SState) (t : State) : Prop :=
  ∃ σ', run σ = .ok RETIRE_SUCCESS σ' ∧ Agrees σ' t ∧
    σ'.regs.get? Register.nextPC = some t.pc ∧ MemAgrees σ' t

/-- A meaning that stores `v` at `a` with width `w` and falls through, against a Sail run that
writes those bytes and retires. -/
theorem retiresMem_store {run : SailM ExecutionResult} {σ : SState} {s : State} {m : Sem}
    {w : SWidth} {a v : Term} (hw : m.write = none) (hst : m.store = some (w, a, v))
    (hn : m.next = .fall) (h : Agrees σ s) (hpc : PcAgrees σ s) (hm : MemAgrees σ s)
    (hW : NoWrap (a.eval s) w.bytes)
    (hrun : run σ = .ok RETIRE_SUCCESS (storeState σ w (a.eval s) (v.eval s))) :
    RetiresMem run σ (m.run s) := by
  have e : m.run s = { s with mem := w.store s.mem (a.eval s) (v.eval s) }.nextPc := by
    unfold Sem.run Sem.apply; rw [hn, hst, hw]
  rw [e]
  exact ⟨_, hrun, h, hpc.2, memWrite_agrees hm w _ _ hW⟩

namespace Derive

open Lean Meta Elab Command Tactic

register_option derive_sem.trace : Bool := {
  defValue := false
  descr := "derive_sem: log the normal form and the words with no reducible match" }

/-- The semantic functions of the table's operator codes (unfolded on both sides). -/
def opDefs : Array Name :=
  #[``RvLift.Isa.Op1.eval, ``RvLift.Isa.Op2.eval, ``RvLift.Isa.ROp.eval, ``RvLift.Isa.IOp.eval,
    ``RvLift.Isa.SOp.eval, ``RvLift.Isa.SOp.evalW, ``RvLift.Isa.RWOp.eval, ``RvLift.Isa.addiwEval,
    ``RvLift.Isa.MOp.eval, ``RvLift.Isa.MWOp.eval, ``RvLift.Isa.BOp.cond, ``RvLift.Isa.LOp.load]

/-- Laws between Sail's bit-vector primitives and the operators (a fixed library). -/
def opLaws : Array Name :=
  #[``RvLift.SailBridge.sail_bool_to_bit, ``RvLift.SailBridge.sail_lt_s, ``RvLift.SailBridge.sail_ge_s,
    ``RvLift.SailBridge.sail_lt_u, ``RvLift.SailBridge.sail_ge_u, ``RvLift.SailBridge.update_zero,
    ``LeanRV64D.Functions.sign_extend, ``Sail.BitVec.signExtend, ``LeanRV64D.Functions.log2_xlen,
    ``RvLift.SailBridge.sail_shl, ``RvLift.SailBridge.sail_shr, ``RvLift.SailBridge.sail_sar,
    ``RvLift.SailBridge.sail_extractLsb_toNat, ``RvLift.SailBridge.toNat_mod_of_le,
    ``RvLift.SailBridge.sail_extractLsb_zero, ``RvLift.SailBridge.setWidth_signExtend_of_le,
    ``BitVec.setWidth_add, ``BitVec.sshiftRight',
    ``LeanRV64D.Functions.not, ``zero_extend, ``Sail.BitVec.zeroExtend,
    ``Sail.BitVec.addInt, ``LeanRV64D.Functions.extend_value, ``RvLift.SailBridge.sail_updateSubrange_full]

/-- Sail's monad stack (state monad `SailM`, the exception monad `SailME` over it, lifts, the
fuelled loop) and the register-write lemma (fixed): each is unfolded, and reduces once applied
to a state. -/
def sailDefs : Array Name :=
  #[``bind, ``EStateM.bind, ``pure, ``EStateM.pure, ``RvLift.SailBridge.wX_bits_eq, ``RvLift.SailBridge.ite_run,
    ``LeanRV64D.Functions.RETIRE_SUCCESS,
    ``LeanRV64D.Functions.get_arch_pc, ``LeanRV64D.Functions.get_next_pc,
    ``Sail.SailME.run, ``PreSail.PreSailME.run, ``ExceptT.run, ``ExceptT.mk, ``ExceptT.bind,
    ``ExceptT.bindCont, ``ExceptT.pure, ``ExceptT.lift, ``ExceptT.map, ``liftM, ``monadLift,
    ``MonadLift.monadLift, ``Functor.map, ``EStateM.map, ``EStateM.get, ``Sail.assert,
    ``PreSail.assert, ``untilFuelM, ``untilFuelM.go]

/-- The memory-access laws (fixed): Sail's `readBytes` against the specification's memory, the
byte order of each width, and Sail's `writeBytes` as `memWrite`. -/
def memLaws : Array Name :=
  #[``RvLift.SailBridge.memLE_1, ``RvLift.SailBridge.memLE_2, ``RvLift.SailBridge.memLE_4,
    ``RvLift.SailBridge.memLE_8, ``RvLift.SailBridge.writeBytes_eq]

/-- The functions of Sail's data-access path that are unfolded, and the platform constants they
read. Data: re-running on another export of the model is editing this list. -/
def memPath : Array Name :=
  #[``LeanRV64D.Functions.vmem_read, ``LeanRV64D.Functions.ext_data_get_addr,
    ``LeanRV64D.Functions.vmem_read_addr, ``LeanRV64D.Functions.split_misaligned,
    ``LeanRV64D.Functions.misaligned_order, ``LeanRV64D.Functions.bits_of_virtaddr,
    ``LeanRV64D.Functions.translateAddr, ``LeanRV64D.Functions.effectivePrivilege,
    ``LeanRV64D.Functions.translationMode, ``LeanRV64D.Functions.is_shadow_stack_access,
    ``LeanRV64D.Functions.mem_read, ``LeanRV64D.Functions.mem_read_priv,
    ``LeanRV64D.Functions.mem_read_priv_meta, ``LeanRV64D.Functions.checked_mem_read,
    ``LeanRV64D.Functions.read_kind_of_flags, ``LeanRV64D.Functions.read_ram,
    ``PreSail.ConcurrencyInterfaceV1.sail_mem_read, ``LeanRV64D.Functions.MemoryOpResult_drop_meta,
    ``LeanRV64D.Functions.xlen_bytes, ``LeanRV64D.Functions.xlen,
    ``LeanRV64D.Functions.plat_misaligned_access, ``LeanRV64D.Functions.allowed_misaligned,
    ``LeanRV64D.Functions.sys_misaligned_allowed_within_exp,
    ``LeanRV64D.Functions.sys_misaligned_byte_by_byte,
    ``LeanRV64D.Functions.sys_misaligned_order_decreasing,
    ``LeanRV64D.Functions.vmem_write, ``LeanRV64D.Functions.vmem_write_addr,
    ``LeanRV64D.Functions.is_store_conditional, ``LeanRV64D.Functions.mem_write_ea,
    ``LeanRV64D.Functions.write_kind_of_flags, ``LeanRV64D.Functions.write_ram_ea,
    ``LeanRV64D.Functions.mem_write_value, ``LeanRV64D.Functions.mem_write_value_meta,
    ``LeanRV64D.Functions.mem_write_value_priv_meta, ``LeanRV64D.Functions.checked_mem_write,
    ``LeanRV64D.Functions.write_ram, ``PreSail.ConcurrencyInterfaceV1.sail_mem_write]

/-- What an access checks and the outcome a region of lifted code admits: an access of `w` bytes
at a virtual address is aligned (`is_aligned_vaddr`), its physical range passes PMP and PMA
(`phys_access_check` returns no exception) and is not MMIO (`within_mmio_readable` is false),
and the bytes it reads lie below `2 ^ 64` (`readBytes`). Each closed occurrence of one in a normal
form becomes a hypothesis of the entry. Data, like `memPath`. -/
inductive Admit where
  /-- a predicate: `= true` -/
  | isTrue
  /-- a state action: returns `none` / `false` and leaves the state as it was -/
  | okNone | okFalse
  /-- `readBytes n (a.toNat) σ`: `NoWrap a n` -/
  | noWrap
  /-- Sail's state after a write, `memWrite σ (a.toNat) n v`: `NoWrap a n` -/
  | noWrapState

def accessLeaves : Array (Name × Admit) :=
  #[(``LeanRV64D.Functions.is_aligned_vaddr, .isTrue),
    (``LeanRV64D.Functions.phys_access_check, .okNone),
    (``LeanRV64D.Functions.within_mmio_readable, .okFalse),
    (``LeanRV64D.Functions.within_mmio_writable, .okFalse),
    (``PreSail.readBytes, .noWrap),
    (``RvLift.SailBridge.memWrite, .noWrapState)]

/-- The fixed recipe, `conv => simp [...]`, on `e`; `extra` are further simp arguments as
source text (they may name the local hypotheses). Contextual only when a hypothesis is guarded
(a jump under a condition). Returns the normal form and `e = nf`. -/
def normalize (e : Expr) (extra : Array String) (contextual : Bool := false) : TermElabM (Expr × Expr) := do
  let args := (opDefs ++ opLaws ++ sailDefs ++ memLaws ++ memPath).map toString ++ extra
  let src := "simp +decide" ++ (if contextual then " +contextual" else "") ++ " [-BitVec.toNat_add, " ++
    ", ".intercalate args.toList ++ "]"
  let stx ← match Parser.runParserCategory (← getEnv) `conv src with
    | .ok s => pure s
    | .error err => throwError "derive_sem: recipe does not parse: {err}"
  let res ← IO.mkRef (none : Option (Expr × Expr))
  let g ← mkFreshExprMVar (mkConst ``True)
  let _ ← Tactic.run g.mvarId! do
    let r ← Conv.convert e (evalTactic stx)
    res.set (some r)
  g.mvarId!.assign (mkConst ``True.intro)
  match ← res.get with
  | some r => return r
  | none => throwError "derive_sem: normalisation produced nothing"

/-- A candidate operator code: `code holes` is the code, `pat holes operands` the normal form
of its evaluation. -/
structure Cand where
  nHoles : Nat
  arity : Nat
  code : Expr
  pat : Expr
  /-- a load code: `pat` takes the memory before its operand (matched against `s.mem`) -/
  load : Bool := false

/-- The constructors of an enumeration type (every constructor without fields). -/
def isEnum (T : Expr) : MetaM (Option (List Name)) := do
  let T ← whnfR T
  let .const n _ := T.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? n | return none
  if !T.getAppArgs.isEmpty then return none
  for c in iv.ctors do
    let some (.ctorInfo ci) := (← getEnv).find? c | return none
    if ci.numFields != 0 then return none
  return some iv.ctors

/-- Every code of `Op1` (`arity 1`) or `Op2` (`arity 2`), read off the datatype: each
constructor, its enumeration arguments expanded, every other argument a hole. -/
def cands (opT : Name) (evalN : Name) (arity : Nat) : TermElabM (Array Cand) := do
  let some (.inductInfo iv) := (← getEnv).find? opT | throwError "not an inductive {opT}"
  let mut out := #[]
  for c in iv.ctors do
    let cty ← inferType (mkConst c)
    let combos ← forallTelescopeReducing cty fun xs _ => do
      let mut choices : List (List (Option Expr)) := [[]]
      for x in xs do
        match ← isEnum (← inferType x) with
        | some vs => choices := choices.flatMap fun pre => vs.map fun v => pre ++ [some (mkConst v)]
        | none => choices := choices.map fun pre => pre ++ [none]
      choices.mapM fun ch => do
        let holes := (xs.zip ch.toArray).filterMap fun (x, o) => if o.isNone then some x else none
        let args := (xs.zip ch.toArray).map fun (x, o) => o.getD x
        let code := mkAppN (mkConst c) args
        withLocalDeclD `a (mkConst ``RvLift.Isa.Word) fun a =>
        withLocalDeclD `b (mkConst ``RvLift.Isa.Word) fun b => do
          let ops := if arity == 1 then #[a] else #[a, b]
          let (nf, _) ← normalize (mkAppN (mkConst evalN) (#[code] ++ ops)) #[]
          return { nHoles := holes.size, arity, code := ← mkLambdaFVars holes code,
                   pat := ← mkLambdaFVars (holes ++ ops) nf : Cand }
    out := out ++ combos.toArray
  return out

/-- The kernel's time for `decl`, checked synchronously against the current environment. -/
def kernelMs (decl : Declaration) : CoreM Nat := do
  let kenv := (← getEnv).toKernelEnv
  let t ← IO.monoMsNow
  match Kernel.Environment.addDecl kenv (← getOptions) decl with
  | .ok _ => pure ()
  | .error e => throwKernelException e
  return (← IO.monoMsNow) - t

/-- Every code of `LOp`, as a candidate whose pattern is the normal form of `LOp.load code m a`. -/
def loadCands : TermElabM (Array Cand) := do
  let some (.inductInfo iv) := (← getEnv).find? ``RvLift.Isa.LOp | throwError "LOp"
  iv.ctors.toArray.mapM fun c =>
    withLocalDeclD `m (mkConst ``RvLift.Isa.Mem) fun m =>
    withLocalDeclD `a (mkConst ``RvLift.Isa.Word) fun a => do
      let (nf, _) ← normalize (mkApp3 (mkConst ``RvLift.Isa.LOp.load) (mkConst c) m a) #[]
      return { nHoles := 0, arity := 1, code := mkConst c, pat := ← mkLambdaFVars #[m, a] nf,
               load := true : Cand }

/-- The codes, computed once per process (they depend only on the table's datatypes and the recipe). -/
initialize candCache : IO.Ref (Option (Array Cand)) ← IO.mkRef none

def allCands : TermElabM (Array Cand) := do
  if let some cs := ← candCache.get then return cs
  let cs := (← cands ``RvLift.Isa.Op1 ``RvLift.Isa.Op1.eval 1) ++
    (← cands ``RvLift.Isa.Op2 ``RvLift.Isa.Op2.eval 2) ++ (← loadCands)
  candCache.set (some cs)
  return cs

def freeOf (st : Array Expr) (e : Expr) : Bool := !st.any fun x => e.containsFVar x.fvarId!

/-- How many matches needed default transparency (reported per entry). -/
initialize slowMatches : IO.Ref Nat ← IO.mkRef 0

/-- Reify a word into a `RvLift.Isa.Term`: registers `s.reg r`, the pc, an operator code whose
normal form matches (holes state-free), or a state-free constant. -/
partial def reify (st : Array Expr) (s : Expr) (cs : Array Cand) (v : Expr) : TermElabM Expr := do
  let v ← instantiateMVars v
  if v.isAppOfArity ``RvLift.Isa.State.reg 2 && v.appFn!.appArg! == s then
    return mkApp (mkConst ``RvLift.Isa.Term.reg) v.appArg!
  if v.isAppOfArity ``RvLift.Isa.State.pc 1 && v.appArg! == s then
    return mkConst ``RvLift.Isa.Term.pc
  for tr in [TransparencyMode.reducible] do
    if tr == .default && (← getOptions).getBool `derive_sem.trace false then
      logInfo m!"no reducible match for{indentExpr v}"
    for c in cs do
      let r? ← withNewMCtxDepth do
        let hs ← (List.range c.nHoles).toArray.mapM fun _ => mkFreshExprMVar none
        let os ← (List.range c.arity).toArray.mapM fun _ => mkFreshExprMVar (mkConst ``RvLift.Isa.Word)
        let pat := if c.load then c.pat.beta #[mkApp (mkConst ``RvLift.Isa.State.mem) s, os[0]!]
          else c.pat.beta (hs ++ os)
        if ← withTransparency tr (isDefEq pat v) then
          let hs ← hs.mapM instantiateMVars
          let os ← os.mapM instantiateMVars
          if hs.all (fun h => !h.hasMVar && freeOf st h) && os.all (fun o => !o.hasMVar) then
            return some (c.code.beta hs, os)
        return none
      if let some (code, os) := r? then
        if tr == .default then slowMatches.modify (· + 1)
        let ts ← os.mapM (reify st s cs)
        if c.load then return mkApp2 (mkConst ``RvLift.Isa.Term.load) code ts[0]!
        return if c.arity == 1 then mkApp2 (mkConst ``RvLift.Isa.Term.un) code ts[0]!
          else mkApp3 (mkConst ``RvLift.Isa.Term.bin) code ts[0]! ts[1]!
  if freeOf st v then
    return mkApp (mkConst ``RvLift.Isa.Term.imm) v
  throwError "derive_sem: no term for{indentExpr v}"

/-- Reify the Sail state after the run: an integer-register write `setX σ rd v`. -/
def reifyState (st : Array Expr) (σ s : Expr) (cs : Array Cand) (σ' : Expr) :
    TermElabM (Expr × Expr × Expr) := do
  if σ'.isAppOfArity ``RvLift.SailBridge.setX 3 && σ'.appFn!.appFn!.appArg! == σ then
    let rd := σ'.appFn!.appArg!
    let t ← reify st s cs σ'.appArg!
    let tT := mkConst ``RvLift.Isa.Term
    let storeTy ← mkAppM ``Prod #[mkConst ``RvLift.Isa.SWidth, ← mkAppM ``Prod #[tT, tT]]
    let sem ← mkAppM ``RvLift.Isa.Sem.mk #[← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[rd, t]],
      ← mkAppOptM ``Option.none #[some storeTy], mkConst ``RvLift.Isa.Next.fall]
    return (sem, rd, t)
  throwError "derive_sem: unrecognised state{indentExpr σ'}"

end Derive

open Lean Parser.Term in
syntax (name := deriveSemCmd) "derive_sem " ident ppSpace bracketedBinder*
  " : " term " table " term : command

namespace Derive
open Lean Meta Elab

/-- A branch condition: `pat a b` is the normal form of `op.cond a b = true`, `prf a b` its
equation. -/
structure CondCand where
  op : Expr
  pat : Expr
  prf : Expr

initialize condCache : IO.Ref (Option (Array CondCand)) ← IO.mkRef none

/-- Every branch condition, read off `BOp`. -/
def allConds : TermElabM (Array CondCand) := do
  if let some cs := ← condCache.get then return cs
  let some (.inductInfo iv) := (← getEnv).find? ``RvLift.Isa.BOp | throwError "BOp"
  let cs ← iv.ctors.toArray.mapM fun c => do
    withLocalDeclD `a (mkConst ``RvLift.Isa.Word) fun a =>
    withLocalDeclD `b (mkConst ``RvLift.Isa.Word) fun b => do
      let e ← mkEq (mkApp3 (mkConst ``RvLift.Isa.BOp.cond) (mkConst c) a b) (mkConst ``Bool.true)
      let (nf, p) ← normalize e #[]
      return { op := mkConst c, pat := ← mkLambdaFVars #[a, b] nf,
               prf := ← mkLambdaFVars #[a, b] p : CondCand }
  condCache.set (some cs)
  return cs

/-- The jumps in a normal form: each `jump_to t _` with a closed target, with the conditions of
the `if`s above it. -/
partial def collectJumps (e : Expr) (guards : List Expr) : Array (List Expr × Expr) :=
  if e.isAppOf ``LeanRV64D.Functions.jump_to && e.getAppNumArgs ≥ 1 && !e.getAppArgs[0]!.hasLooseBVars then
    #[(guards, e.getAppArgs[0]!)]
  else if e.isAppOfArity ``ite 5 && !e.getAppArgs[1]!.hasLooseBVars then
    let a := e.getAppArgs
    collectJumps a[3]! (guards ++ [a[1]!]) ++ collectJumps a[4]! (guards ++ [mkNot a[1]!])
  else match e with
    | .app f x => collectJumps f guards ++ collectJumps x guards
    | .lam _ t b _ => collectJumps t guards ++ collectJumps b guards
    | .mdata _ b => collectJumps b guards
    | _ => #[]

/-- The closed occurrences of an access check (`accessLeaves`) in a normal form, each with its
admitted outcome and the conditions of the `if`s above it. -/
partial def collectLeaves (e : Expr) (guards : List Expr) : Array (List Expr × Expr × Admit) :=
  let here : Array (List Expr × Expr × Admit) :=
    match e.getAppFn.constName? with
    | some n => match accessLeaves.find? (·.1 == n) with
      | some (_, k) => if e.hasLooseBVars then #[] else #[(guards, e, k)]
      | none => #[]
    | none => #[]
  if !here.isEmpty then here
  else if e.isAppOfArity ``ite 5 && !e.getAppArgs[1]!.hasLooseBVars then
    let a := e.getAppArgs
    collectLeaves a[1]! guards ++ collectLeaves a[3]! (guards ++ [a[1]!]) ++
      collectLeaves a[4]! (guards ++ [mkNot a[1]!])
  else match e with
    | .app f x => collectLeaves f guards ++ collectLeaves x guards
    | .lam _ t b _ => collectLeaves t guards ++ collectLeaves b guards
    | .mdata _ b => collectLeaves b guards
    | _ => #[]

/-- The hypothesis admitting an access check's outcome (`Admit`), under its guards. A state action
that is not yet applied to a state is taken at `σ`: every admitted outcome leaves the state as it
was, so an access whose earlier checks pass runs it at `σ`; a hypothesis no proof uses is dropped
from the entry. -/
def leafHyp (σ : Expr) (guards : List Expr) (e : Expr) (k : Admit) : MetaM (Option Expr) := do
  let mut e := e
  if k matches .okNone | .okFalse | .noWrap then
    unless (← whnfR (← inferType e)).isAppOf ``EStateM.Result do
      e := mkApp e σ
      unless (← whnfR (← inferType e)).isAppOf ``EStateM.Result do return none
  let body ← match k with
    | .isTrue => mkEq e (mkConst ``Bool.true)
    | .okNone | .okFalse => do
      let args := e.getAppArgs
      let σ' := args.back!
      let ty ← whnfR (← inferType e)
      let tArgs := ty.getAppArgs
      let α := tArgs[2]!
      let v ← match k with
        | .okNone => mkAppOptM ``Option.none #[some (← whnfR α).appArg!]
        | _ => pure (mkConst ``Bool.false)
      mkEq e (← mkAppOptM ``EStateM.Result.ok #[some tArgs[0]!, some tArgs[1]!, some α, some v, some σ'])
    | .noWrap | .noWrapState => do
      let args := e.getAppArgs
      let (n, ka) := if k matches .noWrap then (args[args.size - 3]!, args[args.size - 2]!)
        else (args[2]!, args[1]!)
      unless ka.isAppOfArity ``BitVec.toNat 2 do throwError "derive_sem: an access at{indentExpr ka}"
      pure (mkApp2 (mkConst ``RvLift.SailBridge.NoWrap) ka.appArg! n)
  return some (guards.foldr (fun g b => mkForall `_ .default g b) body)

/-- `nextPcState σ ?t`, matched up to reducible unfolding. -/
def matchJump (σ σJ : Expr) : MetaM (Option Expr) := withNewMCtxDepth do
  let t ← mkFreshExprMVar (← mkAppM ``BitVec #[mkNatLit 64])
  if ← withReducible (isDefEq (mkApp2 (mkConst ``RvLift.SailBridge.nextPcState) σ t) σJ) then
    let t ← instantiateMVars t
    if !t.hasMVar then return some t
  return none

def okState? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``EStateM.Result.ok 5 && (e.getAppArgs[3]!.isConstOf ``LeanRV64D.Functions.RETIRE_SUCCESS ||
      e.getAppArgs[3]!.isAppOf ``ExecutionResult.Retire_Success)
  then some e.getAppArgs[4]! else none

/-- The reified meaning with what its proof needs. -/
inductive Shape where
  | write (rd t : Expr)
  | jump (rd l tt t : Expr)
  /-- `cc` the condition, `a b` its terms, `P` Sail's proposition. -/
  | branch (cc : CondCand) (aT bT tt P : Expr) (neg : Bool)
  /-- a store of width `w` of `vT` at `aT`; `aW n` the address and byte count of Sail's write -/
  | store (w aT vT aW n : Expr)

def reifyRun (st : Array Expr) (σ s : Expr) (cs : Array Cand) (bcs : Array CondCand) (nf : Expr) :
    TermElabM Shape := do
  if let some σ' := okState? nf then
    if σ'.isAppOfArity ``RvLift.SailBridge.memWrite 4 && σ'.getAppArgs[0]! == σ then
      let args := σ'.getAppArgs
      let k := args[1]!
      let n := args[2]!
      let d := args[3]!
      unless k.isAppOfArity ``BitVec.toNat 2 do throwError "derive_sem: a write at{indentExpr k}"
      let some (.inductInfo iv) := (← getEnv).find? ``RvLift.Isa.SWidth | throwError "SWidth"
      let some w ← iv.ctors.findM? (fun c => isDefEq (mkApp (mkConst ``RvLift.Isa.SWidth.bytes) (mkConst c)) n)
        | throwError "derive_sem: no store width of {n} bytes"
      -- the stored data is the low bytes of a word
      let x := if d.isAppOfArity ``BitVec.setWidth 3 then d.appArg! else d
      unless ← isDefEq (← inferType x) (mkConst ``RvLift.Isa.Word) do
        throwError "derive_sem: stored data is not a word{indentExpr d}"
      return .store (mkConst w) (← reify st s cs k.appArg!) (← reify st s cs x) k.appArg! n
    if σ'.isAppOfArity ``RvLift.SailBridge.setX 3 then
      let rd := σ'.appFn!.appArg!
      let v := σ'.appArg!
      let base := σ'.appFn!.appFn!.appArg!
      if base == σ then return .write rd (← reify st s cs v)
      if let some t := ← matchJump σ base then
        return .jump rd (← reify st s cs v) (← reify st s cs t) t
    throwError "derive_sem: unrecognised state{indentExpr σ'}"
  if nf.isAppOfArity ``ite 5 then
    let a := nf.getAppArgs
    let P := a[1]!
    if let (some σ1, some σ2) := (okState? a[3]!, okState? a[4]!) then
      -- taken on `P` (jump first) or on `¬P` (stay first)
      let cases : List (Expr × Expr × Bool) := [(σ1, σ2, false), (σ2, σ1, true)]
      for (σJ, σE, neg) in cases do
        if σE == σ then
          if let some t := ← matchJump σ σJ then
            let Pc := if neg then mkNot P else P
            for cc in bcs do
              let r? ← withNewMCtxDepth do
                let x ← mkFreshExprMVar (mkConst ``RvLift.Isa.Word)
                let y ← mkFreshExprMVar (mkConst ``RvLift.Isa.Word)
                if ← withReducible (isDefEq (cc.pat.beta #[x, y]) Pc) then
                  return some (← instantiateMVars x, ← instantiateMVars y)
                return none
              if let some (x, y) := r? then
                return .branch cc (← reify st s cs x) (← reify st s cs y) (← reify st s cs t) P neg
            throwError "derive_sem: no branch condition for{indentExpr Pc}"
  throwError "derive_sem: not a retiring run{indentExpr nf}"

def tT : Expr := mkConst ``RvLift.Isa.Term
def evalT (s t : Expr) : Expr := mkApp2 (mkConst ``RvLift.Isa.Term.eval) s t

def mkSem (w : Option (Expr × Expr)) (next : Expr) (st : Option (Expr × Expr × Expr) := none) :
    MetaM Expr := do
  let wT ← mkAppM ``Prod #[mkConst ``RvLift.Isa.Reg, tT]
  let storeTy ← mkAppM ``Prod #[mkConst ``RvLift.Isa.SWidth, ← mkAppM ``Prod #[tT, tT]]
  let wE ← match w with
    | some (rd, t) => mkAppM ``Option.some #[← mkAppM ``Prod.mk #[rd, t]]
    | none => mkAppOptM ``Option.none #[some wT]
  let sE ← match st with
    | some (wd, a, v) => mkAppM ``Option.some #[← mkAppM ``Prod.mk #[wd, ← mkAppM ``Prod.mk #[a, v]]]
    | none => mkAppOptM ``Option.none #[some storeTy]
  mkAppM ``RvLift.Isa.Sem.mk #[wE, sE, next]

/-- Bring the hypotheses `hA_i : guards → aligned4 t = true` into scope. -/
def withAligned {α} (js : List (List Expr × Expr)) (k : Array Expr → TermElabM α) : TermElabM α :=
  go js 0 #[]
where
  go : List (List Expr × Expr) → Nat → Array Expr → TermElabM α
    | [], _, acc => k acc
    | (gs, t) :: rest, i, acc => do
      let al ← mkEq (mkApp (mkConst ``RvLift.Isa.aligned4) t) (mkConst ``Bool.true)
      let ty := gs.foldr (fun g b => mkForall `_ .default g b) al
      withLocalDeclD (Name.mkSimple s!"hA{i}") ty fun h => go rest (i + 1) (acc.push h)

/-- Normalise `lhs` to a fixpoint of access checks: each pass brings the closed checks of the
previous normal form into scope as hypotheses `hM_i` (their admitted outcome, `leafHyp`) and
normalises that normal form again, until a pass finds no new one. A pass is contextual when one of its hypotheses
is guarded. -/
partial def withLeaves {α} (σ lhs : Expr) (base : Array String)
    (k : Array Expr → Expr × Expr → TermElabM α) : TermElabM α :=
  go #[] lhs none 0
where
  go (hMs : Array Expr) (cur : Expr) (prf : Option Expr) (iter : Nat) : TermElabM α := do
    let guarded ← hMs.anyM fun h => return (← inferType h).isForall
    let names := (List.range hMs.size).toArray.map (s!"hM{·}")
    let (nf, q) ← normalize cur (base ++ names) guarded
    let p ← match prf with
      | some p => mkEqTrans p q
      | none => pure q
    let r := (nf, p)
    let mut new : Array Expr := #[]
    let ls := collectLeaves nf []
    -- an occurrence with no guard subsumes the guarded occurrences of the same check
    let ls := ls.filter fun (gs, e, _) => gs.isEmpty || !ls.any fun (gs', e', _) => gs'.isEmpty && e' == e
    for (gs, e, kd) in ls do
      let some ty ← leafHyp σ gs e kd | continue
      let ty ← instantiateMVars ty
      let old ← hMs.anyM fun h => return (← inferType h) == ty
      unless old || new.contains ty do new := new.push ty
    if (← getOptions).getBool `derive_sem.trace false then
      logInfo m!"pass {iter}: new hypotheses {new}"
    if new.isEmpty || iter ≥ 8 then k hMs r else add hMs new.toList nf p iter
  add (hMs : Array Expr) : List Expr → Expr → Expr → Nat → TermElabM α
    | [], nf, p, iter => go hMs nf (some p) (iter + 1)
    | ty :: rest, nf, p, iter =>
      withLocalDeclD (Name.mkSimple s!"hM{hMs.size}") ty fun h => add (hMs.push h) rest nf p iter

end Derive

open Lean Meta Elab Command Derive in
@[command_elab deriveSemCmd] def elabDeriveSem : CommandElab := fun stx => do
  match stx with
  | `(derive_sem $n $bs* : $run table $tbl) => liftTermElabM do
    let t0 ← IO.monoMsNow
    let cs ← allCands
    let bcs ← allConds
    let t1 ← IO.monoMsNow
    Term.elabBinders bs fun ops => do
    withLocalDeclD `σ (mkConst ``RvLift.SailBridge.SState) fun σ =>
    withLocalDeclD `s (mkConst ``RvLift.Isa.State) fun s =>
    withLocalDeclD `h (mkApp2 (mkConst ``RvLift.SailBridge.Agrees) σ s) fun h =>
    withLocalDeclD `hpc (mkApp2 (mkConst ``RvLift.SailBridge.PcAgrees) σ s) fun hpc =>
    withLocalDeclD `hz (mkApp (mkConst ``RvLift.SailBridge.ZcaOff) σ) fun hz =>
    withLocalDeclD `hl (mkApp (mkConst ``RvLift.SailBridge.LandingPadsOff) σ) fun hl =>
    withLocalDeclD `m (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun m =>
    withLocalDeclD `hR (mkApp3 (mkConst ``RvLift.SailBridge.MemRegion) σ s m) fun hR => do
      let runE ← Term.elabTerm run none
      Term.synthesizeSyntheticMVarsNoPostponing
      let runE ← instantiateMVars runE
      let lhs := mkApp runE σ
      let some execN := runE.getAppFn.constName? | throwError "derive_sem: run is not a constant application"
      let base := #[toString execN, "RvLift.SailBridge.rX_bits_eq σ s h",
        "RvLift.SailBridge.readReg_eq hpc.1", "RvLift.SailBridge.readReg_eq hpc.2",
        "RvLift.SailBridge.update_elp_state_eq σ hl", "RvLift.SailBridge.readReg_eq hR.priv",
        "RvLift.SailBridge.readReg_eq hR.mstatus", "hR.mprv", "RvLift.SailBridge.readBytes_eq hR.mem"]
      withLeaves σ lhs base fun hMs (nf1, p1) => do
      let base := base ++ (List.range hMs.size).toArray.map (s!"hM{·}")
      let js := (collectJumps nf1 []).toList
      withAligned js fun hAs => do
      let (nf, p) ← if js.isEmpty then pure (nf1, p1) else
        normalize lhs (base ++ #["RvLift.SailBridge.jump_to_eq σ", "hz"] ++
          (List.range hAs.size).toArray.map (s!"hA{·}")) (contextual := true)
      let t2 ← IO.monoMsNow
      if (← getOptions).getBool `derive_sem.trace false then logInfo m!"normal form{indentExpr nf}"
      slowMatches.set 0
      let shape ← reifyRun #[σ, s] σ s cs bcs nf
      let slow ← slowMatches.get
      let semE ← match shape with
        | .write rd t => mkSem (some (rd, t)) (mkConst ``RvLift.Isa.Next.fall)
        | .jump rd l tt _ => mkSem (some (rd, l)) (mkApp (mkConst ``RvLift.Isa.Next.jump) tt)
        | .branch cc aT bT tt _ _ =>
          mkSem none (mkApp4 (mkConst ``RvLift.Isa.Next.branch) cc.op aT bT tt)
        | .store w aT vT _ _ => mkSem none (mkConst ``RvLift.Isa.Next.fall) (some (w, aT, vT))
      let t3 ← IO.monoMsNow
      let semN := n.getId ++ `sem
      let semTy ← mkForallFVars ops (mkConst ``RvLift.Isa.Sem)
      let semV ← mkLambdaFVars ops semE
      let dv : DefinitionVal :=
        { name := semN, levelParams := [], type := semTy, value := semV,
          hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }
      addDecl (Declaration.defnDecl dv)
      let semApp := mkAppN (mkConst semN) ops
      let retN := if shape matches .store .. then ``RvLift.SailBridge.RetiresMem else ``RvLift.SailBridge.RetiresPc
      let tgt := mkApp3 (mkConst retN) runE σ
        (mkApp2 (mkConst ``RvLift.Isa.Sem.run) semApp s)
      let rflW ← mkEqRefl (mkApp (mkConst ``RvLift.Isa.Sem.write) semApp)
      let rflS ← mkEqRefl (mkApp (mkConst ``RvLift.Isa.Sem.store) semApp)
      let rflN ← mkEqRefl (mkApp (mkConst ``RvLift.Isa.Sem.next) semApp)
      let prf ← match shape with
        | .write rd t =>
          pure <| mkAppN (mkConst ``RvLift.SailBridge.retiresPc_write)
            #[runE, σ, s, semApp, rd, t, rflW, rflS, rflN, h, hpc, p]
        | .jump rd l tt _ =>
          pure <| mkAppN (mkConst ``RvLift.SailBridge.retiresPc_jump)
            #[runE, σ, s, semApp, rd, l, tt, rflW, rflS, rflN, hAs[0]!, h, p]
        | .branch cc aT bT tt P neg => do
          let inst := nf.getAppArgs[2]!
          let hP := cc.prf.beta #[evalT s aT, evalT s bT]
          let ha ← withLocalDeclD `hc (← mkEq (mkApp3 (mkConst ``RvLift.Isa.BOp.cond) cc.op
              (evalT s aT) (evalT s bT)) (mkConst ``Bool.true)) fun hc => do
            mkLambdaFVars #[hc] (mkApp hAs[0]! (← mkEqMP hP hc))
          pure <| mkAppN (mkConst (if neg then ``RvLift.SailBridge.retiresPc_branch_neg
              else ``RvLift.SailBridge.retiresPc_branch))
            #[runE, σ, s, semApp, cc.op, aT, bT, tt, P, inst, rflW, rflS, rflN, hP, ha, h, hpc, p]
        | .store w aT vT aW n => do
          -- the store's expected state, normalised by the same recipe, is Sail's
          let E := mkApp4 (mkConst ``RvLift.SailBridge.storeState) σ w (evalT s aT) (evalT s vT)
          let (nfE, qE) ← normalize E #["RvLift.SailBridge.storeState", "RvLift.Isa.Term.eval",
            "RvLift.Isa.SWidth.bytes"]
          unless ← isDefEq nfE nf.appArg! do
            throwError "derive_sem: the store's state{indentExpr nfE}\nis not Sail's{indentExpr nf.appArg!}"
          let hrun ← mkEqTrans p (← mkCongrArg nf.appFn! (← mkEqSymm qE))
          let some hW ← hMs.findM? (fun x => do
              isDefEq (← inferType x) (mkApp2 (mkConst ``RvLift.SailBridge.NoWrap) aW n))
            | throwError "derive_sem: no NoWrap hypothesis for the store"
          pure <| mkAppN (mkConst ``RvLift.SailBridge.retiresMem_store)
            #[runE, σ, s, semApp, w, aT, vT, rflW, rflS, rflN, h, hpc,
              mkAppN (mkConst ``RvLift.SailBridge.MemRegion.mem) #[σ, s, m, hR], hW, hrun]
      let prf ← instantiateMVars prf
      let region := if prf.containsFVar hR.fvarId! then #[m, hR] else #[]
      let hMs := hMs.filter fun x => prf.containsFVar x.fvarId!
      let hyps := ops ++ #[σ, s, h, hpc, hz, hl] ++ region ++ hMs ++ hAs
      let prfT ← inferType prf
      unless ← isDefEq prfT tgt do throwError "derive_sem: proof of{indentExpr prfT}"
      let thmT ← mkForallFVars hyps tgt
      let thmV ← mkLambdaFVars hyps prf
      let t4 ← IO.monoMsNow
      let thm := Declaration.thmDecl { name := n.getId ++ `retires, levelParams := [], type := thmT, value := thmV }
      let kms ← kernelMs thm
      addDecl thm
      let t5 ← IO.monoMsNow
      let tblE ← Term.elabTerm tbl (some (mkConst ``RvLift.Isa.Sem))
      Term.synthesizeSyntheticMVarsNoPostponing
      let tblE ← instantiateMVars tblE
      unless ← isDefEq semApp tblE do
        throwError "derive_sem: derived{indentExpr semE}\nis not the table's{indentExpr (← whnf tblE)}"
      let eqT ← mkForallFVars ops (← mkEq semApp tblE)
      let eqV ← mkLambdaFVars ops (← mkEqRefl semApp)
      addDecl (.thmDecl { name := n.getId ++ `table, levelParams := [], type := eqT, value := eqV })
      let t6 ← IO.monoMsNow
      logInfo m!"{n.getId}: sem = {semE}\nregion: {← region.mapM fun x => (inferType x : MetaM Expr)}\nper access: {← hMs.mapM fun x => (inferType x : MetaM Expr)}\njump targets: {← hAs.mapM fun x => (inferType x : MetaM Expr)}\ncodes {cs.size} in {t1 - t0} ms; normalise {t2 - t1} ms; reify {t3 - t2} ms; check {t4 - t3} ms; kernel retires {kms} ms (addDecl {t5 - t4} ms); table {t6 - t5} ms; default-transparency matches {slow}"
  | _ => throwUnsupportedSyntax

end RvLift.SailBridge
