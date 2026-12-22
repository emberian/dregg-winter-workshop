import SailBridge.Facts

/-!
# Trap entry and `mret`, derived from Sail

Sail's `trap_handler` from machine mode, for the causes a machine-mode program meets, and its `execute_MRET`, as `Transfer`s:
the cells written, the pc and the mode, each term read off the state the model ends in.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

/-! ## The trap vector -/

theorem vec_mode {v : BitVec 64} (h : bits 1 1 v = 0) :
    trapVectorMode_forwards (_get_Mtvec_Mode v) = if bits 1 0 v = 0 then .TV_Direct else .TV_Vector := by
  have hm : ∀ q : BitVec 2, q.getLsbD 1 = false →
      trapVectorMode_forwards q = if q = 0#2 then .TV_Direct else .TV_Vector := by
    intro q
    have : q = 0#2 ∨ q = 1#2 ∨ q = 2#2 ∨ q = 3#2 := by revert q; decide
    rcases this with rfl | rfl | rfl | rfl <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))
  have e : (_get_Mtvec_Mode v = 0#2) = (bits 1 0 v = 0) := propext (field_eq v 1 0 0#2 (by decide))
  rw [hm]
  · simp only [e]
  have := congrArg (·.getLsbD 0) h
  rw [bits_getLsbD _ _ _ _ (by decide)] at this
  simpa [_get_Mtvec_Mode, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb'] using this

theorem vec_base (v : BitVec 64) : (_get_Mtvec_Base v +++ 0b00#2 : BitVec 64) = setBits 1 0 v 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  have h : i < 64 := h
  rw [setBits_getLsbD _ _ _ _ _ h]
  refine (BitVec.getLsbD_append (x := _get_Mtvec_Base v) (y := 0#2)).trans ?_
  by_cases h1 : i < 2
  · rw [ite_eq_left (by omega)]; simp [h1]
  · rw [ite_eq_right (by omega)]
    show (BitVec.extractLsb' 2 62 v).getLsbD (i - 2) = _
    rw [BitVec.getLsbD_extractLsb', show 2 + (i - 2) = i by omega]
    simp [show i - 2 < 62 by omega]; omega

/-- Where a trap goes: the base, or in vectored mode for an interrupt the entry of its code. -/
theorem vector_eq {σ : SState} {v c : BitVec 64} (hv : σ.regs.get? Register.mtvec = some v) (h : bits 1 1 v = 0) :
    seq (prepare_trap_vector .Machine c) σ = .ok (if bits 63 63 c = 0 then setBits 1 0 v 0 else
      if bits 1 0 v = 0 then setBits 1 0 v 0 else setBits 1 0 v 0 + bits 62 0 c <<< 2) σ := by
  have e1 : ((_get_Mcause_IsInterrupt c == 1#1) = true) = ¬ (bits 63 63 c = 0) := by
    have : (_get_Mcause_IsInterrupt c = 0#1) = (bits 63 63 c = 0) := propext (field_eq c 63 63 0#1 (by decide))
    rw [← this]
    have : ∀ b : BitVec 1, ((b == 1#1) = true) = ¬ (b = 0#1) := by decide
    exact this _
  have e2 : (zero_extend (m := 64) (_get_Mcause_Cause c) : BitVec 64) = bits 62 0 c := extract_bits c 62 0
  refine eq_of_wp ?_
  unfold prepare_trap_vector tvec_addr
  by_cases h0 : bits 1 0 v = 0#64 <;> by_cases h2 : bits 63 63 c = 0#64 <;>
    simp only [BitVec.ofNat_eq_ofNat, vec_mode h, vec_base, e1, e2, h0, h2, ite_true, ite_false, not_true_eq_false, not_false_eq_true] <;>
    walk [vec_mode h, vec_base, e1, e2, h0, h2] <;>
    exact ⟨rfl, rfl⟩

/-! ## Trap entry -/

/-- What Sail's trap handler does from machine mode, as a transfer: it returns the vector and leaves the cells written, the mode set. -/
def TrapIs (c : MState → Word → TrapCause) (t : Transfer) : Prop :=
  ∀ (rs : List PMA_Region) (σ : SState) (m : MState) (x : Word), MRegion rs σ → MCorr σ m → m.priv = .M →
    seq (trap_handler .Machine (c m x) m.u.pc) σ =
      .ok (t.pc.eval m x) (setR (Writes.sail t.writes m x σ) .cur_privilege (sailPriv (Priv.ofWord (t.priv.eval m x))))

set_option hygiene false in
/-- The hypotheses `walk` reads from. -/
macro "hyps" h:ident hc:ident hp:ident : tactic => `(tactic| (
  have hC := MRegion.complete $h
  obtain ⟨xmisa, hmisa, isa_c, isa_h, isa_i, isa_m, isa_s, isa_u⟩ := MRegion.misa $h
  have htv := (MCorr.regs $h $hc).1
  have hpriv := (MCorr.priv $hc).trans (congrArg (fun p => some (sailPriv p)) $hp)
  have hpc := (MCorr.user $hc).pc
  have c1 := MCorr.cells $hc .mstatus
  have c2 := MCorr.cells $hc .mie
  have c3 := MCorr.cells $hc .mip
  have c4 := MCorr.cells $hc .mtvec
  have c5 := MCorr.cells $hc .mepc
  have c6 := MCorr.cells $hc .mcause
  have c7 := MCorr.cells $hc .mtval
  have c8 := MCorr.cells $hc .mtval2
  have c9 := MCorr.cells $hc .mtinst
  have c10 := MCorr.cells $hc .mscratch
  have c11 := MCorr.cells $hc .mcycle
  have c12 := MCorr.cells $hc .minstret
  have c13 := MCorr.cells $hc .mtime
  have c14 := MCorr.cells $hc .mtimecmp
  simp only [Holds, sailPriv] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 hpriv))

theorem tval_ecall (v : BitVec 64) : xtval_exception_value (.E_M_EnvCall ()) v = none := rfl
theorem tval_ebreak (v : BitVec 64) : xtval_exception_value (.E_Breakpoint .Brk_Software) v = some v := rfl
theorem tval_illegal (v : BitVec 64) : xtval_exception_value (.E_Illegal_Instr ()) v = some v := rfl

/-- The pure functions of the trap code, computed. -/
macro "trap_nf" : tactic => `(tactic| (
  dsimp only [trapCause_is_interrupt, trapCause_bits, privLevel_to_bits, privLevel_bits_backwards, privLevel_is_virtual, xtval_is_gva,
    exceptionType_bits_forwards, Bool.false_and]
  simp only [tval_ecall, tval_ebreak, tval_illegal, tval]
  field_nf))

theorem priv_term {p : Privilege} {w : Word} (h : p = sailPriv (Priv.ofWord w)) (t : PTerm) {m : MState} {x : Word} (ht : t.eval m x = w) :
    p = sailPriv (Priv.ofWord (t.eval m x)) := by rw [ht]; exact h

theorem irq_cause (code : BitVec 6) : setBits 62 0 (setBits 63 63 0 (Isa.bit true)) (BitVec.setWidth 64 (BitVec.zeroExtend 63 code)) =
    0x8000000000000000 ||| code.setWidth 64 := by revert code; decide
theorem irq_code (code : BitVec 6) : bits 62 0 (BitVec.setWidth 64 (BitVec.zeroExtend 63 code)) = code.setWidth 64 := by
  revert code; decide

/-- Walk the trap handler, and read the transfer off the state it ends in. -/
syntax "read_trap" "[" term,* "]" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| read_trap [$ts,*] [$ls,*]) => `(tactic| (
  split_transfer
  refine eq_of_wp ?_
  unfold trap_handler
  mwalk [$ts,*, @vector_eq] unfolding [machine_trap_set_mdt, trap_handler_inner, track_trap]
  trap_nf
  try simp only [$ls,*]
  refine ⟨Eq.symm ?_, ?_⟩
  · read_term
  · rw [← priv_term (w := 3) (by rfl) _ (by read_term)]
    refine congrArg (setR · _ _) (Eq.symm ?_)
    read_writes))

/-- An interrupt's entry. -/
derive_term irqEntry (code : BitVec 6) : Transfer := T => ∀ i, interruptType_bits_forwards i = code → TrapIs (fun _ _ => .Interrupt i) T by
  intro i hi rs σ m x h hc hp
  hyps h hc hp
  obtain ⟨b, hre⟩ := reads_reentrance h.complete
  have hge : seq (generate_trap_event (.Interrupt i)) σ = .ok () σ := rfl
  read_trap [hge, hre] [hi, irq_cause, irq_code]

/-! The exceptions: the contexts are the ones `execute` and `try_step` make. -/

def ecallCtx : ExceptionContext :=
  { trap := .E_M_EnvCall (), excinfo_is_gva := false, excinfo := zeros (n := 64), excinfo2 := none, excinst := none, excinst_offset := zeros (n := 5),
    ext := none }
def ebreakCtx (pc : BitVec 64) : ExceptionContext :=
  { trap := .E_Breakpoint .Brk_Software, excinfo_is_gva := false, excinfo := pc, excinfo2 := none, excinst := none,
    excinst_offset := zeros (n := 5), ext := none }

/-- An environment call's entry. -/
derive_term ecallEntry : Transfer := T => TrapIs (fun _ _ => .Exception ecallCtx) T by
  intro rs σ m x h hc hp
  hyps h hc hp
  obtain ⟨b, hre⟩ := reads_reentrance h.complete
  have hge : seq (generate_trap_event (.Exception ecallCtx)) σ = .ok () σ := rfl
  unfold ecallCtx at hge ⊢
  read_trap [hge, hre] []

/-- A breakpoint's entry: `mtval` is the pc. -/
derive_term ebreakEntry : Transfer := T => TrapIs (fun m _ => .Exception (ebreakCtx m.u.pc)) T by
  intro rs σ m x h hc hp
  hyps h hc hp
  obtain ⟨b, hre⟩ := reads_reentrance h.complete
  have hge : seq (generate_trap_event (.Exception (ebreakCtx m.u.pc))) σ = .ok () σ := rfl
  unfold ebreakCtx at hge ⊢
  read_trap [hge, hre] []

/-- An illegal instruction's entry: `mtval` is its word. -/
derive_term illegalEntry : Transfer := T => TrapIs (fun _ x => .Exception (make_instr_exception_context (.E_Illegal_Instr ()) x)) T by
  intro rs σ m x h hc hp
  hyps h hc hp
  obtain ⟨b, hre⟩ := reads_reentrance h.complete
  have hge : seq (generate_trap_event (.Exception (make_instr_exception_context (.E_Illegal_Instr ()) x))) σ = .ok () σ := rfl
  unfold make_instr_exception_context at hge ⊢
  read_trap [hge, hre] []

/-! ## `mret` -/

/-- The mode `mstatus.MPP` and `MPV` name, as a word: `MPV` counts below machine mode. -/
theorem mode_eq {σ : SState} {v : BitVec 64} (h : bits 12 11 v ≠ 2#64) :
    seq (privLevel_bits_forwards (_get_Mstatus_MPP v, if (_get_Mstatus_MPP v == 0b11#2) = true then 0#1 else _get_Mstatus_MPV v)) σ =
      .ok (sailPriv (Priv.ofWord (if bits 12 11 v ^^^ 3 = 0 then 3 else setBits 2 2 (bits 12 11 v) (bits 39 39 v)))) σ := by
  have ha : bits 12 11 v = (_get_Mstatus_MPP v).setWidth 64 := (extract_bits v 12 11).symm
  have hb : bits 39 39 v = (_get_Mstatus_MPV v).setWidth 64 := (extract_bits v 39 39).symm
  rw [ha] at h ⊢; rw [hb]
  generalize (_get_Mstatus_MPP v) = a at h ⊢
  generalize (_get_Mstatus_MPV v) = b
  have : a = 0#2 ∨ a = 1#2 ∨ a = 2#2 ∨ a = 3#2 := by revert a; decide
  have : b = 0#1 ∨ b = 1#1 := by revert b; decide
  rcases ‹a = _ ∨ _› with rfl | rfl | rfl | rfl <;> rcases ‹b = _ ∨ _› with rfl | rfl <;> first | rfl | exact absurd (by decide) h

/-- `mret` clears `MPRV` when it leaves machine mode. -/
theorem leaves_eq {v : BitVec 64} (h : bits 12 11 v ≠ 2#64) :
    ((bne (sailPriv (Priv.ofWord (if bits 12 11 v ^^^ 3 = 0 then 3 else setBits 2 2 (bits 12 11 v) (bits 39 39 v)))) .Machine &&
      xret_clears_mstatus_mprv) = true) = ¬ (bits 12 11 v ^^^ 3 = 0) := by
  have ha : bits 12 11 v = (_get_Mstatus_MPP v).setWidth 64 := (extract_bits v 12 11).symm
  have hb : bits 39 39 v = (_get_Mstatus_MPV v).setWidth 64 := (extract_bits v 39 39).symm
  rw [ha] at h ⊢; rw [hb]
  generalize (_get_Mstatus_MPP v) = a at h ⊢
  generalize (_get_Mstatus_MPV v) = b
  have : a = 0#2 ∨ a = 1#2 ∨ a = 2#2 ∨ a = 3#2 := by revert a; decide
  have : b = 0#1 ∨ b = 1#1 := by revert b; decide
  rcases ‹a = _ ∨ _› with rfl | rfl | rfl | rfl <;> rcases ‹b = _ ∨ _› with rfl | rfl <;> first | rfl | exact absurd (by decide) h | (apply propext; decide)

/-- `mret` reports `vsstatus` when it may have changed it: a callback, which computes nothing. -/
theorem vsstatus_callback {σ : SState} {c : Prop} [Decidable c] {v} {g : BitVec 12 → BitVec 64 → Unit}
    (h : σ.regs.get? Register.vsstatus = some v) :
    seq (if c then (do pure (g (← csr_name_map_backwards "vsstatus") (← readReg Register.vsstatus))) else pure ()) σ = .ok () σ := by
  have hn : seq (csr_name_map_backwards "vsstatus") σ = .ok 0x200#12 σ := by unfold csr_name_map_backwards; rfl
  split
  · simp only [bind, seq_freeBind, EStateM.bind, hn, readReg_eq h]; rfl
  · rfl

theorem ret_done {σ A : SState} {w : Writes} {m : MState} {x pw pc : Word} {q t : PTerm} {v : RegisterType .vsstatus}
    (h1 : Writes.sail w m x σ = A) (h2 : q.eval m x = pw) (h3 : t.eval m x = pc) :
    setR (setR (setR A .cur_privilege (sailPriv (Priv.ofWord pw))) .vsstatus v) .nextPC pc =
      setR (setR (setR (Writes.sail w m x σ) .cur_privilege (sailPriv (Priv.ofWord (q.eval m x)))) .vsstatus v) .nextPC (t.eval m x) := by
  subst h1 h2 h3; rfl

/-- `mret`. Sail's also touches `vsstatus`, which no cell holds. -/
derive_term mretEntry : Transfer := T => ∀ (rs : List PMA_Region) (σ : SState) (m : MState) (x : Word), MRegion rs σ → MCorr σ m → m.priv = .M →
    bits 12 11 (m.cell .mstatus) ≠ 2 → Wp (execute_MRET ()) σ fun a τ => a = RETIRE_SUCCESS ∧ ∃ v,
      τ = setR (setR (setR (Writes.sail T.writes m x σ) .cur_privilege (sailPriv (Priv.ofWord (T.priv.eval m x)))) .vsstatus v)
        .nextPC (T.pc.eval m x) by
  intro rs σ m x h hc hp h2
  replace h2 : bits 12 11 (m.cell .mstatus) ≠ 2#64 := h2
  hyps h hc hp
  split_transfer
  unfold execute_MRET
  mwalk [update_setBits, bits_setBits_ne, h2, @mode_eq, @cond_read, @cond_update, @vsstatus_callback]
    unfolding [xret_clear_dbltrp, xret_modifies_vsstatus, read_henvcfg, prepare_xret_target, get_xepc, align_pc, set_next_pc]
  refine And.intro rfl ?_
  apply Exists.intro
  dsimp only [privLevel_to_bits, privLevel_bits_backwards]
  field_nf [leaves_eq h2, ite_not]
  rw [setR_comm (r := .cur_privilege) (r' := .mstatus) (by decide)]
  apply ret_done
  · read_writes
  · read_term
  · read_term

end RvLift.SailBridge
