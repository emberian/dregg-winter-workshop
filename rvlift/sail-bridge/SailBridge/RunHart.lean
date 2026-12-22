import SailBridge.ExecSail
import SailBridge.DecodeSail
import SailBridge.DecodeSail16
import SailBridge.Walk

/-!
# One step of Sail's machine-mode hart, around the instruction

`run_hart`: `run_hart_active` on a hart that takes no interrupt fetches the word at the pc, decodes it and executes it: what
`execute` (of the base form, for a compressed instruction) ends in is what it ends in. `run_hart_irq`: with an interrupt
to take it returns that and does nothing else. `try_retire` and `try_trap`: the rest of `try_step`, after an instruction that
retires and after a trap. They hold for every instruction and every trap; `SailBridge.Step` and the machine-mode step use them.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

theorem eq_of_wp {α : Type} {m : SailM α} {σ σ' : SState} {a : α} (h : Wp m σ fun b τ => b = a ∧ τ = σ') : seq m σ = .ok a σ' := by
  obtain ⟨b, τ, h1, h2, h3⟩ := h; subst h2 h3; exact h1

theorem in_virtual {σ : SState} {p : Privilege} (h : σ.regs.get? Register.cur_privilege = some p) :
    seq (inVirtualPrivilege ()) σ = .ok (privLevel_is_virtual p) σ := by
  refine eq_of_wp ?_; unfold inVirtualPrivilege; walk []; exact ⟨rfl, rfl⟩

theorem no_pending_trigger (σ : SState) (p) : seq (find_highest_priority_pending_trigger p) σ = .ok none σ := by
  unfold find_highest_priority_pending_trigger; sail_nf [sdtrig_off]
theorem no_trigger_before (σ : SState) (p a b) : seq (match_memory_trigger_before p a b) σ = .ok none σ := by
  unfold match_memory_trigger_before; sail_nf [sdtrig_off]

/-- What `run_hart_active` does with a decoded instruction: `execute`, and the base form of a compressed one. -/
noncomputable def execAs (c : instruction) : SailM ExecutionResult := do
  match (← execute c) with
  | .ExecuteAs c' => execute c'
  | r => pure r

/-- The word a step's trap reports: the instruction, a compressed one in its low half. -/
def instWord (s : State) : BitVec 32 := if isWide (parcel s) then Isa.fetch s else (parcel s).setWidth 32

theorem reads_reentrance {σ : SState} (hC : Complete σ) : Reads (prevent_reentrance .TA_Breakpoint .Machine) σ := by
  unfold prevent_reentrance
  split
  · exact reads_pure
  · split <;> reads hC

theorem no_landing_pad {σ : SState} (h : σ.regs.get? Register.elp = some 0#1) :
    seq (is_landing_pad_expected ()) σ = .ok false σ := by
  unfold is_landing_pad_expected; sail_nf [readReg_eq h, landing_pad_bits_backwards]

/-- The two ways `execAs` ends. -/
theorem execAs_cases {c : instruction} {σ : SState} {Q : ExecutionResult → SState → Prop} (h : Wp (execAs c) σ Q) :
    (∃ r σ', seq (execute c) σ = .ok r σ' ∧ (∀ c', r ≠ .ExecuteAs c') ∧ Q r σ') ∨
      ∃ c' σ1 r σ', seq (execute c) σ = .ok (.ExecuteAs c') σ1 ∧ seq (execute c') σ1 = .ok r σ' ∧ Q r σ' := by
  obtain ⟨r, σ', h, hq⟩ := h
  unfold execAs at h
  simp only [bind, seq_freeBind, EStateM.bind] at h
  cases he : seq (execute c) σ with
  | error e σ1 => rw [he] at h; cases h
  | ok r0 σ1 =>
    rw [he] at h
    cases r0
    case ExecuteAs c' => exact .inr ⟨c', σ1, r, σ', rfl, h, hq⟩
    all_goals (cases h; exact .inl ⟨_, _, rfl, nofun, hq⟩)

/-- **The active hart** fetches the word at the pc, decodes it, sets `nextPC` past it and executes it. -/
theorem run_hart {rs} {σ : SState} {s : State} (h : Hart rs σ) (hc : Corr σ s) (even : aligned2 s.pc = true) (code : CodeOk rs s)
    (hi : seq (dispatchInterrupt .Machine) σ = .ok none σ) {c : instruction} {len : Word}
    (hlen : len = if isWide (parcel s) then 4 else 2)
    (hd : (if isWide (parcel s) then seq (ext_decode (Isa.fetch s)) σ else seq (ext_decode_compressed (parcel s)) σ) = .ok c σ)
    {Q : ExecutionResult → SState → Prop} (hx : Wp (execAs c) (setR σ .nextPC (s.pc + len)) Q) (n : Nat) :
    Wp (run_hart_active n) σ fun v σ' => ∃ r info, v = .Step_Execute (r, info) ∧ info.instbits = instWord s ∧ Q r σ' := by
  have hfetch := fetch_sail h hc even code
  have hpriv := h.priv
  have hpc := hc.pc
  have hC := h.complete
  obtain ⟨b, hre⟩ := reads_reentrance h.complete
  have hz := zcaOn' h
  have hpad := no_landing_pad h.elp
  unfold run_hart_active
  cases hw : isWide (parcel s) <;>
    simp only [fetched, hw, ite_true, Bool.false_eq_true, ite_false] at hfetch hd hlen <;> subst hlen <;>
    rcases execAs_cases hx with ⟨r, σ', h1, h2, hq⟩ | ⟨c', σ1, r, σ', h1, h2, hq⟩
  all_goals
    walk [no_pending_trigger, hi, @in_virtual, no_trigger_before, hre, hfetch, hd, hpad, hz]
    refine wp_bind (wp_ok h1 ?_)
  case' false.inl | true.inl => 
    cases r
    case ExecuteAs c' => exact absurd rfl (h2 c')
  all_goals
    walk [h2]
    exact ⟨_, _, rfl, by simp only [instWord, hw]; rfl, hq⟩

/-- An interrupt to take is the step: nothing is fetched. -/
theorem run_hart_irq {σ : SState} (h : σ.regs.get? Register.cur_privilege = some .Machine) {i : InterruptType} {p : Privilege}
    (hi : seq (dispatchInterrupt .Machine) σ = .ok (some (i, p)) σ) (n : Nat) :
    seq (run_hart_active n) σ = .ok (.Step_Pending_Interrupt (i, p)) σ := by
  refine eq_of_wp ?_
  unfold run_hart_active
  walk [no_pending_trigger, hi]
  exact ⟨rfl, rfl⟩

/-- What the end of a step reads. -/
structure Settled (σ : SState) : Prop where
  active : σ.regs.get? Register.hart_state = some (.HART_ACTIVE ())
  trigger : σ.regs.get? Register.written_trigger_index = some none
  complete : Complete σ

theorem Settled.set {σ : SState} (h : Settled σ) {r : Register} (v : RegisterType r) (h1 : r ≠ .hart_state)
    (h2 : r ≠ .written_trigger_index) : Settled (setR σ r v) :=
  ⟨(setR_other v h1).trans h.active, (setR_other v h2).trans h.trigger, h.complete.set r v⟩

theorem Hart.settled {rs} {σ : SState} (h : Hart rs σ) : Settled σ := ⟨h.active, h.trigger, h.complete⟩

theorem update_triggers_eq {σ : SState} (h : σ.regs.get? Register.written_trigger_index = some none) :
    seq (update_triggers ()) σ = .ok () σ := by
  unfold update_triggers
  sail_nf [sdtrig_off, readReg_eq h, is_none]

/-- The end of a step whose instruction retired: the pc moves to `p` and `minstret` counts if its gate `b` is open. -/
def retired (σ : SState) (p : BitVec 64) (b : Bool) (c : BitVec 64) : SState :=
  setR (if b then setR (setR σ .PC p) .minstret (c + 1) else setR σ .PC p) .written_event_index none

/-- **`try_step` when the instruction retires.** -/
theorem try_retire {σ σ1 : SState} {b0 : Bool} {n : Nat} {w : Bool} {Q : SState → Prop} (hmip : seq (update_mip ()) σ = .ok () σ1)
    (hpriv : σ1.regs.get? Register.cur_privilege = some .Machine) (ha : σ1.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (hb : seq (should_inc_minstret .Machine) σ1 = .ok b0 σ1)
    (hrun : Wp (run_hart_active n) (setR σ1 .minstret_increment b0) fun v σ' =>
      ∃ r info, v = .Step_Execute (r, info) ∧ r = RETIRE_SUCCESS ∧ Q σ')
    (hq : ∀ τ, Q τ → Settled τ) :
    Wp (try_step n w) σ fun a σ' => a = false ∧ ∃ (τ : SState) (p : BitVec 64) (b : Bool) (c : BitVec 64), Q τ ∧ τ.regs.get? Register.nextPC = some p ∧
      τ.regs.get? Register.minstret_increment = some b ∧ τ.regs.get? Register.minstret = some c ∧ σ' = retired τ p b c := by
  unfold try_step
  walk [hmip, hb]
  refine wp_bind (hrun.mono ?_)
  rintro _ τ ⟨_, info, rfl, rfl, hτ⟩
  obtain ⟨h1, h2, h3⟩ := hq τ hτ
  have hp := get_complete h3 .nextPC
  have hi := get_complete h3 .minstret_increment
  have hc := get_complete h3 .minstret
  generalize (τ.regs.get? Register.nextPC).get (h3 .nextPC) = p at hp
  generalize (τ.regs.get? Register.minstret_increment).get (h3 .minstret_increment) = b at hi
  generalize (τ.regs.get? Register.minstret).get (h3 .minstret) = c at hc
  cases b
  all_goals
    walk [icount, clearIndex, @update_triggers_eq] unfolding [tick_pc, dispatch_events]
    exact ⟨rfl, τ, p, _, c, hτ, hp, hi, hc, rfl⟩

/-! ## Traps -/

/-- From machine mode every exception is handled in machine mode, whatever `medeleg` holds. -/
theorem delegatee_machine {σ : SState} (hC : Complete σ) (e : ExceptionType) :
    seq (exception_delegatee e .Machine) σ = .ok .Machine σ := by
  obtain ⟨b, hS⟩ := reads_S hC
  obtain ⟨b', hH⟩ := reads_H hC
  obtain ⟨b2, hV⟩ : Reads (inVirtualPrivilege ()) σ := by unfold inVirtualPrivilege; reads hC
  refine eq_of_wp ?_
  unfold exception_delegatee
  walk [hS, hH, hV] unfolding [bit_to_bool]
  generalize bit_to_bool (BitVec.access _ _) = x
  generalize bit_to_bool (BitVec.access _ _) = y
  cases x <;> cases y <;> cases b <;> cases b' <;> cases b2 <;> walk [hS, hH, hV] <;> exact ⟨rfl, rfl⟩

/-- The trap that a step's outcome `v` stands for, at the pc. -/
inductive TrapsTo (pc : BitVec 64) : Step → TrapCause → Prop where
  | irq (i : InterruptType) : TrapsTo pc (.Step_Pending_Interrupt (i, .Machine)) (.Interrupt i)
  | exc (ctx : ExceptionContext) (info : instr_info) (h : allows_transformed_instruction ctx.trap = false) :
      TrapsTo pc (.Step_Execute (.Trap (.Machine, ctx, pc), info)) (.Exception ctx)
  | illegal (info : instr_info) : TrapsTo pc (.Step_Execute (.Illegal_Instruction (), info))
      (.Exception (make_instr_exception_context (.E_Illegal_Instr ()) (zero_extend (m := 64) info.instbits)))

/-- **`try_step` when the step traps**: Sail's trap handler runs, and the pc is the vector it returns. -/
theorem try_trap {σ σ1 : SState} {b0 : Bool} {n : Nat} {w : Bool} (hmip : seq (update_mip ()) σ = .ok () σ1)
    (hpriv : σ1.regs.get? Register.cur_privilege = some .Machine) (ha : σ1.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (hb : seq (should_inc_minstret .Machine) σ1 = .ok b0 σ1) {v : Step} {τ τ' : SState}
    (hrun : seq (run_hart_active n) (setR σ1 .minstret_increment b0) = .ok v τ) {pc tv : BitVec 64} {c : TrapCause}
    (ht : TrapsTo pc v c) (hτ : Settled τ) (hm : τ.regs.get? Register.cur_privilege = some .Machine)
    (hpc : τ.regs.get? Register.PC = some pc) (hh : seq (trap_handler .Machine c pc) τ = .ok tv τ') (hτ' : Settled τ') :
    seq (try_step n w) σ = .ok false (setR (setR (setR τ' .nextPC tv) .PC tv) .written_event_index none) := by
  refine eq_of_wp ?_
  obtain ⟨h1, h2, hC⟩ := hτ
  obtain ⟨a1, a2, a3⟩ := hτ'
  obtain ⟨b, hH⟩ := reads_H hC
  unfold try_step
  walk [hmip, hb]
  refine wp_bind (wp_ok hrun ?_)
  cases ht with
  | irq i =>
    walk [hh, clearIndex, @update_triggers_eq] unfolding [handle_interrupt, set_next_pc, tick_pc, dispatch_events]
    exact ⟨rfl, rfl⟩
  | exc ctx info h =>
    walk [h, hH, hh, @delegatee_machine, clearIndex, @update_triggers_eq] unfolding [transform_exception_context, exception_handler, set_next_pc,
      tick_pc, dispatch_events]
    exact ⟨rfl, rfl⟩
  | illegal info =>
    walk [hh, @delegatee_machine, clearIndex, @update_triggers_eq] unfolding [handle_exception, exception_handler, set_next_pc, tick_pc,
      dispatch_events]
    exact ⟨rfl, rfl⟩

end RvLift.SailBridge
