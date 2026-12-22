import SailBridge.Clint
import SailBridge.Step

/-!
# The machine-mode step is Sail's

`mstep_is_sail`: from a Sail state of a bare-metal region (`MRegion rs σ`) holding a machine-mode state `m` (`MCorr σ m`), when `m` meets
`MStepOk`, Sail's `try_step` ends in a state holding `m.step machineTable`, in the same region. A step moves the interrupt lines,
then takes an interrupt or executes one instruction: a user instruction, a CSR form, `mret`, or a trap.
`mrun_is_sail` iterates it over a log of clock ticks and line levels: the region is asked for once.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

/-- **What each step must meet**, all of it a computation on `m0`: machine mode; and, unless the step takes an
interrupt, an even pc with its code in ordinary memory, at a word the machine covers, with, by kind of instruction: naturally
aligned accesses to ordinary memory or a CLINT register, `mstatus.MPRV = 0` when there is one, and no
misaligned jump; a CSR of the table; a mode in `mstatus.MPP` that is not the reserved one. -/
def MStepOk (rs : List PMA_Region) (T : PrivTable) (m0 : MState) : Prop :=
  m0.priv = .M ∧
  let m := T.lines.run m0 0
  match m.interrupt T with
  | some _ => True
  | none => aligned2 m.u.pc = true ∧ CodeOk rs m.u ∧
    match decodeM (Isa.fetch m.u) with
    | none => False
    | some .illegal => True
    | some .mret => bits 12 11 (m.cell .mstatus) ≠ 2
    | some (.csr op _ src num) =>
      (csrWrites op src && csrReadOnly num) = true ∨ ∃ r w, T.csr num = some (r, w) ∧ (csrWrites op src = true → w.isSome)
    | some (.user Instr.ecall _) | some (.user Instr.ebreak _) => True
    | some (.user i len) => (execLen len i m.u).status = .running ∧ ∀ p ∈ accesses (semAt len i) m.u,
        bits 17 17 (m.cell .mstatus) = 0 ∧ p.2.toNat % p.1 = 0 ∧ (Ordinary rs p.2 p.1 ∨ ClintAccess rs p.2 p.1)

/-- **The machine-mode step is Sail's.** -/
def MStepIsSail (T : PrivTable) : Prop :=
  ∀ (rs : List PMA_Region) (σ : SState) (m : MState) (n : Nat) (w : Bool), MRegion rs σ → MCorr σ m → MStepOk rs T m →
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (m.step T) ∧ MRegion rs σ'

/-! ## The two sides after a register write -/

theorem Corr.setPC {σ : SState} {s : State} (h : Corr σ s) (p : BitVec 64) : Corr (setR σ .PC p) (s.setPc p) :=
  ⟨agrees_insert_other h.regs PC_ne_xreg _, setR_same _ _ _, h.mem, h.running⟩

/-- A register that no cell, no mode, no pc and no integer register is. -/
def Aside (r : Register) : Prop := r ∉ cellRegs ∧ r ≠ .cur_privilege ∧ r ≠ .PC ∧ ∀ j, r ≠ xreg j
instance (r : Register) : Decidable (Aside r) := inferInstanceAs (Decidable (_ ∧ _))

theorem MCorr.set {σ : SState} {m : MState} (h : MCorr σ m) {r : Register} (v : RegisterType r) (hr : Aside r) : MCorr (setR σ r v) m :=
  ⟨h.user.set v hr.2.2.1 hr.2.2.2, (setR_other v hr.2.1).trans h.priv, fun c => (h.cells c).set v hr.1⟩

theorem MCorr.setPriv {σ : SState} {m : MState} (h : MCorr σ m) (p : Priv) :
    MCorr (setR σ .cur_privilege (sailPriv p)) { m with priv := p } :=
  ⟨h.user.set _ (by decide) (by decide), setR_same _ _ _, fun c => (h.cells c).set _ (by decide)⟩

theorem MCorr.setPC {σ : SState} {m : MState} (h : MCorr σ m) (p : BitVec 64) : MCorr (setR σ .PC p) (m.withU (m.u.setPc p)) :=
  ⟨h.user.setPC p, (setR_other _ (by decide)).trans h.priv, fun c => (h.cells c).set _ (by decide)⟩

theorem MCorr.minstret {σ : SState} {m : MState} (h : MCorr σ m) : MCorr (setR σ .minstret (m.cell .minstret + 1)) m.retire :=
  ⟨h.user.set _ (by decide) (by decide), (setR_other _ (by decide)).trans h.priv, fun c => by
    by_cases e : c = .minstret
    · subst e; exact setR_same _ _ _
    · have := (h.cells c).of_get (σ' := setR σ .minstret (m.cell .minstret + 1)) (setR_other _ fun e' => e (cellReg_inj (c := .minstret) (c' := c) e').symm)
      simpa [MState.retire, e] using this⟩

/-- **A transfer on the two sides**: the cells, the mode and the pc. -/
theorem transfer_corr {rs} {σ : SState} {m : MState} {t : Transfer} {x : Word} (h : MRegion rs σ) (hc : MCorr σ m) (ht : Writes.ok t.writes = true) :
    let τ := setR (Writes.sail t.writes m x σ) .cur_privilege (sailPriv (Priv.ofWord (t.priv.eval m x)))
    Settled τ ∧ MCorr (setR (setR (setR τ .nextPC (t.pc.eval m x)) .PC (t.pc.eval m x)) .written_event_index none) (t.run m x) ∧
      MRegion rs (setR (setR (setR τ .nextPC (t.pc.eval m x)) .PC (t.pc.eval m x)) .written_event_index none) := by
  have hR := (h.sail (m := m) (x := x) (Writes.ok_region ht)).set (r := .cur_privilege) (sailPriv (Priv.ofWord (t.priv.eval m x))) (by decide) (by decide)
  have hM := (hc.sail (x := x) (Writes.ok_written ht)).setPriv (Priv.ofWord (t.priv.eval m x))
  refine ⟨hR.settled, ?_, ((hR.set (r := .nextPC) _ (by decide) (by decide)).set (r := .PC) _ (by decide) (by decide)).set
    (r := .written_event_index) _ (by decide) (by decide)⟩
  exact ((hM.set (r := .nextPC) _ (by decide)).setPC _).set (r := .written_event_index) _ (by decide)

/-! ## The parts of a step -/

/-- The interrupt lines. -/
theorem lines_sail {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) (hp : m.priv = .M) :
    ∃ σ1, seq (update_mip ()) σ = .ok () σ1 ∧ MRegion rs σ1 ∧ MCorr σ1 (linesTable.run m 0) :=
  ⟨_, linesTable.eq rs σ m 0 h hc hp, h.sail (Writes.ok_region (by decide)), hc.sail (Writes.ok_written (by decide))⟩

theorem inc_minstret {rs} {σ : SState} (h : MRegion rs σ) : seq (should_inc_minstret .Machine) σ = .ok true σ := by
  obtain ⟨x, hx, _, hir⟩ := h.inhibit
  obtain ⟨_, y, _, hy, _, hm⟩ := h.filter
  refine eq_of_wp ?_
  unfold should_inc_minstret
  walk [hir, hm] unfolding [counter_priv_filter_bit]
  exact ⟨by simp [counter_priv_filter_bit, hm], rfl⟩

theorem interrupt_eq {m : MState} (hp : m.priv = .M) : (if bits 3 3 (m.cell .mstatus) = 0 then none else
    (irqOrder.find? fun i => (pendingTerm.eval m 0).getLsbD i.toNat).map fun i => (irqOf i, Privilege.Machine)) =
      (m.interrupt machineTable).map fun i => (irqOf i, Privilege.Machine) := by
  unfold MState.interrupt
  by_cases h : bits 3 3 (m.cell .mstatus) = 0
  · rw [ite_eq_left h, ite_eq_left ⟨hp, h⟩]; rfl
  · rw [ite_eq_right h, ite_eq_right fun e => h e.2]; rfl

theorem interrupt_mem {m : MState} {i : BitVec 6} (h : m.interrupt machineTable = some i) : i ∈ irqOrder := by
  unfold MState.interrupt at h
  split at h
  · cases h
  · exact List.mem_of_find?_eq_some h

/-- What a step is made of, at the state `σ1` the lines left. -/
structure Ready (rs : List PMA_Region) (σ1 σ2 : SState) (m : MState) : Prop where
  region1 : MRegion rs σ1
  corr1 : MCorr σ1 m
  priv : m.priv = .M
  eq : σ2 = setR σ1 .minstret_increment true

theorem Ready.region {rs σ1 σ2 m} (h : Ready rs σ1 σ2 m) : MRegion rs σ2 := h.eq ▸ h.region1.set _ (by decide) (by decide)
theorem Ready.corr {rs σ1 σ2 m} (h : Ready rs σ1 σ2 m) : MCorr σ2 m := h.eq ▸ h.corr1.set _ (by decide)
theorem Ready.priv1 {rs σ1 σ2 m} (h : Ready rs σ1 σ2 m) : σ1.regs.get? Register.cur_privilege = some .Machine := by
  rw [h.corr1.priv, h.priv]; rfl
theorem Ready.priv2 {rs σ1 σ2 m} (h : Ready rs σ1 σ2 m) : σ2.regs.get? Register.cur_privilege = some .Machine := by
  rw [h.corr.priv, h.priv]; rfl

/-- **A trap**: the entry of the table is where the step ends. `τ` is the state the trap is taken in. -/
theorem trap_step {rs} {σ σ1 σ2 τ : SState} {m : MState} {n : Nat} {w : Bool} (hr : Ready rs σ1 σ2 m) (hmip : seq (update_mip ()) σ = .ok () σ1)
    {v : LeanRV64D.Step} {x : Word} {t : Transfer} {cause : MState → Word → TrapCause} (ht : TrapIs cause t)
    (hok : Writes.ok t.writes = true) (hrun : seq (run_hart_active n) σ2 = .ok v τ) (hv : TrapsTo m.u.pc v (cause m x)) (hR : MRegion rs τ)
    (hM : MCorr τ m) : ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (t.run m x) ∧ MRegion rs σ' := by
  obtain ⟨hs, hC, hR'⟩ := transfer_corr (x := x) hR hM hok
  have hp : τ.regs.get? Register.cur_privilege = some .Machine := by rw [hM.priv, hr.priv]; rfl
  exact ⟨_, try_trap hmip hr.priv1 hr.region1.active (inc_minstret hr.region1) (hr.eq ▸ hrun) hv hR.settled hp hM.user.pc
    (ht rs τ m x hR hM hr.priv) hs, hC, hR'⟩

/-- **An instruction that retires**: `τ` is the state it ends in, `t` ours before the pc and the count. -/
theorem retire_step {rs} {σ σ1 σ2 τ : SState} {m t : MState} {n : Nat} {w : Bool} (hr : Ready rs σ1 σ2 m)
    (hmip : seq (update_mip ()) σ = .ok () σ1) {b : Bool} {p : BitVec 64}
    (hrun : Wp (run_hart_active n) σ2 fun v σ' => ∃ r info, v = .Step_Execute (r, info) ∧ r = RETIRE_SUCCESS ∧ σ' = τ)
    (hR : MRegion rs τ) (hM : MCorr τ t) (hn : τ.regs.get? Register.nextPC = some p) (hi : τ.regs.get? Register.minstret_increment = some b) :
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (if b then (t.withU (t.u.setPc p)).retire else t.withU (t.u.setPc p)) ∧
      MRegion rs σ' := by
  obtain ⟨_, σ', h1, rfl, τ', p', b', c, e, hp, hb, hc, rfl⟩ := try_retire (Q := (· = τ)) (w := w) hmip hr.priv1 hr.region1.active
    (inc_minstret hr.region1) (hr.eq ▸ hrun) (by rintro _ rfl; exact hR.settled)
  rw [e] at hp hb hc h1
  cases hn.symm.trans hp
  cases hi.symm.trans hb
  obtain rfl : t.cell .minstret = c := Option.some.inj ((hM.cells .minstret).symm.trans hc)
  refine ⟨_, h1, ?_⟩
  have h2 := hM.setPC p
  have hR2 := hR.set (r := .PC) p (by decide) (by decide)
  unfold retired
  cases b
  · exact ⟨h2.set (r := .written_event_index) _ (by decide), hR2.set (r := .written_event_index) _ (by decide) (by decide)⟩
  · exact ⟨h2.minstret.set (r := .written_event_index) _ (by decide),
      (hR2.set (r := .minstret) _ (by decide) (by decide)).set (r := .written_event_index) _ (by decide) (by decide)⟩

/-! ## Decoding, for the machine -/

/-- The word at the pc starts a 32-bit instruction exactly when its parcel does. -/
theorem wide_fetch (s : State) : isWide ((Isa.fetch s).setWidth 16) = isWide (parcel s) := by rw [parcel_eq]

/-- What the word at the pc decodes to in Sail, for each form of the machine: `c` acts, through `execAs`, as `sailOf i`. -/
theorem decode_user {rs} {σ : SState} {s : State} {i : Instr} {len : Word} (h : Hart rs σ) (hd : decodeAt s = some (i, len))
    (hf : i ≠ .fence) (hn : ∀ imm, i ≠ .itype .addi 0 0 imm) :
    ∃ c, (if isWide (parcel s) then seq (ext_decode (Isa.fetch s)) σ else seq (ext_decode_compressed (parcel s)) σ) = .ok c σ ∧
      len = (if isWide (parcel s) then 4 else 2) ∧
      ∀ τ τ' r, (∀ c', r ≠ .ExecuteAs c') → seq (execute (sailOf i)) τ = .ok r τ' → seq (execAs c) τ = .ok r τ' := by
  have direct : ∀ {c τ τ' r}, (∀ c', r ≠ ExecutionResult.ExecuteAs c') → seq (execute c) τ = .ok r τ' → seq (execAs c) τ = .ok r τ' := by
    intro c τ τ' r hr he
    unfold execAs; simp only [bind, seq_freeBind, EStateM.bind, he]
    cases r <;> first | rfl | exact absurd rfl (hr _)
  unfold decodeAt at hd
  split at hd
  · rename_i hw
    obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 hd
    cases e
    simp only [hw, ite_true]
    exact ⟨_, decode_sail _ σ (mEnabled h) i hf hj, trivial, fun τ τ' r hr he => direct hr he⟩
  · rename_i hw
    obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 hd
    cases e
    simp only [hw]
    obtain ⟨c, hc, hx⟩ := decode16_sail (σ := σ) (zcaOn' h) hj
    refine ⟨c, hc, rfl, fun τ τ' r hr he => ?_⟩
    rcases hx with hx | ⟨_, imm, e⟩
    · unfold execAs; simp only [bind, seq_freeBind, EStateM.bind, hx]; exact he
    · exact absurd e (hn imm)

/-- A 32-bit form that is not one of the table's instructions. -/
theorem decode_wide {σ : SState} {s : State} {c : instruction} (hw : isWide (parcel s) = true) (hd : seq (ext_decode (Isa.fetch s)) σ = .ok c σ) :
    (if isWide (parcel s) then seq (ext_decode (Isa.fetch s)) σ else seq (ext_decode_compressed (parcel s)) σ) = .ok c σ := by
  rw [hw]; exact hd

theorem execAs_plain {c : instruction} {τ τ' : SState} {r : ExecutionResult} (hr : ∀ c', r ≠ .ExecuteAs c')
    (he : seq (execute c) τ = .ok r τ') : seq (execAs c) τ = .ok r τ' := by
  unfold execAs; simp only [bind, seq_freeBind, EStateM.bind, he]
  cases r <;> first | rfl | exact absurd rfl (hr _)

/-! ## The environment calls -/

theorem ecall_exec {σ : SState} {pc : BitVec 64} (hp : σ.regs.get? Register.cur_privilege = some .Machine)
    (hpc : σ.regs.get? Register.PC = some pc) : seq (execute (sailOf .ecall)) σ = .ok (.Trap (.Machine, ecallCtx, pc)) σ := by
  show seq (execute_ECALL ()) σ = _
  refine eq_of_wp ?_
  unfold execute_ECALL
  walk [] unfolding [trap]
  exact ⟨rfl, rfl⟩

theorem ebreak_exec {σ : SState} {pc : BitVec 64} (hp : σ.regs.get? Register.cur_privilege = some .Machine)
    (hpc : σ.regs.get? Register.PC = some pc) : seq (execute (sailOf .ebreak)) σ = .ok (.Trap (.Machine, ebreakCtx pc, pc)) σ := by
  show seq (execute_EBREAK ()) σ = _
  refine eq_of_wp ?_
  unfold execute_EBREAK
  walk [@in_virtual] unfolding [trap, exception_context]
  exact ⟨rfl, rfl⟩

/-! ## A step that executes -/

/-- What the hart does at the pc of `m`, from an instruction's execution at the state with `nextPC` set. -/
theorem hart_of_exec {rs σ1 σ2} {m : MState} (hr : Ready rs σ1 σ2 m) (hi : m.interrupt machineTable = none) (even : aligned2 m.u.pc = true)
    (code : CodeOk rs m.u) {c : instruction} {len : Word} (hlen : len = if isWide (parcel m.u) then 4 else 2)
    (hd : (if isWide (parcel m.u) then seq (ext_decode (Isa.fetch m.u)) σ2 else seq (ext_decode_compressed (parcel m.u)) σ2) = .ok c σ2)
    {r : ExecutionResult} {τ : SState} (hx : seq (execAs c) (setR σ2 .nextPC (m.u.pc + len)) = .ok r τ) (n : Nat) :
    ∃ info, seq (run_hart_active n) σ2 = .ok (.Step_Execute (r, info)) τ ∧ info.instbits = instWord m.u := by
  have hh := hr.region.hartOk hr.priv2
  have hirq : seq (dispatchInterrupt .Machine) σ2 = .ok none σ2 := by
    rw [dispatch_eq hr.region hr.corr hr.priv, interrupt_eq hr.priv, hi]; rfl
  obtain ⟨v, τ', h1, r', info, rfl, h2, rfl, rfl⟩ := run_hart hh hr.corr.user even code hirq hlen hd (Q := fun r' τ' => r' = r ∧ τ' = τ)
    (wp_ok hx ⟨rfl, rfl⟩) n
  exact ⟨info, h1, h2⟩

/-- The state an instruction executes in. -/
theorem Ready.next {rs σ1 σ2 m} (h : Ready rs σ1 σ2 m) (p : BitVec 64) : MRegion rs (setR σ2 .nextPC p) ∧ MCorr (setR σ2 .nextPC p) m ∧
    (setR σ2 .nextPC p).regs.get? Register.minstret_increment = some true :=
  ⟨h.region.set _ (by decide) (by decide), h.corr.set _ (by decide), (setR_other _ (by decide)).trans (h.eq ▸ setR_same _ _ _)⟩

/-- The two environment calls trap. -/
theorem call_step {rs} {σ σ1 σ2 : SState} {m : MState} (n : Nat) (w : Bool) (hr : Ready rs σ1 σ2 m) (hmip : seq (update_mip ()) σ = .ok () σ1)
    (hi : m.interrupt machineTable = none) (even : aligned2 m.u.pc = true) (code : CodeOk rs m.u) {i : Instr} {len : Word}
    (hd : decodeAt m.u = some (i, len)) (hc : i = .ecall ∨ i = .ebreak) :
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (m.userStep machineTable i len) ∧ MRegion rs σ' := by
  obtain ⟨c, h1, h2, h3⟩ := decode_user (hr.region.hartOk hr.priv2) hd (by rcases hc with rfl | rfl <;> nofun) (by rcases hc with rfl | rfl <;> nofun)
  obtain ⟨hR, hM, _⟩ := hr.next (m.u.pc + len)
  have hp : (setR σ2 .nextPC (m.u.pc + len)).regs.get? Register.cur_privilege = some .Machine := by rw [hM.priv, hr.priv]; rfl
  rcases hc with rfl | rfl
  · obtain ⟨info, hrun, _⟩ := hart_of_exec hr hi even code h2 h1 (h3 _ _ _ (by intro _ e; cases e) (ecall_exec hp hM.user.pc)) n
    exact trap_step (x := 0) hr hmip ecallEntry.eq (by decide) hrun (.exc _ _ rfl) hR hM
  · obtain ⟨info, hrun, _⟩ := hart_of_exec hr hi even code h2 h1 (h3 _ _ _ (by intro _ e; cases e) (ebreak_exec hp hM.user.pc)) n
    exact trap_step (x := 0) hr hmip ebreakEntry.eq (by decide) hrun (.exc _ _ rfl) hR hM

/-- An instruction Sail finds illegal traps with its word. -/
theorem illegal_step {rs} {σ σ1 σ2 : SState} {m : MState} (n : Nat) (w : Bool) (hr : Ready rs σ1 σ2 m) (hmip : seq (update_mip ()) σ = .ok () σ1)
    (hi : m.interrupt machineTable = none) (even : aligned2 m.u.pc = true) (code : CodeOk rs m.u) (hw : isWide (parcel m.u) = true)
    {c : instruction} (hd : seq (ext_decode (Isa.fetch m.u)) σ2 = .ok c σ2)
    (hx : seq (execute c) (setR σ2 .nextPC (m.u.pc + 4)) = .ok (.Illegal_Instruction ()) (setR σ2 .nextPC (m.u.pc + 4))) :
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (m.illegal machineTable (Isa.fetch m.u)) ∧ MRegion rs σ' := by
  obtain ⟨hR, hM, _⟩ := hr.next (m.u.pc + 4)
  obtain ⟨info, hrun, hinst⟩ := hart_of_exec hr hi even code (len := 4) (by rw [hw]; rfl) (decode_wide hw hd) (execAs_plain (by intro _ e; cases e) hx) n
  have he : (zero_extend (m := 64) info.instbits : BitVec 64) = (Isa.fetch m.u).setWidth 64 := by
    rw [hinst]; simp only [instWord, hw, ite_true]; rfl
  have hv := TrapsTo.illegal (pc := m.u.pc) info
  rw [he] at hv
  exact trap_step hr hmip illegalEntry.eq (by decide) hrun hv hR hM

/-! ## Instructions that retire -/

/-- What an instruction's frame keeps. -/
theorem frame_keeps {rs} {σ σ' : SState} {m : MState} {t : State} (hR : MRegion rs σ) (hM : MCorr σ m) (hF : Frame σ σ') (hA : Agrees σ' t)
    (hN : σ'.regs.get? Register.nextPC = some t.pc) (hm : MemAgrees σ' t) (hr : t.status = .running) :
    MRegion rs σ' ∧ MCorr σ' (m.withU (t.setPc m.u.pc)) := by
  have hreg : ∀ r, r ≠ .nextPC → (∀ j, r ≠ xreg j) → σ'.regs.get? r = σ.regs.get? r := hF
  refine ⟨hR.congr (fun r h => hreg r ?_ ?_) ?_ (hR.complete.frame hF hA hN), ⟨hA, ?_, hm, hr⟩, ?_, fun c => (hM.cells c).congr fun r h => hreg r ?_ ?_⟩
  · intro e; subst e; revert h; decide
  · intro j e; subst e; revert h j; decide
  · rw [hreg _ (by decide) (by decide)]; exact hR.tvec
  · exact (hreg _ (by decide) (by decide)).trans hM.user.pc
  · exact (hreg _ (by decide) (by decide)).trans hM.priv
  · intro e; subst e; revert h; decide
  · intro j e; subst e; revert h j; decide

theorem plain_step {rs} {σ σ1 σ2 : SState} {m : MState} (n : Nat) (w : Bool) (hr : Ready rs σ1 σ2 m) (hmip : seq (update_mip ()) σ = .ok () σ1)
    (hi : m.interrupt machineTable = none) (even : aligned2 m.u.pc = true) (code : CodeOk rs m.u) {i : Instr} {len : Word}
    (hd : decodeAt m.u = some (i, len)) (env : i ≠ .ecall ∧ i ≠ .ebreak) (hrun : (execLen len i m.u).status = .running)
    (data : ∀ p ∈ accesses (semAt len i) m.u, bits 17 17 (m.cell .mstatus) = 0 ∧ p.2.toNat % p.1 = 0 ∧ Ordinary rs p.2 p.1) :
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (m.withU (execLen len i m.u)).retire ∧ MRegion rs σ' := by
  have hh := hr.region.hartOk hr.priv2
  have hv : ∀ p ∈ accesses (semAt len i) m.u, NoMprv σ2 ∧ p.2.toNat % p.1 = 0 ∧ Ordinary rs p.2 p.1 := fun p hp =>
    ⟨⟨_, hr.corr.cells .mstatus, (field_eq (m.cell .mstatus) 17 17 0#1 (by decide)).2 (data p hp).1⟩, (data p hp).2⟩
  obtain ⟨c, h1, h2, σ3, hx, hA, hN, hMm, hF⟩ := decode_exec hh hr.corr.user hd env hv hrun
  obtain ⟨hR, hM, hinc⟩ := hr.next (m.u.pc + len)
  obtain ⟨info, hrun', _⟩ := hart_of_exec hr hi even code h2 h1 hx n
  obtain ⟨hR3, hM3⟩ := frame_keeps hR hM hF hA hN hMm hrun
  exact retire_step hr hmip (wp_ok hrun' ⟨_, _, rfl, rfl, rfl⟩) hR3 hM3 hN ((hF _ (by decide) (by decide)).trans hinc)

/-- A load or store at a timer register. -/
theorem noMprv_of {σ : SState} {m : MState} (hM : MCorr σ m) (h : bits 17 17 (m.cell .mstatus) = 0) : NoMprv σ :=
  ⟨_, hM.cells .mstatus, (field_eq (m.cell .mstatus) 17 17 0#1 (by decide)).2 h⟩

theorem MRegion.setX {rs} {σ : SState} (h : MRegion rs σ) (rd : Reg) (v : Word) : MRegion rs (setX σ rd v) := by
  refine h.congr (fun r hr => setX_other _ _ _ _ fun j e => ?_) (by rw [setX_other _ _ _ _ (by decide)]; exact h.tvec) fun r => ?_
  · subst e; revert hr j; decide
  · by_cases hx : ∀ j, r ≠ xreg j
    · rw [setX_other _ _ _ _ hx]; exact h.complete r
    · unfold SailBridge.setX
      split
      · exact h.complete r
      · simp only [Std.ExtDHashMap.get?_insert]
        split
        · rfl
        · exact h.complete r

theorem MCorr.setX {σ : SState} {m : MState} (h : MCorr σ m) (rd : Reg) (v : Word) : MCorr (setX σ rd v) (m.withU (m.u.setReg rd v)) := by
  refine ⟨⟨agrees_setX _ _ h.user.regs rd v, ?_, ?_, ?_⟩, (setX_other _ _ _ _ (by decide)).trans h.priv,
    fun c => (h.cells c).congr fun r hr => setX_other _ _ _ _ fun j e => ?_⟩
  · show _ = some (m.u.setReg rd v).pc
    rw [setX_other _ _ _ _ PC_ne_xreg, setReg_pc']; exact h.user.pc
  · intro a
    have h1 : (SailBridge.setX σ rd v).mem = σ.mem := by unfold SailBridge.setX; split <;> rfl
    have h2 : (m.u.setReg rd v).mem = m.u.mem := by unfold State.setReg; split <;> rfl
    show (SailBridge.setX σ rd v).mem[a.toNat]? = some ((m.u.setReg rd v).mem a)
    rw [h1, h2]; exact h.user.mem a
  · have h2 : (m.u.setReg rd v).status = m.u.status := by unfold State.setReg; split <;> rfl
    exact h2.trans h.user.running
  · subst e; revert hr j; decide

theorem clint_step {rs} {σ σ1 σ2 : SState} {m : MState} (n : Nat) (w : Bool) (hr : Ready rs σ1 σ2 m) (hmip : seq (update_mip ()) σ = .ok () σ1)
    (hi : m.interrupt machineTable = none) (even : aligned2 m.u.pc = true) (code : CodeOk rs m.u) {i : Instr} {len : Word}
    (hd : decodeAt m.u = some (i, len)) (hv : bits 17 17 (m.cell .mstatus) = 0) {rs1 : Reg} {imm : BitVec 12} {c : Cell}
    (ha : clintCell (m.u.reg rs1 + imm.signExtend 64) = some c) (hac : ClintAccess rs (m.u.reg rs1 + imm.signExtend 64) 8)
    (hc : (∃ rd, i = .load .ld rd rs1 imm) ∨ ∃ rs2, i = .store .sd rs1 rs2 imm) :
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (m.userStep machineTable i len) ∧ MRegion rs σ' := by
  obtain ⟨hR, hM, hinc⟩ := hr.next (m.u.pc + len)
  obtain ⟨cc, h1, h2, h3⟩ := decode_user (hr.region.hartOk hr.priv2) hd (by rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> nofun)
    (by rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> nofun)
  have hn := setR_same σ2 .nextPC (m.u.pc + len)
  rcases hc with ⟨rd, rfl⟩ | ⟨rs2, rfl⟩
  · obtain ⟨info, hrun, _⟩ := hart_of_exec hr hi even code h2 h1
      (h3 _ _ _ (by intro _ e; cases e) (clint_ld (rd := rd) hR hM hr.priv (noMprv_of hM hv) ha hac)) n
    have := retire_step (w := w) hr hmip (wp_ok hrun ⟨_, _, rfl, rfl, rfl⟩) (hR.setX rd (m.cell c)) (hM.setX rd (m.cell c))
      ((setX_other _ _ _ _ (by decide)).trans hn) ((setX_other _ _ _ _ (by decide)).trans hinc)
    simpa only [MState.userStep, ha, State.nextPc, State.setPc, setReg_pc', MState.withU, ite_true] using this
  · obtain ⟨info, hrun, _⟩ := hart_of_exec hr hi even code h2 h1
      (h3 _ _ _ (by intro _ e; cases e) (clint_sd (rs2 := rs2) hR hM hr.priv (noMprv_of hM hv) ha hac)) n
    have hw : Written c = true ∧ (c = .mtvec → bits 1 1 (m.u.reg rs2) = 0) ∧ cellReg c ≠ .minstret_increment := by
      rcases clintCell_cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, nofun, by decide⟩
    have hM' : MCorr (setC c (m.u.reg rs2) (setR σ2 .nextPC (m.u.pc + len))) { m with cell := fun c' => if c' = c then m.u.reg rs2 else m.cell c' } :=
      ⟨corr_setC _ _ hM.user, (get_setC _ _ (by decide)).trans hM.priv, fun c' => holds_setC hw.1 (hM.cells c')⟩
    have := retire_step (w := w) hr hmip (wp_ok hrun ⟨_, _, rfl, rfl, rfl⟩) (region_setC hw.1 hw.2.1 hR) hM'
      ((get_setC _ _ (by decide)).trans hn) ((get_setC _ _ (by decide)).trans hinc)
    simpa only [MState.userStep, ha, State.nextPc, State.setPc, MState.withU, ite_true] using this

/-! ## CSR instructions and `mret` -/

/-- `mip` reads with the external line in, as `csrStep` writes it. -/
theorem mip_dest {σ : SState} {m : MState} (hM : MCorr σ m) : mipRead.eval m 0 = m.cell .mip ||| (m.cell .meiLine <<< 11) := by
  obtain ⟨b, hb', hb⟩ := hM.cells .meiLine
  clear hb'
  simp only [mipRead, PTerm.eval, Op2.eval, ROp.eval, hb]
  congr 1
  clear hb
  revert b; decide

theorem csrWrites_ok {num : BitVec 12} {r ws} (h : machineCsr num = some (r, some ws)) {m : MState} {v : Word} (hv : bits 1 1 (m.cell .mtvec) = 0) :
    ∀ p ∈ ws, Written p.1 = true ∧ (p.1 = .mtvec → bits 1 1 (p.2.eval m v) = 0) := by
  have hm := machineCsr_mem h
  simp only [csrNums, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h
  case inr.inr.inr.inl =>
    intro p hp
    obtain rfl := List.mem_singleton.1 hp
    refine ⟨rfl, fun _ => ?_⟩
    exact tvec_kept hv
  all_goals exact Writes.ok_region (by decide)

/-- The cells after a CSR's write, if the table has one. -/
def writeCells (wr : Option Writes) (m : MState) (v : Word) : MState := match wr with | some ws => ws.run m v | none => m

/-- `csrStep` on a CSR of the table, in the terms of `csr_sail`. -/
theorem csrStep_eq {T : PrivTable} {m : MState} {op rd src num} {w : BitVec 32} {r : PTerm} {wr : Option Writes} (hT : T.csr num = some (r, wr))
    (hn : (csrWrites op src && csrReadOnly num) = false) : m.csrStep T op rd src num w =
      let dest := if num = 0x344 then r.eval m 0 ||| (m.cell .meiLine <<< 11) else r.eval m 0
      let v := csrNew op (r.eval m 0) (srcVal m.u src)
      let m1 := if csrWrites op src then writeCells wr m v else m
      let m2 := m1.withU (m.u.setReg rd dest).nextPc
      if csrWrites op src && num == 0xb02 then m2 else m2.retire := by
  unfold MState.csrStep
  simp only [hn, hT, Bool.false_eq_true, ite_false]
  cases src <;> cases op <;> cases wr <;> rfl

theorem csr_step {rs} {σ σ1 σ2 : SState} {m : MState} (n : Nat) (w : Bool) (hr : Ready rs σ1 σ2 m) (hmip : seq (update_mip ()) σ = .ok () σ1)
    (hi : m.interrupt machineTable = none) (even : aligned2 m.u.pc = true) (code : CodeOk rs m.u) (hw : isWide (parcel m.u) = true)
    {op rd src num} (hd : seq (ext_decode (Isa.fetch m.u)) σ2 = .ok (csrOf op rd src num) σ2) {r : PTerm} {wr : Option Writes}
    (ht : machineCsr num = some (r, wr)) (hn : (csrWrites op src && csrReadOnly num) = false) (hs : csrWrites op src = true → wr.isSome) :
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (m.csrStep machineTable op rd src num (Isa.fetch m.u)) ∧ MRegion rs σ' := by
  obtain ⟨hR, hM, hinc⟩ := hr.next (m.u.pc + 4)
  have hx := csr_sail hR hM hr.priv ht hn hs (rd := rd)
  have hnp := setR_same σ2 .nextPC (m.u.pc + 4)
  obtain ⟨info, hrun, _⟩ := hart_of_exec hr hi even code (len := 4) (by rw [hw]; rfl) (decode_wide hw hd)
    (execAs_plain (by intro _ e; cases e) hx) n
  have hdest : (if num = 0x344 then r.eval m 0 ||| (m.cell .meiLine <<< 11) else r.eval m 0) = csrDest num r m := by
    unfold csrDest
    split
    · rename_i e; subst e; cases ht; exact (mip_dest hM).symm
    · rfl
  rw [csrStep_eq (T := machineTable) ht hn]
  simp only [hdest]
  generalize csrDest num r m = dest at hrun ⊢
  generalize csrNew op (r.eval m 0) (srcVal m.u src) = v at hrun ⊢
  cases hW : csrWrites op src with
  | false =>
    simp only [hW, csrAfter] at hrun
    have := retire_step (w := w) hr hmip (wp_ok hrun ⟨_, _, rfl, rfl, rfl⟩) (hR.setX rd dest) (hM.setX rd dest)
      ((setX_other _ _ _ _ (by decide)).trans hnp) ((setX_other _ _ _ _ (by decide)).trans hinc)
    simpa only [State.nextPc, State.setPc, setReg_pc', MState.withU, ite_true, Bool.false_and, Bool.false_eq_true, ite_false] using this
  | true =>
    obtain ⟨ws, rfl⟩ := Option.isSome_iff_exists.1 (hs hW)
    simp only [hW, csrAfter] at hrun
    have hok := csrWrites_ok ht (m := m) (v := v) (MCorr.regs hR hM).1
    have hR' := hR.sail (x := v) hok
    have hM' := hM.sail (x := v) fun p hp => (hok p hp).1
    have hu : (ws.run m v).u = m.u := rfl
    by_cases h2 : num = 0xb02
    · subst h2
      have := retire_step (w := w) hr hmip (wp_ok hrun ⟨_, _, rfl, rfl, rfl⟩) ((hR'.set (r := .minstret_increment) false (by decide) (by decide)).setX rd dest)
        ((hM'.set (r := .minstret_increment) false (by decide)).setX rd dest)
        ((setX_other _ _ _ _ (by decide)).trans ((setR_other _ (by decide)).trans ((Writes.sail_get (by decide)).trans hnp)))
        ((setX_other _ _ _ _ (by decide)).trans (setR_same _ _ _))
      simpa only [State.nextPc, State.setPc, setReg_pc', MState.withU, hu, writeCells, ite_true, Bool.true_and, Bool.false_eq_true, ite_false, BEq.rfl] using this
    · have h2' : (num == 0xb02) = false := by simpa using h2
      have hst : csrState num ws m v (setR σ2 .nextPC (m.u.pc + 4)) = Writes.sail ws m v (setR σ2 .nextPC (m.u.pc + 4)) := ite_eq_right h2
      simp only [hst] at hrun
      have := retire_step (w := w) hr hmip (wp_ok hrun ⟨_, _, rfl, rfl, rfl⟩) (hR'.setX rd dest) (hM'.setX rd dest)
        ((setX_other _ _ _ _ (by decide)).trans ((Writes.sail_get (by decide)).trans hnp))
        ((setX_other _ _ _ _ (by decide)).trans ((Writes.sail_get (by decide)).trans hinc))
      simpa only [State.nextPc, State.setPc, setReg_pc', MState.withU, hu, h2', writeCells, ite_true, Bool.true_and, Bool.false_eq_true, ite_false] using this

theorem mret_step {rs} {σ σ1 σ2 : SState} {m : MState} (n : Nat) (w : Bool) (hr : Ready rs σ1 σ2 m) (hmip : seq (update_mip ()) σ = .ok () σ1)
    (hi : m.interrupt machineTable = none) (even : aligned2 m.u.pc = true) (code : CodeOk rs m.u) (hw : isWide (parcel m.u) = true)
    (hd : seq (ext_decode (Isa.fetch m.u)) σ2 = .ok (.MRET ()) σ2) (h2 : bits 12 11 (m.cell .mstatus) ≠ 2) :
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ MCorr σ' (machineTable.mret.run m 0).retire ∧ MRegion rs σ' := by
  obtain ⟨hR, hM, hinc⟩ := hr.next (m.u.pc + 4)
  obtain ⟨_, τ, hx, rfl, v, hτ⟩ := mretEntry.eq rs _ m 0 hR hM hr.priv h2
  obtain ⟨info, hrun, _⟩ := hart_of_exec hr hi even code (len := 4) (by rw [hw]; rfl) (decode_wide hw hd)
    (execAs_plain (c := .MRET ()) (by intro _ e; cases e) hx) n
  subst hτ
  have hok : Writes.ok mretEntry.writes = true := by decide
  have hR' := ((hR.sail (m := m) (x := 0) (Writes.ok_region hok)).set (r := .cur_privilege) (sailPriv (Priv.ofWord (mretEntry.priv.eval m 0)))
    (by decide) (by decide)).set (r := .vsstatus) v (by decide) (by decide)
  have hM' := ((hM.sail (x := 0) (Writes.ok_written hok)).setPriv (Priv.ofWord (mretEntry.priv.eval m 0))).set (r := .vsstatus) v (by decide)
  exact retire_step (w := w) hr hmip (wp_ok hrun ⟨_, _, rfl, rfl, rfl⟩) (hR'.set (r := .nextPC) _ (by decide) (by decide))
    (hM'.set (r := .nextPC) _ (by decide)) (setR_same _ _ _)
    ((setR_other _ (by decide)).trans ((setR_other _ (by decide)).trans ((setR_other _ (by decide)).trans ((Writes.sail_get (by decide)).trans hinc))))

/-! ## The step -/

theorem decodeM_user {w : BitVec 32} {i len} (h : decodeM w = some (.user i len)) : decodeWord w = some (i, len) := by
  unfold decodeM at h
  split at h
  · rename_i e; cases h; exact e
  · repeat' split at h
    all_goals cases h

theorem decodeM_wide {w : BitVec 32} {x : MInstr} (h : decodeM w = some x) (hx : ∀ i len, x ≠ .user i len) :
    decodeWord w = none ∧ isWide (w.setWidth 16) = true ∧ (x = .mret → w = 0x30200073#32) ∧ (x = .illegal → noOpcode w = true) := by
  unfold decodeM at h
  split at h
  · cases h; exact absurd rfl (hx _ _)
  · rename_i hd
    split at h; · cases h
    rename_i hw
    refine ⟨hd, by simpa using hw, ?_⟩
    split at h
    · rename_i e; cases h; exact ⟨fun _ => e, nofun⟩
    split at h
    · rename_i e; cases h; exact ⟨nofun, fun _ => e⟩
    repeat' split at h
    all_goals (cases h; try exact ⟨nofun, nofun⟩)

/-- An 8-byte access is LD's or SD's. -/
theorem access_shape {i : Instr} {len : Word} {s : State} {p : Nat × Word} (hp : p ∈ accesses (semAt len i) s) (h8 : p.1 = 8) :
    ∃ rs1 imm, p.2 = s.reg rs1 + BitVec.signExtend 64 imm ∧ ((∃ rd, i = .load .ld rd rs1 imm) ∨ ∃ rs2, i = .store .sd rs1 rs2 imm) := by
  cases i with
  | load op rd rs1 imm =>
    have hp : p ∈ [(op.width.bytes, s.reg rs1 + BitVec.signExtend 64 imm)] := hp
    obtain rfl := List.mem_singleton.1 hp
    replace h8 : op.width.bytes = 8 := h8
    refine ⟨rs1, imm, rfl, .inl ⟨rd, ?_⟩⟩
    cases op <;> first | rfl | exact absurd h8 (by decide)
  | store op rs1 rs2 imm =>
    have hp : p ∈ [(op.bytes, s.reg rs1 + BitVec.signExtend 64 imm)] := hp
    obtain rfl := List.mem_singleton.1 hp
    replace h8 : op.bytes = 8 := h8
    refine ⟨rs1, imm, rfl, .inr ⟨rs2, ?_⟩⟩
    cases op <;> first | rfl | exact absurd h8 (by decide)
  | rtype op => cases op <;> cases hp
  | itype op => cases op <;> cases hp
  | shiftiop op => cases op <;> cases hp
  | rtypew op => cases op <;> cases hp
  | shiftiwop op => cases op <;> cases hp
  | utype op => cases op <;> cases hp
  | branch op => cases op <;> cases hp
  | mul op => cases op <;> cases hp
  | mulw op => cases op <;> cases hp
  | _ => cases hp

/-- The timer's registers are not ordinary memory. -/
theorem clint_not_ordinary {rs} {a : Word} {c : Cell} (hc : clintCell a = some c) : ¬ Ordinary rs a 8 := by
  rintro ⟨_, _, h, _⟩
  obtain ⟨e1, e2, _, _⟩ := windows_eq
  rw [Apart, e1, e2] at h
  rcases clintCell_cases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> revert h <;> decide

theorem userStep_plain {T : PrivTable} {m : MState} {i : Instr} {len : Word} (env : i ≠ .ecall ∧ i ≠ .ebreak)
    (h : ∀ rs1 imm c, ((∃ rd, i = .load .ld rd rs1 imm) ∨ ∃ rs2, i = .store .sd rs1 rs2 imm) →
      clintCell (m.u.reg rs1 + BitVec.signExtend 64 imm) ≠ some c) : m.userStep T i len = (m.withU (execLen len i m.u)).retire := by
  unfold MState.userStep
  split
  · exact absurd rfl env.1
  · exact absurd rfl env.2
  · split
    · rename_i e; exact absurd e (h _ _ _ (.inl ⟨_, rfl⟩))
    · rfl
  · split
    · rename_i e; exact absurd e (h _ _ _ (.inr ⟨_, rfl⟩))
    · rfl
  · rfl

/-- **The machine-mode step is Sail's**, for the table derived from Sail. -/
theorem mstep_is_sail : MStepIsSail machineTable := by
  intro rs σ m0 n w h hc ok
  obtain ⟨hp, ok⟩ := ok
  obtain ⟨σ1, hmip, h1, hc1⟩ := lines_sail h hc hp
  have hr : Ready rs σ1 (setR σ1 .minstret_increment true) (linesTable.run m0 0) := ⟨h1, hc1, hp, rfl⟩
  unfold MState.step
  simp only [show machineTable.lines = linesTable from rfl] at ok ⊢
  generalize linesTable.run m0 0 = m at ok hr ⊢
  generalize setR σ1 .minstret_increment true = σ2 at hr
  clear h1 hc1 hp h hc
  cases hi : m.interrupt machineTable with
  | some i =>
    have hirq : seq (dispatchInterrupt .Machine) σ2 = .ok (some (irqOf i, .Machine)) σ2 := by
      rw [dispatch_eq hr.region hr.corr hr.priv, interrupt_eq hr.priv, hi]; rfl
    exact trap_step (x := 0) hr hmip (irqEntry.eq i (irqOf i) (irqOf_code i (interrupt_mem hi))) rfl (run_hart_irq hr.priv2 hirq n)
      (.irq _) hr.region hr.corr
  | none =>
    simp only [hi] at ok ⊢
    obtain ⟨even, code, ok⟩ := ok
    cases hd : decodeM (Isa.fetch m.u) with
    | none => rw [hd] at ok; exact ok.elim
    | some x =>
      simp only [hd] at ok ⊢
      cases x with
      | user i len =>
        have hdw : decodeAt m.u = some (i, len) := (decodeAt_eq _).trans (decodeM_user hd)
        by_cases h1 : i = .ecall
        · exact call_step n w hr hmip hi even code hdw (.inl h1)
        by_cases h2 : i = .ebreak
        · exact call_step n w hr hmip hi even code hdw (.inr h2)
        have ok : (execLen len i m.u).status = .running ∧ ∀ p ∈ accesses (semAt len i) m.u,
            bits 17 17 (m.cell .mstatus) = 0 ∧ p.2.toNat % p.1 = 0 ∧ (Ordinary rs p.2 p.1 ∨ ClintAccess rs p.2 p.1) := by
          cases i <;> first | exact ok | exact absurd rfl h1 | exact absurd rfl h2
        obtain ⟨hrun, data⟩ := ok
        by_cases hcl : ∃ rs1 imm c, ((∃ rd, i = .load .ld rd rs1 imm) ∨ ∃ rs2, i = .store .sd rs1 rs2 imm) ∧
            clintCell (m.u.reg rs1 + BitVec.signExtend 64 imm) = some c
        · obtain ⟨rs1, imm, c, hform, ha⟩ := hcl
          have hmem : (8, m.u.reg rs1 + BitVec.signExtend 64 imm) ∈ accesses (semAt len i) m.u := by
            rcases hform with ⟨rd, rfl⟩ | ⟨rs2, rfl⟩ <;> exact List.mem_singleton.2 rfl
          obtain ⟨hv, _, hac⟩ := data _ hmem
          exact clint_step n w hr hmip hi even code hdw hv ha (hac.resolve_left (clint_not_ordinary ha)) hform
        · have hno : ∀ rs1 imm c, ((∃ rd, i = .load .ld rd rs1 imm) ∨ ∃ rs2, i = .store .sd rs1 rs2 imm) →
              clintCell (m.u.reg rs1 + BitVec.signExtend 64 imm) ≠ some c := fun rs1 imm c hf e => hcl ⟨rs1, imm, c, hf, e⟩
          show ∃ σ', _ ∧ MCorr σ' (m.userStep machineTable i len) ∧ _
          rw [userStep_plain ⟨h1, h2⟩ hno]
          refine plain_step n w hr hmip hi even code hdw ⟨h1, h2⟩ hrun fun p hp => ?_
          obtain ⟨hv, hal, ho | ⟨h8, hs, _⟩⟩ := data p hp
          · exact ⟨hv, hal, ho⟩
          · obtain ⟨rs1, imm, e, hform⟩ := access_shape hp h8
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
            exact absurd (e ▸ hc) (hno rs1 imm c hform)
      | csr op rd src num =>
        obtain ⟨hdw, hwide, _, _⟩ := decodeM_wide hd nofun
        rw [wide_fetch] at hwide
        have hdec := decode_csr σ2 hdw hd
        cases hill : csrWrites op src && csrReadOnly num with
        | true =>
          have := illegal_step n w hr hmip hi even code hwide hdec (csr_sail_illegal (hr.next (m.u.pc + 4)).2.1 hr.priv hill)
          unfold MState.csrStep
          simpa only [hill, ite_true] using this
        | false =>
          rcases ok with ok | ⟨r, wr, ht, hs⟩
          · rw [hill] at ok; cases ok
          · exact csr_step n w hr hmip hi even code hwide hdec ht hill hs
      | mret =>
        obtain ⟨_, hwide, he, _⟩ := decodeM_wide hd nofun
        rw [wide_fetch] at hwide
        exact mret_step n w hr hmip hi even code hwide (by rw [he rfl]; exact decode_mret σ2) ok
      | illegal =>
        obtain ⟨_, hwide, _, ho⟩ := decodeM_wide hd nofun
        rw [wide_fetch] at hwide
        exact illegal_step n w hr hmip hi even code hwide (decode_illegal _ σ2 (ho rfl)) rfl

/-! ## Runs, with the environment's inputs -/

/-- What Sail's platform does between two steps: `tick_clock`, then the lines. -/
noncomputable def sailInput (e : Inputs) : SailM Unit := do
  (List.range e.ticks).forM fun _ => tick_clock ()
  writeReg Register.sig_meip (BitVec.ofBool e.mei)
  writeReg Register.sig_msip (BitVec.ofBool e.msi)

/-- `k` steps of Sail's `try_step`, the inputs before each. -/
noncomputable def sailSteps (e : Nat → Inputs) (w : Bool) : Nat → SailM Unit
  | 0 => pure ()
  | k + 1 => do sailSteps e w k; sailInput (e k); let _ ← try_step k w

/-- The clock and the cycle counter after `n` ticks. -/
def _root_.RvLift.Isa.MState.tick (m : MState) (n : Nat) : MState :=
  { m with cell := fun
      | .mtime => m.cell .mtime + BitVec.ofNat 64 n
      | .mcycle => m.cell .mcycle + BitVec.ofNat 64 n
      | c => m.cell c }

theorem xreg_aside : ∀ j, xreg j ∉ cellRegs := by decide

theorem MCorr.of_cells {σ σ' : SState} {m m' : MState} (h : MCorr σ m) (hu : m'.u = m.u) (hp : m'.priv = m.priv)
    (hm : σ'.mem = σ.mem) (hr : ∀ r, r ∉ cellRegs → σ'.regs.get? r = σ.regs.get? r) (hc : ∀ c, Holds σ' (m'.cell c) c) : MCorr σ' m' := by
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_⟩, ?_, hc⟩
  · have := h.user.regs j hj
    rw [hu]; simp only [getX] at this ⊢
    rw [hr _ (xreg_aside j)]; exact this
  · rw [hu]; exact (hr _ (by decide)).trans h.user.pc
  · intro a; rw [hm, hu]; exact h.user.mem a
  · rw [hu]; exact h.user.running
  · rw [hp]; exact (hr _ (by decide)).trans h.priv

theorem get_two {σ : SState} {r1 r2 r : Register} (v1 : RegisterType r1) (v2 : RegisterType r2) (h1 : r1 ≠ r) (h2 : r2 ≠ r) :
    (setR (setR σ r1 v1) r2 v2).regs.get? r = σ.regs.get? r := (setR_other _ h2).trans (setR_other _ h1)

/-- One tick of Sail's clock. -/
theorem tick_sail {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) (hp : m.priv = .M) :
    ∃ σ', seq (tick_clock ()) σ = .ok () σ' ∧ MCorr σ' (m.tick 1) ∧ MRegion rs σ' := by
  have hpriv : σ.regs.get? Register.cur_privilege = some .Machine := by rw [hc.priv, hp]; rfl
  obtain ⟨x, hx, hcy, _⟩ := h.inhibit
  obtain ⟨y, _, hy, _, hm, _⟩ := h.filter
  have h1 : σ.regs.get? Register.mcycle = some (m.cell .mcycle) := hc.cells .mcycle
  have h2 : σ.regs.get? Register.mtime = some (m.cell .mtime) := hc.cells .mtime
  refine ⟨setR (setR σ .mcycle (m.cell .mcycle + 1)) .mtime (m.cell .mtime + 1), ?_, ?_,
    (h.set (r := .mcycle) _ (by decide) (by decide)).set (r := .mtime) _ (by decide) (by decide)⟩
  · refine eq_of_wp ?_
    unfold tick_clock clint_tick_clock
    walk [hcy, show counter_priv_filter_bit y .Machine = 0#1 from hm] unfolding [should_inc_mcycle]
    exact ⟨rfl, rfl⟩
  · refine hc.of_cells rfl rfl rfl (fun r hr => ?_) fun c => ?_
    · exact get_two _ _ (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
    · by_cases e1 : c = .mtime
      · subst e1; exact setR_same _ _ _
      by_cases e2 : c = .mcycle
      · subst e2; exact (setR_other _ (by decide)).trans (setR_same _ _ _)
      have : (m.tick 1).cell c = m.cell c := by cases c <;> first | rfl | exact absurd rfl e1 | exact absurd rfl e2
      rw [this]
      exact (hc.cells c).of_get (get_two _ _ (fun e => e2 (cellReg_inj (c := .mcycle) (c' := c) e).symm)
        (fun e => e1 (cellReg_inj (c := .mtime) (c' := c) e).symm))

theorem ticks_sail {rs} : ∀ (l : List Nat) (σ : SState) (m : MState), MRegion rs σ → MCorr σ m → m.priv = .M →
    ∃ σ', seq (l.forM fun _ => tick_clock ()) σ = .ok () σ' ∧ MCorr σ' (m.tick l.length) ∧ MRegion rs σ'
  | [], σ, m, h, hc, _ => ⟨σ, rfl, by
      have : m.tick 0 = m := by
        unfold MState.tick
        cases m; congr 1; funext c; cases c <;> first | rfl | exact BitVec.add_zero _
      exact this.symm ▸ hc, h⟩
  | _ :: l, σ, m, h, hc, hp => by
    obtain ⟨σ1, h1, hc1, hr1⟩ := tick_sail h hc hp
    obtain ⟨σ2, h2, hc2, hr2⟩ := ticks_sail l σ1 (m.tick 1) hr1 hc1 hp
    refine ⟨σ2, ?_, ?_, hr2⟩
    · simp only [List.forM, bind, seq_freeBind, EStateM.bind, h1]; exact h2
    · have : ∀ n, (m.tick 1).tick n = m.tick (n + 1) := by
        intro n; unfold MState.tick
        congr 1; funext c
        cases c <;> first | rfl | (simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 n])
      rw [List.length_cons, ← this]; exact hc2

theorem ofBool_word (b : Bool) : Isa.bit b = (BitVec.ofBool b).setWidth 64 := by cases b <;> rfl

/-- **The environment's inputs are Sail's**: ticks of the clock, then the two lines. -/
theorem input_sail {rs} {σ : SState} {m : MState} (e : Inputs) (h : MRegion rs σ) (hc : MCorr σ m) (hp : m.priv = .M) :
    ∃ σ', seq (sailInput e) σ = .ok () σ' ∧ MCorr σ' (m.input e) ∧ MRegion rs σ' := by
  obtain ⟨σ1, h1, hc1, hr1⟩ := ticks_sail (List.range e.ticks) σ m h hc hp
  rw [List.length_range] at hc1
  refine ⟨setR (setR σ1 .sig_meip (BitVec.ofBool e.mei)) .sig_msip (BitVec.ofBool e.msi), ?_, ?_,
    (hr1.set (r := .sig_meip) _ (by decide) (by decide)).set (r := .sig_msip) _ (by decide) (by decide)⟩
  · refine eq_of_wp ?_
    unfold sailInput
    refine wp_bind (wp_ok h1 ?_)
    walk []
    exact ⟨rfl, rfl⟩
  · refine hc1.of_cells rfl rfl rfl (fun r hr => ?_) fun c => ?_
    · exact get_two _ _ (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
    · by_cases e1 : c = .msiLine
      · subst e1; exact ⟨_, setR_same _ _ _, ofBool_word _⟩
      by_cases e2 : c = .meiLine
      · subst e2; exact ⟨_, (setR_other _ (by decide)).trans (setR_same _ _ _), ofBool_word _⟩
      have : (m.input e).cell c = (m.tick e.ticks).cell c := by cases c <;> first | rfl | exact absurd rfl e1 | exact absurd rfl e2
      rw [this]
      exact (hc1.cells c).of_get (get_two _ _ (fun e => e2 (cellReg_inj (c := .meiLine) (c' := c) e).symm)
        (fun e => e1 (cellReg_inj (c := .msiLine) (c' := c) e).symm))

/-- **A run with interrupts is Sail's run**, for every log of inputs. `MStepOk` asks for machine mode at each step, so a
run stops at the state an `mret` into a lower mode ends in: that `mret` is covered, the next step is not. -/
theorem mrun_is_sail (rs : List PMA_Region) (σ : SState) (m : MState) (e : Nat → Inputs) (w : Bool) (h : MRegion rs σ) (hc : MCorr σ m) :
    ∀ k : Nat, (∀ j < k, MStepOk rs machineTable ((MState.steps machineTable e j m).input (e j))) →
      ∃ σ', seq (sailSteps e w k) σ = .ok () σ' ∧ MCorr σ' (MState.steps machineTable e k m) ∧ MRegion rs σ'
  | 0, _ => ⟨σ, rfl, hc, h⟩
  | k + 1, ok => by
    obtain ⟨σ1, h1, hc1, hr1⟩ := mrun_is_sail rs σ m e w h hc k fun j hj => ok j (Nat.lt_succ_of_lt hj)
    have okk := ok k (Nat.lt_succ_self k)
    obtain ⟨σ2, h2, hc2, hr2⟩ := input_sail (e k) hr1 hc1 okk.1
    obtain ⟨σ3, h3, hc3, hr3⟩ := mstep_is_sail rs σ2 _ k w hr2 hc2 okk
    refine ⟨σ3, ?_, hc3, hr3⟩
    simp only [sailSteps, bind, seq_freeBind, EStateM.bind, h1, h2, h3]
    rfl

end RvLift.SailBridge

#assert_std_axioms RvLift.SailBridge.mstep_is_sail RvLift.SailBridge.mrun_is_sail
