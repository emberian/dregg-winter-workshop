import SailBridge.Fetch

/-! # The parts of Sail's `try_step` around `execute`, in a machine-mode region -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

/-! ## What a register write keeps -/

theorem Complete.set {σ : SState} (h : Complete σ) (r : Register) (v : RegisterType r) : Complete (setR σ r v) := by
  intro r'
  by_cases e : r = r'
  · subst e; rw [setR_same]; rfl
  · rw [setR_other v e]; exact h r'

/-- The registers a hart and a region constrain. -/
def hartRegs : List Register :=
  [.cur_privilege, .mseccfg, .misa, .hart_state, .elp, .written_trigger_index, .pmpcfg_n, .pma_regions, .htif_tohost_base]
def regionRegs : List Register := .mstatus :: hartRegs

theorem Hart.congr {rs} {σ σ' : SState} (h : Hart rs σ) (hr : ∀ r ∈ hartRegs, σ'.regs.get? r = σ.regs.get? r)
    (hC : Complete σ') : Hart rs σ' where
  priv := (hr _ (by decide)).trans h.priv
  mseccfg := by rw [hr _ (by decide)]; exact h.mseccfg
  misa := by rw [hr _ (by decide)]; exact h.misa
  active := (hr _ (by decide)).trans h.active
  elp := (hr _ (by decide)).trans h.elp
  trigger := (hr _ (by decide)).trans h.trigger
  pmp := by rw [hr _ (by decide)]; exact h.pmp
  pma := (hr _ (by decide)).trans h.pma
  htif := (hr _ (by decide)).trans h.htif
  complete := hC

theorem Hart.set {rs} {σ : SState} (h : Hart rs σ) {r : Register} (v : RegisterType r) (hr : r ∉ hartRegs) :
    Hart rs (setR σ r v) :=
  h.congr (fun r' h' => setR_other v fun e => hr (e ▸ h')) (h.complete.set r v)

theorem Region.congr {rs} {σ σ' : SState} (h : Region rs σ) (hr : ∀ r ∈ regionRegs, σ'.regs.get? r = σ.regs.get? r)
    (hC : Complete σ') : Region rs σ' where
  toHart := h.toHart.congr (fun r hm => hr r (List.mem_cons_of_mem _ hm)) hC
  mstatus := by rw [hr _ (by decide)]; exact h.mstatus

theorem Region.set {rs} {σ : SState} (h : Region rs σ) {r : Register} (v : RegisterType r) (hr : r ∉ regionRegs) :
    Region rs (setR σ r v) :=
  h.congr (fun r' h' => setR_other v fun e => hr (e ▸ h')) (h.complete.set r v)

/-- An instruction's frame keeps completeness. -/
theorem Complete.frame {σ σ' : SState} {t : State} (h : Complete σ) (hf : Frame σ σ') (ha : Agrees σ' t)
    {p : BitVec 64} (hn : σ'.regs.get? Register.nextPC = some p) : Complete σ' := fun r => by
  · by_cases e : r = .nextPC
    · subst e; rw [hn]; rfl
    · by_cases hx : ∃ j, j ≠ 0 ∧ r = xreg j
      · obtain ⟨j, hj, e⟩ := hx; subst e
        have := ha j hj
        simp only [getX] at this
        cases hg : σ'.regs.get? (xreg j) with
        | none => rw [hg] at this; cases this
        | some _ => rfl
      · rw [hf r e fun j ej => hx ?_]
        · exact h r
        · by_cases hj : j = 0
          · subst hj; exact ⟨1, by decide, ej⟩
          · exact ⟨j, hj, ej⟩

/-- An instruction's frame keeps the region. -/
theorem Region.frame {rs} {σ σ' : SState} {t : State} (h : Region rs σ) (hf : Frame σ σ') (ha : Agrees σ' t)
    {p : BitVec 64} (hn : σ'.regs.get? Register.nextPC = some p) : Region rs σ' := by
  refine h.congr (fun r hr => hf r ?_ ?_) (h.complete.frame hf ha hn)
  · intro e; subst e; revert hr; decide
  · intro j e; subst e; revert hr j; decide

/-- Writing a register that is neither the pc nor an integer register keeps the correspondence. -/
theorem Corr.set {σ : SState} {s : State} (h : Corr σ s) {r : Register} (v : RegisterType r) (hp : r ≠ .PC)
    (hx : ∀ j, r ≠ xreg j) : Corr (setR σ r v) s :=
  ⟨agrees_insert_other h.regs hx v, (setR_other v hp).trans h.pc, h.mem, h.running⟩

/-! ## Before `execute` -/

theorem reads_mipName {σ : SState} : Reads (csr_name_map_backwards "mip") σ := by
  refine ⟨0x344#12, ?_⟩
  unfold csr_name_map_backwards; rfl

/-- **The interrupt lines**: `update_mip` recomputes `mip` and changes nothing else. -/
theorem updateMip {σ : SState} (hC : Complete σ) : ∃ v, seq (update_mip ()) σ = .ok () (setR σ .mip v) := by
  suffices h : Wp (update_mip ()) σ fun _ σ' => ∃ v, σ' = setR σ .mip v by
    obtain ⟨_, _, h1, v, h2⟩ := h; subst h2; exact ⟨v, h1⟩
  unfold update_mip get_mtime get_hart_mtimecmp machine_software_interrupt_pending clint_get_mtime clint_get_hart_mtimecmp
    clint_machine_software_interrupt_pending sig_machine_software_interrupt_pending read_henvcfg
  iterate 9 (refine wp_bind (wp_reads (by reads hC [reads_Sstc hC, reads_H hC, reads_mask hC _]) fun _ => ?_))
  refine wp_bind (wp_write ?_)
  have hC' := hC.set .mip ‹_›
  refine wp_reads ?_ fun _ => ⟨_, rfl⟩
  reads hC' [reads_mipName, reads_mipRead hC']

/-- `minstret`'s gate for this step. -/
theorem reads_inc {σ : SState} (hC : Complete σ) (p) : Reads (should_inc_minstret p) σ := by
  unfold should_inc_minstret; reads hC

/-- **No interrupt is taken** in machine mode with `mstatus.MIE = 0`, whatever is pending or enabled. -/
theorem noInterrupt {rs} {σ : SState} (h : Region rs σ) : seq (dispatchInterrupt .Machine) σ = .ok none σ := by
  have hC := h.complete
  obtain ⟨m, hm, hmie, _⟩ := h.mstatus
  have hp : seq (getPendingSet .Machine) σ = .ok none σ := by
    suffices hw : Wp (getPendingSet .Machine) σ fun a σ' => a = none ∧ σ' = σ by
      obtain ⟨a, σ', h1, h2, h3⟩ := hw; subst h2 h3; exact h1
    unfold getPendingSet
    refine wp_bind (wp_reads (reads_reg hC _) fun _ => ?_)
    split
    · exact wp_pure ⟨rfl, rfl⟩
    · refine wp_bind (wp_reads (reads_S hC) fun _ => ?_)
      split
      all_goals
      refine wp_bind (wp_reads (by reads hC) fun _ => ?_)
      refine wp_bind (wp_reads (reads_H hC) fun _ => ?_)
      split
      all_goals
      refine wp_bind (wp_reads (by reads hC) fun _ => ?_)
      refine wp_bind (wp_reads (reads_mipRead hC) fun _ => ?_)
      refine wp_bind (wp_reads (reads_reg hC _) fun _ => ?_)
      refine wp_bind (wp_pure ?_)
      refine wp_bind (wp_ok (a := false) (σ' := σ) ?_ ?_)
      · sail_nf [readReg_eq hm, hmie]
      refine wp_bind (wp_ok (a := false) (σ' := σ) ?_ ?_)
      · sail_nf []
      refine wp_bind (wp_ok (a := false) (σ' := σ) ?_ ?_)
      · sail_nf []
      exact wp_pure ⟨rfl, rfl⟩
  unfold dispatchInterrupt
  simp only [bind, seq_freeBind, EStateM.bind, hp]; rfl

/-! ## After `execute` -/

theorem clearIndex (σ : SState) : seq (clear_written_event_index ()) σ = .ok () (setR σ .written_event_index none) :=
  writeReg_eq _ _ _

theorem updateTriggers {rs} {σ : SState} (h : Hart rs σ) : seq (update_triggers ()) σ = .ok () σ := by
  unfold update_triggers
  sail_nf [sdtrig_off, readReg_eq h.trigger, is_none]

theorem icount (σ : SState) (p b) : seq (match_icount_triggers p b) σ = .ok () σ := by
  unfold match_icount_triggers
  sail_nf [sdtrig_off]

end RvLift.SailBridge
