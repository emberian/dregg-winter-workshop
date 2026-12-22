import SailBridge.PTermRead

/-!
# What the model reads about a bare-metal hart

`currentlyEnabled` of the extensions the privileged code asks about, from `misa`; the names of the CSRs its callbacks take.
`mwalk` is `walk` with these.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

section
variable {σ : SState} {x : BitVec 64}

theorem off_smdbltrp : seq (currentlyEnabled .Ext_Smdbltrp) σ = .ok false σ := by unfold currentlyEnabled hartSupports; rfl
theorem off_ssdbltrp : seq (currentlyEnabled .Ext_Ssdbltrp) σ = .ok false σ := by unfold currentlyEnabled hartSupports; rfl
theorem off_sscofpmf : seq (currentlyEnabled .Ext_Sscofpmf) σ = .ok false σ := by unfold currentlyEnabled hartSupports; rfl
theorem on_zicsr : seq (currentlyEnabled .Ext_Zicsr) σ = .ok true σ := by unfold currentlyEnabled hartSupports; rfl
theorem on_zicntr : seq (currentlyEnabled .Ext_Zicntr) σ = .ok true σ := by
  refine eq_of_wp ?_; unfold currentlyEnabled; walk [@on_zicsr]; exact ⟨rfl, rfl⟩

variable (hx : σ.regs.get? Register.misa = some x)
include hx
theorem on_U (u : _get_Misa_U x = 1#1) : seq (currentlyEnabled .Ext_U) σ = .ok true σ := by
  refine eq_of_wp ?_; unfold currentlyEnabled; walk [u, @on_zicsr]; exact ⟨by simp [u], rfl⟩
theorem on_S (s : _get_Misa_S x = 1#1) (u : _get_Misa_U x = 1#1) : seq (currentlyEnabled .Ext_S) σ = .ok true σ := by
  refine eq_of_wp ?_; unfold currentlyEnabled; walk [s, u, @on_U, @on_zicsr]; exact ⟨by simp [s], rfl⟩
theorem on_Sv39 (s : _get_Misa_S x = 1#1) (u : _get_Misa_U x = 1#1) : seq (currentlyEnabled .Ext_Sv39) σ = .ok true σ := by
  refine eq_of_wp ?_; unfold currentlyEnabled; walk [@on_S]; exact ⟨rfl, rfl⟩
theorem off_Sv32 (s : _get_Misa_S x = 1#1) (u : _get_Misa_U x = 1#1) : seq (currentlyEnabled .Ext_Sv32) σ = .ok false σ := by
  refine eq_of_wp ?_; unfold currentlyEnabled; walk [@on_S]; exact ⟨by unfold hartSupports; rfl, rfl⟩
theorem on_H (h : _get_Misa_H x = 1#1) (i : _get_Misa_I x = 1#1) (s : _get_Misa_S x = 1#1) (u : _get_Misa_U x = 1#1) :
    seq (currentlyEnabled .Ext_H) σ = .ok true σ := by
  refine eq_of_wp ?_; unfold currentlyEnabled; walk [h, i, @on_S, @on_Sv39, @off_Sv32]; exact ⟨by simp [h, i], rfl⟩
theorem on_Sstc (s : _get_Misa_S x = 1#1) (u : _get_Misa_U x = 1#1) : seq (currentlyEnabled .Ext_Sstc) σ = .ok true σ := by
  refine eq_of_wp ?_; unfold currentlyEnabled; walk [@on_S, @on_zicsr]; exact ⟨rfl, rfl⟩
theorem on_Zca (c : _get_Misa_C x = 1#1) : seq (currentlyEnabled .Ext_Zca) σ = .ok true σ := zcaOn_of_misa hx c
theorem vm_supported (s : _get_Misa_S x = 1#1) (u : _get_Misa_U x = 1#1) : seq (virtual_memory_supported ()) σ = .ok true σ := by
  refine eq_of_wp ?_; unfold virtual_memory_supported; walk [@on_Sv39, @off_Sv32]; exact ⟨rfl, rfl⟩
end

section
variable {σ : SState}
theorem name_mstatus : seq (csr_name_map_backwards "mstatus") σ = .ok 0x300#12 σ := by unfold csr_name_map_backwards; rfl
theorem name_mstatush : seq (csr_name_map_backwards "mstatush") σ = .ok 0x310#12 σ := by unfold csr_name_map_backwards; rfl
theorem name_mcause : seq (csr_name_map_backwards "mcause") σ = .ok 0x342#12 σ := by unfold csr_name_map_backwards; rfl
theorem name_mtval : seq (csr_name_map_backwards "mtval") σ = .ok 0x343#12 σ := by unfold csr_name_map_backwards; rfl
theorem name_mepc : seq (csr_name_map_backwards "mepc") σ = .ok 0x341#12 σ := by unfold csr_name_map_backwards; rfl
theorem name_mtval2 : seq (csr_name_map_backwards "mtval2") σ = .ok 0x34B#12 σ := by unfold csr_name_map_backwards; rfl
theorem name_mtinst : seq (csr_name_map_backwards "mtinst") σ = .ok 0x34A#12 σ := by unfold csr_name_map_backwards; rfl
theorem name_mip : seq (csr_name_map_backwards "mip") σ = .ok 0x344#12 σ := by unfold csr_name_map_backwards; rfl
theorem clear_mcontrol6 : seq (clear_mcontrol6_matches ()) σ = .ok () σ := by
  unfold clear_mcontrol6_matches; sail_nf [sdtrig_off]
theorem itrigger_none (i p q) : seq (match_itrigger_triggers i p q) σ = .ok () σ := by
  unfold match_itrigger_triggers; sail_nf [sdtrig_off]
theorem etrigger_none (i p q) : seq (match_etrigger_triggers i p q) σ = .ok () σ := by
  unfold match_etrigger_triggers; sail_nf [sdtrig_off]
end

syntax "mwalk" "[" term,* "]" ("unfolding" "[" ident,* "]")? : tactic
macro_rules
  | `(tactic| mwalk [$ts,*]) => `(tactic| mwalk [$ts,*] unfolding [read_mstatus])
  | `(tactic| mwalk [$ts,*] unfolding [$us,*]) => `(tactic| walk [@off_smdbltrp, @off_ssdbltrp, @off_sscofpmf, @on_zicsr, @on_zicntr, @on_U,
      @on_S, @on_H, @on_Sstc, @on_Zca, @vm_supported, @sdtrig_off, @in_virtual, icount, @clear_mcontrol6, @itrigger_none, @etrigger_none,
      @name_mstatus, @name_mstatush, @name_mcause, @name_mtval, @name_mepc, @name_mtval2, @name_mtinst, @name_mip, $ts,*] unfolding [read_mstatus, $us,*])

/-- The hart's configuration and the cells' registers, as hypotheses for `walk`. -/
theorem MCorr.regs {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) :
    bits 1 1 (m.cell .mtvec) = 0 ∧ m.cell .mhartid = 0 := by
  obtain ⟨v, h1, h2⟩ := h.tvec
  have := hc.cells .mtvec
  have h3 := hc.cells .mhartid
  simp only [Holds] at this h3
  rw [h1] at this; rw [h.hart] at h3
  exact ⟨Option.some.inj this ▸ h2, (Option.some.inj h3).symm⟩

end RvLift.SailBridge
