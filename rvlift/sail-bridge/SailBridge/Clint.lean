import SailBridge.CsrSail

/-!
# The timer's registers, loaded and stored

`clint_ld`, `clint_sd`: an 8-byte load or store at `mtimecmp` or `mtime` (`clintCell`), where the platform's map is readable and
writable, reads or writes the register; the walk is the one of a load or store of memory up to the device test.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

/-- An 8-byte access at a CLINT register, in a region of the map that is readable and writable. -/
def ClintAccess (rs : List PMA_Region) (a : Word) (n : Nat) : Prop :=
  n = 8 ∧ (clintCell a).isSome ∧
    ∃ r, matching_pma_region rs (.Physaddr a) 8 = some r ∧ r.attributes.readable = true ∧ r.attributes.writable = true

theorem clintCell_cases {a : Word} {c : Cell} (h : clintCell a = some c) :
    (a = 0x2004000#64 ∧ c = .mtimecmp) ∨ (a = 0x200bff8#64 ∧ c = .mtime) := by
  unfold clintCell at h
  split at h
  · rename_i e; cases h; exact .inl ⟨e, rfl⟩
  · split at h
    · rename_i e; cases h; exact .inr ⟨e, rfl⟩
    · cases h

theorem clint_check {rs} {σ : SState} (h : Hart rs σ) {a : Word} {c : Cell} (hc : clintCell a = some c) (hr : ClintAccess rs a 8)
    {acc} (hacc : acc = .Load .Data ∨ acc = .Store .Data) :
    seq (check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) 8 false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
  obtain ⟨_, _, r, hr, hrd, hwr⟩ := hr
  have hal : is_aligned_paddr (.Physaddr a) 8 = true := by
    rcases clintCell_cases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hp : seq (pmaCheck (.Physaddr a) 8 acc .PBMT_PMA false) σ = .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
    unfold pmaCheck
    rcases hacc with rfl | rfl <;>
      sail_nf [readReg_eq h.pma, hr, hrd, hwr, hal, override_PMA, mag_pma_check, is_mag_applicable_access]
  unfold check_pma_with_pmp_priority
  sail_nf [hp]

theorem in_clint {σ : SState} (hh : σ.regs.get? Register.mhartid = some 0) {a : Word} {c : Cell} (hc : clintCell a = some c) :
    seq (within_clint (.Physaddr a) 8) σ = .ok true σ := by
  refine eq_of_wp ?_
  unfold within_clint
  rcases clintCell_cases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (walk []; exact ⟨by decide +kernel, rfl⟩)

theorem clint_read {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) {a : Word} {c : Cell} (ha : clintCell a = some c) :
    seq (within_mmio_readable (.Physaddr a) 8) σ = .ok true σ ∧
      seq (mmio_read (.Load .Data) (.Physaddr a) 8) σ = .ok (.Ok (m.cell c)) σ := by
  have hw := in_clint h.hart ha
  have hh := h.hart
  have h1 : σ.regs.get? Register.mtimecmp = some (m.cell .mtimecmp) := hc.cells .mtimecmp
  have h2 : σ.regs.get? Register.mtime = some (m.cell .mtime) := hc.cells .mtime
  constructor
  · refine eq_of_wp ?_
    unfold within_mmio_readable
    walk [hw]
    exact ⟨rfl, rfl⟩
  · refine eq_of_wp ?_
    unfold mmio_read
    walk [hw]
    unfold clint_load
    rcases clintCell_cases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (walk []; exact ⟨by simp [zero_extend, Sail.BitVec.zeroExtend], rfl⟩)

theorem clint_write {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) {a : Word} {c : Cell} (ha : clintCell a = some c)
    (v : BitVec 64) : seq (within_mmio_writable (.Physaddr a) 8) σ = .ok true σ ∧
      seq (mmio_write (.Physaddr a) 8 v) σ = .ok (.Ok true) (setC c v σ) := by
  have hw := in_clint h.hart ha
  have hh := h.hart
  constructor
  · refine eq_of_wp ?_
    unfold within_mmio_writable
    walk [hw]
    exact ⟨rfl, rfl⟩
  · refine eq_of_wp ?_
    unfold mmio_write
    walk [hw]
    unfold clint_store
    rcases clintCell_cases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (walk []; exact ⟨rfl, by simp [zero_extend, Sail.BitVec.zeroExtend, setC]⟩)

/-- What the checks and the device say about an access of 8 bytes at a device register. -/
structure Device (σ : SState) (a : BitVec 64) (acc : MemoryAccessType mem_payload) : Prop where
  priv : σ.regs.get? Register.cur_privilege = some .Machine
  complete : Complete σ
  aligned : is_aligned_vaddr (.Virtaddr a) 8 = true
  check : seq (check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) 8 false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ
  pmp : seq (pmpCheck (.Physaddr a) 8 acc .Machine) σ = .ok none σ

/-- The mode and the pointer masking of a machine-mode access. -/
def machineAccess : AccessInfo := { eff_privilege := .Machine, pmlen := 0, as_guest := false }

theorem device_vread {σ : SState} {a w : BitVec 64} (h : Device σ a (.Load .Data))
    (hin : seq (within_mmio_readable (.Physaddr a) 8) σ = .ok true σ) (hrd : seq (mmio_read (.Load .Data) (.Physaddr a) 8) σ = .ok (.Ok w) σ) :
    seq (vmem_read_addr (.Virtaddr a) 8 (.Load .Data) machineAccess false false false) σ = .ok (.Ok w) σ := by
  unfold machineAccess
  sail_nf [h.aligned, h.check, h.pmp, hin, hrd, readReg_eq h.priv, readReg_complete h.complete]

theorem device_vwrite {σ σ' : SState} {a v : BitVec 64} (h : Device σ a (.Store .Data))
    (hin : seq (within_mmio_writable (.Physaddr a) 8) σ = .ok true σ) (hwr : seq (mmio_write (.Physaddr a) 8 v) σ = .ok (.Ok true) σ')
    (hp' : σ'.regs.get? Register.cur_privilege = some .Machine) :
    seq (vmem_write_addr (.Virtaddr a) 8 v (.Store .Data) machineAccess false false false) σ = .ok (.Ok true) σ' := by
  unfold machineAccess
  sail_nf [h.aligned, h.check, h.pmp, hin, hwr, readReg_eq h.priv, readReg_complete h.complete]

/-- The effective address of a machine-mode access without pointer masking. -/
theorem data_addr {σ : SState} {s : State} (hA : Agrees σ s) (hp : σ.regs.get? Register.cur_privilege = some .Machine) (hC : Complete σ)
    (rs1 : Reg) (o : BitVec 64) (acc) (n : Nat) :
    seq (get_transformed_data_addr (.Regidx (rbits rs1)) o acc machineAccess n) σ = .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg rs1 + o))) σ := by
  unfold machineAccess
  sail_nf [rX_bits_eq σ s hA, readReg_eq hp, readReg_complete hC]

theorem access_info {σ : SState} (hp : σ.regs.get? Register.cur_privilege = some .Machine) (hv : NoMprv σ)
    (hs : ∃ c, σ.regs.get? Register.mseccfg = some c ∧ _get_Seccfg_PMM c = 0#2) {acc} (hacc : acc = .Load .Data ∨ acc = .Store .Data) :
    seq (default_access_info acc) σ = .ok machineAccess σ := by
  obtain ⟨mst, hmst, hmprv⟩ := hv
  obtain ⟨sec, hsec, hpmm⟩ := hs
  unfold machineAccess
  rcases hacc with rfl | rfl <;> sail_nf [readReg_eq hp, readReg_eq hmst, hmprv, readReg_eq hsec, hpmm]

theorem clint_ld {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) (hp : m.priv = .M) (hv : NoMprv σ) {rs1 rd : Reg}
    {imm : BitVec 12} {c : Cell} (ha : clintCell (m.u.reg rs1 + imm.signExtend 64) = some c)
    (hr : ClintAccess rs (m.u.reg rs1 + imm.signExtend 64) 8) :
    seq (execute (sailOf (.load .ld rd rs1 imm))) σ = .ok RETIRE_SUCCESS (setX σ rd (m.cell c)) := by
  have hpriv : σ.regs.get? Register.cur_privilege = some .Machine := by rw [hc.priv, hp]; rfl
  have hH := h.hartOk hpriv
  obtain ⟨hin, hrd⟩ := clint_read h hc ha
  have hi := access_info hpriv hv h.mseccfg (.inl rfl)
  have hal : is_aligned_vaddr (.Virtaddr (m.u.reg rs1 + imm.signExtend 64)) 8 = true := by
    rcases clintCell_cases ha with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
  have hvr := device_vread ⟨hpriv, h.complete, hal, clint_check hH ha hr (.inl rfl), pmpOk hH _ _ _⟩ hin hrd
  have hda := data_addr hc.user.regs hpriv h.complete rs1 (imm.signExtend 64) (.Load .Data) 8
  have hx := fun τ => wX_bits_eq τ rd
  show seq (execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false 8) σ = _
  refine eq_of_wp ?_
  unfold execute_LOAD
  walk [hi, hda, hvr, hx] unfolding [vmem_read, vmem_read_explicit]
  exact ⟨rfl, by simp [extend_value, sign_extend, Sail.BitVec.signExtend]⟩

theorem clint_sd {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) (hp : m.priv = .M) (hv : NoMprv σ) {rs1 rs2 : Reg}
    {imm : BitVec 12} {c : Cell} (ha : clintCell (m.u.reg rs1 + imm.signExtend 64) = some c)
    (hr : ClintAccess rs (m.u.reg rs1 + imm.signExtend 64) 8) :
    seq (execute (sailOf (.store .sd rs1 rs2 imm))) σ = .ok RETIRE_SUCCESS (setC c (m.u.reg rs2) σ) := by
  have hpriv : σ.regs.get? Register.cur_privilege = some .Machine := by rw [hc.priv, hp]; rfl
  have hH := h.hartOk hpriv
  have hfull : (Sail.BitVec.extractLsb (m.u.reg rs2) (((8 : Nat) *i (8 : Nat)) -i 1).toNat 0 : BitVec 64) = m.u.reg rs2 := extract_all _
  obtain ⟨hin, hwr⟩ := clint_write h hc ha (Sail.BitVec.extractLsb (m.u.reg rs2) (((8 : Nat) *i (8 : Nat)) -i 1).toNat 0)
  have hi := access_info hpriv hv h.mseccfg (.inr rfl)
  have hal : is_aligned_vaddr (.Virtaddr (m.u.reg rs1 + imm.signExtend 64)) 8 = true := by
    rcases clintCell_cases ha with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
  have hvw := device_vwrite ⟨hpriv, h.complete, hal, clint_check hH ha hr (.inr rfl), pmpOk hH _ _ _⟩ hin hwr
    ((get_setC _ _ (by decide)).trans hpriv)
  have hda := data_addr hc.user.regs hpriv h.complete rs1 (imm.signExtend 64) (.Store .Data) 8
  have hx := rX_bits_eq σ m.u hc.user.regs
  show seq (execute_STORE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) 8) σ = _
  refine eq_of_wp ?_
  unfold execute_STORE
  walk [hi, hda, hvw, hx] unfolding [vmem_write, vmem_write_explicit]
  exact ⟨rfl, congrArg (setC c · σ) hfull⟩

end RvLift.SailBridge
