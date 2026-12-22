import SailBridge.TableIrq

/-!
# The CSRs of a bare-metal program, derived from Sail

For each number of the table: machine mode may access it, what `read_CSR` returns, and the cells `write_CSR` writes, with the
model's legalisation of the value in the terms.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

def ReadIs (num : BitVec 12) (t : PTerm) : Prop :=
  ∀ (rs : List PMA_Region) (σ : SState) (m : MState) (x : Word), MRegion rs σ → MCorr σ m → m.priv = .M →
    seq (read_CSR num) σ = .ok (t.eval m x) σ

/-- A write to `minstret` also stops this instruction's own count. -/
def WriteIs (num : BitVec 12) (w : Writes) : Prop :=
  ∀ (rs : List PMA_Region) (σ : SState) (m : MState) (x : Word), MRegion rs σ → MCorr σ m → m.priv = .M →
    Wp (write_CSR num x) σ fun r τ => (∃ f, r = .Ok f) ∧
      τ = if num = 0xb02 then setR (Writes.sail w m x σ) .minstret_increment false else Writes.sail w m x σ

theorem extract_all (x : BitVec 64) : (Sail.BitVec.extractLsb x 63 0 : BitVec 64) = x := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
theorem cast_64 : ((64 : Nat) : Int) = 64 := rfl
theorem no_zicfilp : hartSupports .Ext_Zicfilp = false := by unfold hartSupports; rfl
theorem on_zca : hartSupports .Ext_Zca = true := by unfold hartSupports; rfl
theorem setBits_word (a v : Word) : setBits 63 0 a v = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [setBits_getLsbD _ _ _ _ _ h, ite_eq_left (by omega)]; rfl

/-- The normal form of a CSR's word. -/
macro "csr_nf" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| field_nf [cast_64, extract_all, setBits_word, BitVec.setWidth_eq, no_zicfilp, $ls,*])

syntax "read_csr" "[" term,* "]" "[" Lean.Parser.Tactic.simpLemma,* "]" "unfolding" "[" ident,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| read_csr [$ts,*] [$ls,*] unfolding [$us,*]) => `(tactic| (
    intro rs σ m x h hc hp
    hyps h hc hp
    refine eq_of_wp ?_
    unfold read_CSR
    mwalk [$ts,*] unfolding [$us,*]
    refine ⟨Eq.symm ?_, rfl⟩
    csr_nf [$ls,*]
    read_term))

syntax "write_csr" "[" term,* "]" "[" Lean.Parser.Tactic.simpLemma,* "]" "unfolding" "[" ident,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| write_csr [$ts,*] [$ls,*] unfolding [$us,*]) => `(tactic| (
    intro rs σ m x h hc hp
    hyps h hc hp
    irq_hyps h hc
    unfold write_CSR
    mwalk [$ts,*] unfolding [$us,*]
    refine ⟨⟨_, rfl⟩, Eq.symm ?_⟩
    csr_nf [$ls,*]
    read_writes))

derive_term mstatusRead : PTerm := T => ReadIs 0x300 T by read_csr [] [] unfolding []
derive_term misaRead : PTerm := T => ReadIs 0x301 T by read_csr [show σ.regs.get? Register.misa = some (m.cell .misa) from MCorr.cells hc .misa] [] unfolding []
derive_term mieRead : PTerm := T => ReadIs 0x304 T by read_csr [] [] unfolding []
derive_term mtvecRead : PTerm := T => ReadIs 0x305 T by read_csr [] [] unfolding [get_mtvec]
derive_term mscratchRead : PTerm := T => ReadIs 0x340 T by read_csr [] [] unfolding []
derive_term mepcRead : PTerm := T => ReadIs 0x341 T by read_csr [] [] unfolding [get_xepc, align_pc]
derive_term mcauseRead : PTerm := T => ReadIs 0x342 T by read_csr [] [] unfolding []
derive_term mtvalRead : PTerm := T => ReadIs 0x343 T by read_csr [] [] unfolding []
derive_term mipKept : PTerm := T => ReadIs 0x344 T by read_csr [] [] unfolding [read_mip]
derive_term mtinstRead : PTerm := T => ReadIs 0x34A T by read_csr [] [] unfolding []
derive_term mtval2Read : PTerm := T => ReadIs 0x34B T by read_csr [] [] unfolding []
derive_term mcycleRead : PTerm := T => ReadIs 0xB00 T by read_csr [] [] unfolding []
derive_term minstretRead : PTerm := T => ReadIs 0xB02 T by read_csr [] [] unfolding []
derive_term mhartidRead : PTerm := T => ReadIs 0xF14 T by read_csr [show σ.regs.get? Register.mhartid = some (m.cell .mhartid) from MCorr.cells hc .mhartid] [] unfolding []

/-! ## Writes -/

/-- The nominal mode a write of `MPP` leaves: the reserved 2 becomes user mode. -/
theorem nominal_eq {σ : SState} {xm v : BitVec 64} {p : BitVec 2} (hx : σ.regs.get? Register.misa = some xm) (s : _get_Misa_S xm = 1#1)
    (u : _get_Misa_U xm = 1#1) : seq (legalize_nominal_privLevel (_get_Mstatus_MPP v) p) σ =
      .ok (if _get_Mstatus_MPP v = 2#2 then 0#2 else _get_Mstatus_MPP v) σ := by
  generalize _get_Mstatus_MPP v = a
  have : a = 0#2 ∨ a = 1#2 ∨ a = 2#2 ∨ a = 3#2 := by revert a; decide
  refine eq_of_wp ?_
  unfold legalize_nominal_privLevel
  rcases this with rfl | rfl | rfl | rfl <;>
    walk [@on_U, @on_S] unfolding [have_nominal_privLevel, lowest_supported_privLevel] <;> exact ⟨rfl, rfl⟩

theorem nominal_word (v : BitVec 64) : (if Sail.BitVec.extractLsb v 12 11 = 2#2 then 0#2 else Sail.BitVec.extractLsb v 12 11).setWidth 64 =
    if bits 12 11 v ^^^ 2 = 0 then 0 else bits 12 11 v := by
  rw [← extract_bits]
  generalize (Sail.BitVec.extractLsb v 12 11 : BitVec 2) = a
  revert a; decide

theorem dirty_word (x : BitVec 64) (hi lo : Nat) (h : hi - lo + 1 = 2) :
    Isa.bit (extStatus_map_backwards ((Sail.BitVec.extractLsb x hi lo).cast h) == .Dirty) = Isa.bit (!(bits hi lo x).ult 3) := by
  rw [← extract_bits, ← BitVec.setWidth_cast (h := h)]
  generalize (Sail.BitVec.extractLsb x hi lo).cast h = a
  revert a; decide

theorem dirty_fs (x : BitVec 64) : Isa.bit (extStatus_map_backwards (Sail.BitVec.extractLsb x 14 13) == .Dirty) = Isa.bit (!(bits 14 13 x).ult 3) :=
  dirty_word x 14 13 rfl
theorem dirty_xs (x : BitVec 64) : Isa.bit (extStatus_map_backwards (Sail.BitVec.extractLsb x 16 15) == .Dirty) = Isa.bit (!(bits 16 15 x).ult 3) :=
  dirty_word x 16 15 rfl
theorem dirty_vs (x : BitVec 64) : Isa.bit (extStatus_map_backwards (Sail.BitVec.extractLsb x 10 9) == .Dirty) = Isa.bit (!(bits 10 9 x).ult 3) :=
  dirty_word x 10 9 rfl
theorem legal_fs (s : BitVec 2) : legalize_extStatus plat_mstatus_legal_fs s = s := rfl
theorem legal_vs (s : BitVec 2) : legalize_extStatus plat_mstatus_legal_vs s = s := rfl
theorem bit_or (a b : Bool) : Isa.bit (a || b) = Isa.bit a ||| Isa.bit b := by cases a <;> cases b <;> rfl

theorem mode_kept {o v : BitVec 64} (h : bits 1 1 o = 0) : bits 1 1 (setBits 1 0 v (bits 1 0 o)) = 0 := by
  rw [← h]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bits_getLsbD _ _ _ _ hi, bits_getLsbD _ _ _ _ hi]
  by_cases h1 : i = 0
  · subst h1; rw [setBits_getLsbD _ _ _ _ _ (by decide), bits_getLsbD _ _ _ _ (by decide)]; simp
  · simp [h1]

/-- A mode that is not reserved is followed by one that is not. -/
theorem tvec_kept {o v : BitVec 64} (h : bits 1 1 o = 0) : bits 1 1 (if bits 1 1 v = 0 then v else setBits 1 0 v (bits 1 0 o)) = 0 := by
  split
  · assumption
  · exact mode_kept h

/-- What a write of `v` over `o` leaves in `mtvec`: a reserved mode is not taken. -/
theorem tvec_eq {σ : SState} {o v : BitVec 64} (h : bits 1 1 o = 0) :
    seq (legalize_tvec o v true 2 true 2) σ = .ok (if bits 1 1 v = 0 then v else setBits 1 0 v (bits 1 0 o)) σ := by
  have keep : ∀ w : BitVec 64, bits 1 1 w = 0 → ∃ t, trapVectorMode_forwards (_get_Mtvec_Mode w) = t ∧ (t = .TV_Direct ∨ t = .TV_Vector) := by
    intro w hw; rw [vec_mode hw]; split <;> exact ⟨_, rfl, by simp⟩
  have mk : ∀ w, Mk_Mtvec w = w := fun _ => rfl
  refine eq_of_wp ?_
  unfold legalize_tvec
  by_cases hv : bits 1 1 v = 0
  · obtain ⟨t, e, rfl | rfl⟩ := keep v hv <;> walk [mk, e] <;> exact ⟨by rw [ite_eq_left hv]; rfl, rfl⟩
  · have hr : trapVectorMode_forwards (_get_Mtvec_Mode v) = .TV_Reserved := by
      have hm : ∀ q : BitVec 2, q.getLsbD 1 = true → trapVectorMode_forwards q = .TV_Reserved := by
        intro q
        have : q = 0#2 ∨ q = 1#2 ∨ q = 2#2 ∨ q = 3#2 := by revert q; decide
        rcases this with rfl | rfl | rfl | rfl <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))
      refine hm _ ?_
      have : v.getLsbD 1 = true := by
        cases e : v.getLsbD 1
        · refine absurd (BitVec.eq_of_getLsbD_eq fun i hi => ?_) hv
          rw [bits_getLsbD _ _ _ _ hi]
          by_cases h1 : i = 0
          · subst h1; rw [show 1 + 0 = 1 from rfl, e]; rfl
          · simp [h1]
        · rfl
      simpa [_get_Mtvec_Mode, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb'] using this
    have ho := mode_kept (v := v) h
    have eu : _update_Mtvec_Mode v (_get_Mtvec_Mode o) = setBits 1 0 v (bits 1 0 o) := by field_nf
    obtain ⟨t, e, rfl | rfl⟩ := keep _ ho <;> walk [mk, hr, eu, e] <;> exact ⟨by rw [ite_eq_right hv]; exact eu, rfl⟩

derive_term mstatusWrite : Writes := T => WriteIs 0x300 T by
  write_csr [@nominal_eq] [nominal_word, bit_or, legal_fs, legal_vs, dirty_fs, dirty_xs, dirty_vs] unfolding [legalize_mstatus]
derive_term mieWrite : Writes := T => WriteIs 0x304 T by write_csr [] [] unfolding [legalize_mie, supported_interrupts_mask]
derive_term mtvecWrite : Writes := T => WriteIs 0x305 T by write_csr [@tvec_eq] [] unfolding [set_mtvec]
derive_term mscratchWrite : Writes := T => WriteIs 0x340 T by write_csr [] [] unfolding []
derive_term mepcWrite : Writes := T => WriteIs 0x341 T by write_csr [] [legalize_xepc, on_zca] unfolding [set_xepc]
derive_term mtvalWrite : Writes := T => WriteIs 0x343 T by write_csr [] [show mtval_is_readonly_zero () = false from rfl] unfolding []
derive_term mipWrite : Writes := T => WriteIs 0x344 T by write_csr [hvh, hvh0, henv0] [] unfolding [write_mip, legalize_mip,
  supported_interrupts_mask, read_mip, external_interrupts_pending, sig_external_interrupts_pending, supervisor_software_interrupt_pending,
  sig_supervisor_software_interrupt_pending, selected_vgein_in_hgeip]
derive_term mtinstWrite : Writes := T => WriteIs 0x34A T by write_csr [] [] unfolding []
derive_term mtval2Write : Writes := T => WriteIs 0x34B T by write_csr [] [] unfolding []
derive_term mcycleWrite : Writes := T => WriteIs 0xB00 T by write_csr [] [] unfolding []

derive_term minstretWrite : Writes := T => WriteIs 0xB02 T by
  intro rs σ m x h hc hp
  hyps h hc hp
  unfold write_CSR
  mwalk []
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [ite_eq_left rfl]
  refine congrArg (setR · _ _) (Eq.symm ?_)
  csr_nf []
  read_writes

end RvLift.SailBridge
