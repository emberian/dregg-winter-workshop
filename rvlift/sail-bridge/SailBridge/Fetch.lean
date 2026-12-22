import SailBridge.Region
import LeanRV64D.Fetch

/-!
# Fetch against Sail

`fetch_sail`: from a state of a region (`Region`) holding `s` (`Corr`), with the four bytes at a 4-aligned pc
in ordinary memory and an instruction of our decoder, Sail's `fetch` returns `F_Base` of the word our
machine fetches and leaves its state as it was. `fetch4` and `fetch2` are the reads of one aligned
granule; `pmaOk`, `pmpOk` and `notMmio` are the three checks each makes, from `Ordinary` and the
region. `sail_nf` is the derivation's fixed recipe (`Derive.opLaws`, `sailDefs`, `memPath`, ...) as a tactic.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

open Lean Elab Tactic in
/-- The derivation's fixed recipe (plumbing, access path) as a tactic, with further simp arguments. -/
elab "sail_nf" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let names := Derive.opLaws ++ Derive.sailDefs ++ Derive.memLaws ++ Derive.memPath ++ Derive.memAccessPath
  let base := ", ".intercalate (names.map toString).toList
  let extra := ts.getElems.map fun t => t.raw.reprint.getD ""
  let src := "simp +decide [" ++ base ++ (if extra.isEmpty then "" else ", " ++ ", ".intercalate extra.toList) ++ "]"
  match Parser.runParserCategory (← getEnv) `tactic src with
  | .ok s => evalTactic s
  | .error e => throwError "sail_nf: {e}"

theorem zcaOn' {σ : SState} {rs} (h : Region rs σ) : seq (currentlyEnabled .Ext_Zca) σ = .ok true σ := by
  obtain ⟨x, hx, _, hc⟩ := h.misa; exact zcaOn_of_misa hx hc

theorem pmaOk {σ : SState} {rs} (h : Region rs σ) {a : Word} {n : Nat} (hn : n = 2 ∨ n = 4)
    (ho : Ordinary rs a n) (ha : a.toNat % n = 0) :
    seq (pmaCheck (.Physaddr a) n (.InstructionFetch ()) .PBMT_PMA false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
  obtain ⟨_, ⟨r, hr, _, _, hx⟩, _, _⟩ := ho
  have hal : is_aligned_paddr (.Physaddr a) n = true := by
    simp only [is_aligned_paddr, beq_iff_eq, toNatInt_tmod, ha]; rfl
  unfold pmaCheck
  sail_nf [readReg_eq h.pma, hr, hx, hal, override_PMA, mag_pma_check, is_mag_applicable_access]

/-- An entry that is off matches no address. -/
theorem pmpMatch_off {e : BitVec 8} (h : _get_Pmpcfg_ent_A e = 0#2) (p : physaddr) (w x y : BitVec 64) :
    pmpMatchAddr p w e x y = pure .PMP_NoMatch := by
  unfold pmpMatchAddr; rw [h]; rfl

theorem pmpRead {σ : SState} {rs} (h : Region rs σ) (i : Nat) : ∃ x, seq (pmpReadAddrReg i) σ = .ok x σ := by
  obtain ⟨v, hv, _⟩ := h.pmp
  unfold pmpReadAddrReg
  sail_nf [readReg_eq hv, readReg_complete h.complete, sys_pmp_grain]
  split <;> exact ⟨_, rfl⟩

theorem pmpOk {σ : SState} {rs} (h : Region rs σ) (p : physaddr) (n : Nat) (acc) :
    seq (pmpCheck p n acc .Machine) σ = .ok none σ := by
  obtain ⟨v, hv, hoff⟩ := h.pmp
  -- the model indexes the entries by `Int`
  have hm : ∀ (k : Int) (hk : k.toNat < 64) (w x y : BitVec 64), seq (pmpMatchAddr p w (v[k]'hk) x y) σ = .ok .PMP_NoMatch σ :=
    fun k hk w x y => by
      have e := pmpMatch_off (hoff ⟨k.toNat, hk⟩) p w x y
      exact (congrArg (fun m => seq m σ) e).trans rfl
  have hrd : ∀ i, ∃ x, seq (pmpReadAddrReg i) σ = .ok x σ := pmpRead h
  let f := fun i => (hrd i).choose
  have hf : ∀ i, seq (pmpReadAddrReg i) σ = .ok (f i) σ := fun i => (hrd i).choose_spec
  clear_value f
  unfold pmpCheck
  sail_nf [readReg_eq hv, sys_pmp_count, hf, hm]

theorem notMmio {σ : SState} {rs} (h : Region rs σ) {a : Word} {n : Nat} (hn : 0 < n) (ho : Ordinary rs a n) :
    seq (within_mmio_readable (.Physaddr a) n) σ = .ok false σ := by
  obtain ⟨_, _, h1, h2⟩ := ho
  obtain ⟨e1, e2, e3, e4⟩ := windows_eq
  simp only [Apart, e1, e2, e3, e4] at h1 h2
  have c1 : (((33554432 : Int) ≤b (a.toNat : Int)) && (((a.toNat : Int) + (n : Int)) ≤b 33603584)) = false := by
    simp at h1 ⊢; omega
  have c2 : (((201326592 : Int) ≤b (a.toNat : Int)) && (((a.toNat : Int) + (n : Int)) ≤b 201326624)) = false := by
    simp at h2 ⊢; omega
  sail_nf [within_mmio_readable, get_config_rvfi, within_clint, within_sig, within_htif_readable, within_htif_writable,
    e1, e2, e3, e4, plat_have_clint, plat_have_sig, readReg_complete h.complete, BitVec.toNatInt]
  simp only [c1, c2]
  sail_nf [readReg_eq h.htif]

theorem checkOk {σ : SState} {rs} (h : Region rs σ) {a : Word} {n : Nat} (hn : n = 2 ∨ n = 4)
    (ho : Ordinary rs a n) (ha : a.toNat % n = 0) :
    seq (check_pma_with_pmp_priority (.InstructionFetch ()) .PBMT_PMA .Machine (.Physaddr a) n false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
  unfold check_pma_with_pmp_priority
  sail_nf [pmaOk h hn ho ha]

/-- **A fetch of four bytes** at an aligned address in ordinary memory reads them. -/
theorem fetch4 {σ : SState} {s : State} {rs} (h : Region rs σ) (hm : MemAgrees σ s) {a : Word}
    (ho : Ordinary rs a 4) (ha : a.toNat % 4 = 0) :
    seq (fetch_bytes a a 4) σ = .ok (.FetchBytes_Success (s.mem.read32 a)) σ := by
  obtain ⟨m, hms, _, _⟩ := h.mstatus
  have hW : NoWrap a 4 := ho.1
  have hal : is_aligned_paddr (.Physaddr a) 4 = true := by
    simp only [is_aligned_paddr, beq_iff_eq, toNatInt_tmod, ha]; rfl
  unfold fetch_bytes
  sail_nf [ext_fetch_check_pc, readReg_eq hms, readReg_eq h.priv, readReg_complete h.complete, checkOk h (.inr rfl) ho ha, hal,
    pmpOk h, notMmio h (by decide) ho, seq_sail_mem_read (hm := hm), hW]

/-- **A fetch of two bytes**, for a fetch that starts at `pc`. -/
theorem fetch2 {σ : SState} {s : State} {rs} (h : Region rs σ) (hm : MemAgrees σ s) (pc : Word) {a : Word}
    (ho : Ordinary rs a 2) (ha : a.toNat % 2 = 0) :
    seq (fetch_bytes pc a 2) σ = .ok (.FetchBytes_Success (s.mem.read16 a)) σ := by
  obtain ⟨m, hms, _, _⟩ := h.mstatus
  have hW : NoWrap a 2 := ho.1
  have hal : is_aligned_paddr (.Physaddr a) 2 = true := by
    simp only [is_aligned_paddr, beq_iff_eq, toNatInt_tmod, ha]; rfl
  unfold fetch_bytes
  sail_nf [ext_fetch_check_pc, readReg_eq hms, readReg_eq h.priv, readReg_complete h.complete, checkOk h (.inl rfl) ho ha, hal,
    pmpOk h, notMmio h (by decide) ho, seq_sail_mem_read (hm := hm), hW]

/-- A word our decoder reads has its two low bits set: it is not a compressed encoding. -/
theorem notRvc {w : BitVec 32} {i : Instr} (h : decode w = some i) : Sail.BitVec.extractLsb w 1 0 = 0b11#2 := by
  unfold decode at h
  split at h
  case h_14 => cases h
  all_goals
    rename_i e
    have hop := op_field e (by decide)
    rw [field_sub hop 1 0 (by decide) (by decide) (by decide)]; decide

/-- **Sail fetches the word our machine fetches**, at a 4-aligned pc. -/
theorem fetch_sail {σ : SState} {s : State} {rs} (h : Region rs σ) (hc : Corr σ s) (ha : aligned4 s.pc = true)
    (ho : Ordinary rs s.pc 4) {i : Instr} (hd : decode (Isa.fetch s) = some i) :
    seq (LeanRV64D.Functions.fetch ()) σ = .ok (.F_Base (Isa.fetch s)) σ := by
  obtain ⟨b0, b1⟩ := access_aligned ha
  have h4 : s.pc.toNat % 4 = 0 := by
    simp only [aligned4, beq_iff_eq] at ha
    have := congrArg BitVec.toNat ha
    simpa [BitVec.extractLsb'_toNat] using this
  have hal : is_aligned_vaddr (.Virtaddr s.pc) 4 = true := by
    simp only [is_aligned_vaddr, beq_iff_eq, toNatInt_tmod, h4]; rfl
  have hr := notRvc hd
  have hr2 : (s.mem.read32 s.pc).setWidth 2 = 3#2 := by
    rw [sail_extractLsb_zero] at hr; exact hr
  have hf := fetch4 h hc.mem ho h4
  unfold LeanRV64D.Functions.fetch
  sail_nf [get_config_rvfi, ext_fetch_check_pc, readReg_eq hc.pc, b0, b1, zcaOn' h, hal, hf, isRVC, hr2, Isa.fetch]
end RvLift.SailBridge
