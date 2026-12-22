import SailBridge.Wp
import LeanRV64D.Fetch

/-!
# Fetch against Sail

`fetch_sail`: from a state of a region (`Region`) holding `s` (`Corr`), at an even pc with its code in ordinary memory
(`CodeOk`), Sail's `fetch` returns the parcel at the pc, or the 32-bit word it starts, and leaves its state as it was.
At a 4-aligned pc it reads four bytes; otherwise the parcel, then the next one if it is needed. `fetch4` and `fetch2` are the reads of one aligned
granule. `pmaOk`, `pmpOk`, `notMmio` and `notMmioW` are the checks that a fetch, a load or a store makes, from
`Ordinary` and the region. `sail_nf` is the derivation's fixed recipe (`Derive.opLaws`, `sailDefs`, `memPath`, ...) as a tactic.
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

/-- The accesses an instruction of the table makes: its fetch, a load, a store. -/
def PlainAccess (acc : MemoryAccessType mem_payload) : Prop :=
  acc = .InstructionFetch () ∨ acc = .Load .Data ∨ acc = .Store .Data

theorem pmaOk {σ : SState} {rs} (h : Region rs σ) {a : Word} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (ho : Ordinary rs a n) (ha : a.toNat % n = 0) {acc} (hacc : PlainAccess acc) :
    seq (pmaCheck (.Physaddr a) n acc .PBMT_PMA false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
  obtain ⟨_, ⟨r, hr, hrd, hwr, hx⟩, _, _⟩ := ho
  have hal : is_aligned_paddr (.Physaddr a) n = true := by
    simp only [is_aligned_paddr, beq_iff_eq, toNatInt_tmod, ha]; rfl
  unfold pmaCheck
  rcases hacc with rfl | rfl | rfl <;>
    sail_nf [readReg_eq h.pma, hr, hrd, hwr, hx, hal, override_PMA, mag_pma_check, is_mag_applicable_access]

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

/-- The three device windows miss `n` bytes of ordinary memory. -/
theorem notDevice {σ : SState} {rs} (h : Region rs σ) {a : Word} {n : Nat} (hn : 0 < n) (ho : Ordinary rs a n) :
    seq (within_clint (.Physaddr a) n) σ = .ok false σ ∧ seq (within_sig (.Physaddr a) n) σ = .ok false σ ∧
      seq (within_htif_writable (.Physaddr a) n) σ = .ok false σ := by
  obtain ⟨_, _, h1, h2⟩ := ho
  obtain ⟨e1, e2, e3, e4⟩ := windows_eq
  simp only [Apart, e1, e2, e3, e4] at h1 h2
  have c1 : (((33554432 : Int) ≤b (a.toNat : Int)) && (((a.toNat : Int) + (n : Int)) ≤b 33603584)) = false := by
    simp at h1 ⊢; omega
  have c2 : (((201326592 : Int) ≤b (a.toNat : Int)) && (((a.toNat : Int) + (n : Int)) ≤b 201326624)) = false := by
    simp at h2 ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · sail_nf [within_clint, e1, e2, plat_have_clint, readReg_complete h.complete, BitVec.toNatInt, c1]
  · sail_nf [within_sig, e3, e4, plat_have_sig, readReg_complete h.complete, BitVec.toNatInt, c2]
  · sail_nf [within_htif_writable, readReg_eq h.htif]

theorem notMmio {σ : SState} {rs} (h : Region rs σ) {a : Word} {n : Nat} (hn : 0 < n) (ho : Ordinary rs a n) :
    seq (within_mmio_readable (.Physaddr a) n) σ = .ok false σ := by
  obtain ⟨h1, h2, h3⟩ := notDevice h hn ho
  sail_nf [within_mmio_readable, get_config_rvfi, within_htif_readable, h1, h2, h3]

theorem notMmioW {σ : SState} {rs} (h : Region rs σ) {a : Word} {n : Nat} (hn : 0 < n) (ho : Ordinary rs a n) :
    seq (within_mmio_writable (.Physaddr a) n) σ = .ok false σ := by
  obtain ⟨h1, h2, h3⟩ := notDevice h hn ho
  sail_nf [within_mmio_writable, get_config_rvfi, h1, h2, h3]

theorem checkOk {σ : SState} {rs} (h : Region rs σ) {a : Word} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (ho : Ordinary rs a n) (ha : a.toNat % n = 0) {acc} (hacc : PlainAccess acc) :
    seq (check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) n false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
  unfold check_pma_with_pmp_priority
  sail_nf [pmaOk h hn ho ha hacc]

/-- **A fetch of four bytes** at an aligned address in ordinary memory reads them. -/
theorem fetch4 {σ : SState} {s : State} {rs} (h : Region rs σ) (hm : MemAgrees σ s) {a : Word}
    (ho : Ordinary rs a 4) (ha : a.toNat % 4 = 0) :
    seq (fetch_bytes a a 4) σ = .ok (.FetchBytes_Success (s.mem.read32 a)) σ := by
  obtain ⟨m, hms, _, _⟩ := h.mstatus
  have hW : NoWrap a 4 := ho.1
  have hal : is_aligned_paddr (.Physaddr a) 4 = true := by
    simp only [is_aligned_paddr, beq_iff_eq, toNatInt_tmod, ha]; rfl
  unfold fetch_bytes
  sail_nf [ext_fetch_check_pc, readReg_eq hms, readReg_eq h.priv, readReg_complete h.complete, checkOk h (by decide) ho ha (.inl rfl), hal,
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
  sail_nf [ext_fetch_check_pc, readReg_eq hms, readReg_eq h.priv, readReg_complete h.complete, checkOk h (by decide) ho ha (.inl rfl), hal,
    pmpOk h, notMmio h (by decide) ho, seq_sail_mem_read (hm := hm), hW]

/-- What a fetch at the pc returns: the parcel, or the word it starts. -/
def fetched (s : State) : FetchResult := if isWide (parcel s) then .F_Base (Isa.fetch s) else .F_RVC (parcel s)

theorem isRVC_eq {σ : SState} {rs} (h : Region rs σ) (x : BitVec 16) : seq (isRVC x) σ = .ok (!isWide x) σ := by
  have e : (Sail.BitVec.extractLsb x 1 0 == 0b11#2) = isWide x := rfl
  have hz := zcaOn' h
  unfold isRVC
  rw [e]
  cases isWide x
  · exact hz
  · rfl

/-- **Sail fetches what our machine fetches**, at an even pc. -/
theorem fetch_sail {σ : SState} {s : State} {rs} (h : Region rs σ) (hc : Corr σ s) (ha : aligned2 s.pc = true)
    (ho : CodeOk rs s) : seq (LeanRV64D.Functions.fetch ()) σ = .ok (fetched s) σ := by
  have b0 := access_even ha
  have h2 : s.pc.toNat % 2 = 0 := by
    simp only [aligned2, beq_iff_eq] at ha
    have := congrArg BitVec.toNat ha
    simpa [BitVec.extractLsb'_toNat] using this
  have hal : is_aligned_vaddr (.Virtaddr s.pc) 4 = aligned4 s.pc := by
    rw [Bool.eq_iff_iff]
    simp only [is_aligned_vaddr, beq_iff_eq, toNatInt_tmod, aligned4]
    constructor
    · intro e; apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]; omega
    · intro e; have := congrArg BitVec.toNat e; simp [BitVec.extractLsb'_toNat] at this; omega
  have hz := zcaOn' h
  have hpc := hc.pc
  have hzi : seq (currentlyEnabled .Ext_Ziccif) σ = .ok true σ := by unfold currentlyEnabled hartSupports; rfl
  suffices hw : Wp (LeanRV64D.Functions.fetch ()) σ fun a σ' => a = fetched s ∧ σ' = σ by
    obtain ⟨a, σ', h1, h2, h3⟩ := hw; subst h2 h3; exact h1
  unfold CodeOk at ho
  unfold LeanRV64D.Functions.fetch
  refine wpe_ifFalse rfl ?_
  refine wpe_assoc (wpe_lift (wp_read hpc ?_))
  refine wpe_assoc (wpe_lift (wp_read hpc ?_))
  refine wpe_pure_bind ?_
  -- the pc is even, and Zca is on
  refine wpe_lift (wp_read hpc ?_)
  rw [b0]
  refine wpe_assoc (wpe_pure_bind ?_)
  refine wpe_assoc (wpe_lift (wp_read hpc ?_))
  refine wpe_assoc (wpe_pure_bind ?_)
  cases (BitVec.access s.pc 1 != 0#1)
  case' true => refine wpe_assoc (wpe_lift (wp_ok hz (wpe_pure_bind ?_)))
  case' false => refine wpe_pure_bind ?_
  all_goals
    refine wpe_ifFalse rfl ?_
    refine wpe_lift (wp_read hpc ?_)
    rw [hal]
    refine wpe_assoc (wpe_pure_bind ?_)
    cases h4 : aligned4 s.pc
  -- a 4-aligned pc: one read of four bytes
  case' true.true | false.true =>
    rw [h4, if_pos rfl] at ho
    have h4' : s.pc.toNat % 4 = 0 := by
      simp only [aligned4, beq_iff_eq] at h4
      have := congrArg BitVec.toNat h4
      simpa [BitVec.extractLsb'_toNat] using this
    have hp : Sail.BitVec.extractLsb (s.mem.read32 s.pc) 15 0 = parcel s := by
      rw [sail_extractLsb_zero]; exact (parcel_eq s).symm
    refine wpe_lift (wp_ok hzi (wpe_ifTrue rfl ?_))
    refine wpe_lift (wp_read hpc ?_)
    refine wpe_lift (wp_read hpc ?_)
    refine wpe_lift (wp_ok (fetch4 h hc.mem ho h4') ?_)
    refine wpe_lift (wp_ok (isRVC_eq h _) ?_)
    simp only [hp]
    unfold fetched
    cases isWide (parcel s)
    · exact wpe_ifTrue rfl (wpe_pure ⟨rfl, rfl⟩)
    · exact wpe_ifFalse rfl (wpe_pure ⟨rfl, rfl⟩)
  -- otherwise the parcel, and the next one when the first starts a 32-bit instruction
  all_goals
    rw [h4, if_neg Bool.false_ne_true] at ho
    refine wpe_pure_bind (wpe_ifFalse rfl ?_)
    refine wpe_lift (wp_read hpc ?_)
    refine wpe_lift (wp_read hpc ?_)
    refine wpe_lift (wp_ok (fetch2 h hc.mem s.pc ho.1 h2) ?_)
    refine wpe_lift (wp_ok (isRVC_eq h _) ?_)
    unfold fetched
    cases hw : isWide (parcel s)
    · exact wpe_ifTrue (by simp only [parcel] at hw; rw [hw]; rfl) (wpe_pure ⟨rfl, rfl⟩)
    · refine wpe_ifFalse (by simp only [parcel] at hw; rw [hw]; rfl) ?_
      refine wpe_lift (wp_read hpc ?_)
      refine wpe_lift (wp_read hpc ?_)
      have e2 : (s.pc + 2).toNat % 2 = 0 := by rw [BitVec.toNat_add]; simp; omega
      exact wpe_lift (wp_ok (fetch2 h hc.mem s.pc (ho.2 hw) e2) (wpe_pure ⟨rfl, rfl⟩))
end RvLift.SailBridge
