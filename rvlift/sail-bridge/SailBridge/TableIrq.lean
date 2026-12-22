import SailBridge.TableTrap

/-!
# Interrupts, derived from Sail

The interrupt lines that `update_mip` moves into `mip` at the start of a step, the value `mip` reads with the external line in, the set of
interrupts `getPendingSet` offers machine mode, and the order `findPendingInterrupt` takes them in.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

theorem bit0_word (b : BitVec 32) : (BitVec.access b 0).setWidth 64 = bits 0 0 (b.setWidth 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [bits_getLsbD _ _ _ _ h]
  by_cases h1 : i = 0
  · subst h1; simp [Sail.BitVec.access]
  · simp [Sail.BitVec.access, h1]

theorem sail_le_u (a b : BitVec 64) : zopz0zIzJ_u a b = !b.ult a := by
  simp only [zopz0zIzJ_u, BitVec.ult, BitVec.toNatInt]; exact Bool.eq_iff_iff.2 (by simp [Nat.not_lt])

/-- `henvcfg.STCE` reads zero while `menvcfg.STCE` is. -/
theorem henvcfg_stce {σ : SState} (hC : Complete σ) {x : BitVec 64} (hx : σ.regs.get? Register.menvcfg = some x)
    (h0 : _get_MEnvcfg_STCE x = 0#1) : ∃ v, seq (read_henvcfg ()) σ = .ok v σ ∧ _get_HEnvcfg_STCE v = 0#1 := by
  suffices hw : Wp (read_henvcfg ()) σ fun v τ => τ = σ ∧ _get_HEnvcfg_STCE v = 0#1 by
    obtain ⟨v, τ, h1, h2, h3⟩ := hw; subst h2; exact ⟨v, h1, h3⟩
  unfold read_henvcfg
  walk []
  refine ⟨rfl, ?_⟩
  rw [h0]
  refine (field_eq _ 63 63 0#1 (by decide)).2 ?_
  field_nf [BitVec.zero_and]

set_option hygiene false in
macro "irq_hyps" h:ident hc:ident : tactic => `(tactic| (
  obtain ⟨xenv, henv, henv0⟩ := MRegion.menvcfg $h
  obtain ⟨vh, hvh, hvh0⟩ := henvcfg_stce (MRegion.complete $h) henv henv0
  have hhvip := MRegion.hvip $h
  have hmideleg : σ.regs.get? Register.mideleg = some (0#64) := MRegion.mideleg $h
  obtain ⟨hseip, hssip, hgeie⟩ := MRegion.lines $h
  replace hgeie : σ.regs.get? Register.hgeie = some (0#64) := hgeie
  obtain ⟨bmsip, hbmsip, emsip⟩ := MCorr.cells $hc .msip
  obtain ⟨bmei, hbmei, emei⟩ := MCorr.cells $hc .meiLine
  obtain ⟨bmsi, hbmsi, emsi⟩ := MCorr.cells $hc .msiLine))

theorem mip_callback {σ : SState} (hC : Complete σ) {g : BitVec 12 → BitVec 64 → Unit} :
    Reads (do pure (g (← csr_name_map_backwards "mip") (← read_mip .IncludePlatformInterrupts))) σ := by
  reads hC [reads_mipName, reads_mipRead hC]

derive_term linesTable : Writes := T => ∀ (rs : List PMA_Region) (σ : SState) (m : MState) (x : Word), MRegion rs σ → MCorr σ m → m.priv = .M →
    seq (update_mip ()) σ = .ok () (Writes.sail T m x σ) by
  intro rs σ m x h hc hp
  hyps h hc hp
  irq_hyps h hc
  refine eq_of_wp ?_
  unfold update_mip
  mwalk [henv0, hvh, hvh0] unfolding [get_mtime, get_hart_mtimecmp, machine_software_interrupt_pending, clint_get_mtime, clint_get_hart_mtimecmp,
    clint_machine_software_interrupt_pending, sig_machine_software_interrupt_pending, supported_interrupts_mask]
  refine wp_reads ?_ fun _ => ⟨rfl, Eq.symm ?_⟩
  · exact reads_bind (reads_ite (mip_callback (hC.set _ _)) reads_pure) fun _ => reads_pure
  · field_nf [sail_le_u, bit0_word, BitVec.setWidth_or, ← emsip, ← emsi, hhvip, BitVec.or_zero]
    read_writes

/-- What a read of `mip` returns: the external line is in it. -/
derive_term mipRead : PTerm := T => ∀ (rs : List PMA_Region) (σ : SState) (m : MState) (x : Word), MRegion rs σ → MCorr σ m → m.priv = .M →
    seq (read_mip .IncludePlatformInterrupts) σ = .ok (T.eval m x) σ by
  intro rs σ m x h hc hp
  hyps h hc hp
  irq_hyps h hc
  refine eq_of_wp ?_
  unfold read_mip
  mwalk [] unfolding [external_interrupts_pending, sig_external_interrupts_pending, supervisor_software_interrupt_pending,
    sig_supervisor_software_interrupt_pending, selected_vgein_in_hgeip, supported_interrupts_mask]
  refine ⟨Eq.symm ?_, rfl⟩
  field_nf [BitVec.zero_eq, BitVec.and_zero, bne_self_eq_false, ← emei]
  read_term

/-! ## The set and the order -/

/-- Sail's interrupt of a code. -/
def irqOf (code : BitVec 6) : InterruptType :=
  match code.toNat with
  | 1 => .I_S_Software | 2 => .I_VS_Software | 3 => .I_M_Software | 5 => .I_S_Timer | 6 => .I_VS_Timer | 7 => .I_M_Timer
  | 9 => .I_S_External | 10 => .I_VS_External | 11 => .I_M_External | 12 => .I_SG_External | 13 => .I_COF | _ => .I_Reserved_0

theorem order_cons {ip : BitVec 64} {n : Nat} {L : List (BitVec 6)} {rest : Option InterruptType} {t : InterruptType} (hn : n < 64)
    (ht : irqOf (BitVec.ofNat 6 n) = t) (h : (L.find? fun i => ip.getLsbD i.toNat).map irqOf = rest) :
    ((BitVec.ofNat 6 n :: L).find? fun i => ip.getLsbD i.toNat).map irqOf =
      if (Sail.BitVec.extractLsb ip n n == 1#1) = true then some t else rest := by
  have e : (Sail.BitVec.extractLsb ip n n == 1#1) = ip.getLsbD n := by
    rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.eq_of_getLsbD_eq_iff]
    simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb']
    constructor
    · intro h; have := h 0 (by omega); simpa using this
    · intro h i hi; obtain rfl : i = 0 := by omega
      simpa using h
  rw [List.find?_cons, e, show (BitVec.ofNat 6 n).toNat = n by simp; omega]
  cases ip.getLsbD n
  · simpa using h
  · simp [ht]

/-- The order in which pending interrupts are taken. -/
derive_term irqOrder : List (BitVec 6) := T => ∀ ip : BitVec 64, (T.find? fun i => ip.getLsbD i.toNat).map irqOf = findPendingInterrupt ip by
  intro ip
  unfold findPendingInterrupt
  simp only [Mk_Minterrupts, _get_Minterrupts_MEI, _get_Minterrupts_MSI, _get_Minterrupts_MTI, _get_Minterrupts_SEI, _get_Minterrupts_SSI,
    _get_Minterrupts_STI, _get_Minterrupts_SGEI, _get_Minterrupts_VSEI, _get_Minterrupts_VSSI, _get_Minterrupts_VSTI, _get_Minterrupts_LCOFI]
  iterate 11 (apply order_cons (by decide) (by rfl))
  exact (rfl : (List.find? _ []).map irqOf = none)

theorem and_ones (a : BitVec 64) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
theorem zeros_eq : (zeros (n := 64)) = 0#64 := rfl

/-- The interrupts machine mode may take, `mstatus.MIE` apart. -/
derive_term pendingTerm : PTerm := T => ∀ (rs : List PMA_Region) (σ : SState) (m : MState) (x : Word), MRegion rs σ → MCorr σ m → m.priv = .M →
    seq (getPendingSet .Machine) σ =
      .ok (if bits 3 3 (m.cell .mstatus) = 0 ∨ T.eval m x = 0 then none else some (T.eval m x, .Machine)) σ by
  intro rs σ m x h hc hp
  have hr := mipRead.eq rs σ m x h hc hp
  hyps h hc hp
  irq_hyps h hc
  suffices H : ∀ v : Word, v = mipRead.eval m x &&& m.cell .mie → seq (getPendingSet .Machine) σ =
      .ok (if bits 3 3 (m.cell .mstatus) = 0#64 ∨ v = 0#64 then none else some (v, .Machine)) σ by
    refine H _ ?_
    read_term
  rintro _ rfl
  generalize mipRead.eval m x = r at hr
  have hmie : (_get_Mstatus_MIE (m.cell .mstatus) == 1#1) = !decide (bits 3 3 (m.cell .mstatus) = 0#64) := by
    have e := field_eq (m.cell .mstatus) 3 3 0#1 (by decide)
    have : ∀ b : BitVec 1, (b == 1#1) = !decide (b = 0#1) := by decide
    rw [show _get_Mstatus_MIE (m.cell .mstatus) = Sail.BitVec.extractLsb (m.cell .mstatus) 3 3 from rfl, this]
    simp only [e]; rfl
  refine eq_of_wp ?_
  unfold getPendingSet
  by_cases h0 : m.cell .mie = 0#64
  · walk [zeros_eq, h0]
    exact ⟨by simp [h0], rfl⟩
  · by_cases h3 : bits 3 3 (m.cell .mstatus) = 0#64 <;> by_cases h4 : r &&& m.cell .mie = 0#64 <;>
      walk [h0, hr, @on_S, @on_H, hmie, h3, h4, zeros_eq, and_ones] <;> exact ⟨by simp [h3, h4, and_ones], rfl⟩

/-- **The interrupt a machine-mode step takes** is the first of `irqOrder` in the pending set, if `mstatus.MIE` is set. -/
theorem dispatch_eq {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) (hp : m.priv = .M) :
    seq (dispatchInterrupt .Machine) σ = .ok (if bits 3 3 (m.cell .mstatus) = 0 then none else
      (irqOrder.find? fun i => (pendingTerm.eval m 0).getLsbD i.toNat).map fun i => (irqOf i, .Machine)) σ := by
  have hs := pendingTerm.eq rs σ m 0 h hc hp
  generalize pendingTerm.eval m 0 = v at hs ⊢
  have ho := irqOrder.eq v
  refine eq_of_wp ?_
  unfold dispatchInterrupt
  refine wp_bind (wp_ok hs ?_)
  by_cases h3 : bits 3 3 (m.cell .mstatus) = 0
  · simp only [h3, true_or, ite_true]; exact wp_pure ⟨rfl, rfl⟩
  · by_cases h4 : v = 0
    · subst h4; simp only [h3, or_true, ite_true, ite_false]
      exact wp_pure ⟨by simp; rfl, rfl⟩
    · simp only [h3, h4, or_false, ite_false, ← ho]
      cases irqOrder.find? fun i => v.getLsbD i.toNat <;> exact wp_pure ⟨rfl, rfl⟩

theorem irqOf_code : ∀ i ∈ irqOrder, interruptType_bits_forwards (irqOf i) = i := by decide

end RvLift.SailBridge
