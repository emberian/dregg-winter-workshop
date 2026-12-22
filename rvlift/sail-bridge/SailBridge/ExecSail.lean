import SailBridge.Around
import SailBridge.DeriveRun
import SailBridge.DeriveM
import SailBridge.DeriveLoad
import SailBridge.DeriveLoadHB
import SailBridge.DeriveLoadU
import SailBridge.DeriveLoadUB
import SailBridge.DeriveStore
import SailBridge.DeriveStoreHB

/-!
# `execute` against `execLen`, for every instruction

`exec_sail`: from a state of a machine-mode hart holding `s` with `nextPC = pc + len`, Sail's `execute` of an instruction of
the table that is not an environment call retires into a state holding `execLen len i s`, every other register
unchanged. The cases are the derived entries; the per-access checks come from `Ordinary` and the hart, and
the alignment of a jump's target from `execLen len i s` not faulting. FENCE retires with nothing changed
(`fence_retires`): a barrier is no effect of the sequential interpretation.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

theorem retiresMem_of_pc {run : SailM ExecutionResult} {σ : SState} {s t : State} (h : RetiresPc run σ t)
    (hm : MemAgrees σ s) (ht : t.mem = s.mem) : RetiresMem run σ t := by
  obtain ⟨σ', h1, h2, h3, h4, h5⟩ := h
  exact ⟨σ', h1, h2, h3, fun a => by rw [h4, ht]; exact hm a, h5⟩

theorem run_mem {m : Sem} (hs : m.store = none) (hn : m.next ≠ .ecall ∧ m.next ≠ .ebreak) (s : State) :
    (m.run s).mem = s.mem :=
  funext fun x => (m.run_frame hn s).2.1 x (by simp [Sem.storeBytes, hs])

theorem jumpTo_aligned {m : Sem} {s : State} {t : Word} (h : (m.jumpTo s t).status = .running) : aligned2 t = true := by
  unfold Sem.jumpTo at h
  split at h
  · assumption
  · cases h

theorem branch_aligned {op : BOp} {a b t : Term} {m : Sem} {s : State} (hn : m.next = .branch op a b t)
    (h : (m.run s).status = .running) (hc : op.cond (a.eval s) (b.eval s) = true) : aligned2 (t.eval s) = true := by
  unfold Sem.run at h; rw [hn] at h; simp only [hc, ite_true] at h; exact jumpTo_aligned h

theorem Hart.memRegion {rs} {σ : SState} {s : State} (h : Hart rs σ) (hv : NoMprv σ) (hm : MemAgrees σ s) :
    ∃ m c, MemRegion σ s m c := by
  obtain ⟨m, h1, h2⟩ := hv
  obtain ⟨c, h3, h4⟩ := h.mseccfg
  exact ⟨m, c, h.priv, h1, h2, h3, h4, h.complete, hm⟩

/-- What a derived load or store asks of its access. -/
theorem access_ok {rs} {σ : SState} (h : Hart rs σ) {a : Word} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hd : a.toNat % n = 0 ∧ Ordinary rs a n) {acc} (hacc : PlainAccess acc) :
    is_aligned_vaddr (.Virtaddr a) n = true ∧
    seq (check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) n false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ ∧
    seq (pmpCheck (.Physaddr a) n acc .Machine) σ = .ok none σ ∧
    seq (within_mmio_readable (.Physaddr a) n) σ = .ok false σ ∧
    seq (within_mmio_writable (.Physaddr a) n) σ = .ok false σ ∧ NoWrap a n := by
  refine ⟨?_, checkOk h hn hd.2 hd.1 hacc, pmpOk h _ _ _, notMmio h (by omega) hd.2, notMmioW h (by omega) hd.2, hd.2.1⟩
  simp only [is_aligned_vaddr, beq_iff_eq, toNatInt_tmod, hd.1]; rfl

/-- **FENCE retires and changes nothing**, whatever its operands. -/
theorem fence_retires {rs} {σ : SState} (h : Hart rs σ) {c : instruction} (hc : IsFence c) :
    seq (execute c) σ = .ok RETIRE_SUCCESS σ := by
  rcases hc with rfl | ⟨fm, p, q, r, d, rfl⟩
  · rfl
  · have hb : ∀ b, seq (LeanRV64D.ArchSem.sail_barrier b) σ = .ok () σ := fun _ => rfl
    have hf : seq (is_fiom_active ()) σ = .ok false σ := by unfold is_fiom_active; sail_nf [readReg_eq h.priv]
    have he : seq (generate_event .EV_FENCE) σ = .ok () σ := by
      unfold generate_event; sail_nf [readReg_eq h.priv, event_callback]
    suffices hw : Wp (execute (.FENCE (fm, p, q, r, d))) σ fun a σ' => a = RETIRE_SUCCESS ∧ σ' = σ by
      obtain ⟨a, σ', h1, h2, h3⟩ := hw; subst h2 h3; exact h1
    show Wp (execute_FENCE fm p q r d) σ _
    unfold execute_FENCE
    refine wp_bind (wp_ok hf ?_)
    refine wp_bind (wp_ok (a := ()) (σ' := σ) ?_ ?_)
    · split <;> first | exact hb _ | rfl
    exact wp_bind (wp_ok he (wp_pure ⟨rfl, rfl⟩))

/-- **`execute` is `execLen`**, for every instruction but FENCE and the environment calls. -/
theorem exec_sail {rs} {σ : SState} {s : State} (h : Hart rs σ) (hA : Agrees σ s) {len : Word} (hP : PcAgrees σ s len)
    (hm : MemAgrees σ s) (i : Instr) (hf : i ≠ .fence) (he : i ≠ .ecall ∧ i ≠ .ebreak)
    (hd : ∀ p ∈ accesses (semAt len i) s, NoMprv σ ∧ p.2.toNat % p.1 = 0 ∧ Ordinary rs p.2 p.1)
    (hr : (execLen len i s).status = .running) : RetiresMem (execute (sailOf i)) σ (execLen len i s) := by
  have hz : ZcaOn σ := zcaOn' h
  have hl := landingPadsOff σ
  have nostore : ∀ {m : Sem} {run}, m.store = none → m.next ≠ .ecall ∧ m.next ≠ .ebreak →
      RetiresPc run σ (m.run s) → RetiresMem run σ (m.run s) :=
    fun hs hn hx => retiresMem_of_pc hx hm (run_mem hs hn s)
  cases i with
  | fence => exact absurd rfl hf
  | ecall => exact absurd rfl he.1
  | ebreak => exact absurd rfl he.2
  | rtype op rd rs1 rs2 =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    cases op
    · exact Derived.add.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.sub.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.sll.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.slt.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.sltu.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.xor.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.srl.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.sra.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.or.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.and.retires rd rs1 rs2 len σ s hA hP hz hl
  | itype op rd rs1 imm =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    cases op
    · exact Derived.addi.retires rd rs1 imm len σ s hA hP hz hl
    · exact Derived.slti.retires rd rs1 imm len σ s hA hP hz hl
    · exact Derived.sltiu.retires rd rs1 imm len σ s hA hP hz hl
    · exact Derived.xori.retires rd rs1 imm len σ s hA hP hz hl
    · exact Derived.ori.retires rd rs1 imm len σ s hA hP hz hl
    · exact Derived.andi.retires rd rs1 imm len σ s hA hP hz hl
  | shiftiop op rd rs1 sh =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    cases op
    · exact Derived.slli.retires rd rs1 sh len σ s hA hP hz hl
    · exact Derived.srli.retires rd rs1 sh len σ s hA hP hz hl
    · exact Derived.srai.retires rd rs1 sh len σ s hA hP hz hl
  | rtypew op rd rs1 rs2 =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    cases op
    · exact Derived.addw.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.subw.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.sllw.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.srlw.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.sraw.retires rd rs1 rs2 len σ s hA hP hz hl
  | shiftiwop op rd rs1 sh =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    cases op
    · exact Derived.slliw.retires rd rs1 sh len σ s hA hP hz hl
    · exact Derived.srliw.retires rd rs1 sh len σ s hA hP hz hl
    · exact Derived.sraiw.retires rd rs1 sh len σ s hA hP hz hl
  | addiw rd rs1 imm => exact nostore rfl ⟨nofun, nofun⟩ (Derived.addiw.retires rd rs1 imm len σ s hA hP hz hl)
  | utype op rd imm =>
    cases op
    · exact nostore rfl ⟨nofun, nofun⟩ (Derived.lui.retires rd imm len σ s hA hP hz hl)
    · exact nostore rfl ⟨nofun, nofun⟩ (Derived.auipc.retires rd imm len σ s hA hP hz hl)
  | jal rd imm => exact nostore rfl ⟨nofun, nofun⟩ (Derived.jal.retires rd imm len σ s hA hP hz hl (jumpTo_aligned hr))
  | jalr rd rs1 imm =>
    exact nostore rfl ⟨nofun, nofun⟩ (Derived.jalr.retires rd rs1 imm len σ s hA hP hz hl (jumpTo_aligned hr))
  | branch op rs1 rs2 imm =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    have ha := branch_aligned (m := semAt len (.branch op rs1 rs2 imm)) rfl hr
    cases op
    · exact Derived.beq.retires rs1 rs2 imm len σ s hA hP hz hl fun hc => ha (by simpa [BOp.cond, Term.eval] using hc)
    · exact Derived.bne.retires rs1 rs2 imm len σ s hA hP hz hl fun hc => ha (by simpa [BOp.cond, Term.eval] using hc)
    · exact Derived.blt.retires rs1 rs2 imm len σ s hA hP hz hl fun hc => ha (by simpa [BOp.cond, Term.eval] using hc)
    · exact Derived.bge.retires rs1 rs2 imm len σ s hA hP hz hl fun hc => ha (by simpa [BOp.cond, Term.eval] using hc)
    · exact Derived.bltu.retires rs1 rs2 imm len σ s hA hP hz hl fun hc => ha (by simpa [BOp.cond, Term.eval] using hc)
    · exact Derived.bgeu.retires rs1 rs2 imm len σ s hA hP hz hl fun hc => ha (by simpa [BOp.cond, Term.eval] using hc)
  | mul op rd rs1 rs2 =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    cases op
    · exact Derived.mul.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.mulh.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.mulhsu.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.mulhu.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.div.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.divu.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.rem.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.remu.retires rd rs1 rs2 len σ s hA hP hz hl
  | mulw op rd rs1 rs2 =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    cases op
    · exact Derived.mulw.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.divw.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.divuw.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.remw.retires rd rs1 rs2 len σ s hA hP hz hl
    · exact Derived.remuw.retires rd rs1 rs2 len σ s hA hP hz hl
  | load op rd rs1 imm =>
    refine nostore rfl ⟨nofun, nofun⟩ ?_
    obtain ⟨hv, hp⟩ := hd (op.width.bytes, s.reg rs1 + imm.signExtend 64) (List.mem_singleton.2 rfl)
    obtain ⟨m, c, hR⟩ := h.memRegion hv hm
    cases op
    · obtain ⟨a, b, c, d, _, e⟩ := access_ok (n := 1) h (by decide) hp (.inr (.inl rfl))
      exact Derived.lb.retires rd rs1 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, d, _, e⟩ := access_ok (n := 2) h (by decide) hp (.inr (.inl rfl))
      exact Derived.lh.retires rd rs1 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, d, _, e⟩ := access_ok (n := 4) h (by decide) hp (.inr (.inl rfl))
      exact Derived.lw.retires rd rs1 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, d, _, e⟩ := access_ok (n := 8) h (by decide) hp (.inr (.inl rfl))
      exact Derived.ld.retires rd rs1 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, d, _, e⟩ := access_ok (n := 1) h (by decide) hp (.inr (.inl rfl))
      exact Derived.lbu.retires rd rs1 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, d, _, e⟩ := access_ok (n := 2) h (by decide) hp (.inr (.inl rfl))
      exact Derived.lhu.retires rd rs1 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, d, _, e⟩ := access_ok (n := 4) h (by decide) hp (.inr (.inl rfl))
      exact Derived.lwu.retires rd rs1 imm len σ s hA hP hz hl _ _ hR _ a b c d e
  | store op rs1 rs2 imm =>
    obtain ⟨hv, hp⟩ := hd (op.bytes, s.reg rs1 + imm.signExtend 64) (List.mem_singleton.2 rfl)
    obtain ⟨m, c, hR⟩ := h.memRegion hv hm
    cases op
    · obtain ⟨a, b, c, _, d, e⟩ := access_ok (n := 1) h (by decide) hp (.inr (.inr rfl))
      exact Derived.sb.retires rs1 rs2 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, _, d, e⟩ := access_ok (n := 2) h (by decide) hp (.inr (.inr rfl))
      exact Derived.sh.retires rs1 rs2 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, _, d, e⟩ := access_ok (n := 4) h (by decide) hp (.inr (.inr rfl))
      exact Derived.sw.retires rs1 rs2 imm len σ s hA hP hz hl _ _ hR _ a b c d e
    · obtain ⟨a, b, c, _, d, e⟩ := access_ok (n := 8) h (by decide) hp (.inr (.inr rfl))
      exact Derived.sd.retires rs1 rs2 imm len σ s hA hP hz hl _ _ hR _ a b c d e

end RvLift.SailBridge
