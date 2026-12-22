import SailBridge.RunHart
import RvLift.Isa.Priv

/-!
# Machine-mode states of the two machines

`MCorr σ m`: the Sail state σ holds the machine-mode state `m`, between steps. `MRegion rs σ`: what a bare-metal program never
changes. `Writes.sail`: a list of cell writes as register writes of a Sail state; `MCorr.sail` and `MRegion.sail` say it is
`Writes.run` on our side and keeps the region.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

def sailPriv : Priv → Privilege
  | .U => .User | .S => .Supervisor | .M => .Machine | .VU => .VirtualUser | .VS => .VirtualSupervisor

/-- Sail's register for a cell holds `w`. -/
def Holds (σ : SState) (w : Word) : Cell → Prop
  | .mstatus => σ.regs.get? Register.mstatus = some w
  | .misa => σ.regs.get? Register.misa = some w
  | .mie => σ.regs.get? Register.mie = some w
  | .mip => σ.regs.get? Register.mip = some w
  | .mtvec => σ.regs.get? Register.mtvec = some w
  | .mepc => σ.regs.get? Register.mepc = some w
  | .mcause => σ.regs.get? Register.mcause = some w
  | .mtval => σ.regs.get? Register.mtval = some w
  | .mtval2 => σ.regs.get? Register.mtval2 = some w
  | .mtinst => σ.regs.get? Register.mtinst = some w
  | .mscratch => σ.regs.get? Register.mscratch = some w
  | .mhartid => σ.regs.get? Register.mhartid = some w
  | .mcycle => σ.regs.get? Register.mcycle = some w
  | .minstret => σ.regs.get? Register.minstret = some w
  | .mtime => σ.regs.get? Register.mtime = some w
  | .mtimecmp => σ.regs.get? Register.mtimecmp = some w
  | .msip => ∃ b : BitVec 32, σ.regs.get? Register.msip = some b ∧ w = b.setWidth 64
  | .meiLine => ∃ b : BitVec 1, σ.regs.get? Register.sig_meip = some b ∧ w = b.setWidth 64
  | .msiLine => ∃ b : BitVec 1, σ.regs.get? Register.sig_msip = some b ∧ w = b.setWidth 64

/-- The Sail state holds the machine-mode state, between steps. -/
structure MCorr (σ : SState) (m : MState) : Prop where
  user : Corr σ m.u
  priv : σ.regs.get? Register.cur_privilege = some (sailPriv m.priv)
  cells : ∀ c, Holds σ (m.cell c) c

/-- **What a bare-metal program never changes**, on a platform whose memory map is `rs`. The first group is the hart's
configuration, the second the sources of interrupts of the modes it does not use, the third the counters' gates;
all hold after reset. The last is how the model reads its state. -/
structure MRegion (rs : List PMA_Region) (σ : SState) : Prop where
  /-- the extensions C, H, I, M, S and U are on -/
  misa : ∃ x, σ.regs.get? Register.misa = some x ∧ _get_Misa_C x = 1#1 ∧ _get_Misa_H x = 1#1 ∧ _get_Misa_I x = 1#1 ∧
    _get_Misa_M x = 1#1 ∧ _get_Misa_S x = 1#1 ∧ _get_Misa_U x = 1#1
  mseccfg : ∃ c, σ.regs.get? Register.mseccfg = some c ∧ _get_Seccfg_PMM c = 0#2
  /-- the trap vector's mode is direct or vectored: a CSR write leaves the mode as it was when it asks for a reserved one -/
  tvec : ∃ v : BitVec 64, σ.regs.get? Register.mtvec = some v ∧ bits 1 1 v = 0
  hart : σ.regs.get? Register.mhartid = some 0
  pmp : ∃ v, σ.regs.get? Register.pmpcfg_n = some v ∧ ∀ i : Fin 64, _get_Pmpcfg_ent_A v[i] = 0#2
  pma : σ.regs.get? Register.pma_regions = some rs
  htif : σ.regs.get? Register.htif_tohost_base = some none
  /-- nothing is delegated, and no line or timer of S, VS or VU mode is up -/
  mideleg : σ.regs.get? Register.mideleg = some 0
  hvip : σ.regs.get? Register.hvip = some 0
  menvcfg : ∃ x, σ.regs.get? Register.menvcfg = some x ∧ _get_MEnvcfg_STCE x = 0#1
  lines : σ.regs.get? Register.sig_seip = some 0#1 ∧ σ.regs.get? Register.sig_ssip = some 0#1 ∧ σ.regs.get? Register.hgeie = some 0
  /-- the counters run -/
  inhibit : ∃ x, σ.regs.get? Register.mcountinhibit = some x ∧ _get_Counterin_CY x = 0#1 ∧ _get_Counterin_IR x = 0#1
  filter : ∃ x y, σ.regs.get? Register.mcyclecfg = some x ∧ σ.regs.get? Register.minstretcfg = some y ∧
    _get_CountSmcntrpmf_MINH x = 0#1 ∧ _get_CountSmcntrpmf_MINH y = 0#1
  active : σ.regs.get? Register.hart_state = some (.HART_ACTIVE ())
  elp : σ.regs.get? Register.elp = some 0#1
  trigger : σ.regs.get? Register.written_trigger_index = some none
  complete : Complete σ

theorem MRegion.hartOk {rs} {σ : SState} (h : MRegion rs σ) (hp : σ.regs.get? Register.cur_privilege = some .Machine) :
    Hart rs σ := by
  obtain ⟨x, h1, c, _, _, m, _, _⟩ := h.misa
  exact ⟨hp, h.mseccfg, ⟨x, h1, m, c⟩, h.active, h.elp, h.trigger, h.pmp, h.pma, h.htif, h.complete⟩

theorem MRegion.settled {rs} {σ : SState} (h : MRegion rs σ) : Settled σ := ⟨h.active, h.trigger, h.complete⟩

/-! ## What a register write keeps -/

/-- The registers a region constrains, `mtvec` apart. -/
def mregionRegs : List Register :=
  [.misa, .mseccfg, .mhartid, .pmpcfg_n, .pma_regions, .htif_tohost_base, .mideleg, .hvip, .menvcfg, .sig_seip, .sig_ssip, .hgeie,
   .mcountinhibit, .mcyclecfg, .minstretcfg, .hart_state, .elp, .written_trigger_index]

theorem MRegion.congr {rs} {σ σ' : SState} (h : MRegion rs σ) (hr : ∀ r ∈ mregionRegs, σ'.regs.get? r = σ.regs.get? r)
    (ht : ∃ v : BitVec 64, σ'.regs.get? Register.mtvec = some v ∧ bits 1 1 v = 0) (hC : Complete σ') : MRegion rs σ' where
  misa := by rw [hr _ (by decide)]; exact h.misa
  mseccfg := by rw [hr _ (by decide)]; exact h.mseccfg
  tvec := ht
  hart := (hr _ (by decide)).trans h.hart
  pmp := by rw [hr _ (by decide)]; exact h.pmp
  pma := (hr _ (by decide)).trans h.pma
  htif := (hr _ (by decide)).trans h.htif
  mideleg := (hr _ (by decide)).trans h.mideleg
  hvip := (hr _ (by decide)).trans h.hvip
  menvcfg := by rw [hr _ (by decide)]; exact h.menvcfg
  lines := ⟨(hr _ (by decide)).trans h.lines.1, (hr _ (by decide)).trans h.lines.2.1, (hr _ (by decide)).trans h.lines.2.2⟩
  inhibit := by rw [hr _ (by decide)]; exact h.inhibit
  filter := by rw [hr .mcyclecfg (by decide), hr .minstretcfg (by decide)]; exact h.filter
  active := (hr _ (by decide)).trans h.active
  elp := (hr _ (by decide)).trans h.elp
  trigger := (hr _ (by decide)).trans h.trigger
  complete := hC

theorem MRegion.set {rs} {σ : SState} (h : MRegion rs σ) {r : Register} (v : RegisterType r) (hr : r ∉ mregionRegs) (ht : r ≠ .mtvec) :
    MRegion rs (setR σ r v) :=
  h.congr (fun r' h' => setR_other v fun e => hr (e ▸ h')) (by rw [setR_other v ht]; exact h.tvec) (h.complete.set r v)

/-- The registers of the cells. -/
def cellRegs : List Register :=
  [.mstatus, .misa, .mie, .mip, .mtvec, .mepc, .mcause, .mtval, .mtval2, .mtinst, .mscratch, .mhartid, .mcycle, .minstret, .mtime,
   .mtimecmp, .msip, .sig_meip, .sig_msip]

theorem Holds.congr {σ σ' : SState} {w : Word} {c : Cell} (h : Holds σ w c)
    (hr : ∀ r ∈ cellRegs, σ'.regs.get? r = σ.regs.get? r) : Holds σ' w c := by
  cases c
  case msip | meiLine | msiLine => obtain ⟨b, h1, h2⟩ := h; exact ⟨b, (hr _ (by decide)).trans h1, h2⟩
  all_goals exact (hr _ (by decide)).trans h

theorem Holds.set {σ : SState} {w : Word} {c : Cell} (h : Holds σ w c) {r : Register} (v : RegisterType r) (hr : r ∉ cellRegs) :
    Holds (setR σ r v) w c := h.congr fun r' h' => setR_other v fun e => hr (e ▸ h')

/-! ## Cell writes -/

/-- The cells a table writes: machine-mode CSRs and counters a program may change. -/
def Written (c : Cell) : Bool :=
  match c with
  | .misa | .mhartid | .msip | .meiLine | .msiLine => false
  | _ => true

/-- Sail's state with a cell's register written. -/
def setC (c : Cell) (w : Word) (σ : SState) : SState :=
  match c with
  | .mstatus => setR σ .mstatus w
  | .misa => setR σ .misa w
  | .mie => setR σ .mie w
  | .mip => setR σ .mip w
  | .mtvec => setR σ .mtvec w
  | .mepc => setR σ .mepc w
  | .mcause => setR σ .mcause w
  | .mtval => setR σ .mtval w
  | .mtval2 => setR σ .mtval2 w
  | .mtinst => setR σ .mtinst w
  | .mscratch => setR σ .mscratch w
  | .mhartid => setR σ .mhartid w
  | .mcycle => setR σ .mcycle w
  | .minstret => setR σ .minstret w
  | .mtime => setR σ .mtime w
  | .mtimecmp => setR σ .mtimecmp w
  | .msip => setR σ .msip (w.setWidth 32)
  | .meiLine => setR σ .sig_meip (w.setWidth 1)
  | .msiLine => setR σ .sig_msip (w.setWidth 1)

/-- The register of a cell. -/
def cellReg : Cell → Register
  | .mstatus => .mstatus | .misa => .misa | .mie => .mie | .mip => .mip | .mtvec => .mtvec | .mepc => .mepc | .mcause => .mcause
  | .mtval => .mtval | .mtval2 => .mtval2 | .mtinst => .mtinst | .mscratch => .mscratch | .mhartid => .mhartid
  | .mcycle => .mcycle | .minstret => .minstret | .mtime => .mtime | .mtimecmp => .mtimecmp | .msip => .msip
  | .meiLine => .sig_meip | .msiLine => .sig_msip

theorem cellReg_inj {c c' : Cell} (h : cellReg c = cellReg c') : c = c' := by
  have : ∀ c : Cell, [Cell.mstatus, .misa, .mie, .mip, .mtvec, .mepc, .mcause, .mtval, .mtval2, .mtinst, .mscratch, .mhartid, .mcycle,
      .minstret, .mtime, .mtimecmp, .msip, .meiLine, .msiLine].find? (cellReg · == cellReg c) = some c := by
    intro c; cases c <;> decide
  exact Option.some.inj ((this c).symm.trans (by rw [h]; exact this c'))

theorem Holds.of_get {σ σ' : SState} {w : Word} {c : Cell} (h : Holds σ w c)
    (hr : σ'.regs.get? (cellReg c) = σ.regs.get? (cellReg c)) : Holds σ' w c := by
  cases c
  case msip | meiLine | msiLine => obtain ⟨b, h1, h2⟩ := h; exact ⟨b, hr.trans h1, h2⟩
  all_goals exact hr.trans h

theorem get_setC' {σ : SState} (c : Cell) (w : Word) {r : Register} (hr : cellReg c ≠ r) :
    (setC c w σ).regs.get? r = σ.regs.get? r := by
  cases c <;> exact setR_other _ hr

theorem holds_setC {σ : SState} {c c' : Cell} {w v : Word} (hc : Written c) (h : Holds σ v c') :
    Holds (setC c w σ) (if c' = c then w else v) c' := by
  by_cases e : c' = c
  · subst e; rw [ite_eq_left rfl]
    cases c' <;> first | (cases hc; done) | exact setR_same _ _ _
  · rw [ite_eq_right e]; exact h.of_get (get_setC' c w fun e' => e (cellReg_inj e').symm)

theorem corr_setC {σ : SState} {s : State} (c : Cell) (w : Word) (h : Corr σ s) : Corr (setC c w σ) s := by
  cases c <;> exact h.set _ (by decide) (by decide)

theorem get_setC {σ : SState} (c : Cell) (w : Word) {r : Register} (hr : r ∉ cellRegs) :
    (setC c w σ).regs.get? r = σ.regs.get? r := by
  cases c <;> exact setR_other _ (fun e => hr (e ▸ by decide))

theorem region_setC {rs} {σ : SState} {c : Cell} {w : Word} (hc : Written c) (ht : c = .mtvec → bits 1 1 w = 0) (h : MRegion rs σ) :
    MRegion rs (setC c w σ) := by
  cases c
  case mtvec =>
    refine h.congr (fun r hr => setR_other _ fun e => ?_) ⟨w, setR_same _ _ _, ht rfl⟩ (h.complete.set _ _)
    subst e; revert hr; decide
  all_goals first | (cases hc; done) | exact h.set _ (by decide) (by decide)

/-- A list of cell writes, every term read at `m`, as writes of Sail's registers. -/
def Writes.sail (w : Writes) (m : MState) (x : Word) (σ : SState) : SState :=
  w.foldr (fun p τ => setC p.1 (p.2.eval m x) τ) σ

theorem Writes.sail_get {w : Writes} {m : MState} {x : Word} {σ : SState} {r : Register} (hr : r ∉ cellRegs) :
    (Writes.sail w m x σ).regs.get? r = σ.regs.get? r := by
  induction w with
  | nil => rfl
  | cons p w ih => exact (get_setC _ _ hr).trans ih

theorem Writes.sail_corr {w : Writes} {m : MState} {x : Word} {σ : SState} {s : State} (h : Corr σ s) :
    Corr (Writes.sail w m x σ) s := by
  induction w with
  | nil => exact h
  | cons p w ih => exact corr_setC _ _ ih

theorem Writes.sail_holds {w : Writes} {m : MState} {x : Word} {σ : SState} (hw : ∀ p ∈ w, Written p.1) (h : ∀ c, Holds σ (m.cell c) c) :
    ∀ c, Holds (Writes.sail w m x σ) ((w.run m x).cell c) c := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    intro c
    have := holds_setC (w := p.2.eval m x) (hw p (List.mem_cons_self ..)) (ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) c)
    refine cast ?_ this
    congr 1
    simp only [Writes.run, List.lookup]
    by_cases e : c = p.1
    · subst e; simp
    · rw [ite_eq_right e, show (c == p.1) = false by simpa using e]

/-- **Cell writes on the two sides.** -/
theorem MCorr.sail {σ : SState} {m : MState} {w : Writes} {x : Word} (h : MCorr σ m) (hw : ∀ p ∈ w, Written p.1) :
    MCorr (Writes.sail w m x σ) (w.run m x) :=
  ⟨Writes.sail_corr h.user, (Writes.sail_get (by decide)).trans h.priv, Writes.sail_holds hw h.cells⟩

theorem MRegion.sail {rs} {σ : SState} {m : MState} {w : Writes} {x : Word} (h : MRegion rs σ)
    (hw : ∀ p ∈ w, Written p.1 = true ∧ (p.1 = .mtvec → bits 1 1 (p.2.eval m x) = 0)) : MRegion rs (Writes.sail w m x σ) := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    exact region_setC (hw p (List.mem_cons_self ..)).1 (hw p (List.mem_cons_self ..)).2 (ih fun q hq => hw q (List.mem_cons_of_mem _ hq))

/-- A table entry's writes, checked once: cells a program may change, `mtvec` not among them. -/
def Writes.ok (w : Writes) : Bool := w.all fun p => Written p.1 && p.1 != .mtvec
theorem Writes.ok_written {w : Writes} (h : Writes.ok w = true) : ∀ p ∈ w, Written p.1 := fun p hp => by
  have := List.all_eq_true.1 h p hp; simp at this; exact this.1
theorem Writes.ok_region {w : Writes} (h : Writes.ok w = true) {m : MState} {x : Word} :
    ∀ p ∈ w, Written p.1 = true ∧ (p.1 = .mtvec → bits 1 1 (p.2.eval m x) = 0) := fun p hp => by
  have := List.all_eq_true.1 h p hp; simp at this; exact ⟨this.1, fun e => absurd e this.2⟩

end RvLift.SailBridge
