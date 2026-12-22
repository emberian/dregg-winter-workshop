import SailBridge.MStep

/-!
# An instance: a bare-metal program that traps, returns and is interrupted

`exists_mcorr`: every running machine-mode state whose cells fit their registers is held by a Sail state of a bare-metal
region, whatever the platform's memory map, so `mrun_is_sail` is about something. `run`: seven steps of a program at `0x80000000` on a platform with a timer
at `0x2000000` and 2 GiB of RAM. It writes `mtvec`, makes an environment call, and in the handler enables the timer's interrupt, sets
`mepc`, stores the compare register and returns with `mret`; one tick of the clock later the timer's interrupt is taken. `reaches`: where it ends.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

/-- A value for every register: the cells and the pc of `m`, the region's fixed values, and each other register's default. -/
def mregVal (rs : List PMA_Region) (m : MState) : (r : Register) → RegisterType r
  | .mstatus => m.cell .mstatus
  | .misa => m.cell .misa
  | .mie => m.cell .mie
  | .mip => m.cell .mip
  | .mtvec => m.cell .mtvec
  | .mepc => m.cell .mepc
  | .mcause => m.cell .mcause
  | .mtval => m.cell .mtval
  | .mtval2 => m.cell .mtval2
  | .mtinst => m.cell .mtinst
  | .mscratch => m.cell .mscratch
  | .mhartid => m.cell .mhartid
  | .mcycle => m.cell .mcycle
  | .minstret => m.cell .minstret
  | .mtime => m.cell .mtime
  | .mtimecmp => m.cell .mtimecmp
  | .msip => (m.cell .msip).setWidth 32
  | .sig_meip => (m.cell .meiLine).setWidth 1
  | .sig_msip => (m.cell .msiLine).setWidth 1
  | .cur_privilege => sailPriv m.priv
  | .mideleg => 0#64
  | .hvip => 0#64
  | .menvcfg => 0#64
  | .sig_seip => 0#1
  | .sig_ssip => 0#1
  | .hgeie => 0#64
  | .mcountinhibit => 0#32
  | .mcyclecfg => 0#64
  | .minstretcfg => 0#64
  | r => regVal rs m.u r

/-- The cells hold what their registers can, and what the region asks of them. -/
structure CellsOk (m : MState) : Prop where
  misa : _get_Misa_C (m.cell .misa) = 1#1 ∧ _get_Misa_H (m.cell .misa) = 1#1 ∧ _get_Misa_I (m.cell .misa) = 1#1 ∧
    _get_Misa_M (m.cell .misa) = 1#1 ∧ _get_Misa_S (m.cell .misa) = 1#1 ∧ _get_Misa_U (m.cell .misa) = 1#1
  tvec : bits 1 1 (m.cell .mtvec) = 0
  hart : m.cell .mhartid = 0
  msip : (m.cell .msip).toNat < 2 ^ 32
  mei : (m.cell .meiLine).toNat < 2
  msi : (m.cell .msiLine).toNat < 2

theorem narrow {n : Nat} {w : Word} (h : w.toNat < 2 ^ n) : w = (w.setWidth n).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt w.isLt]

/-- **The hypotheses are inhabited.** -/
theorem exists_mcorr (rs : List PMA_Region) (m : MState) (hs : m.u.status = .running) (hk : CellsOk m) : ∃ σ, MRegion rs σ ∧ MCorr σ m := by
  obtain ⟨R, hR⟩ := exists_regs (mregVal rs m)
  obtain ⟨M, hM⟩ := exists_mem m.u.mem (2 ^ 64)
  refine ⟨{ (default : SState) with regs := R, mem := M }, ?_, ⟨⟨fun j hj => ?_, hR _, fun a => ?_, hs⟩, hR _, fun c => ?_⟩⟩
  · exact {
      misa := ⟨_, hR _, hk.misa⟩
      mseccfg := ⟨_, hR _, (by decide : _get_Seccfg_PMM 0#64 = 0#2)⟩
      tvec := ⟨_, hR _, hk.tvec⟩
      hart := (hR _).trans (congrArg some hk.hart)
      pmp := ⟨_, hR _, fun i => by simp only [mregVal, regVal]; rw [show (Vector.replicate 64 0#8)[i] = 0#8 by simp]; decide⟩
      pma := hR _
      htif := hR _
      mideleg := hR _
      hvip := hR _
      menvcfg := ⟨_, hR _, (by decide : _get_MEnvcfg_STCE 0#64 = 0#1)⟩
      lines := ⟨hR _, hR _, hR _⟩
      inhibit := ⟨_, hR _, (by decide : _get_Counterin_CY 0#32 = 0#1), (by decide : _get_Counterin_IR 0#32 = 0#1)⟩
      filter := ⟨_, _, hR _, hR _, (by decide : _get_CountSmcntrpmf_MINH 0#64 = 0#1), (by decide : _get_CountSmcntrpmf_MINH 0#64 = 0#1)⟩
      active := hR _
      elp := hR _
      trigger := hR _
      complete := fun r => by simp only [hR r]; rfl }
  · fin32_cases j
    · exact absurd rfl hj
    all_goals (simp only [getX, xreg, hR]; rfl)
  · simp only [hM, a.isLt, ite_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · cases c
    case msip => exact ⟨_, hR _, narrow hk.msip⟩
    case meiLine => exact ⟨_, hR _, narrow (n := 1) hk.mei⟩
    case msiLine => exact ⟨_, hR _, narrow (n := 1) hk.msi⟩
    all_goals exact hR _

namespace MStepExample

/-- The timer's window, then the RAM. -/
def platform : List PMA_Region :=
  [{ base := 0x2000000, size := 0xC000, include_in_device_tree := false
     attributes := { (default : PMA) with readable := true, writable := true, executable := false } }, StepExample.ram]

/-- The words of the program: `csrrw x0, mtvec, x5; ecall; nop`, and the handler `csrrw x0, mie, x6; csrrw x0, mepc, x7; sd x8, 0(x9); mret`. -/
def word (a : Nat) : BitVec 32 :=
  match a with
  | 0x80000000 => 0x30529073
  | 0x80000004 => 0x00000073
  | 0x80000008 => 0x00000013
  | 0x80000100 => 0x30431073
  | 0x80000104 => 0x34139073
  | 0x80000108 => 0x0084b023
  | 0x8000010c => 0x30200073
  | _ => 0

def m0 : MState where
  u := {
    pc := 0x80000000
    x := fun r => match r.val with
      | 5 => 0x80000100 | 6 => 0x80 | 7 => 0x80000008 | 8 => 1 | 9 => 0x2004000 | _ => 0
    mem := fun a => (word (a.toNat / 4 * 4)).extractLsb' (8 * (a.toNat % 4)) 8
    input := []
    output := []
    status := .running }
  priv := .M
  cell := fun
    | .mstatus => 8
    | .misa => 0x8000000000141184
    | .mtimecmp => 0xffffffffffffffff
    | _ => 0

/-- One tick of the clock before the seventh step. -/
def inputs (j : Nat) : Inputs := { ticks := if j = 6 then 1 else 0, mei := false, msi := false }

/-- The state the `j`-th step starts from. -/
abbrev at' (j : Nat) : MState := (MState.steps machineTable inputs j m0).input (inputs j)

theorem code_ok (s : State) (h4 : aligned4 s.pc = true) (h : 0x80000000 ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ 0x80002000)
    (hm : matching_pma_region platform (.Physaddr s.pc) 4 = some StepExample.ram) : CodeOk platform s := by
  obtain ⟨e1, e2, e3, e4⟩ := windows_eq
  rw [CodeOk, if_pos h4]
  refine ⟨by omega, ⟨StepExample.ram, hm, rfl, rfl, rfl⟩, .inr ?_, .inr ?_⟩
  · rw [e1, e2]; simp; omega
  · rw [e3, e4]; simp; omega

/-- A step that takes no interrupt, by its instruction. -/
theorem ok_of {m1 : MState} (d : MInstr) (hp : m1.priv = .M) (hi : (linesTable.run m1 0).interrupt machineTable = none)
    (h4 : aligned4 (linesTable.run m1 0).u.pc = true) (h2 : aligned2 (linesTable.run m1 0).u.pc = true)
    (hpc : 0x80000000 ≤ (linesTable.run m1 0).u.pc.toNat ∧ (linesTable.run m1 0).u.pc.toNat + 4 ≤ 0x80002000)
    (hm : matching_pma_region platform (.Physaddr (linesTable.run m1 0).u.pc) 4 = some StepExample.ram)
    (hd : decodeM (Isa.fetch (linesTable.run m1 0).u) = some d)
    (hk : match d with
      | .illegal => True
      | .mret => bits 12 11 ((linesTable.run m1 0).cell .mstatus) ≠ 2
      | .csr op _ src num => (csrWrites op src && csrReadOnly num) = true ∨
          ∃ r w, machineTable.csr num = some (r, w) ∧ (csrWrites op src = true → w.isSome)
      | .user .ecall _ | .user .ebreak _ => True
      | .user i len => (execLen len i (linesTable.run m1 0).u).status = .running ∧ ∀ p ∈ accesses (semAt len i) (linesTable.run m1 0).u,
          bits 17 17 ((linesTable.run m1 0).cell .mstatus) = 0 ∧ p.2.toNat % p.1 = 0 ∧ (Ordinary platform p.2 p.1 ∨ ClintAccess platform p.2 p.1)) :
    MStepOk platform machineTable m1 := by
  refine ⟨hp, ?_⟩
  simp only [show machineTable.lines = linesTable from rfl, hi, hd]
  refine ⟨h2, code_ok _ h4 hpc hm, ?_⟩
  cases d with
  | user i len => cases i <;> exact hk
  | _ => exact hk

theorem step_ok : ∀ j < 7, MStepOk platform machineTable (at' j) := by
  intro j hj
  match j, hj with
  | 0, _ =>
    exact ok_of (.csr .rw 0 (.inl 5) 0x305) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rfl) (by decide +kernel) (.inr ⟨_, _, rfl, fun _ => rfl⟩)
  | 1, _ =>
    exact ok_of (.user .ecall 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rfl) (by decide +kernel) trivial
  | 2, _ =>
    exact ok_of (.csr .rw 0 (.inl 6) 0x304) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rfl) (by decide +kernel) (.inr ⟨_, _, rfl, fun _ => rfl⟩)
  | 3, _ =>
    exact ok_of (.csr .rw 0 (.inl 7) 0x341) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rfl) (by decide +kernel) (.inr ⟨_, _, rfl, fun _ => rfl⟩)
  | 4, _ =>
    refine ok_of (.user (.store .sd 9 8 0) 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rfl) (by decide +kernel) ⟨by decide +kernel, fun p hp => ?_⟩
    have e : accesses (semAt 4 (.store .sd 9 8 0)) (linesTable.run (at' 4) 0).u = [(8, 0x2004000)] := by decide +kernel
    rw [e] at hp; obtain rfl := List.mem_singleton.1 hp
    exact ⟨by decide +kernel, by decide +kernel, .inr ⟨rfl, by decide +kernel, _, rfl, rfl, rfl⟩⟩
  | 5, _ =>
    exact ok_of .mret (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rfl) (by decide +kernel) (by decide +kernel)
  | 6, _ =>
    have hi : (linesTable.run (at' 6) 0).interrupt machineTable = some 7 := by decide +kernel
    refine ⟨by decide +kernel, ?_⟩
    simp only [show machineTable.lines = linesTable from rfl, hi]

/-- **The run is Sail's**, from every Sail state that holds the program at its start. -/
theorem run (σ : SState) (w : Bool) (h : MRegion platform σ) (hc : MCorr σ m0) :
    ∃ σ', seq (sailSteps inputs w 7) σ = .ok () σ' ∧ MCorr σ' (MState.steps machineTable inputs 7 m0) ∧ MRegion platform σ' :=
  mrun_is_sail platform σ m0 inputs w h hc 7 step_ok

/-- There is such a state. -/
theorem start : ∃ σ, MRegion platform σ ∧ MCorr σ m0 :=
  exists_mcorr platform m0 rfl ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The seventh step took the timer's interrupt: the hart is in the handler, `mcause` names the timer, `mepc` the instruction `mret` had
returned to; five instructions had retired (the environment call and the interrupt retire none). -/
theorem reaches : let m := MState.steps machineTable inputs 7 m0
    m.u.pc = 0x80000100 ∧ m.priv = .M ∧ m.cell .mcause = 0x8000000000000007 ∧ m.cell .mepc = 0x80000008 ∧ m.cell .minstret = 5 := by
  decide +kernel

end MStepExample

end RvLift.SailBridge

#assert_std_axioms RvLift.SailBridge.exists_mcorr RvLift.SailBridge.MStepExample.run RvLift.SailBridge.MStepExample.start
  RvLift.SailBridge.MStepExample.reaches
