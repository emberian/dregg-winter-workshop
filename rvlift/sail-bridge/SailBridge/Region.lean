import SailBridge.DecodeSail
import SailBridge.Derive

/-!
# A region of machine-mode code, and the states of the two machines in it

`Corr σ s`: the Sail state σ holds the running state `s` of `RvLift.Isa`, between steps. `Hart rs σ`: what fetching and
executing an instruction in machine mode asks of the hart, on a platform whose memory map is `rs`. `Region rs σ`: what a
region of machine-mode code that takes no interrupt fixes once. `StepOk rs s i`: what one step
must meet, a computation on `s`. `exists_corr`: every running state is held by a Sail state in the region,
so `Region` and `Corr` together are inhabited for every memory map.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

/-- The Sail state `σ` holds the running state `s`, between steps. -/
structure Corr (σ : SState) (s : State) : Prop where
  regs : Agrees σ s
  pc : σ.regs.get? Register.PC = some s.pc
  mem : MemAgrees σ s
  running : s.status = .running

/-- The `n` bytes from `a` do not meet the window of `size` bytes at `base`. -/
def Apart (a : Word) (n : Nat) (base size : Word) : Prop :=
  a.toNat + n ≤ base.toNat ∨ base.toNat + size.toNat ≤ a.toNat

/-- The two windows in the pinned configuration. -/
theorem windows_eq : plat_clint_base = 0x2000000#64 ∧ plat_clint_size = 0xC000#64 ∧
    plat_sig_base = 0xC000000#64 ∧ plat_sig_size = 0x20#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- The `n` bytes from `a` are ordinary memory for a platform whose PMA regions are `rs`: inside one
region that is readable, writable and executable, and apart from the two register windows the model
gives its platform, the CLINT and the interrupt generator (`windows_eq` has their values). -/
def Ordinary (rs : List PMA_Region) (a : Word) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧
  (∃ r, matching_pma_region rs (.Physaddr a) n = some r ∧
    r.attributes.readable = true ∧ r.attributes.writable = true ∧ r.attributes.executable = true) ∧
  Apart a n plat_clint_base plat_clint_size ∧ Apart a n plat_sig_base plat_sig_size

/-- **What fetching and executing in machine mode asks of the hart.** -/
structure Hart (rs : List PMA_Region) (σ : SState) : Prop where
  /-- machine mode: Sail translates no address -/
  priv : σ.regs.get? Register.cur_privilege = some Privilege.Machine
  /-- pointer masking off -/
  mseccfg : ∃ c, σ.regs.get? Register.mseccfg = some c ∧ _get_Seccfg_PMM c = 0#2
  /-- the M and C extensions on -/
  misa : ∃ x, σ.regs.get? Register.misa = some x ∧ _get_Misa_M x = 1#1 ∧ _get_Misa_C x = 1#1
  /-- the hart is not in a wait state -/
  active : σ.regs.get? Register.hart_state = some (.HART_ACTIVE ())
  /-- no landing pad expected -/
  elp : σ.regs.get? Register.elp = some 0#1
  /-- no pending write of a debug trigger -/
  trigger : σ.regs.get? Register.written_trigger_index = some none
  /-- every PMP entry is off -/
  pmp : ∃ v, σ.regs.get? Register.pmpcfg_n = some v ∧ ∀ i : Fin 64, _get_Pmpcfg_ent_A v[i] = 0#2
  /-- the platform's memory map -/
  pma : σ.regs.get? Register.pma_regions = some rs
  /-- no HTIF device -/
  htif : σ.regs.get? Register.htif_tohost_base = some none
  /-- every register of the model has a value -/
  complete : Complete σ

/-- `mstatus.MPRV = 0`: data accesses are the current mode's. -/
def NoMprv (σ : SState) : Prop := ∃ m, σ.regs.get? Register.mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1

/-- **What a region of machine-mode code fixes once.** No step of `StepOk` code changes any of it. -/
structure Region (rs : List PMA_Region) (σ : SState) : Prop extends Hart rs σ where
  /-- `mstatus.MIE = 0`: machine mode takes no interrupt; `MPRV = 0`: data accesses are machine mode's -/
  mstatus : ∃ m, σ.regs.get? Register.mstatus = some m ∧ _get_Mstatus_MIE m = 0#1 ∧ _get_Mstatus_MPRV m = 0#1

theorem Region.noMprv {rs} {σ : SState} (h : Region rs σ) : NoMprv σ := by
  obtain ⟨m, h1, _, h2⟩ := h.mstatus; exact ⟨m, h1, h2⟩

/-- The data accesses of a meaning at `s`: width in bytes and address. -/
def accesses (m : Sem) (s : State) : List (Nat × Word) :=
  (m.terms.flatMap Term.loads).map (fun p => (p.1.width.bytes, p.2.eval s)) ++
    match m.store with | some (w, a, _) => [(w.bytes, a.eval s)] | none => []

/-- The bytes that a fetch at the pc reads are ordinary memory: the four at a 4-aligned pc, whatever the instruction's
length; otherwise the parcel, and the next one when it starts a 32-bit instruction. -/
def CodeOk (rs : List PMA_Region) (s : State) : Prop :=
  if aligned4 s.pc then Ordinary rs s.pc 4
  else Ordinary rs s.pc 2 ∧ (isWide (parcel s) = true → Ordinary rs (s.pc + 2) 2)

/-- **What each step must meet**, all of it a computation on `s`; `i` is the instruction at the pc and `len` its length. -/
structure StepOk (rs : List PMA_Region) (s : State) (i : Instr) (len : Word) : Prop where
  /-- the pc is even, and the code there is in ordinary memory -/
  even : aligned2 s.pc = true
  code : CodeOk rs s
  /-- it is an instruction of the table, 32-bit or compressed, that is not an environment call -/
  dec : decodeAt s = some (i, len)
  env : i ≠ .ecall ∧ i ≠ .ebreak
  /-- each data access is naturally aligned and in ordinary memory -/
  data : ∀ p ∈ accesses (semAt len i) s, p.2.toNat % p.1 = 0 ∧ Ordinary rs p.2 p.1
  /-- the step does not fault (a jump's target is even) -/
  runs : (step s).status = .running

/-! ## The hypotheses are inhabited -/

/-- Any total memory is held by some Sail byte map. -/
theorem exists_mem (m : Mem) : ∀ n : Nat, ∃ M : Std.ExtHashMap Nat (BitVec 8),
    ∀ k, M[k]? = if k < n then some (m (BitVec.ofNat 64 k)) else none
  | 0 => ⟨∅, fun k => by simp⟩
  | n + 1 => by
    obtain ⟨M, hM⟩ := exists_mem m n
    refine ⟨M.insert n (m (BitVec.ofNat 64 n)), fun k => ?_⟩
    rw [Std.ExtHashMap.getElem?_insert, hM]
    by_cases h : n = k
    · subst h; simp
    · have : (n == k) = false := by simpa using h
      rw [this]; simp only [Bool.false_eq_true, ite_false]
      by_cases h1 : k < n
      · simp [h1, Nat.lt_succ_of_lt h1]
      · simp [h1, show ¬ k < n + 1 by omega]

/-- A value for every register: the integer registers and the pc of `s`, the region's fixed values,
and each other register's default. -/
def regVal (rs : List PMA_Region) (s : State) : (r : Register) → RegisterType r
  | .x1 => s.x 1
  | .x2 => s.x 2
  | .x3 => s.x 3
  | .x4 => s.x 4
  | .x5 => s.x 5
  | .x6 => s.x 6
  | .x7 => s.x 7
  | .x8 => s.x 8
  | .x9 => s.x 9
  | .x10 => s.x 10
  | .x11 => s.x 11
  | .x12 => s.x 12
  | .x13 => s.x 13
  | .x14 => s.x 14
  | .x15 => s.x 15
  | .x16 => s.x 16
  | .x17 => s.x 17
  | .x18 => s.x 18
  | .x19 => s.x 19
  | .x20 => s.x 20
  | .x21 => s.x 21
  | .x22 => s.x 22
  | .x23 => s.x 23
  | .x24 => s.x 24
  | .x25 => s.x 25
  | .x26 => s.x 26
  | .x27 => s.x 27
  | .x28 => s.x 28
  | .x29 => s.x 29
  | .x30 => s.x 30
  | .x31 => s.x 31
  | .PC => s.pc
  | .cur_privilege => .Machine
  | .hart_state => .HART_ACTIVE ()
  | .misa => 0x1004#64
  | .pma_regions => rs
  | .mstatus => 0#64
  | .mseccfg => 0#64
  | .elp => 0#1
  | .written_trigger_index => none
  | .htif_tohost_base => none
  | .pmpcfg_n => Vector.replicate 64 0#8
  | r => by cases r <;> exact default

theorem exists_regs (g : (r : Register) → RegisterType r) : ∃ R : Std.ExtDHashMap Register RegisterType,
    ∀ r, R.get? r = some (g r) := by
  have key : ∀ L : List Register, ∃ R : Std.ExtDHashMap Register RegisterType, ∀ r ∈ L, R.get? r = some (g r) := by
    intro L
    induction L with
    | nil => exact ⟨∅, fun r h => by cases h⟩
    | cons a L ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨R.insert a (g a), fun r hr => ?_⟩
      rw [Std.ExtDHashMap.get?_insert]
      by_cases h : a = r
      · subst h; simp
      · have h' : (a == r) = false := by simpa using h
        simp only [h', Bool.false_eq_true, dite_false]
        exact hR r (by cases hr with | head => exact absurd rfl h | tail _ h => exact h)
  obtain ⟨R, hR⟩ := key ((List.range 256).map Register.ofNat)
  refine ⟨R, fun r => hR r (List.mem_map.2 ⟨r.ctorIdx, List.mem_range.2 ?_, Register.ofNat_ctorIdx r⟩)⟩
  cases r <;> decide

/-- **The hypotheses are inhabited**: every running state of the machine is held by a Sail state in
the region, whatever the platform's memory map. -/
theorem exists_corr (rs : List PMA_Region) (s : State) (hs : s.status = .running) :
    ∃ σ, Region rs σ ∧ Corr σ s := by
  obtain ⟨R, hR⟩ := exists_regs (regVal rs s)
  obtain ⟨M, hM⟩ := exists_mem s.mem (2 ^ 64)
  refine ⟨{ (default : SState) with regs := R, mem := M }, ?_, ?_⟩
  · exact {
      priv := hR _
      mstatus := ⟨_, hR _, (by decide : _get_Mstatus_MIE 0#64 = 0#1), (by decide : _get_Mstatus_MPRV 0#64 = 0#1)⟩
      mseccfg := ⟨_, hR _, (by decide : _get_Seccfg_PMM 0#64 = 0#2)⟩
      misa := ⟨_, hR _, (by decide : _get_Misa_M 0x1004#64 = 1#1), (by decide : _get_Misa_C 0x1004#64 = 1#1)⟩
      active := hR _
      elp := hR _
      trigger := hR _
      pmp := ⟨_, hR _, fun i => by simp only [regVal]; rw [show (Vector.replicate 64 0#8)[i] = 0#8 by simp]; decide⟩
      pma := hR _
      htif := hR _
      complete := fun r => by simp only [hR r]; rfl }
  · refine ⟨fun j hj => ?_, hR _, fun a => ?_, hs⟩
    · fin32_cases j
      · exact absurd rfl hj
      all_goals (simp only [getX, xreg, hR]; rfl)
    · simp only [hM, a.isLt, ite_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end RvLift.SailBridge
