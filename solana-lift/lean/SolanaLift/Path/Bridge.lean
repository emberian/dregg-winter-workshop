import SolanaLift.Path.RunLift
import SolanaLift.Path.Mapped
import SolanaLift.Refine.RunSyscalls
import SolanaLift.Refine.LiftKeys

/-!
# A lifted run on the runtime's multi-region input reaches `Svm.bpfExecute`

Current mainnet (`virtual_address_space_adjustments`, `account_data_direct_mapping`) hands a
program its input as several regions: per account a metadata region of the serialization
buffer and a region that maps the account's data. trjitt's machine enters such a run as
`spaceVm` of a `RunShape` and an input space (`SolanaLift.Path.RunDump`), and the lifted paths
(`run_lowerWrites`, `run_lane`) conclude about runs from it. This file joins those runs to the
runtime model.

* `Laid`, `SpaceHolds`, `regionShape` (`SolanaLift.Path.Mapped`): the facts of the runtime's
  input regions `MemRel` uses, the space holding each region's bytes at its offset, and a
  region's offset, size and writability. `serialize_mapped` proves them for every instruction,
  with the aligned layout's buffer as the space.
* `space_rel`: `Svm.Program.initState` on those regions, with the runtime's zero stack and heap
  and the ELF's read-only image, is related (`StateRel`) to `spaceVm` of their shape and space.
* `bpfExecute_return`: a run of trjitt's machine from there to a normal exit makes
  `Svm.bpfExecute` return `Svm.bpfReturn` of a related state.
* `bpfExecute_of_space`: with the run's exit code and final region bytes, the result is
  `spaceReturn`: the program error of a nonzero code, or the runtime's read-back of the regions
  (`pullAccounts`, `bufferAfter`, `deserializeParameters`). `bpfExecute_fail_of_space`: a nonzero
  code fails the instruction whatever the run left in memory.
* `liftCtx`, `lift_path_rel`: the executor with its memory, log, sysvar and derivation rules,
  reading the slot's sysvars as words of the path; its paths are runs under `liftHandler`, whose every key is
  the runtime's on the bank's invocation contexts of a top-level instruction (`keyRel_lift`,
  `HandlerCtx`).
* `bpfExecute_of_liftPath`: a path the executor follows to the outermost exit is
  `Svm.bpfExecute` returning `spaceReturn` of its register 0 and its final cells
  (`finalBytes`, `inputAt_final`), on every bank whose sysvar cache the path's sysvar words hold.
  `bpfExecute_fail_of_liftLane`: a satisfied lane of a failing
  path's exit circuit (`exitSpec`) fails the instruction with the lane's exit code.
* `bpfExecute_fail_of_mappedLane`: the same on mainnet's layout for every instruction of the
  template's shape, the region facts discharged by `serialize_mapped`.

The read-back after direct mapping in closed form, for instructions whose accounts are first
references and programs that change only account data, is `SolanaLift.Path.ReadBack`. What is
open: that read-back with repeated references, and for programs that change lamports, owners or
lengths; syscall keys under `virtual_address_space_adjustments` (the memory and log
keys are proved with it inactive).
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench SolanaLift.Refine

set_option autoImplicit false

/-- The registers the runtime starts a program with (v0 and v3: r10 at the top of the first
    frame). -/
def entryRegs (r2 : UInt64) : Array UInt64 := #[0, 0x400000000, r2, 0, 0, 0, 0, 0, 0, 0, 0x200001000]

theorem inputAt_spaceVm (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape)
    (space : ByteArray) (cu : Int64) {i : Nat} (hi : i < sh.regions.size) :
    inputAt (spaceVm image prog sh space cu).mem i = regionOf space sh.regions[i] := by
  unfold inputAt
  by_cases h0 : i = 0
  · subst h0
    simp [spaceVm, RunShape.first, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  · simp only [h0, if_false, spaceVm]
    rw [getElem!_pos _ _ (by simp [RunShape.rest]; omega)]
    simp only [Array.getElem_map, RunShape.rest, Array.getElem_extract]
    congr 2
    omega

/-- **The runtime's entry state on several input regions is `spaceVm`.** For a certified
    program, `Svm.Program.initState` with the ELF's read-only image, the runtime's zero stack,
    a zero heap of `heapSize ≥ sh.heap` bytes and the input regions `rs`, with `r2`, is related
    to trjitt's `spaceVm` on the shape of `rs` and a space holding their bytes, when the
    shape's registers are the runtime's and its stack fits the runtime's.

    Who discharges the hypotheses: `rc`, `certifyRuntime`; `lay`, the serializer's regions
    (a computation on the instruction); `hsh`, `hspace`, `hregs`, `hstack`, `hheap`, the shape
    and space the lifted path is for, against the serialized regions (computations);
    `hheap'`, `hcu`, the invocation's heap and meter. -/
theorem space_rel {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf)
    {sh : RunShape} {space : ByteArray} {rs : Array Svm.InputRegion} (lay : Laid rs)
    (hsh : sh.regions = rs.map regionShape) (hspace : SpaceHolds space rs) {r2 : UInt64}
    (hregs : sh.regs = entryRegs r2) (hstack : sh.stack ≤ Svm.stackMax) {heapSize : Nat}
    (hheap : sh.heap ≤ heapSize) (hheap' : heapSize ≤ 2 ^ 32) (cu : Nat) (hcu : cu < 2 ^ 63)
    (resize : Int) :
    StateRel (rc.loaded.toProgram f) (spaceVm rc.image rc.prog sh space (Int64.ofInt cu))
      ((rc.loaded.toProgram f).initState cu
        { rodata := rc.loaded.image.extract 0 rc.loaded.rodataSz, stack := Svm.Bytes.zeros Svm.stackMax,
          heap := Svm.Bytes.zeros heapSize, input := rs, resizeDelta := resize } r2) := by
  have hp := rc.progRel
  have hv := rc.version
  have hpv : rc.prog.version = rc.image.version :=
    (Decompile.decoded_config _ rc.verified).1.version
  have hsv : (rc.loaded.toProgram f).version = version rc.image.version := by rw [hp.version, hpv]
  have hsb : (rc.loaded.toProgram f).version.manualStackFrameBump = false := by
    rw [hsv]; exact bump_version hv
  have hsz : sh.regions.size = rs.size := by rw [hsh, Array.size_map]
  have hshi : ∀ i (h : i < rs.size), sh.regions[i]'(hsz ▸ h) = regionShape rs[i] := by
    intro i h; simp only [hsh, Array.getElem_map]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [spaceVm, hregs, entryRegs]
  · rintro ⟨q, hq16⟩ hq
    simp only at hq
    simp only [spaceVm, hregs, entryRegs, Svm.Program.initState, Svm.Machine.getReg, hsb]
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
      q = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Svm.stackRegionStart, Svm.stackFrameSize, Svm.inputRegionStart] <;> rfl
  · simp only [spaceVm, MainnetBench.scenarioVm, Svm.Program.initState]; exact hp.entry.symm
  · simpa [Svm.Program.initState] using hcu
  · rfl
  · simp [spaceVm, MainnetBench.scenarioVm, Svm.Program.initState, FramesRel]
  · have hlow : (rc.loaded.toProgram f).memCfg.lowerRodata = rc.image.version.lowerRodataVaddr := by
      simp only [Svm.Program.memCfg, hsv, lowerRodata_version]
    refine ⟨?_, ?_, rfl, ?_, ?_, rfl, ?_, fun i hi => ?_, fun i k hik hk => ?_, ?_⟩
    · simp only [spaceVm, MainnetBench.scenarioVm, Svm.Program.initState, hlow]
      exact ⟨_, rodataB_window rc.rodata⟩
    · refine ⟨rfl, ?_, ?_, fun i _ => by
        show (zeroByteArray sh.stack).get! i = (Svm.Bytes.zeros Svm.stackMax).get! (0 + i)
        rw [zeroByteArray_get, zeros_get]⟩
      · show 0 + (zeroByteArray sh.stack).size ≤ (Svm.Bytes.zeros Svm.stackMax).size
        simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, zeroByteArray,
          ElfReloc.zeroByteArray_size]
        omega
      · show (Svm.Bytes.zeros Svm.stackMax).size ≤ 2 ^ 32
        simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Svm.stackMax]; omega
    · show (Svm.Bytes.zeros Svm.stackMax).size ≤ 2 ^ 31
      simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Svm.stackMax]; omega
    · have hz : (Svm.Bytes.zeros heapSize).size = heapSize := by
        simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate]
      refine ⟨rfl, ?_, by show (Svm.Bytes.zeros heapSize).size ≤ 2 ^ 32; rw [hz]; exact hheap',
        fun i _ => by
          show (zeroByteArray sh.heap).get! i = (Svm.Bytes.zeros heapSize).get! (0 + i)
          rw [zeroByteArray_get, zeros_get]⟩
      show 0 + (zeroByteArray sh.heap).size ≤ (Svm.Bytes.zeros heapSize).size
      rw [hz, zeroByteArray, ElfReloc.zeroByteArray_size]; omega
    · show rs.size = (sh.rest.map (regionOf space)).size + 1
      simp only [Array.size_map, RunShape.rest, Array.size_extract, hsz]
      have := lay.nonempty
      omega
    · show InputRel (inputAt (spaceVm rc.image rc.prog sh space (Int64.ofInt cu)).mem i) rs[i]
      rw [inputAt_spaceVm _ _ _ _ _ (hsz ▸ hi), hshi i hi]
      refine ⟨rfl, hspace i hi, rfl, lay.reserved i hi, lay.small i hi⟩
    · exact lay.ordered i k hik hk
    · show (regionOf space sh.first).vaddr = Svm.inputRegionStart
      have h0 := lay.nonempty
      have e : sh.first = regionShape (rs[0]'h0) := by
        unfold RunShape.first
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hsz ▸ h0), Option.getD_some,
          hshi 0 h0]
      rw [e]
      show inputBase + (rs[0]'h0).vaddrOffset.toUInt64 = _
      rw [lay.first]; rfl

/-! ## The read-back looks at each region's bytes and writability -/

/-- What of an input region the runtime's read-back uses: its bytes and writability. -/
def seen (r : Svm.InputRegion) : Svm.InputRegion :=
  { vaddrOffset := 0, data := r.data, addressSpaceReserved := 0, writable := r.writable }

theorem foldl_zip_seen {γ : Type} (F : γ → Svm.RegionDesc × Svm.InputRegion → γ)
    (hF : ∀ c d x, F c (d, seen x) = F c (d, x)) (regions : Array Svm.RegionDesc)
    (a : Array Svm.InputRegion) (init : γ) :
    (regions.zip a).foldl F init = (regions.zip (a.map seen)).foldl F init := by
  rw [Array.zip_map_right, Array.foldl_map]
  congr 1
  funext c y
  rcases y with ⟨d, x⟩
  exact (hF c d x).symm

/-- `Svm.pullAccounts` reads the regions' bytes and writability and the growth total. -/
theorem pull_congr (regions : Array Svm.RegionDesc) (instr : Svm.InstrInfo) (t : Svm.TxnCtx)
    {a b : Svm.Memory} (hr : a.resizeDelta = b.resizeDelta) (h : a.input.map seen = b.input.map seen) :
    Svm.pullAccounts regions instr t a = Svm.pullAccounts regions instr t b := by
  unfold Svm.pullAccounts
  rw [foldl_zip_seen _ (fun c d x => ?_) _ a.input, foldl_zip_seen _ (fun c d x => ?_) _ b.input, h, hr]
  all_goals cases d.account <;> simp [seen, Svm.TxnCtx.syncMappedData]

/-- `Svm.Serialized.bufferAfter` reads the regions' bytes. -/
theorem bufferAfter_congr (sr : Svm.Serialized) {a b : Array Svm.InputRegion}
    (h : a.map seen = b.map seen) : sr.bufferAfter a = sr.bufferAfter b := by
  unfold Svm.Serialized.bufferAfter
  rw [foldl_zip_seen _ (fun c d x => ?_) _ a, foldl_zip_seen _ (fun c d x => ?_) _ b, h]
  all_goals simp [seen]

/-- The runtime's input regions `rs` with their bytes replaced by `D`. -/
def withData (rs : Array Svm.InputRegion) (D : Nat → ByteArray) : Array Svm.InputRegion :=
  rs.mapIdx fun i r => { r with data := D i }

/-- A memory whose input regions are `rs` holding `D`, with growth total `resize`: all the
    runtime's read-back looks at once a program has stopped. -/
def finMem (rs : Array Svm.InputRegion) (D : Nat → ByteArray) (resize : Int) : Svm.Memory :=
  { Svm.Memory.empty with input := withData rs D, resizeDelta := resize }

/-- What `Svm.bpfReturn` makes of a program that stopped with `code` in r0, `cu` units left and
    input regions `rs` holding `D`. -/
def spaceReturn (cfg : Svm.SerializeCfg) (sr : Svm.Serialized) (t : Svm.TxnCtx)
    (instr : Svm.InstrInfo) (rs : Array Svm.InputRegion) (D : Nat → ByteArray) (code : UInt64)
    (cu : Nat) : Svm.InstrOutcome :=
  let t₁ := Svm.pullAccounts sr.regions instr t (finMem rs D t.resizeDelta)
  if code.toNat ≠ 0 then ⟨t₁, cu, .fail (Svm.programError code.toNat)⟩
  else
    let r := Svm.deserializeParameters cfg t₁ instr false sr.preLens
      (sr.bufferAfter (withData rs D))
    ⟨r.2, cu, .ofExcept r.1⟩

/-! ## The theorem -/

set_option maxHeartbeats 1000000 in
/-- **The runtime's execution of the instruction is its read-back of a related state.** Under
    the hypotheses of `bpfExecute_of_space` about the program, the serialization, the shape and
    the space, a run of trjitt's machine from `spaceVm` to a normal exit after `N` units with
    `code` in r0 gives an `Svm` state `sv'` related to its end state, with the account-growth
    total of the transaction and `N` units spent, such that `Svm.bpfExecute` returns
    `Svm.bpfReturn` of `sv'`. Who discharges the hypotheses: as in `bpfExecute_of_space`. -/
theorem bpfExecute_return (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {sysJ : SyscallHandler}
    {Q : Svm.InvokeCtx → Prop}
    (hk : ∀ key, KeyRelOn (fun _ c => Q c) (rc.loaded.toProgram env.features) Eq key sysJ
      (Svm.syscallHandler env.features (rc.loaded.toProgram env.features).memCfg invoke))
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (hQ : ∀ c : Svm.InvokeCtx, c.features = env.features → c.sysvars = env.sysvars →
      c.isDeprecated = false → c.txn = t → Q c)
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (lay : Laid (sr.inputRegions t instr)) {sh : RunShape} {space : ByteArray}
    (hsh : sh.regions = (sr.inputRegions t instr).map regionShape)
    (hspace : SpaceHolds space (sr.inputRegions t instr))
    (hregs : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (cu N : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + N ≤ cu) {out : VmState} {F : Nat}
    (hrun : runFuel rc.prog sysJ F (spaceVm rc.image rc.prog sh space
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int))) = .halt .ok out)
    (left : out.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) - OfNat.ofNat N) :
    ∃ sv' : Svm.VmState, StateRel (rc.loaded.toProgram env.features) out sv' ∧
      sv'.mem.resizeDelta = t.resizeDelta ∧ sv'.cu = cu - Svm.heapCost env.heapSize - N ∧
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        Svm.bpfReturn (.ofFeatures env.features) sr t instr false sv' := by
  generalize hr2 : UInt64.ofNat
    (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0) =
    r2 at hregs
  generalize hcost : Svm.heapCost env.heapSize = cost at budget hrun left ⊢
  have hmax : env.heapSize ≤ 2 ^ 32 := by unfold Svm.heapMax at heapMax; omega
  have start := space_rel rc lay hsh hspace hregs hstack hheap hmax (cu - cost) (by omega)
    t.resizeDelta
  let ctx : Svm.InvokeCtx :=
    { features := env.features, txn := t, instr := instr, isDeprecated := false
      sysvars := env.sysvars, epochStakes := env.epochStakes, accMetas := sr.metas
      regions := sr.regions }
  obtain ⟨sv', c', any, hc', hs', resize⟩ := run_keyRelOn rc.progRel (I := (· = ctx))
    (fun key => KeyRelOn.mono (fun _ c hc => hc ▸ hQ ctx rfl rfl rfl rfl) (hk key))
    (fun a b ha hb => hb ▸ ha) start rfl hrun
  subst hc'
  simp only [ctx] at any
  have left' : sv'.cu = cu - cost - N :=
    cu_after (by omega) (by omega) hs'.cuSmall left hs'.cu
  refine ⟨sv', hs', resize, left', ?_⟩
  simp only [Svm.bpfExecute, ok, hcost, pure_bind, Id.run, show ¬ cost > cu by omega,
    show ¬ env.heapSize > Svm.heapMax by omega, ite_false, hr2, any]
  rfl

set_option maxHeartbeats 1000000 in
/-- **`Svm.bpfExecute` of a certified program from a run on its multi-region input.** The
    runtime serializes the instruction (`ok`) into input regions `rs = sr.inputRegions t instr`
    that lie as `Laid` asks. If trjitt's machine, entered as `spaceVm` on their shape and a
    space holding their bytes with the registers the runtime passes, runs the certified program
    under `sysJ` to a normal exit after `N` units with `code` in r0, keeping each region's
    writability and leaving region `i` holding `D i`, then `Svm.bpfExecute` charges the heap
    cost and `N` and returns what the runtime's read-back makes of `code` and `D`
    (`spaceReturn`): with `code ≠ 0` it fails with the program error of `code`; with
    `code = 0` it is the read-back of the regions.

    Who discharges the hypotheses: `rc`, `certifyRuntime`; `hk`, each key of `sysJ` against the
    runtime's handler on contexts of `Q` (`keyRel_lift` with `HandlerCtx`, `keyRel_default` for a
    run without syscalls), `hQ` that the invocation's context is one of them; `ok`, `lay`, the
    serialization (computations on the instruction); `hsh`, `hspace`, `hregs`, `hstack`,
    `hheap`, the shape and space against the serialized regions (computations); `hcu`,
    `heapMax`, `budget`, the invocation; `run`, the lifted path (`bpfExecute_of_liftPath`
    discharges it from the symbolic executor's run). -/
theorem bpfExecute_of_space (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {sysJ : SyscallHandler}
    {Q : Svm.InvokeCtx → Prop}
    (hk : ∀ key, KeyRelOn (fun _ c => Q c) (rc.loaded.toProgram env.features) Eq key sysJ
      (Svm.syscallHandler env.features (rc.loaded.toProgram env.features).memCfg invoke))
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (hQ : ∀ c : Svm.InvokeCtx, c.features = env.features → c.sysvars = env.sysvars →
      c.isDeprecated = false → c.txn = t → Q c)
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (lay : Laid (sr.inputRegions t instr)) {sh : RunShape} {space : ByteArray}
    (hsh : sh.regions = (sr.inputRegions t instr).map regionShape)
    (hspace : SpaceHolds space (sr.inputRegions t instr))
    (hregs : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (cu N : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + N ≤ cu) (code : UInt64) (D : Nat → ByteArray)
    (run : ∃ out : VmState, ∃ F : Nat, runFuel rc.prog sysJ F
        (spaceVm rc.image rc.prog sh space
          (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int))) = .halt .ok out ∧
      out.getReg 0 = code ∧
      out.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) - OfNat.ofNat N ∧
      out.mem.extRegions.size + 1 = (sr.inputRegions t instr).size ∧
      ∀ i (h : i < (sr.inputRegions t instr).size), (inputAt out.mem i).data = D i ∧
        (inputAt out.mem i).writable = (sr.inputRegions t instr)[i].writable) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      spaceReturn (.ofFeatures env.features) sr t instr (sr.inputRegions t instr) D code
        (cu - Svm.heapCost env.heapSize - N) := by
  obtain ⟨out, F, hrun, r0, left, hext, hfin⟩ := run
  obtain ⟨sv', hs', resize, left', hex⟩ := bpfExecute_return invoke env rc hk hQ ok lay hsh hspace
    hregs hstack hheap cu N hcu heapMax budget hrun left
  rw [hex]
  generalize hrs : sr.inputRegions t instr = rs at hext hfin ⊢
  have status : (sv'.getReg 0).toNat = code.toNat := by
    rw [← hs'.reg 0 (by decide)]
    exact congrArg UInt64.toNat r0
  have hsize : sv'.mem.input.size = rs.size := by rw [hs'.mem.count, hext]
  have hseen : sv'.mem.input.map seen = (withData rs D).map seen := by
    apply Array.ext (by simp [withData, hsize])
    intro i h1 h2
    have hi : i < rs.size := by simpa [hsize] using h1
    have hr := hs'.mem.input i (by simpa using h1)
    obtain ⟨hd, hw⟩ := hfin i hi
    simp only [Array.getElem_map, withData, Array.getElem_mapIdx, seen]
    rw [← hr.data, ← hr.writable, hd, hw]
  have pull : Svm.pullAccounts sr.regions instr t sv'.mem =
      Svm.pullAccounts sr.regions instr t (finMem rs D t.resizeDelta) :=
    pull_congr _ _ _ resize hseen
  have after : sr.bufferAfter sv'.mem.input = sr.bufferAfter (withData rs D) :=
    bufferAfter_congr sr hseen
  by_cases hc : code.toNat = 0
  · simp only [Svm.bpfReturn, pull, status, hc, ne_eq, not_true_eq_false, after, left',
      spaceReturn, Id.run, ite_false, pure_bind]
    rfl
  · simp only [Svm.bpfReturn, pull, status, hc, ne_eq, not_false_eq_true, ite_true, left',
      spaceReturn, Id.run]
    rfl

/-- **A run that stops with an error code fails the instruction.** Under the hypotheses of
    `bpfExecute_return`, a run of trjitt's machine from `spaceVm` to a normal exit after `N`
    units with `code ≠ 0` in r0 makes `Svm.bpfExecute` fail with the program error of `code`,
    charging the heap cost and `N`. Nothing is assumed of the memory the run leaves: the
    runtime keeps of it only what `Svm.pullAccounts` copies into the accounts, and a failed
    instruction's transaction is rolled back. Who discharges the hypotheses: as in
    `bpfExecute_of_space`; `hcode`, the path's exit (`exitSpec`). -/
theorem bpfExecute_fail_of_space (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {sysJ : SyscallHandler}
    {Q : Svm.InvokeCtx → Prop}
    (hk : ∀ key, KeyRelOn (fun _ c => Q c) (rc.loaded.toProgram env.features) Eq key sysJ
      (Svm.syscallHandler env.features (rc.loaded.toProgram env.features).memCfg invoke))
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (hQ : ∀ c : Svm.InvokeCtx, c.features = env.features → c.sysvars = env.sysvars →
      c.isDeprecated = false → c.txn = t → Q c)
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (lay : Laid (sr.inputRegions t instr)) {sh : RunShape} {space : ByteArray}
    (hsh : sh.regions = (sr.inputRegions t instr).map regionShape)
    (hspace : SpaceHolds space (sr.inputRegions t instr))
    (hregs : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (cu N : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + N ≤ cu) (code : UInt64) (hcode : code ≠ 0)
    (run : ∃ out : VmState, ∃ F : Nat, runFuel rc.prog sysJ F
        (spaceVm rc.image rc.prog sh space
          (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int))) = .halt .ok out ∧
      out.getReg 0 = code ∧
      out.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) - OfNat.ofNat N) :
    (Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).result =
        .fail (Svm.programError code.toNat) ∧
      (Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).cu =
        cu - Svm.heapCost env.heapSize - N := by
  obtain ⟨out, F, hrun, r0, left⟩ := run
  obtain ⟨sv', hs', -, left', hex⟩ := bpfExecute_return invoke env rc hk hQ ok lay hsh hspace
    hregs hstack hheap cu N hcu heapMax budget hrun left
  have status : (sv'.getReg 0).toNat = code.toNat := by
    rw [← hs'.reg 0 (by decide)]
    exact congrArg UInt64.toNat r0
  have hc : code.toNat ≠ 0 := fun e => hcode (UInt64.toNat_inj.mp e)
  rw [hex]
  simp only [Svm.bpfReturn, status, hc, ne_eq, not_false_eq_true, ite_true, left', Id.run]
  exact ⟨rfl, rfl⟩

/-! ## Paths with the proved syscalls -/

/-- The executor's context for runs of shape `sh`: the executor's syscall rules whose runtime
    bodies are proved to match (`liftSymKeys`: memory, log, sysvar getters and derivations), the
    slot's sysvars read as the words `slotSysvars` lays out, the derivations' call records stated
    with the runtime's hash and curve decision (`runCtx`'s `svmCrypto`). The handler its paths run under is `liftHandler`,
    whose keys are all the runtime's (`keyRel_lift`). -/
def liftCtx (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape)
    (known : List (Nat × UInt8)) : Decompile.Sym.Ctx :=
  runCtx image prog sh known slotSysvars liftSymKeys

/-- `run_path_rel` for `liftCtx` under `liftHandler` of a bank's feature set `f` and sysvar
    cache `sv`, the path's sysvar words `vars` holding the bytes of the cache's table (`hsv`). -/
theorem lift_path_rel {image : LoadedElf} {prog : VerifiedProgram}
    (slots : prog.insns.size = prog.numSlots) (f : Svm.FeatureSet) (sv : Svm.SysvarCache)
    {sh : RunShape} {known : List (Nat × UInt8)}
    {gs : List UInt64} {budget fuel : Nat} {hints rest : List Bool} {final : Decompile.Sym.St}
    {conds : List Decompile.Sym.Cond}
    (ran : Decompile.Sym.run (liftCtx image prog sh known) none (fun _ => false) budget fuel
      (runSt prog sh gs) hints [] = .ok (.exit final, rest, conds))
    {space : ByteArray} (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, Decompile.Sym.lookup known j = some v → space.get! j = v)
    {vars : List UInt64}
    (hsv : Decompile.Sym.SvRel (liftCtx image prog sh known) (spaceEnv prog space vars) (tableOf sv))
    (hbud : (budget : Int) ≤ cu.toInt) (hc : ∀ x ∈ conds, x.holds (spaceEnv prog space vars)) :
    ∃ out k, (∀ F, runFuel prog (liftHandler (svmCfg prog f sv)) (k + F) (spaceVm image prog sh space cu) =
        .halt .ok out) ∧
      Decompile.Sym.Rel (liftCtx image prog sh known) (spaceEnv prog space vars) cu.toInt final out :=
  run_path_rel slots (sysOk_lift (svmCfg prog f sv) rfl) ran cu hok hknown hsv hbud hc

/-- A run of the executor that reaches the outermost exit charged at most its budget. -/
theorem run_exit_used (cx : Decompile.Sym.Ctx) (oracle : Option Decompile.Sym.Env)
    (stop : Nat → Bool) (budget : Nat) :
    ∀ (n : Nat) (σ : Decompile.Sym.St) (hints : List Bool) (conds : List Decompile.Sym.Cond)
      (final : Decompile.Sym.St) (rest : List Bool) (cs : List Decompile.Sym.Cond),
      Decompile.Sym.run cx oracle stop budget n σ hints conds = .ok (.exit final, rest, cs) →
      final.used ≤ budget := by
  intro n
  induction n with
  | zero => intro σ hints conds final rest cs hr; simp [Decompile.Sym.run] at hr
  | succ n ih =>
    intro σ hints conds final rest cs hr
    simp only [Decompile.Sym.run] at hr
    split at hr
    · cases hr
    split at hr
    · cases hr
    · split at hr
      · rename_i hu
        cases hr; exact hu
      · cases hr
    · split at hr
      · exact ih _ _ _ _ _ _ hr
      · cases hr

/-- The executor's region of trjitt's input region `i`: `input`, then the further regions. -/
def rgnAt (i : Nat) : Decompile.Sym.Rgn := if i = 0 then .input else .ext (i - 1)

/-- The bytes of trjitt's input region `i` (of `n` bytes) at the end of a path: the executor's
    final cells, evaluated on `ρ`. -/
def finalBytes (cx : Decompile.Sym.Ctx) (final : Decompile.Sym.St) (ρ : Decompile.Sym.Env)
    (n i : Nat) : ByteArray :=
  ⟨(Array.range n).map fun j => ((final.cell cx (rgnAt i) j).eval ρ).toUInt8⟩

theorem finalBytes_size (cx : Decompile.Sym.Ctx) (final : Decompile.Sym.St)
    (ρ : Decompile.Sym.Env) (n i : Nat) : (finalBytes cx final ρ n i).size = n := by
  simp [finalBytes, ByteArray.size]

theorem finalBytes_get (cx : Decompile.Sym.Ctx) (final : Decompile.Sym.St)
    (ρ : Decompile.Sym.Env) {n j : Nat} (i : Nat) (hj : j < n) :
    (finalBytes cx final ρ n i).get! j = ((final.cell cx (rgnAt i) j).eval ρ).toUInt8 := by
  simp [finalBytes, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hj]

/-- **The regions a path leaves.** At the end of a path the executor followed from
    `runSt`, trjitt's input region `i` holds the executor's final cells and keeps the shape's
    writability. -/
theorem inputAt_final {image : LoadedElf} {prog : VerifiedProgram} {sh : RunShape}
    {known : List (Nat × UInt8)} {ρ : Decompile.Sym.Env} {c0 : Int} {final : Decompile.Sym.St}
    {out : VmState} (rel : Decompile.Sym.Rel (liftCtx image prog sh known) ρ c0 final out)
    {n : Nat} (hok : sh.ok n = true) {i : Nat} (hi : i < sh.regions.size) :
    (inputAt out.mem i).data =
        finalBytes (liftCtx image prog sh known) final ρ (sh.regions[i]).size i ∧
      (inputAt out.mem i).writable = (sh.regions[i]).writable := by
  obtain ⟨-, hoff, hw, -, -⟩ := ok_parts hok
  by_cases h0 : i = 0
  · subst h0
    have hf : sh.first = sh.regions[0] := by
      unfold RunShape.first
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    have hr := rel.input
    refine ⟨ba_ext ?_ (fun j hj => ?_), ?_⟩
    · rw [finalBytes_size, inputAt_zero, hr.size]; simp [liftCtx, runCtx, hf]
    · have hj' : j < sh.regions[0].size := by
        rw [inputAt_zero, hr.size] at hj; simpa [liftCtx, runCtx, hf] using hj
      rw [finalBytes_get _ _ _ 0 hj', inputAt_zero, hr.bytes j (by simpa [liftCtx, runCtx, hf] using hj')]
      rfl
    · rw [inputAt_zero, hr.writable, ← hf, hw]
  · have hi' : i - 1 < sh.rest.size := by simp [RunShape.rest]; omega
    have hcx : i - 1 < (liftCtx image prog sh known).ext.size := by simpa [liftCtx, runCtx] using hi'
    have hr := rel.ext (i - 1) hcx
    have hx : (liftCtx image prog sh known).ext[i - 1]! =
        ⟨inputBase + sh.rest[i - 1].off.toUInt64, sh.rest[i - 1].size, sh.rest[i - 1].writable⟩ := by
      rw [getElem!_pos (liftCtx image prog sh known).ext (i - 1) hcx]
      simp [liftCtx, runCtx]
    have hrest : sh.rest[i - 1] = sh.regions[i] := by
      simp only [RunShape.rest, Array.getElem_extract]
      congr 1; omega
    have hat : inputAt out.mem i = out.mem.extRegions[i - 1]! := by
      unfold inputAt; rw [if_neg h0]
    rw [hx] at hr
    have hrg : rgnAt i = .ext (i - 1) := by unfold rgnAt; rw [if_neg h0]
    refine ⟨ba_ext ?_ (fun j hj => ?_), ?_⟩
    · rw [finalBytes_size, hat, hr.size, hrest]
    · have hj' : j < sh.regions[i].size := by rw [hat, hr.size, hrest] at hj; exact hj
      rw [finalBytes_get _ _ _ i hj', hat, hr.bytes j (by rw [hrest]; exact hj'), hrg]
    · rw [hat, hr.writable, hrest]

set_option maxHeartbeats 1000000 in
/-- **A path the executor follows is `Svm.bpfExecute` of the instruction.**
    For a certified program, a run of the symbolic executor with its syscall rules (`liftCtx`)
    from `runSt` to the outermost exit (`ran`), on a space and shape that are the runtime's
    serialized regions (`lay`, `hsh`, `hspace`, `hok`, `hregs`, `hstack`, `hheap`) holding the
    known bytes (`hknown`), where the path's conditions hold (`hc`): `Svm.bpfExecute` charges
    the heap cost and the path's units and returns the runtime's read-back (`spaceReturn`) of
    the path's register 0 and of the regions holding the executor's final cells
    (`finalBytes`).

    Who discharges the hypotheses: `rc`, `certifyRuntime`; `slots`, the program certificate;
    `ran`, the evaluation of `Sym.run`; `ok`, `lay`, `hsh`, `hspace`, `hok`, `hregs`,
    `hstack`, `hheap`, computations on the instruction and its serialized regions; `hknown`,
    the shape's known bytes against the space; `hc`, the path's conditions on the space (the
    circuit of the path: `pathCircuit_sound`); `hsv`, the receiver's: the path's sysvar words
    are the bytes of the bank's sysvar cache; `hco`, `Svm.SlotBank.sysvars_coherent`; `hgs`, the
    bank's feature set; `htop`, the transaction's executor (a top-level instruction runs at stack
    height 1); `hcu`, `heapMax`, `hbud`, the invocation. -/
theorem bpfExecute_of_liftPath (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {gs : List UInt64} {budget fuel : Nat}
    {hints rest : List Bool} {final : Decompile.Sym.St} {conds : List Decompile.Sym.Cond}
    (ran : Decompile.Sym.run (liftCtx rc.image rc.prog sh known) none (fun _ => false) budget fuel
      (runSt rc.prog sh gs) hints [] = .ok (.exit final, rest, conds))
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (lay : Laid (sr.inputRegions t instr)) {space : ByteArray}
    (hsh : sh.regions = (sr.inputRegions t instr).map regionShape)
    (hspace : SpaceHolds space (sr.inputRegions t instr)) (hok : sh.ok space.size = true)
    (hregs : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (hknown : ∀ j v, Decompile.Sym.lookup known j = some v → space.get! j = v)
    {vars : List UInt64}
    (hsv : Decompile.Sym.SvRel (liftCtx rc.image rc.prog sh known) (spaceEnv rc.prog space vars)
      (tableOf env.sysvars))
    (hco : env.sysvars.Coherent) (hgs : env.features.active .get_sysvar_syscall_enabled = true)
    (htop : t.stackHeight = 1)
    (hc : ∀ x ∈ conds, x.holds (spaceEnv rc.prog space vars))
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost env.heapSize + budget ≤ cu) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      spaceReturn (.ofFeatures env.features) sr t instr (sr.inputRegions t instr)
        (fun i => finalBytes (liftCtx rc.image rc.prog sh known) final (spaceEnv rc.prog space vars)
          (sh.regions[i]!).size i)
        ((final.regs[0]!).eval (spaceEnv rc.prog space vars))
        (cu - Svm.heapCost env.heapSize - final.used) := by
  have hused := run_exit_used _ _ _ _ _ _ _ _ _ _ _ ran
  have hc0 : (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt =
      ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  obtain ⟨out, k, hk, rel⟩ := lift_path_rel slots env.features env.sysvars ran
    (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) hok hknown hsv
    (by rw [hc0]; omega) hc
  have hsz : sh.regions.size = (sr.inputRegions t instr).size := by rw [hsh, Array.size_map]
  refine bpfExecute_of_space invoke env rc (keyRel_lift rc.progRel.cfgRel rfl rfl env.features hgs invoke)
    (fun c hf hs hd ht => handlerCtx_svm rc.prog hco hf hs hd (by rw [ht]; exact htop)) ok lay hsh hspace hregs hstack
    hheap cu final.used hcu heapMax (by omega) _ _ ⟨out, k + 0, hk 0, rel.regs 0 (by omega),
      cu_sub (by omega) (by omega) (by rw [rel.cu, hc0]), ?_, fun i hi => ?_⟩
  · rw [rel.next, ← hsz]
    have := ok_nonempty hok
    simp [liftCtx, runCtx, RunShape.rest]; omega
  · obtain ⟨hd, hw⟩ := inputAt_final rel hok (hsz ▸ hi)
    refine ⟨by rw [hd, getElem!_pos _ _ (hsz ▸ hi)], ?_⟩
    rw [hw]
    simp only [hsh, Array.getElem_map, regionShape]


set_option maxHeartbeats 1000000 in
/-- **A failing path, proved as a lane, fails the instruction in `Svm.bpfExecute`.** For a
    certified program, a run of the symbolic executor with its syscall rules (`liftCtx`) from
    `runSt` to the outermost exit (`ran`), the circuit of its conditions and register 0
    (`exitSpec`, `hc`), its lane form (`hL`) and a satisfied lane (`hs`, `hp`) whose public
    words are the path's atoms on the space (`hin`), and an exit code that is not zero
    (`hcode`): on the runtime's serialized regions (`lay`, `hsh`, `hspace`, `hok`, `hregs`,
    `hstack`, `hheap`, `hknown`), `Svm.bpfExecute` fails with the program error of the lane's
    exit code and charges the heap cost and the path's units.

    Who discharges the hypotheses: `rc`, `certifyRuntime`; `slots`, the program certificate;
    `ran`, `hc`, `hL`, computations (the executor, the lowering and the lane form); `hs`, `hp`,
    what the proof system's verifier establishes of the lane; `hreq`, the hash coprocessor's and
    curve sidecar's proofs over the published requests (`ReqsHold`); `hin`, `hknown`, `hcode`, the
    receiver's, of the public words and the space; `ok`, `lay`, `hsh`, `hspace`, `hok`,
    `hregs`, `hstack`, `hheap`, computations on the instruction and its serialized regions;
    `hsv`, the receiver's, of the path's sysvar words against the bank's sysvar cache; `hco`,
    `Svm.SlotBank.sysvars_coherent`; `hgs`, the bank's feature set; `htop`, the transaction's
    executor (a top-level instruction runs at stack height 1); `hcu`, `heapMax`, `hbud`, the
    invocation. -/
theorem bpfExecute_fail_of_liftLane (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {gs : List UInt64} {budget fuel : Nat}
    {hints rest : List Bool} {final : Decompile.Sym.St} {conds : List Decompile.Sym.Cond}
    (ran : Decompile.Sym.run (liftCtx rc.image rc.prog sh known) none (fun _ => false) budget fuel
      (runSt rc.prog sh gs) hints [] = .ok (.exit final, rest, conds))
    {c : Dsig.Compiler.SlabCircuit.SlabCircuit}
    (hc : pathCircuit? (exitSpec rc.prog.version final conds) = some c)
    {c3 : Dsig.Compiler.SlabCall.Circuit} {forms : List Dsig.Compiler.SlabLinElim.PortForm}
    {kept : Array Nat} (hL : laneForm c = some (c3, forms, kept))
    {w f : Nat → BitVec 64} (hs : c3.Sat [] w) {pub : List (BitVec 64)}
    (hp : forms.map (·.eval w f) = pub ++ [1#64])
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (lay : Laid (sr.inputRegions t instr)) {space : ByteArray}
    (hsh : sh.regions = (sr.inputRegions t instr).map regionShape)
    (hspace : SpaceHolds space (sr.inputRegions t instr)) (hok : sh.ok space.size = true)
    (hregs : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (hknown : ∀ j v, Decompile.Sym.lookup known j = some v → space.get! j = v)
    {vars : List UInt64}
    (hsv : Decompile.Sym.SvRel (liftCtx rc.image rc.prog sh known) (spaceEnv rc.prog space vars)
      (tableOf env.sysvars))
    (hco : env.sysvars.Coherent) (hgs : env.features.active .get_sysvar_syscall_enabled = true)
    (htop : t.stackHeight = 1)
    (hin : AtomsHold pub (spaceEnv rc.prog space vars) (exitSpec rc.prog.version final conds).atoms)
    (hreq : ReqsHold svmCrypto pub (exitSpec rc.prog.version final conds))
    (hcode : ((exitSpec rc.prog.version final conds).outputs pub).getD 0 0#64 ≠ 0#64)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost env.heapSize + budget ≤ cu) :
    (Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).result =
        .fail (Svm.programError
          (((exitSpec rc.prog.version final conds).outputs pub).getD 0 0#64).toNat) ∧
      (Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).cu =
        cu - Svm.heapCost env.heapSize - final.used := by
  have hused := run_exit_used _ _ _ _ _ _ _ _ _ _ _ ran
  have hc0 : (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt =
      ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  obtain ⟨w', hw'⟩ := laneForm_sound hL hs hp
  obtain ⟨hconds, houts⟩ := pathCircuit_sound hc hw' (spaceEnv rc.prog space vars) rfl hin hreq
  obtain ⟨out, k, hk, rel⟩ := lift_path_rel slots env.features env.sysvars ran
    (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) hok hknown hsv
    (by rw [hc0]; omega) (pruneConds_holds hconds)
  have hr0 : out.regs[0]!.toBitVec =
      ((exitSpec rc.prog.version final conds).outputs pub).getD 0 0#64 := by
    rw [houts 0 (by simp [exitSpec]), rel.regs 0 (by omega)]
    rfl
  exact bpfExecute_fail_of_space invoke env rc (keyRel_lift rc.progRel.cfgRel rfl rfl env.features hgs invoke)
    (fun c hf hs hd ht => handlerCtx_svm rc.prog hco hf hs hd (by rw [ht]; exact htop)) ok lay hsh hspace hregs
    hstack hheap cu final.used hcu heapMax (by omega)
    (UInt64.ofBitVec (((exitSpec rc.prog.version final conds).outputs pub).getD 0 0#64))
    (fun e => hcode (congrArg UInt64.toBitVec e))
    ⟨out, k + 0, hk 0, UInt64.eq_of_toBitVec_eq hr0, cu_sub (by omega) (by omega) (by rw [rel.cu, hc0])⟩

/-! ## On current mainnet's input, for every instruction of a shape -/

/-- The layout feature set of current mainnet: `virtual_address_space_adjustments` and
    `account_data_direct_mapping` active. -/
structure Mapped (f : Svm.FeatureSet) : Prop where
  vas : f.active .virtual_address_space_adjustments = true
  direct : f.active .account_data_direct_mapping = true

/-- The input layouts the token leaves are proved for: the copied single buffer of a runtime
    without `virtual_address_space_adjustments`, or current mainnet's mapped regions. -/
def InputLayout (f : Svm.FeatureSet) : Prop :=
  f.active .virtual_address_space_adjustments = false ∨ Mapped f

theorem legacyCfg_of {cfg : Svm.SerializeCfg} (h : cfg.vasAdjust = false) : legacyCfg cfg = cfg := by
  cases cfg; simp only at h; subst h; rfl

/-- The instruction-data address the runtime passes in r2 on a shape (SIMD-0321). -/
def r2Of (f : Svm.FeatureSet) (S : Shape) : UInt64 :=
  UInt64.ofNat (if f.active .provide_instruction_data_offset_in_vm_r2 then
    Svm.inputRegionStart.toNat + S.ixOff else 0)

set_option maxHeartbeats 1000000 in
/-- **A failing path, proved as a lane, fails every instruction of its shape on mainnet's
    input.** `bpfExecute_fail_of_liftLane` with the region facts discharged by
    `serialize_mapped`: on a feature set with the mapped layout (`fm`), for an instruction whose
    input has the template's shape `S` (`hS`) and whose program may change the data of the
    template's accounts (`hW`), the runtime's regions are the template's (`htpl`), laid out as
    `MemRel` needs, and held by the aligned buffer `legacyBuf`, which is the input space; the
    lane's public words are the path's atoms on that buffer (`hin`).

    Who discharges the hypotheses: `rc`, `certifyRuntime`; `slots`, the program certificate;
    `ran`, `hc`, `hL`, computations of the template (the executor, the lowering, the lane form);
    `htpl`, `hok`, `hknownS`, `hregs`, `hstack`, computations on the template's shape (`decide`
    on the template); `hs`, `hp`, what the proof system's verifier establishes of the lane; `hreq`,
    as in `bpfExecute_fail_of_liftLane`; `hin`,
    `hcode`, the receiver's, of the public words and the transaction's accounts; `fm`, the bank's
    feature set; `count`, `prog`, `res`, transaction loading; `hS`, `hW`, the instruction's shape
    and its accounts' owners against the template's; `hco`, `hgs`, `htop` as in
    `bpfExecute_fail_of_liftLane`; `hheap`, `hcu`, `heapMax`, `hbud`, the invocation. -/
theorem bpfExecute_fail_of_mappedLane (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {gs : List UInt64} {budget fuel : Nat}
    {hints rest : List Bool} {final : Decompile.Sym.St} {conds : List Decompile.Sym.Cond}
    (ran : Decompile.Sym.run (liftCtx rc.image rc.prog sh known) none (fun _ => false) budget fuel
      (runSt rc.prog sh gs) hints [] = .ok (.exit final, rest, conds))
    {c : Dsig.Compiler.SlabCircuit.SlabCircuit}
    (hc : pathCircuit? (exitSpec rc.prog.version final conds) = some c)
    {c3 : Dsig.Compiler.SlabCall.Circuit} {forms : List Dsig.Compiler.SlabLinElim.PortForm}
    {kept : Array Nat} (hL : laneForm c = some (c3, forms, kept))
    {w f : Nat → BitVec 64} (hs : c3.Sat [] w) {pub : List (BitVec 64)}
    (hp : forms.map (·.eval w f) = pub ++ [1#64])
    {S : Shape} {W : Nat → Bool} (htpl : sh.regions = S.mapped W) (hok : sh.ok S.size = true)
    (hknownS : known = S.known) (hregs : sh.regs = entryRegs (r2Of env.features S))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (fm : Mapped env.features)
    (hco : env.sysvars.Coherent) (hgs : env.features.active .get_sysvar_syscall_enabled = true)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (htop : t.stackHeight = 1)
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (res : Resolves t instr)
    (hS : Shape.of (.ofFeatures env.features) t instr = S)
    (hW : ∀ k, k < instr.accounts.size → canChange t instr k = W k)
    {vars : List UInt64}
    (hsv : Decompile.Sym.SvRel (liftCtx rc.image rc.prog sh known)
      (spaceEnv rc.prog (legacyBuf (.ofFeatures env.features) t instr pk) vars) (tableOf env.sysvars))
    (hin : AtomsHold pub (spaceEnv rc.prog (legacyBuf (.ofFeatures env.features) t instr pk) vars)
      (exitSpec rc.prog.version final conds).atoms)
    (hreq : ReqsHold svmCrypto pub (exitSpec rc.prog.version final conds))
    (hcode : ((exitSpec rc.prog.version final conds).outputs pub).getD 0 0#64 ≠ 0#64)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost env.heapSize + budget ≤ cu) :
    (Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).result =
        .fail (Svm.programError
          (((exitSpec rc.prog.version final conds).outputs pub).getD 0 0#64).toNat) ∧
      (Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false).cu =
        cu - Svm.heapCost env.heapSize - final.used := by
  obtain ⟨sr, ok, mo, addr, -⟩ := serialize_mapped (.ofFeatures env.features) fm.vas fm.direct t instr
    pk count prog res
  have hsize : (legacyBuf (.ofFeatures env.features) t instr pk).size = S.size := by
    rw [legacyBuf_size, hS]
  have hok' : sh.ok (legacyBuf (.ofFeatures env.features) t instr pk).size = true := by
    rw [hsize]; exact hok
  have small := (ok_parts hok).2.2.2.1
  have hlen : (Shape.of (.ofFeatures env.features) t instr).accounts.length = instr.accounts.size :=
    posList_length _ _ _
  have hsh : sh.regions = (sr.inputRegions t instr).map regionShape := by
    rw [mo.shape, htpl, ← hS]
    exact Shape.mapped_congr _ (fun k hk => (hW k (by omega)).symm)
  have hregs' : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)) := by
    rw [hregs, r2Of, addr, ← hS, Shape.ixOff, legacyRecords_size',
      show 16 + recsSize (Shape.of (.ofFeatures env.features) t instr).accounts =
        8 + recsSize (posList t instr instr.accounts.size) + 8 by
          rw [show (Shape.of (.ofFeatures env.features) t instr).accounts =
            posList t instr instr.accounts.size from rfl]; omega]
  have hknown : ∀ j v, Decompile.Sym.lookup known j = some v →
      (legacyBuf (.ofFeatures env.features) t instr pk).get! j = v := by
    intro j v h
    rw [hknownS, ← hS] at h
    exact legacyBuf_known _ t instr pk count prog res j v h
  exact bpfExecute_fail_of_liftLane invoke env rc slots ran hc hL hs hp ok (mo.laid (by omega)) hsh
    mo.space hok' hregs' hstack hheap hknown hsv hco hgs htop hin hreq hcode cu hcu heapMax hbud

end SolanaLift.Path
