import SolanaLift.Path.RunLift
import SolanaLift.Refine.RunSyscalls

/-!
# A lifted run on the runtime's multi-region input reaches `Svm.bpfExecute`

Current mainnet (`virtual_address_space_adjustments`, `account_data_direct_mapping`) hands a
program its input as several regions: per account a metadata region of the serialization
buffer and a region that maps the account's data. trjitt's machine enters such a run as
`spaceVm` of a `RunShape` and an input space (`SolanaLift.Path.RunDump`), and the lifted paths
(`run_lowerWrites`, `run_lane`) conclude about runs from it. This file joins those runs to the
runtime model.

* `Laid`: the facts of the runtime's input regions `MemRel` uses: they start at offset 0 with a
  writable region, each region's bytes lie inside its reserved range and the input region's
  4 GiB, and the reserved ranges come in order. `SpaceHolds`: the space holds each region's
  bytes at its offset. `regionShape`: a region's offset, size and writability.
* `space_rel`: `Svm.Program.initState` on those regions, with the runtime's zero stack and heap
  and the ELF's read-only image, is related (`StateRel`) to `spaceVm` of their shape and space.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench SolanaLift.Refine

set_option autoImplicit false

/-- The shape of one of the runtime's input regions: its offset, size and writability. -/
def regionShape (r : Svm.InputRegion) : RegionShape := ⟨r.vaddrOffset, r.data.size, r.writable⟩

/-- The runtime's input regions lie as `MemRel` relates them: a writable first region at
    offset 0, each region's bytes inside its reserved range and below the input region's
    4 GiB, and the reserved ranges in order. -/
structure Laid (rs : Array Svm.InputRegion) : Prop where
  nonempty : 0 < rs.size
  first : (rs[0]'nonempty).vaddrOffset = 0
  firstWritable : (rs[0]'nonempty).writable = true
  reserved : ∀ i (h : i < rs.size), rs[i].data.size ≤ rs[i].addressSpaceReserved
  small : ∀ i (h : i < rs.size), rs[i].vaddrOffset + rs[i].data.size ≤ 2 ^ 32
  ordered : ∀ i k (hik : i < k) (hk : k < rs.size),
    (rs[i]'(Nat.lt_trans hik hk)).vaddrOffset + (rs[i]'(Nat.lt_trans hik hk)).addressSpaceReserved ≤
      rs[k].vaddrOffset

/-- The input space holds each region's bytes at the region's offset. -/
def SpaceHolds (space : ByteArray) (rs : Array Svm.InputRegion) : Prop :=
  ∀ i (h : i < rs.size),
    space.extract rs[i].vaddrOffset (rs[i].vaddrOffset + rs[i].data.size) = rs[i].data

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
    runtime's handler (`keyRel_default` for a run without syscalls); `ok`, `lay`, the
    serialization (computations on the instruction); `hsh`, `hspace`, `hregs`, `hstack`,
    `hheap`, the shape and space against the serialized regions (computations); `hcu`,
    `heapMax`, `budget`, the invocation; `run`, the lifted path (`run_path_rel`, with
    `run_lowerWrites` for the bytes `D`). -/
theorem bpfExecute_of_space (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {sysJ : SyscallHandler}
    (hk : ∀ key, KeyRel (rc.loaded.toProgram env.features) Eq key sysJ
      (Svm.syscallHandler env.features (rc.loaded.toProgram env.features).memCfg invoke))
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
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
  generalize hr2 : UInt64.ofNat
    (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0) =
    r2 at hregs
  generalize hrs : sr.inputRegions t instr = rs at lay hsh hspace run
  obtain ⟨out, F, hrun₀, r0, left, hext, hfin⟩ := run
  generalize hcost : Svm.heapCost env.heapSize = cost at budget hrun₀ left ⊢
  have hmax : env.heapSize ≤ 2 ^ 32 := by unfold Svm.heapMax at heapMax; omega
  have start := space_rel rc lay hsh hspace hregs hstack hheap hmax (cu - cost) (by omega)
    t.resizeDelta
  let ctx : Svm.InvokeCtx :=
    { features := env.features, txn := t, instr := instr, isDeprecated := false
      sysvars := env.sysvars, epochStakes := env.epochStakes, accMetas := sr.metas
      regions := sr.regions }
  obtain ⟨sv', c', any, hc', hs', resize⟩ := run_keyRel rc.progRel hk (I := (· = ctx))
    (fun a b ha hb => hb ▸ ha) start rfl hrun₀
  subst hc'
  simp only [ctx] at any
  have status : (sv'.getReg 0).toNat = code.toNat := by
    rw [← hs'.reg 0 (by decide)]
    exact congrArg UInt64.toNat r0
  have left' : sv'.cu = cu - cost - N :=
    cu_after (by omega) (by omega) hs'.cuSmall left hs'.cu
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
  rw [← hrs] at pull after ⊢
  subst hrs
  by_cases hc : code.toNat = 0
  · simp only [Svm.bpfExecute, ok, hcost, pure_bind, Id.run, show ¬ cost > cu by omega,
      show ¬ env.heapSize > Svm.heapMax by omega, ite_false, hr2, any, Svm.bpfReturn, pull,
      status, hc, ne_eq, not_true_eq_false, after, left', spaceReturn]
    rfl
  · simp only [Svm.bpfExecute, ok, hcost, pure_bind, Id.run, show ¬ cost > cu by omega,
      show ¬ env.heapSize > Svm.heapMax by omega, ite_false, hr2, any, Svm.bpfReturn, pull,
      status, hc, ne_eq, not_false_eq_true, ite_true, left', spaceReturn]
    rfl

end SolanaLift.Path
