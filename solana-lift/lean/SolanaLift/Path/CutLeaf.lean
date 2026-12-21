import SolanaLift.Path.Bridge
import SolanaLift.Path.ReadBack
import SolanaLift.Path.CutRun

/-!
# A decompiled path on current mainnet's input, to `Svm.bpfExecute`

`bpfExecute_of_cut`: for a certified program and a path proved on every cut input
(`CutReturns`, from `#cut_path`), an instruction whose accounts are first references, on a bank
with mainnet's mapped layout (`Mapped`), executes with the accounts written back from the path's
final snapshot (`writeBack`). It has no hypothesis about the read-back: `readBack_mapped` proves
it from the run changing only account data.
-/

namespace SolanaLift.CutRun
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift.Path SolanaLift.Refine

set_option autoImplicit false
set_option maxRecDepth 48000

/-- The shape a path on `S`'s mapped regions is run at: the runtime's registers, one stack
    frame, trjitt's heap. -/
def leafShape (S : Shape) (W : Nat → Bool) (r2 : UInt64) : RunShape :=
  { regs := entryRegs r2, stack := 4096, heap := 32768, regions := S.mapped W }

/-- `spaceVm` is the cut machine of the program's entry. -/
theorem spaceVm_cut (image : LoadedElf) (prog : VerifiedProgram) (S : Shape) (W : Nat → Bool)
    (r2 : UInt64) (L : ByteArray) (cu : Int64) :
    spaceVm image prog (leafShape S W r2) L cu =
      cutVm (leafShape S W r2) (entry prog.entryPc L 0x200001000 r2)
        (spaceVm image prog (leafShape S W r2) L cu) cu := rfl

theorem zeros_len (n : Nat) : (zeroByteArray n).size = n := by
  rw [zeroByteArray, ElfReloc.zeroByteArray_size]

theorem spaceVm_heap (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape) (L : ByteArray)
    (cu : Int64) : (spaceVm image prog sh L cu).mem.heap.vaddr = 0x300000000 ∧
      (spaceVm image prog sh L cu).mem.heap.data.size = sh.heap := ⟨rfl, zeros_len _⟩

/-- The entry frame is one a cut path runs in. -/
theorem spaceVm_frame {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf)
    (hv : f.active .virtual_address_space_adjustments = true) (S : Shape) (W : Nat → Bool)
    (r2 : UInt64) (L : ByteArray) (cu : Int64) {ks : List UInt64}
    (slots : ∀ k ∈ ks, (0x200001000 + k - 0x200000000 : UInt64).toNat + 8 ≤ 4096 ∧
      (0x200000000 : UInt64) ≤ 0x200001000 + k) :
    Frame rc.prog 0x200001000 ks (spaceVm rc.image rc.prog (leafShape S W r2) L cu) := by
  have hc : rc.prog.cfg = AgaveConfig.forElf rc.image true := by
    have h := rc.verified
    rw [hv] at h
    exact (decoded_config _ h).2.2
  have hz := zeros_len
  obtain ⟨heapV, heapS⟩ := spaceVm_heap rc.image rc.prog (leafShape S W r2) L cu
  refine ⟨by rw [hc]; rfl, ⟨?_, ?_, ?_⟩, fun k hk => ?_⟩
  · show (0x200000000 : UInt64).toNat + 2 * (zeroByteArray 4096).size ≤ _
    rw [hz]; decide
  · rw [heapV, heapS]
    show _ + (32768 : Nat) ≤ _
    decide
  · obtain ⟨k, w⟩ : ∃ k, Window _ _ k _ := ⟨_, rodataB_window rc.rodata⟩
    have hv' := w.1
    have fit := w.2
    show (roVaddr rc.image).toNat + rc.image.rodata.size ≤ _
    have h := rc.rodata
    simp only [rodataB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
    have : roBase rc.image ≤ 0x100000000 := by unfold roBase; split <;> decide
    rw [base_nat]
    omega
  · obtain ⟨h1, h2⟩ := slots k hk
    refine ⟨h2, rfl, ?_, .inr ?_⟩
    · show _ ≤ (zeroByteArray 4096).size
      rw [hz]; exact h1
    · rw [hc]; exact h1

theorem cuts_of_mapped {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {L : ByteArray} {S : Shape}
    {sr : Svm.Serialized} (mo : MappedOk t instr L S sr) (small : L.size < 2 ^ 32) (r2 : UInt64) :
    Cuts (leafShape S (canChange t instr) r2) L.size := by
  have hr : (leafShape S (canChange t instr) r2).regions = sr.regions.map descShape := mo.shapes.symm
  have hs : (leafShape S (canChange t instr) r2).regions.size = sr.regions.size := by rw [hr]; simp
  have at_ : ∀ k (h : k < sr.regions.size), (leafShape S (canChange t instr) r2).regions[k]'(hs ▸ h) =
      descShape sr.regions[k] := by
    intro k h; simp only [hr, Array.getElem_map]
  refine ⟨by rw [hs]; exact mo.nonempty, small, fun k h => ?_, fun i k hik hk => ?_⟩
  · have h' : k < sr.regions.size := hs ▸ h
    rw [at_ k h']
    have g := mo.regs k h'
    have := g.seg.fits
    rw [g.size] at this
    exact this
  · have h' : k < sr.regions.size := hs ▸ hk
    rw [at_ i (by omega), at_ k h']
    have := mo.chained.ordered i k hik h'
    have := (mo.regs i (by omega)).le
    show sr.regions[i].vaddrOffset + sr.regions[i].regionSz ≤ sr.regions[k].vaddrOffset
    omega

variable {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey}

set_option maxHeartbeats 1000000 in
/-- **A path proved on cut inputs is `Svm.bpfExecute` of the instruction on a mapped layout.**
    The instruction's accounts are first references resolving to `acc i` at `key i`; `L` is its
    aligned buffer (`legacyBuf`). The path (`path`) runs from the program's entry on `L` cut into
    the runtime's regions to a snapshot with 0 in r0 whose buffer differs from `L` only in
    accounts' data bytes, and changes only accounts the program may change. Then
    `Svm.bpfExecute` charges the heap cost and the path's units and succeeds, with every
    account's data replaced by its bytes in the path's final buffer.

    Who discharges the hypotheses: `rc`, `certifyRuntime`; `path`, `#cut_path` at the certified
    code; `fm`, the bank's feature set; `count`, `prog`, `fresh`, `hacc`, `hkey`, transaction
    loading; `lam`, `big`, the bank's account invariants; `frame`, `mayWrite`, the leaf's
    statement of what the path writes; the rest, the invocation. -/
theorem bpfExecute_of_cut (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (fm : Mapped env.features) {pk : Svm.Pubkey}
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i))
    (lam : ∀ i, i < instr.accounts.size → (acc i).lamports < 2 ^ 64)
    (big : ∀ i, i < instr.accounts.size → (acc i).data.size ≤ Svm.maxPermittedDataLength)
    (small : (legacyBuf (.ofFeatures env.features) t instr pk).size < 2 ^ 32)
    {ks : List UInt64} (slots : ∀ k ∈ ks, (0x200001000 + k - 0x200000000 : UInt64).toNat + 8 ≤ 4096 ∧
      (0x200000000 : UInt64) ≤ 0x200001000 + k)
    {N : Nat} {last : UInt64 → Snap} {ws : UInt64 → List (UInt64 × UInt64)}
    (path : ∀ r2, CutReturns rc.prog
      (leafShape (Shape.of (.ofFeatures env.features) t instr) (canChange t instr) r2) 0x200001000 ks
      (entry rc.prog.entryPc (legacyBuf (.ofFeatures env.features) t instr pk) 0x200001000 r2) N (last r2) (ws r2))
    {B' : ByteArray} (left : ∀ r2, (last r2).data = B') (zero : ∀ r2, (last r2).regs[0]! = 0)
    (frame : ∀ j, (∀ i, i < instr.accounts.size →
      ¬ (recOff acc i + 88 ≤ j ∧ j < recOff acc i + 88 + (acc i).data.size)) →
        B'.get! j = (legacyBuf (.ofFeatures env.features) t instr pk).get! j)
    (mayWrite : ∀ i, i < instr.accounts.size →
      ((instr.accounts.getD i default).isWritable = true ∧ (acc i).owner = pk) ∨
        recordData B' (recOff acc i) (acc i).data.size = (acc i).data)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + N ≤ cu) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      ⟨writeBack t instr B' acc instr.accounts.size, cu - Svm.heapCost env.heapSize - N, .ok ()⟩ := by
  have res : Resolves t instr := fun i hi _ => by
    rw [show (instr.accounts.getD i default).indexInTxn = idxOf instr i from rfl, hacc i hi, hkey i hi]
    exact ⟨rfl, rfl⟩
  obtain ⟨sr, ok, mo, -, -, pre⟩ := serialize_mapped (.ofFeatures env.features) fm.vas fm.direct t instr
    pk count prog res
  have hpre : ∀ i, i < instr.accounts.size → sr.preLens.getD i 0 = (acc i).data.size := by
    intro i hi
    have ha := hacc i hi
    unfold idxOf at ha
    rw [pre i hi]
    simp only [legacyPreLen, fresh i hi, ha, Option.getD_some]
  generalize hS : Shape.of (.ofFeatures env.features) t instr = S at mo path
  generalize hL : legacyBuf (.ofFeatures env.features) t instr pk = L at mo path small frame
  -- The run.
  let r2 : UInt64 := UInt64.ofNat
    (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)
  let sh := leafShape S (canChange t instr) r2
  let cu₀ := Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)
  let f := spaceVm rc.image rc.prog sh L cu₀
  have cuts := cuts_of_mapped mo small r2
  have hcu0 : (N : Int) ≤ cu₀.toInt := by
    show _ ≤ (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
    omega
  have run := (path r2).2 cuts defaultSyscallHandler f cu₀ 0
    (spaceVm_frame rc fm.vas S (canChange t instr) r2 L cu₀ slots) hcu0
  have size : B'.size = L.size := by rw [← left r2]; exact (path r2).1
  -- The regions the run leaves.
  have hin : (sr.inputRegions t instr).size = sr.regions.size := by simp [Svm.Serialized.inputRegions]
  have hreg : sh.regions = (sr.inputRegions t instr).map regionShape := mo.shape.symm
  have hrs : sh.regions.size = sr.regions.size := by rw [hreg, Array.size_map, hin]
  have hri : ∀ i (h : i < sr.regions.size), sh.regions[i]'(hrs ▸ h) = descShape sr.regions[i] := by
    intro i h
    have : sh.regions = sr.regions.map descShape := mo.shapes.symm
    simp only [this, Array.getElem_map]
  have hrest : sh.rest.size + 1 = sr.regions.size := by
    have h0 := cuts.nonempty
    have h1 : sh.rest.size = sh.regions.size - 1 := by simp [RunShape.rest]
    rw [h1, ← hrs]
    exact Nat.sub_add_cancel h0
  let D : Nat → ByteArray := fun i => (leftRegion B' (sr.regions.getD i default)).data
  have exec := bpfExecute_of_space invoke env rc (Q := fun _ => True) (sysJ := defaultSyscallHandler)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) ok (mo.laid (by omega)) hreg mo.space
    (show sh.regs = entryRegs r2 from rfl) (by show (4096 : Nat) ≤ _; decide) heap cu N hcu heapMax budget 0 D
    ⟨_, 0 + N, run, zero r2, rfl, by
      show (sh.rest.map _).size + 1 = _
      rw [Array.size_map, hin]; exact hrest, fun i hi => by
      have hi' : i < sr.regions.size := by rw [← hin]; exact hi
      have e : inputAt (cutVm sh (last r2) (pokes f 0x200001000 (ws r2)) (cu₀ - Int64.ofInt N)).mem i =
          regionOf B' (descShape sr.regions[i]) := by
        rw [← hri i hi', ← left r2]
        show inputAt (cutMem sh (last r2).data _) i = _
        unfold inputAt cutMem
        by_cases h0 : i = 0
        · subst h0
          rw [if_pos rfl]
          show regionOf _ sh.first = _
          rw [first_get cuts.nonempty]
        · rw [if_neg h0]
          have hk : i - 1 < sh.rest.size := by
            have : sh.rest.size = sh.regions.size - 1 := by simp [RunShape.rest]
            omega
          show (sh.rest.map _)[i - 1]! = _
          rw [getElem!_pos _ _ (by simpa using hk), Array.getElem_map]
          obtain ⟨_, q⟩ := rest_get hk
          rw [q]
          congr 2; omega
      rw [e]
      refine ⟨?_, ?_⟩
      · show B'.extract _ _ = (leftRegion B' (sr.regions.getD i default)).data
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi']; rfl
      · exact (inputRegions_get sr t instr i hi).2.2.2.symm⟩
  rw [exec]
  -- The read-back.
  have fits : ∀ i, i < instr.accounts.size → recOff acc i + 88 + (acc i).data.size ≤ L.size := by
    intro i hi
    obtain ⟨last, x, hregs, -, -, -⟩ := serialize_closed _ fm.vas fm.direct count prog fresh hacc hkey ok
    obtain ⟨d, hm, -, hs, hv⟩ := mst_mem (t := t) (instr := instr) (acc := acc) (key := key) _ i hi
    have hm' : d ∈ sr.regions := by rw [hregs]; simp [hm]
    obtain ⟨q, hq, rfl⟩ := Array.mem_iff_getElem.mp hm'
    have g := mo.regs q hq
    have := g.seg.fits
    rw [g.size, hs, hv] at this
    exact this
  obtain ⟨pull, back⟩ := readBack_mapped (.ofFeatures env.features) fm.vas fm.direct count prog fresh
    hacc hkey lam big ok mo hpre size fits frame mayWrite
  have hw : (withData (sr.inputRegions t instr) D).map seen = (sr.regions.map (leftRegion B')).map seen := by
    apply Array.ext (by simp [withData, hin])
    intro i h1 h2
    have hi : i < sr.regions.size := by simpa using h2
    have hw := (inputRegions_get sr t instr i (by omega)).2.2.2
    simp only [Array.getElem_map, withData, Array.getElem_mapIdx, seen]
    rw [hw]
    show Svm.InputRegion.mk _ _ _ _ _ = Svm.InputRegion.mk _ _ _ _ _
    simp only [D, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  have p : Svm.pullAccounts sr.regions instr t (finMem (sr.inputRegions t instr) D t.resizeDelta) =
      writeBack t instr B' acc instr.accounts.size := by
    exact (pull_congr sr.regions instr t (a := finMem (sr.inputRegions t instr) D t.resizeDelta)
      (b := { Svm.Memory.empty with
        input := sr.regions.map (leftRegion B'), resizeDelta := t.resizeDelta }) rfl hw).trans pull
  unfold spaceReturn
  simp only [p, UInt64.toNat_zero, ne_eq, not_true_eq_false, ite_false, bufferAfter_congr sr hw, back]
  rfl

end SolanaLift.CutRun
