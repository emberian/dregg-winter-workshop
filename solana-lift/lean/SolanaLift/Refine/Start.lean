import SolanaLift.Refine.Loaded
import Trjitt.Decompile.Fetch
import Trjitt.MainnetInputs

/-!
# The runtime's initial VM state is related to trjitt's scenario state

`Svm.bpfExecute` starts a program with `Svm.Program.initState`: r1 the
input region, r2 the instruction-data address, r10 the top of the first
frame, a 256 KiB zero stack, a zero heap of the requested size, the ELF's
read-only image and the serialized input. `start_rel` proves that this
state is related by `StateRel` to trjitt's `MainnetBench.scenarioVm` on the
same input bytes and r2, for the program a `RuntimeCertificate` certifies,
given one serialized input region (no direct mapping) and a heap of at
least 32 KiB (the runtime's minimum).

The statement is the same for both versions the certificate admits. r10 is
`0x200001000`, the top of the first frame, at v0 and at v3 (neither bumps the
stack frame by hand). The read-only image is trjitt's `rodata` at its ELF
address inside region 1 at v0, and at address 0, the start of region 0, at
v3. The stack is the runtime's 256 KiB of zeros, of which trjitt's start
state shows the first 4096 bytes (a program without internal calls) or 64
or 128 KiB, the same at both versions; v3 has no frame gaps, which only
matters once a program makes internal calls.
-/

namespace SolanaLift.Refine
open Trjitt

theorem pushZero_get (k : Nat) : ∀ (buf : ByteArray), (∀ j, buf.get! j = 0) →
    ∀ i, (ElfReloc.pushZeroBytes k buf).get! i = 0 := by
  induction k with
  | zero => intro buf h i; exact h i
  | succ k ih =>
    intro buf h i
    apply ih
    intro j
    rcases buf with ⟨a⟩
    simp only [ByteArray.push, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_push] at h ⊢
    by_cases hj : j = a.size
    · simp [hj]
    · simp only [hj, if_false]; exact h j

theorem zeroByteArray_get (n i : Nat) : (Sbpf.zeroByteArray n).get! i = 0 := by
  unfold Sbpf.zeroByteArray ElfReloc.zeroByteArray
  apply pushZero_get
  intro j
  simp [ByteArray.emptyWithCapacity, ByteArray.get!, Array.getElem!_eq_getD]; rfl

theorem zeros_get (n i : Nat) : (Svm.Bytes.zeros n).get! i = 0 := by
  simp only [Svm.Bytes.zeros, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_replicate]
  by_cases h : i < n <;> simp [h] <;> rfl

theorem rodataB_window {img : Sbpf.LoadedElf} {l : Svm.Elf.Loaded} (h : rodataB img l = true) :
    Window { vaddr := roVaddr img, data := img.rodata, writable := false }
      (if img.version.lowerRodataVaddr then 0 else 0x100000000)
      ((roVaddr img).toNat - roBase img) (l.image.extract 0 l.rodataSz) := by
  simp only [rodataB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hsz : (l.image.extract 0 l.rodataSz).size = l.rodataSz := by
    simp [ByteArray.size_extract]; omega
  refine ⟨?_, by rw [hsz]; exact h2, by rw [hsz]; exact h4, ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add]
    have hk : (UInt64.ofNat ((roVaddr img).toNat - roBase img)).toNat =
        (roVaddr img).toNat - roBase img := by
      have := (roVaddr img).toNat_lt; simp; omega
    rw [hk]
    have hv := (roVaddr img).toNat_lt
    unfold roBase at h1 ⊢
    cases hl : img.version.lowerRodataVaddr
    · simp only [hl, Bool.false_eq_true, ite_false] at h1 ⊢
      simp; omega
    · simp only [ite_true, UInt64.toNat_zero, Nat.zero_add, Nat.sub_zero]
      exact (Nat.mod_eq_of_lt hv).symm
  · intro i hi
    change i < img.rodata.size at hi
    change img.rodata.get! i = _
    rw [h5 i hi]
    simp only [ByteArray.get!, ByteArray.data_extract, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?, Array.getElem?_extract]
    simp [show (roVaddr img).toNat - roBase img + i < min l.rodataSz l.image.size by omega]

/-- The versions the certificate admits start r10 at the top of the first frame
    in both models. -/
theorem bump_version {v : Sbpf.Version} (h : v.manualStackFrameBump = false) :
    (version v).manualStackFrameBump = false := by
  cases v <;> first | rfl | cases h

theorem lowerRodata_version (v : Sbpf.Version) :
    (version v).lowerRodataVaddr = v.lowerRodataVaddr := by
  cases v <;> rfl

/-- **The runtime's initial state is trjitt's scenario state.** -/
theorem start_rel {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapSize : Nat) (hheap : 32768 ≤ heapSize)
    (hheap' : heapSize ≤ 2 ^ 32) (r : Svm.InputRegion) (b : ByteArray) (hv0 : r.vaddrOffset = 0)
    (hdata : r.data = b) (hwr : r.writable = true) (hres : b.size ≤ r.addressSpaceReserved)
    (hb : b.size < 2 ^ 32) (r2 : UInt64) (resize : Int) :
    StateRel (rc.loaded.toProgram f)
      (MainnetBench.scenarioVm rc.image rc.prog b (Int64.ofInt cu) r2)
      ((rc.loaded.toProgram f).initState cu
        { rodata := rc.loaded.image.extract 0 rc.loaded.rodataSz, stack := Svm.Bytes.zeros Svm.stackMax,
          heap := Svm.Bytes.zeros heapSize, input := #[r], resizeDelta := resize } r2) := by
  have hp := rc.progRel
  have hv := rc.version
  have hpv : rc.prog.version = rc.image.version :=
    (Decompile.decoded_config _ rc.verified).1.version
  have hsv : (rc.loaded.toProgram f).version = version rc.image.version := by rw [hp.version, hpv]
  have hsb : (rc.loaded.toProgram f).version.manualStackFrameBump = false := by
    rw [hsv]; exact bump_version hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MainnetBench.scenarioVm]
  · rintro ⟨q, hq16⟩ hq
    simp only at hq
    simp only [MainnetBench.scenarioVm, Svm.Program.initState, Svm.Machine.getReg, hv, hsb]
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
      q = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Svm.stackRegionStart, Svm.stackFrameSize, Svm.inputRegionStart] <;> rfl
  · simp only [MainnetBench.scenarioVm, Svm.Program.initState]; exact hp.entry.symm
  · simpa [Svm.Program.initState] using hcu
  · rfl
  · simp [MainnetBench.scenarioVm, Svm.Program.initState, FramesRel]
  · have hlow : (rc.loaded.toProgram f).memCfg.lowerRodata = rc.image.version.lowerRodataVaddr := by
      simp only [Svm.Program.memCfg, hsv, lowerRodata_version]
    have hstk : ∀ n : Nat, n ≤ Svm.stackMax →
        Window { vaddr := 0x200000000, data := Sbpf.zeroByteArray n, writable := true }
          Svm.stackRegionStart 0 (Svm.Bytes.zeros Svm.stackMax) := fun n hn =>
      ⟨rfl, by
          simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Sbpf.zeroByteArray,
            ElfReloc.zeroByteArray_size]; omega,
        by simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Svm.stackMax]; omega,
        fun i _ => by rw [zeroByteArray_get, zeros_get]⟩
    refine MemRel.single ?_ ?_ rfl ?_ ?_ rfl rfl (r := r) rfl hv0 hdata hwr hres rfl (Nat.le_of_lt hb)
    · simp only [MainnetBench.scenarioVm, Svm.Program.initState, hlow]
      exact ⟨_, rodataB_window rc.rodata⟩
    · simp only [MainnetBench.scenarioVm, Svm.Program.initState]
      apply hstk
      split
      · decide
      · split <;> decide
    · show (Svm.Bytes.zeros Svm.stackMax).size ≤ 2 ^ 31
      simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Svm.stackMax]; omega
    · have hz : (Svm.Bytes.zeros heapSize).size = heapSize := by
        simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate]
      have hw : ∀ n, n ≤ heapSize →
          Window { vaddr := 0x300000000, data := Sbpf.zeroByteArray n, writable := true }
            0x300000000 0 (Svm.Bytes.zeros heapSize) := fun n hn =>
        ⟨rfl, by rw [hz, Sbpf.zeroByteArray, ElfReloc.zeroByteArray_size]; omega,
          by rw [hz]; exact hheap', fun i _ => by rw [zeroByteArray_get, zeros_get]⟩
      exact hw _ hheap

/-- The runtime's read-only region `l.image.extract 0 l.rodataSz` at `roBase img` is trivially
a `Window` of itself at offset `0`. -/
theorem fullRodata_window {img : Sbpf.LoadedElf} {l : Svm.Elf.Loaded} (h : rodataB img l = true) :
    Window { vaddr := UInt64.ofNat (roBase img), data := l.image.extract 0 l.rodataSz, writable := false }
      (if img.version.lowerRodataVaddr then 0 else 0x100000000) 0 (l.image.extract 0 l.rodataSz) := by
  simp only [rodataB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, _⟩ := h
  have hsz : (l.image.extract 0 l.rodataSz).size = l.rodataSz := by
    simp [ByteArray.size_extract]; omega
  refine ⟨?_, by simp [hsz], by rw [hsz]; exact h4, fun _ _ => by simp⟩
  dsimp only; unfold roBase
  cases img.version.lowerRodataVaddr <;> decide

/-- Trjitt's scenario state with the runtime's full read-only image (`rc.loaded.image.extract 0 rc.loaded.rodataSz`)
mapped at `roBase rc.image` (`0` for v3, `0x100000000` for v0 — matching `Svm.Elf.load` and `optimize_rodata = false`). -/
def fullRoVm {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf)
    (b : ByteArray) (cu : Int64) (r2 : UInt64 := 0) : Sbpf.VmState :=
  let vm := MainnetBench.scenarioVm rc.image rc.prog b cu r2
  { vm with mem := { vm.mem with
      rodata := { vaddr := UInt64.ofNat (roBase rc.image),
                  data := rc.loaded.image.extract 0 rc.loaded.rodataSz,
                  writable := false } } }

/-- **The runtime's initial state is also related to `fullRoVm`** (identical registers, stack,
heap, and input to `start_rel`, with the full un-trimmed read-only image `[0..rodataSz)` at `roBase`). -/
theorem start_rel_fullRo {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapSize : Nat) (hheap : 32768 ≤ heapSize)
    (hheap' : heapSize ≤ 2 ^ 32) (r : Svm.InputRegion) (b : ByteArray) (hv0 : r.vaddrOffset = 0)
    (hdata : r.data = b) (hwr : r.writable = true) (hres : b.size ≤ r.addressSpaceReserved)
    (hb : b.size < 2 ^ 32) (r2 : UInt64) (resize : Int) :
    StateRel (rc.loaded.toProgram f)
      (fullRoVm rc b (Int64.ofInt cu) r2)
      ((rc.loaded.toProgram f).initState cu
        { rodata := rc.loaded.image.extract 0 rc.loaded.rodataSz, stack := Svm.Bytes.zeros Svm.stackMax,
          heap := Svm.Bytes.zeros heapSize, input := #[r], resizeDelta := resize } r2) := by
  have base := start_rel rc cu hcu heapSize hheap hheap' r b hv0 hdata hwr hres hb r2 resize
  have hpv : rc.prog.version = rc.image.version := (Decompile.decoded_config _ rc.verified).1.version
  have hsv : (rc.loaded.toProgram f).version = version rc.image.version := by rw [rc.progRel.version, hpv]
  have hlow : (rc.loaded.toProgram f).memCfg.lowerRodata = rc.image.version.lowerRodataVaddr := by
    simp only [Svm.Program.memCfg, hsv, lowerRodata_version]
  exact { base with
    mem := { base.mem with
      rodata := by
        simp only [fullRoVm, Svm.Program.initState, hlow]
        exact ⟨0, fullRodata_window rc.rodata⟩ } }

end SolanaLift.Refine
