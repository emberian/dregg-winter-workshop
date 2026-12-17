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
    Window { vaddr := img.rodataVaddr, data := img.rodata, writable := false } 0x100000000
      (img.rodataVaddr.toNat - 0x100000000) (l.image.extract 0 l.rodataSz) := by
  simp only [rodataB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hsz : (l.image.extract 0 l.rodataSz).size = l.rodataSz := by
    simp [ByteArray.size_extract]; omega
  refine ⟨?_, by rw [hsz]; exact h2, by rw [hsz]; exact h4, ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add]
    have : (UInt64.ofNat (img.rodataVaddr.toNat - 0x100000000)).toNat =
        img.rodataVaddr.toNat - 0x100000000 := by simp; omega
    rw [this]; simp; omega
  · intro i hi
    change i < img.rodata.size at hi
    change img.rodata.get! i = _
    rw [h5 i hi]
    simp only [ByteArray.get!, ByteArray.data_extract, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?, Array.getElem?_extract]
    simp [show img.rodataVaddr.toNat - 0x100000000 + i < min l.rodataSz l.image.size by omega]

/-- **The runtime's initial state is trjitt's scenario state.** -/
theorem start_rel {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapSize : Nat) (hheap : 32768 ≤ heapSize)
    (hheap' : heapSize ≤ 2 ^ 32) (r : Svm.InputRegion) (b : ByteArray) (hv0 : r.vaddrOffset = 0)
    (hdata : r.data = b) (hwr : r.writable = true) (hres : b.size ≤ r.addressSpaceReserved)
    (hb : b.size < 2 ^ 32) (r2 : UInt64) (resize : Int) :
    StateRel (rc.loaded.toProgram f)
      (MainnetBench.scenarioVm rc.trj.image rc.trj.prog b (Int64.ofInt cu) r2)
      ((rc.loaded.toProgram f).initState cu
        { rodata := rc.loaded.image.extract 0 rc.loaded.rodataSz, stack := Svm.Bytes.zeros Svm.stackMax,
          heap := Svm.Bytes.zeros heapSize, input := #[r], resizeDelta := resize } r2) := by
  have hp := rc.progRel
  have hv := rc.trj.version
  have hpv : rc.trj.prog.version = .v0 :=
    (Decompile.decoded_config _ rc.trj.verified).1.version.trans hv
  have hsv : (rc.loaded.toProgram f).version = .v0 := by rw [hp.version, hpv]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MainnetBench.scenarioVm]
  · rintro ⟨q, hq16⟩ hq
    simp only at hq
    simp only [MainnetBench.scenarioVm, Svm.Program.initState, Svm.Machine.getReg, hv, hsv]
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
      q = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Svm.stackRegionStart, Svm.stackFrameSize, Svm.inputRegionStart] <;> rfl
  · simp only [MainnetBench.scenarioVm, Svm.Program.initState]; exact hp.entry.symm
  · simpa [Svm.Program.initState] using hcu
  · rfl
  · simp [MainnetBench.scenarioVm, Svm.Program.initState, FramesRel]
  · have hlow : (rc.loaded.toProgram f).memCfg.lowerRodata = false := by
      simp [Svm.Program.memCfg, hsv, Svm.SbpfVersion.lowerRodataVaddr, Svm.SbpfVersion.geV3]
    have hstk : ∀ n : Nat, n ≤ Svm.stackMax →
        Window { vaddr := 0x200000000, data := Sbpf.zeroByteArray n, writable := true }
          Svm.stackRegionStart 0 (Svm.Bytes.zeros Svm.stackMax) := fun n hn =>
      ⟨rfl, by
          simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Sbpf.zeroByteArray,
            ElfReloc.zeroByteArray_size]; omega,
        by simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Svm.stackMax]; omega,
        fun i _ => by rw [zeroByteArray_get, zeros_get]⟩
    refine ⟨rfl, ?_, ?_, rfl, ?_, ?_, rfl, ?_, rfl, hb⟩
    · simp only [MainnetBench.scenarioVm, Svm.Program.initState, hlow, hv,
        Sbpf.Version.lowerRodataVaddr, Bool.false_eq_true, if_false]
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
    · exact ⟨r, rfl, hv0, hdata, hwr, by rw [← hdata] at hres ⊢; exact hres⟩

end SolanaLift.Refine
