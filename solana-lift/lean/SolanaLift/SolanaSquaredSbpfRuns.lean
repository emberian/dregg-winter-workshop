-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfEvidence
import SolanaLift.SolanaSquaredSbpfFiles

/-!
# The deployed counter on Solana's runtime

`counter_counts`: `Svm.bpfExecute` of `crossing_counter.so` on a counter that holds 3, with the byte 7 as the
instruction's data, succeeds, charges nothing but the fee that was already taken, and leaves 10. The word machine's run
of the program's 2,470 slots is `CounterRun.counterRun_proves`, evaluated by the kernel.

`IsCounter rc` (SolanaLift.SolanaSquaredSbpfFiles) says that the certified ELF `rc` has that text, that read-only data and that
layout, and `solana-deployed-runs` decides it on the file.
-/

namespace SolanaLift.SolanaSquared.SbpfEvidence.CounterRuns

open Svm Trjitt SolanaLift.Refine SolanaLift.SbpfZkExec SolanaLift.Cpi SolanaLift.SolanaSquared
open PanZk.Zkvm PanZk.Zkvm.SbpfWordSem PanZk.Zkvm.SbpfChipletSound
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open PanZk.Zkvm.SbpfSparseSound.CounterRun
open SbpfFiles
open Witness

set_option autoImplicit false

/-- The features that `solana-deployed-runs` certifies the file under are the witness's. -/
theorem features_same : legacy = env0.features := rfl

/-! ## The input, word by word -/

def head0 : List Word := 0x100ff#64 :: (counterAddr0.words ++ counterProg0.words ++ [5000000#64, 40#64])
def head1 : List Word := 0x101ff#64 :: (payer0.words ++ Dg.zero.words ++ [4995000#64, 0#64])

/-- Word `q` of the serialized input. -/
def inWord (q : Nat) : Word :=
  if q = 0 then 2#64 else if q < 12 then head0.getD (q - 1) 0#64
  else if q < 17 then (payer0.words ++ [3#64]).getD (q - 12) 0#64 else if q < 1297 then 0#64
  else if q = 1297 then 0xffffffffffffffff#64 else if q < 1309 then head1.getD (q - 1298) 0#64
  else if q < 2589 then 0#64 else if q = 2589 then 0xffffffffffffffff#64
  else if q = 2590 then 1#64 else if q = 2591 then 7#64 else if q = 2594 then 0x100#64 else 0#64

theorem inWord_head0 {q : Nat} (h : 0 < q) (h' : q < 12) : inWord q = head0.getD (q - 1) 0#64 := by
  unfold inWord; rw [ite_eq_right (by omega), ite_eq_left h']

theorem inWord_data {q : Nat} (h : 12 ≤ q) (h' : q < 17) : inWord q = (payer0.words ++ [3#64]).getD (q - 12) 0#64 := by
  unfold inWord; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h']

theorem inWord_room0 {q : Nat} (h : 17 ≤ q) (h' : q < 1297) : inWord q = 0#64 := by
  unfold inWord; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h']

theorem inWord_head1 {q : Nat} (h : 1298 ≤ q) (h' : q < 1309) : inWord q = head1.getD (q - 1298) 0#64 := by
  unfold inWord
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h']

theorem inWord_room1 {q : Nat} (h : 1309 ≤ q) (h' : q < 2589) : inWord q = 0#64 := by
  unfold inWord
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h']

/-- Word `q` of the input buffer after the run: the count, and the original length that the program notes beside the flags. -/
def outWord (q : Nat) : Word := if q = 1 then 0x28000100ff#64 else if q = 16 then 10#64 else inWord q

theorem u64le_byte (v : Word) (k : Nat) (hk : k < 8) : (Bytes.u64le v.toNat).get! k = byteOfWord v k := by
  rw [u64le_get! _ _ hk, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem serialized :
    ∃ sr : Serialized,
      serializeParameters (SerializeCfg.ofFeatures env0.features) tCharged instr0 false = .ok sr ∧
      sr.inputRegions tCharged instr0 = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      sr.buffer.size = 20761 ∧
      (∀ i < 2, sr.preLens.getD i 0 = legacyPreLen tCharged instr0 i) ∧
      ∀ i < 20761, sr.buffer.get! i = byteOfWord (inWord (i / 8)) (i % 8) := by
  obtain ⟨sr, hser, hinp, hreg, hbufRaw, _, _, hpreAt⟩ :=
    serialize_legacy (SerializeCfg.ofFeatures env0.features) rfl tCharged instr0 (pubkeyOfDg counterProg0)
      (by decide) rfl witness_resolves
  have hrec0 : legacyRecord tCharged instr0 0 =
      AlignedRecord.header false true false (pubkeyOfDg counterAddr0) (pubkeyOfDg counterProg0) 5000000 40 ++
      (counterAcc0 3#64).data ++ Bytes.zeros 10240 ++ Bytes.u64le (2 ^ 64 - 1) := by
    simp [legacyRecord, instr0, tCharged, t0, Serialize.duplicateOf, counterAcc0, wordsToBytes_size,
      Bytes.alignUp, bpfAlignOfU128, maxPermittedDataIncrease]
  have hrec1 : legacyRecord tCharged instr0 1 =
      AlignedRecord.header true true false (pubkeyOfDg payer0) Pubkey.zero 4995000 0 ++
      ByteArray.empty ++ Bytes.zeros 10240 ++ Bytes.u64le (2 ^ 64 - 1) := by
    simp [legacyRecord, instr0, tCharged, t0, Serialize.duplicateOf, Serialize.indexByte, payerAcc0,
      Bytes.alignUp, bpfAlignOfU128, maxPermittedDataIncrease]
  have hrecs : legacyRecords tCharged instr0 2 = legacyRecord tCharged instr0 0 ++ legacyRecord tCharged instr0 1 := by
    simp [legacyRecords, ByteArray.empty_append]
  have hsh0 : (AlignedRecord.header false true false (pubkeyOfDg counterAddr0) (pubkeyOfDg counterProg0) 5000000 40).size = 88 :=
    AlignedRecord.header_size ..
  have hsh1 : (AlignedRecord.header true true false (pubkeyOfDg payer0) Pubkey.zero 4995000 0).size = 88 :=
    AlignedRecord.header_size ..
  have hsd0 : (counterAcc0 3#64).data.size = 40 := wordsToBytes_size _ 40
  have hsz0 : (legacyRecord tCharged instr0 0).size = 10376 := by
    rw [hrec0]; simp only [ByteArray.size_append, hsh0, hsd0, zeros_size, u64le_size]
  have hsz1 : (legacyRecord tCharged instr0 1).size = 10336 := by
    rw [hrec1]; simp only [ByteArray.size_append, hsh1, zeros_size, u64le_size, ByteArray.size_empty]
  have htail0 : legacyTail (SerializeCfg.ofFeatures env0.features).directAccountPointers tCharged instr0 = .empty := by
    simp [legacyTail, show (SerializeCfg.ofFeatures env0.features).directAccountPointers = false from rfl]
  have hbufEq : sr.buffer = Bytes.u64le 2 ++ (legacyRecord tCharged instr0 0 ++ (legacyRecord tCharged instr0 1 ++
      (Bytes.u64le 1 ++ (instr0.data ++ (pubkeyOfDg counterProg0).bytes)))) := by
    rw [hbufRaw, htail0, ByteArray.append_empty,
      show instr0.accounts.size = 2 from rfl, show instr0.data.size = 1 from rfl, hrecs]
    simp only [ByteArray.append_assoc]
  have hszBuf : sr.buffer.size = 20761 := by
    rw [hbufEq]
    simp only [ByteArray.size_append, hsz0, hsz1, u64le_size, Pubkey.size_eq, show instr0.data.size = 1 from rfl]
  refine ⟨sr, hser, hinp, hreg, hszBuf, hpreAt, fun i hi => ?_⟩
  rw [hbufEq]
  simp only [get!_append_ba, u64le_size, hsz0, hsz1, show instr0.data.size = 1 from rfl]
  by_cases c0 : i < 8
  · rw [ite_eq_left c0, show i / 8 = 0 by omega, show i % 8 = i by omega]
    exact u64le_byte 2#64 i c0
  rw [ite_eq_right c0]
  by_cases c1 : i - 8 < 10376
  · rw [ite_eq_left c1, hrec0, record_get!, hsh0, hsd0, zeros_size]
    by_cases d0 : i - 8 < 88
    · rw [ite_eq_left d0]
      refine (header_get! false true counterAddr0 counterProg0 5000000#64 40#64 (i - 8) d0).trans ?_
      rw [show (i - 8) % 8 = i % 8 by omega, show (i - 8) / 8 = i / 8 - 1 by omega]
      rw [inWord_head0 (by omega) (by omega)]; rfl
    rw [ite_eq_right d0]
    by_cases d1 : i - 8 < 88 + 40
    · rw [ite_eq_left d1]
      refine (wordsToBytes_get! _ 40 _ (by omega)).trans ?_
      rw [show (i - 8 - 88) % 8 = i % 8 by omega, show (i - 8 - 88) / 8 = i / 8 - 12 by omega]
      rw [inWord_data (by omega) (by omega)]
    rw [ite_eq_right d1]
    by_cases d2 : i - 8 < 88 + 40 + 10240
    · rw [ite_eq_left d2, zeros_get!, inWord_room0 (by omega) (by omega), byteOfWord_zero]
    rw [ite_eq_right d2, show i - 8 - 88 - 40 - 10240 = i % 8 by omega, show i / 8 = 1297 by omega]
    exact u64le_byte 0xffffffffffffffff#64 _ (by omega)
  rw [ite_eq_right c1]
  by_cases c2 : i - 8 - 10376 < 10336
  · rw [ite_eq_left c2, hrec1, record_get!, hsh1, zeros_size, ByteArray.size_empty]
    by_cases d0 : i - 8 - 10376 < 88
    · rw [ite_eq_left d0]
      have q := header_get! true true payer0 Dg.zero 4995000#64 0#64 (i - 8 - 10376) d0
      rw [pubkeyOfDg_zero] at q
      refine q.trans ?_
      rw [show (i - 8 - 10376) % 8 = i % 8 by omega, show (i - 8 - 10376) / 8 = i / 8 - 1298 by omega]
      rw [inWord_head1 (by omega) (by omega)]; rfl
    rw [ite_eq_right d0, ite_eq_right (by omega)]
    by_cases d2 : i - 8 - 10376 < 88 + 0 + 10240
    · rw [ite_eq_left d2, zeros_get!, inWord_room1 (by omega) (by omega), byteOfWord_zero]
    rw [ite_eq_right d2, show i - 8 - 10376 - 88 - 0 - 10240 = i % 8 by omega, show i / 8 = 2589 by omega]
    exact u64le_byte 0xffffffffffffffff#64 _ (by omega)
  rw [ite_eq_right c2]
  by_cases c3 : i - 8 - 10376 - 10336 < 8
  · rw [ite_eq_left c3, show i - 8 - 10376 - 10336 = i % 8 by omega, show i / 8 = 2590 by omega]
    exact u64le_byte 1#64 _ (by omega)
  rw [ite_eq_right c3]
  -- The data byte and the program's address, 33 bytes.
  have last : ∀ j < 33, (if j < 1 then instr0.data.get! j else (pubkeyOfDg counterProg0).bytes.get! (j - 1)) =
      byteOfWord (inWord ((j + 20728) / 8)) ((j + 20728) % 8) := by decide +kernel
  have q := last (i - 8 - 10376 - 10336 - 8) (by omega)
  rw [show i - 8 - 10376 - 10336 - 8 + 20728 = i by omega] at q
  exact q

/-! ## The run -/

/-- The touched words before the run are the input's; those outside of the input are zero. -/
theorem before_is : ∀ t ∈ counterRun.dict,
    (0x400000000 ≤ t.addr.toNat ∧ t.addr.toNat < 0x400000000 + 20761 ∧ t.addr.toNat % 8 = 0 ∧
      t.before = inWord ((t.addr.toNat - 0x400000000) / 8) ∧ t.after = outWord ((t.addr.toNat - 0x400000000) / 8)) ∨
    (t.addr.toNat + 8 ≤ 0x300000000 ∧ t.before = 0#64) := by decide +kernel

theorem changed_touched : ∀ q ∈ [1, 16], ∃ t ∈ counterRun.dict, t.addr = BitVec.ofNat 64 (0x400000000 + 8 * q) := by
  decide +kernel

theorem inputByte (gaps : Bool) (m : Sbpf.GuestMem) (i : Nat) (hi : i < 20761) :
    guestBytes gaps m (BitVec.ofNat 64 (0x400000000 + i)) = (m.input.data.get! i).toBitVec := by
  unfold guestBytes
  have ha : (BitVec.ofNat 64 (0x400000000 + i)).toNat = 0x400000000 + i := by rw [BitVec.toNat_ofNat]; omega
  rw [ha]
  simp only [show ¬ 0x400000000 + i < SbpfWordSem.heapBase.toNat by show ¬ _ < 0x300000000; omega,
    show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl, show ¬ 0x400000000 + i < 0x400000000 by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]

theorem addr_add (a : Word) (k : Nat) : a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.toNat + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

variable {elf : ByteArray} {rc : RuntimeCertificate env0.features elf}

theorem statesRun (h : IsCounter rc) {sr : Serialized}
    (hser : serializeParameters (SerializeCfg.ofFeatures env0.features) tCharged instr0 false = .ok sr)
    (hinp : sr.inputRegions tCharged instr0 = #[wholeInput sr.buffer])
    (hreg : sr.regions = #[wholeRegion sr.buffer.size]) (hsz : sr.buffer.size = 20761)
    (hbytes : ∀ i < 20761, sr.buffer.get! i = byteOfWord (inWord (i / 8)) (i % 8)) :
    StatesRun env0 0 rc tCharged instr0 200000 sr counterRun 200000#64 [] (entryCtx env0 tCharged instr0 sr) := by
  let c : SvmSyscalls.SyscallCfg := SvmSyscalls.SyscallCfg.ofProgram rc.prog
  let sc : SbpfWordSem.SysCfg := sysCfgOf c
  let j : Sbpf.VmState := Refine.fullRoVm rc sr.buffer (Int64.ofInt 200000) 0
  have hcodeLen : counterCode.length = 2470 := by rw [h.code, List.length_map, List.length_range, h.size]
  have hroLen : counterRo.length = 344 := by rw [h.ro, List.length_map, List.length_range]
  have hroLe : rc.loaded.rodataSz ≤ rc.loaded.image.size := by
    have hro := rc.rodata
    simp only [Refine.rodataB, Bool.and_eq_true, decide_eq_true_eq] at hro
    exact hro.1.1.2
  have hcfg : counterRun.cfg 200000#64 =
      { ver := .v3, numSlots := BitVec.ofNat 64 counterCode.length
        textVaddr := 0x100000000#64, gaps := false
        roVaddr := 0#64, roLen := BitVec.ofNat 64 counterRo.length
        stackLen := 65536#64, heapLen := 32768#64, inputLen := BitVec.ofNat 64 (legacyLen false), budget := 200000#64 } := rfl
  exact {
    serialized := hser
    input := hinp
    regions := hreg
    small := by rw [hsz]; decide
    noVas := rfl
    cu_lt := by decide
    heap := by decide
    heapMax := by decide
    units := by decide
    covers := by decide
    between := by
      rw [hcfg]
      exact {
        ok := {
          numSlots := by rw [hcodeLen]; decide
          budget := by decide
          stack := by decide
          stack_frames := fun h => by cases h
          heap := by decide
          input := by decide
          ro := by rw [hroLen]; decide }
        gaps := h.gaps
        frame := h.frame
        gaps' := h.gaps.trans h.stackGaps.symm }
    cfgRel := by
      rw [hcfg]
      exact {
        version := h.pversion
        numSlots := by rw [hcodeLen]; exact h.slots
        insns_size := h.insns.trans h.slots.symm
        textVaddr := h.textVaddr
        maxCallDepth := h.depth
        stackFrameSize := h.frame
        gaps := h.gaps }
    prog := by
      rw [hcfg]
      exact progOk_of_rc (spl := false) rc h.code h.version (h.slots.trans h.size.symm) (by rw [h.size]; decide)
    height := rfl
    entry := ⟨sc, c, j, entryMemory rc.loaded env0.heapSize sr.buffer tCharged.resizeDelta,
      sysCfgOf_rel (fun _ => rfl), rfl, rfl, rfl, rfl, Or.inr rfl,
      { stack_vaddr := rfl
        stack_size := by
          show (Trjitt.Sbpf.zeroByteArray (if !hasCalls rc then 4096
            else if rc.image.version.stackFrameGaps then 131072 else 65536)).size = 65536
          rw [Trjitt.Sbpf.zeroByteArray_size, h.calls, h.version]; rfl
        stack_writable := rfl
        heap_vaddr := rfl
        heap_size := by simp [j, Refine.fullRoVm, MainnetBench.scenarioVm, counterRun, Stmt.cfg]
        heap_writable := rfl
        input_vaddr := rfl
        input_size := by show sr.buffer.data.size = 20761; rw [ByteArray.size_data]; exact hsz
        input_writable := rfl
        ro_vaddr := by
          show (UInt64.ofNat (Refine.roBase rc.image)).toBitVec = 0#64
          unfold Refine.roBase; rw [h.version]; decide
        ro_size := by
          show (rc.loaded.image.extract 0 rc.loaded.rodataSz).size = (BitVec.ofNat 64 counterRo.length).toNat
          rw [ByteArray.size_extract, Nat.min_eq_left hroLe, Nat.sub_zero, h.rodata, hroLen]; rfl
        ext := rfl },
      by show rc.prog.entryPc < 2 ^ 64; rw [h.entry]; decide,
      (fun k hk => by
        have hk' : k < 344 := hroLen ▸ hk
        unfold guestRo
        have hrv : j.mem.rodata.vaddr.toBitVec = 0#64 := by
          show (UInt64.ofNat (Refine.roBase rc.image)).toBitVec = 0#64
          unfold Refine.roBase; rw [h.version]; decide
        rw [hrv, show counterRun.roVaddr = 0#64 from rfl, BitVec.zero_add, BitVec.sub_zero, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
        have e : counterRo[k]? = some (((rc.loaded.image.extract 0 rc.loaded.rodataSz).get! k).toBitVec) := by
          rw [h.ro, List.getElem?_map, List.getElem?_range hk']; rfl
        exact (Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans e)).symm),
      { r0 := rfl
        regs := fun i hi1 hi2 => by
          have hbump := rc.version
          dsimp only [initSt, counterRun]
          simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, hbump, Bool.false_eq_true, ↓reduceIte]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega
        pc := by
          unfold initSt; simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, h.entry, counterRun]
        cu := rfl
        frames := rfl
        mem := rfl },
      (fun t ht k hk => by
        have hk8 : k < 8 := Nat.lt_of_lt_of_le hk (by unfold wordLen; split <;> omega)
        rcases before_is t ht with ⟨lo, hi, al, eb, _⟩ | ⟨lo, eb⟩
        · have hk' : t.addr.toNat - 0x400000000 + k < 20761 := by
            unfold wordLen at hk
            rw [show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl,
              show counterRun.inputLen.toNat = 20761 from rfl] at hk
            split at hk <;> omega
          rw [addr_add, show t.addr.toNat + k = 0x400000000 + (t.addr.toNat - 0x400000000 + k) by omega,
            inputByte _ _ _ hk']
          show (sr.buffer.get! _).toBitVec = _
          rw [hbytes _ hk', eb, show (t.addr.toNat - 0x400000000 + k) / 8 = (t.addr.toNat - 0x400000000) / 8 by omega,
            show (t.addr.toNat - 0x400000000 + k) % 8 = k by omega]
          simp only [byteOfWord, UInt8.toBitVec_ofBitVec]
        · rw [addr_add, eb]
          unfold guestBytes
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            ite_eq_left (show t.addr.toNat + k < SbpfWordSem.heapBase.toNat by show _ < 0x300000000; omega)]
          show ((Trjitt.Sbpf.zeroByteArray _).get! _).toBitVec = _
          rw [zeroByteArray_get!]; simp),
      Shape.refl _,
      rfl⟩
    records := rfl
    invokes := fun _ h => nomatch h
    callees := fun _ h => nomatch h }

/-- Every byte of the input buffer after the run. -/
theorem after_bytes {sr : Serialized} (hbytes : ∀ i < 20761, sr.buffer.get! i = byteOfWord (inWord (i / 8)) (i % 8))
    {s' : SbpfWordSem.St} (ends : Ends counterRun (entryBytes env0 rc sr counterRun 200000#64) s') :
    ∀ i < 20761, (inputOf (counterRun.cfg 200000#64) s').get! i = byteOfWord (outWord (i / 8)) (i % 8) := by
  intro i hi
  have hget : (inputOf (counterRun.cfg 200000#64) s').get! i =
      UInt8.ofBitVec (s'.mem (SbpfWordSem.inputBase + BitVec.ofNat 64 i)) := by
    have hlen : (counterRun.cfg 200000#64).inputLen.toNat = 20761 := rfl
    dsimp only [inputOf, ofByteList]
    rw [hlen, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        List.getElem?_toArray, List.getElem?_map, readBytes_getElem?]
    simp [hi]
  rw [hget]
  let w : Word := BitVec.ofNat 64 (0x400000000 + 8 * (i / 8))
  have hw : w.toNat = 0x400000000 + 8 * (i / 8) := by
    show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
  have ha : SbpfWordSem.inputBase + BitVec.ofNat 64 i = w + BitVec.ofNat 64 (i % 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl]; omega
  have hal : SbpfWordSem.alignW (SbpfWordSem.inputBase + BitVec.ofNat 64 i) = w := by
    apply BitVec.eq_of_toNat_eq
    rw [alignW_toNat, hw, BitVec.toNat_add, BitVec.toNat_ofNat, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl]
    omega
  by_cases touched : ∃ t ∈ counterRun.dict, t.addr = w
  · obtain ⟨t, ht, et⟩ := touched
    rcases before_is t ht with ⟨_, _, _, _, e⟩ | ⟨lo, _⟩
    · have q := ends.after t ht (i % 8) (by
        rw [et]; unfold wordLen
        rw [hw, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl, show counterRun.inputLen.toNat = 20761 from rfl]
        split <;> omega)
      rw [ha, ← et, q, e, et, hw, show (0x400000000 + 8 * (i / 8) - 0x400000000) / 8 = i / 8 by omega]; rfl
    · rw [et, hw] at lo; omega
  · have q := ends.rest (SbpfWordSem.inputBase + BitVec.ofNat 64 i) fun t ht e => touched ⟨t, ht, e.trans hal⟩
    have same : outWord (i / 8) = inWord (i / 8) := by
      unfold outWord
      rw [ite_eq_right fun e => touched ?_, ite_eq_right fun e => touched ?_]
      · obtain ⟨t, ht, et⟩ := changed_touched 16 (by decide)
        exact ⟨t, ht, by rw [et]; show _ = BitVec.ofNat 64 _; rw [e]⟩
      · obtain ⟨t, ht, et⟩ := changed_touched 1 (by decide)
        exact ⟨t, ht, by rw [et]; show _ = BitVec.ofNat 64 _; rw [e]⟩
    rw [q, same, ← hbytes i hi]
    unfold entryBytes
    rw [show SbpfWordSem.inputBase + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x400000000 + i) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl]
      omega, inputByte _ _ _ hi]
    exact UInt8.ofBitVec_toBitVec _

/-- A range of a buffer whose bytes are those of words. -/
theorem extract_words {buf : ByteArray} {f : Nat → Word} {size lo n : Nat} (hsz : buf.size = size) (fit : lo + n ≤ size)
    (al : lo % 8 = 0) (hb : ∀ i < size, buf.get! i = byteOfWord (f (i / 8)) (i % 8)) (ws : List Word)
    (hw : ∀ k < n, f (lo / 8 + k / 8) = ws.getD (k / 8) 0#64) : buf.extract lo (lo + n) = wordsToBytes ws n := by
  apply byteArray_ext_get! (by rw [ByteArray.size_extract, wordsToBytes_size]; omega)
  intro k hk
  have hk' : k < n := by rw [ByteArray.size_extract] at hk; omega
  rw [get!_extract_ba buf lo (lo + n) k (by omega) (by omega), hb _ (by omega), wordsToBytes_get! _ _ _ hk',
    show (lo + k) / 8 = lo / 8 + k / 8 by omega, show (lo + k) % 8 = k % 8 by omega, hw k hk']

/-- **What the runtime makes of the end of the run**: success, the payer as charged, and 10 in the counter. -/
theorem returned_is {sr : Serialized} (hpre : ∀ i < 2, sr.preLens.getD i 0 = legacyPreLen tCharged instr0 i)
    (hbytes : ∀ i < 20761, sr.buffer.get! i = byteOfWord (inWord (i / 8)) (i % 8))
    {s' : SbpfWordSem.St} (ends : Ends counterRun (entryBytes env0 rc sr counterRun 200000#64) s') :
    let o := returned env0.features sr.preLens instr0 (counterRun.cfg 200000#64) tCharged s'
    o.result = .ok () ∧ o.txn.accounts[0]? = some (payerAcc0 4995000) ∧
      o.txn.accounts[1]? = some (counterAcc0 10#64) := by
  let buf := inputOf (counterRun.cfg 200000#64) s'
  have hb : ∀ i < 20761, buf.get! i = byteOfWord (outWord (i / 8)) (i % 8) := after_bytes hbytes ends
  have hsz : buf.size = 20761 := by
    show ((SbpfWordSem.readBytes _ _ _).map UInt8.ofBitVec).toArray.size = 20761
    simp [SbpfWordSem.readBytes, counterRun, Stmt.cfg]
  have word : ∀ q < 2595, loadLE buf (8 * q) 8 = (outWord q).toNat := fun q hq =>
    loadLE_eight_word buf (8 * q) (outWord q) fun k hk => by
      rw [hb _ (by omega), show (8 * q + k) / 8 = q by omega, show (8 * q + k) % 8 = k by omega]
  have hown0 : buf.extract 48 80 = (pubkeyOfDg counterProg0).bytes :=
    extract_words (lo := 48) (n := 32) hsz (by decide) rfl hb counterProg0.words (by decide)
  have hown1 : buf.extract 10424 10456 = Pubkey.zero.bytes := by
    rw [← pubkeyOfDg_zero]
    exact extract_words (lo := 10424) (n := 32) hsz (by decide) rfl hb Dg.zero.words (by decide)
  have hdata0 : buf.extract 96 136 = (counterAcc0 10#64).data :=
    extract_words (lo := 96) (n := 40) hsz (by decide) rfl hb (payer0.words ++ [10#64]) (by decide)
  have hs0 := abiV1Step_legacy_data (SerializeCfg.ofFeatures env0.features) rfl instr0 sr.preLens buf 0 8 #[] tCharged
    ⟨1, 0, true, false⟩ (counterAcc0 3#64) (counterAcc0 10#64).data rfl rfl (array_not_contains (by decide))
    (by rw [hpre 0 (by decide)]; simp [legacyPreLen, instr0, tCharged, t0, Serialize.duplicateOf, counterAcc0, wordsToBytes_size])
    (by simp [counterAcc0, wordsToBytes_size]) rfl rfl rfl (word 10 (by decide))
    ((word 11 (by decide)).trans (by simp only [counterAcc0, wordsToBytes_size]; decide))
    (by simp [counterAcc0, wordsToBytes_size, maxPermittedDataLength])
    (by simp only [AlignedRecord.dataOff, hsz, counterAcc0, wordsToBytes_size]; decide)
    (by simp only [counterAcc0, wordsToBytes_size]; exact hdata0) hown0
  let t1 := tCharged.setAccount 1 (counterAcc0 10#64)
  have hs1 := abiV1Step_legacy_unchanged (SerializeCfg.ofFeatures env0.features) rfl instr0 sr.preLens buf 1 10384 #[1] t1
    ⟨0, 1, true, true⟩ (payerAcc0 4995000) rfl rfl (array_not_contains (by decide))
    (by rw [hpre 1 (by decide)]; simp [legacyPreLen, instr0, tCharged, t0, Serialize.duplicateOf, Serialize.indexByte, payerAcc0])
    (word 1307 (by decide)) (word 1308 (by decide)) (by simp [payerAcc0, maxPermittedDataLength])
    (by simp only [AlignedRecord.dataOff, hsz, payerAcc0, ByteArray.size_empty]; decide)
    (by change buf.extract 10472 10472 = .empty
        apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hsz])
        intro k hk; rw [ByteArray.size_extract] at hk; simp [hsz] at hk)
    hown1
  have hdes : deserializeParameters (SerializeCfg.ofFeatures env0.features) tCharged instr0 false sr.preLens buf = (.ok (), t1) := by
    unfold deserializeParameters Deserialize.abiV1
    simp only [Bool.false_eq_true, ite_false]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hsz2 : instr0.accounts.size = 2 := rfl
    rw [hsz2]
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      List.range'_succ, List.range'_zero, Nat.zero_add, List.forIn_cons, List.forIn_nil]
    have hstep0 : ((Deserialize.abiV1Step (SerializeCfg.ofFeatures env0.features) instr0 sr.preLens buf 0 (8, #[])).run).run tCharged =
        (.ok (.yield (10384, #[1])), t1) := by
      simpa [counterAcc0, wordsToBytes_size, Serialize.alignUp, bpfAlignOfU128, maxPermittedDataIncrease,
        AlignedRecord.dataOff, AlignedRecord.dataLenOff, AlignedRecord.lamportsOff,
        AlignedRecord.ownerOff, AlignedRecord.keyOff, AlignedRecord.rentEpochSize, t1] using hs0
    have hstep1 : ((Deserialize.abiV1Step (SerializeCfg.ofFeatures env0.features) instr0 sr.preLens buf 1 (10384, #[1])).run).run t1 =
        (.ok (.yield (20720, #[1, 0])), t1) := by
      simpa [payerAcc0, Serialize.alignUp, bpfAlignOfU128, maxPermittedDataIncrease,
        AlignedRecord.dataOff, AlignedRecord.dataLenOff, AlignedRecord.lamportsOff,
        AlignedRecord.ownerOff, AlignedRecord.keyOff, AlignedRecord.rentEpochSize] using hs1
    rw [m_run_bind, m_run_bind, hstep0]; dsimp only
    rw [m_run_bind, hstep1]; dsimp only
    rw [m_run_pure]; dsimp only
    exact m_run_pure () t1
  have hret : returned env0.features sr.preLens instr0 (counterRun.cfg 200000#64) tCharged s' =
      { txn := t1, cu := 200000 - counterRun.cuUsed.toNat, result := .ok () } := by
    unfold returned
    rw [ends.exitCode, show counterRun.exitCode = 0#64 from rfl]
    simp only [↓reduceIte]
    rw [hdes, ends.cu]; rfl
  intro o
  show (returned env0.features sr.preLens instr0 (counterRun.cfg 200000#64) tCharged s').result = _ ∧ _
  rw [show o = _ from hret, hret]
  exact ⟨rfl, rfl, rfl⟩

/-- **The deployed counter counts on Solana's runtime.** For the certified ELF of `crossing_counter.so`,
`Svm.bpfExecute` of the instruction with the byte 7 on a counter at 3 succeeds and leaves 10; the payer is as it was. -/
theorem counter_counts (h : IsCounter rc) :
    let o := bpfExecute (executeInstrN 1 env0) env0 tCharged instr0 200000
      ⟨rc.loaded, rc.loaded.toProgram env0.features⟩ false
    o.result = .ok () ∧ o.txn.accounts[0]? = some (payerAcc0 4995000) ∧
      o.txn.accounts[1]? = some (counterAcc0 10#64) := by
  obtain ⟨sr, hser, hinp, hreg, hsz, hpre, hbytes⟩ := serialized
  obtain ⟨s₁, hrun, hends⟩ := proved_invoking_refines (statesRun h hser hinp hreg hsz hbytes) counterRun_proves
  have hret := returned_is hpre hbytes hends
  simpa [hrun, show (entryCtx env0 tCharged instr0 sr).txn = tCharged from rfl] using hret

/-- The count is not left at another number. -/
theorem counter_not_eleven (h : IsCounter rc) :
    (bpfExecute (executeInstrN 1 env0) env0 tCharged instr0 200000
      ⟨rc.loaded, rc.loaded.toProgram env0.features⟩ false).txn.accounts[1]? ≠ some (counterAcc0 11#64) := by
  rw [(counter_counts h).2.2]
  intro e
  have q := congrArg (fun a : Option Svm.Account => (a.getD default).data.get! 32) e
  exact absurd q (by
    simp only [Option.getD_some, counterAcc0, wordsToBytes_get! _ 40 32 (by decide)]; decide)

#assert_std_axioms features_same counter_counts counter_not_eleven

end SolanaLift.SolanaSquared.SbpfEvidence.CounterRuns
