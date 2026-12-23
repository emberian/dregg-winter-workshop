import PanZk.ZkLean.ZkHolBookSoundSem
import PanZk.ZkLean.ZkLeanBuildTreeSound

/-!
# `PanZk.ZkLean.ZkHolBookSoundContracts`: 12-Region `zkHolSemBook` Contracts & Table Lookup Theorems
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ExecLookup
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook
open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

section ZkHolContractsDraft

/-- `nodeCertArr[0 .. nA - 1]` and `memoCertArr[0 .. nM - 1]` match the `itemPtr` certificates in
`nodeArr` and `memoArr`, and `stepCertArr[0 .. nS - 1]` matches `stepArr`. -/
def MemoTablePinned (mem : Heap) (bundlePtr : BitVec 64) : Prop :=
  let nM := (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat
  let memoArr := (mem (mem (bundlePtr + 14#64)).1).2
  let memoCertArr := (mem (bundlePtr + 2#64)).2
  ∀ j < nM,
    let itemPtr := (mem (memoArr + BitVec.ofNat 64 j)).2
    let tabPtr  := (mem (memoCertArr + BitVec.ofNat 64 j)).2
    let (_, mw0, mw1, mw2) := readHash4 mem itemPtr
    readHash4 mem tabPtr = (mw0, mw1, mw2 &&& 0xFFFFFFFF#64, 0#64)

def StepTablePinned (mem : Heap) (bundlePtr : BitVec 64) : Prop :=
  let nS := (((mem (bundlePtr + 13#64)).2 >>> 32) &&& 0xFFFF#64).toNat
  let stepArr := (mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1
  let stepCertArr := (mem (bundlePtr + 3#64)).1
  ∀ k < nS,
    let itemPtr := (mem (stepArr + BitVec.ofNat 64 k)).2
    let tabPtr  := (mem (stepCertArr + BitVec.ofNat 64 k)).2
    let (_, _, _, hyps_concl) := readHash4 mem itemPtr
    readHash4 mem tabPtr = (hyps_concl &&& 0xFFFFFFFF#64, hyps_concl >>> 32, 0#64, 0#64)

def EnvEntryCert (mem : Heap) (bundlePtr : BitVec 64) (idx : Nat) : Prop :=
  let envCertArr := (mem (bundlePtr + 3#64)).2
  let nEnvAll := ((mem (bundlePtr + 13#64)).2 >>> 48).toNat
  let nStrs := (mem (bundlePtr + 12#64)).2.toNat
  let ar := extractHolArena mem bundlePtr
  let recPtr := (mem (envCertArr + BitVec.ofNat 64 idx)).2
  let (key64, val, _, _) := readHash4 mem recPtr
  0 < idx → idx + 1 < nEnvAll →
    let key32 := (key64 &&& 0xFFFFFFFF#64).toNat
    let hi32  := (key64 >>> 32).toNat
    let isFv  := decide ((hi32 >>> 31) ≠ 0)
    let envId := hi32 &&& 0x3FFFFFFF
    key64 = encodeHolEnvKey64 isFv envId key32 ∧
    val.toNat < ar.length ∧
    (isFv = false → key32 < nStrs ∧ key32 < 2 ^ 32 ∧ (viewAt ar val.toNat).isTy = true) ∧
    (isFv = true → key32 < ar.length ∧
      ∃ fn fty, viewAt ar key32 = .fvar fn fty ∧
        (viewAt ar val.toNat).isTm = true ∧
        tyAt ar val.toNat = fty ∧
        rngAt ar val.toNat = 0)

def EnvTableSorted (mem : Heap) (bundlePtr : BitVec 64) : Prop :=
  let envCertArr := (mem (bundlePtr + 3#64)).2
  let nEnvAll := ((mem (bundlePtr + 13#64)).2 >>> 48).toNat
  let envKey := fun i : Nat => (mem (mem (envCertArr + BitVec.ofNat 64 i)).2).1
  2 ≤ nEnvAll ∧
  envKey 0 = 0#64 ∧
  envKey (nEnvAll - 1) = 0xFFFFFFFFFFFFFFFF#64 ∧
  (∀ j, j + 1 < nEnvAll → (envKey j).toNat < (envKey (j + 1)).toNat) ∧
  (∀ idx < nEnvAll, EnvEntryCert mem bundlePtr idx)

end ZkHolContractsDraft

section ZkHolEnvProofsDraft

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

theorem strictMono_of_adj {f : Nat → Nat} {n : Nat}
    (hadj : ∀ j, j + 1 < n → f j < f (j + 1)) :
    ∀ {i j : Nat}, i < j → j < n → f i < f j
  | _, 0, h, _ => nomatch h
  | i, j + 1, hij, hjn => by
    by_cases heq : i = j
    · subst heq; exact hadj i hjn
    · exact Nat.lt_trans (strictMono_of_adj hadj (by omega) (by omega)) (hadj j hjn)

theorem strictMono_inj {f : Nat → Nat} {n : Nat}
    (hadj : ∀ j, j + 1 < n → f j < f (j + 1))
    {i j : Nat} (hi : i < n) (hj : j < n) (heq : f i = f j) : i = j := by
  by_cases hlt : i < j
  · have := strictMono_of_adj hadj hlt hj; omega
  · by_cases hgt : j < i
    · have := strictMono_of_adj hadj hgt hi; omega
    · omega

theorem strictMono_gap_miss {f : Nat → Nat} {n eIdx q : Nat}
    (hadj : ∀ j, j + 1 < n → f j < f (j + 1))
    (he : eIdx + 1 < n) (hlo : f eIdx < q) (hhi : q < f (eIdx + 1)) :
    ∀ j < n, f j ≠ q := by
  intro j hj hEq
  by_cases hle : j ≤ eIdx
  · by_cases hjEq : j = eIdx
    · subst hjEq; omega
    · have := strictMono_of_adj hadj (show j < eIdx by omega) (by omega); omega
  · by_cases hjEq : j = eIdx + 1
    · subst hjEq; omega
    · have := strictMono_of_adj hadj (show eIdx + 1 < j by omega) hj; omega

end ZkHolEnvProofsDraft

section ZkHolAxiomIndexProofsDraft

theorem filtRange_length_lt_of_true (p : Nat → Bool) :
    ∀ {m k : Nat}, k < m → p k = true →
      ((List.range k).filter p).length < ((List.range m).filter p).length
  | 0, _, hk, _ => nomatch hk
  | m + 1, k, hk, hpk => by
    rw [List.range_succ, List.filter_append]
    by_cases hkm : k = m
    · subst hkm
      simp [hpk]
    · have ih := filtRange_length_lt_of_true p (show k < m by omega) hpk
      rw [List.length_append]
      omega

theorem filtRange_getElem?_at (p : Nat → Bool) :
    ∀ {n k : Nat}, k < n → p k = true →
      ((List.range n).filter p)[((List.range k).filter p).length]? = some k
  | 0, _, hk, _ => nomatch hk
  | m + 1, k, hk, hpk => by
    rw [List.range_succ, List.filter_append]
    by_cases hkm : k = m
    · subst hkm
      simp [hpk]
    · have hkLt : k < m := by omega
      have hlenLt := filtRange_length_lt_of_true p hkLt hpk
      rw [List.getElem?_append_left hlenLt]
      exact filtRange_getElem?_at p hkLt hpk

end ZkHolAxiomIndexProofsDraft

section ZkHolRegionsWave1Draft

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

theorem bit0_iff_mod2_ne_zero (x : BitVec 64) :
    x.getLsbD 0 = true ↔ x.toNat % 2 ≠ 0 := by
  rw [BitVec.getLsbD_eq_getElem (by decide : 0 < 64)]
  simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]

theorem pack_depth_idx_16 {d i : BitVec 64}
    (hd : d.toNat < 65536) (hi : i.toNat < 2 ^ 48) :
    ((d ||| (i <<< 16)) &&& 0xFFFF#64).toNat = d.toNat ∧
    ((d ||| (i <<< 16)) >>> 16).toNat = i.toNat := by
  have hdEq : d = BitVec.ofNat 64 d.toNat := (bv64_ofNat_toNat d).symm
  have hiEq : i = BitVec.ofNat 64 i.toNat := (bv64_ofNat_toNat i).symm
  have hm16 : (0xFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 16 - 1) := by decide
  have hLo : ((d ||| (i <<< 16)) &&& 0xFFFF#64) = d := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [hm16]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      getLsbD_mask_pow2 16 k (by decide) hk, hk, decide_true, Bool.true_and]
    by_cases h16 : k < 16
    · simp [h16]
    · have hpow : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hdEq, getLsbD_ofNat_false_of_lt hk (Nat.lt_of_lt_of_le hd hpow)]
      simp [h16]
  have hHi : ((d ||| (i <<< 16)) >>> 16) = i := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLsbD_ushiftRight_add, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h48 : k < 48
    · have hk16 : k + 16 < 64 := by omega
      have hge16 : ¬ (k + 16 < 16) := by omega
      have hpow : 2 ^ 16 ≤ 2 ^ (k + 16) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hdEq, getLsbD_ofNat_false_of_lt hk16 (Nat.lt_of_lt_of_le hd hpow)]
      simp [hk16, hge16, Nat.add_sub_cancel]
    · have hge64 : ¬ (k + 16 < 64) := by omega
      have hpow : 2 ^ 48 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hiEq, getLsbD_ofNat_false_of_lt hk (Nat.lt_of_lt_of_le hi hpow)]
      simp [hge64, BitVec.getLsbD_of_ge d (k + 16) (by omega)]
  rw [hLo, hHi]
  exact ⟨rfl, rfl⟩

end ZkHolRegionsWave1Draft



open PanZk.OpenTheory
open PanZk.HolMeta


/-- Trace-scoped node entry certification invariant at index `idx` of `nodeCertArr` (`R_4: zhNodeSrc`). -/
def NodeEntryCert (H : Sponge64) (QRun : Block64 → Prop) (mem : Heap) (bundlePtr : BitVec 64) (idx : Nat) : Prop :=
  let ar := extractHolArena mem bundlePtr
  let semAt := extractHolSemAt mem bundlePtr
  let nodeCertArr := (mem (bundlePtr + 2#64)).1
  let recPtr := (mem (nodeCertArr + BitVec.ofNat 64 idx)).2
  let w0 := (mem recPtr).1
  let w1 := (mem recPtr).2
  idx < ar.length →
    ((w0 >>> 24) &&& 0xFF#64) = 0#64 ∧
    NodeCanonicalFields (decodeHolNode w0 w1) ∧
    NodeSemHashStep H QRun ar semAt idx ∧
    (MemoTablePinned mem bundlePtr →
      ∀ tbExt : Tables,
        min (mem (bundlePtr + 12#64)).1.toNat (2 ^ 32) ≤ tbExt.names.length →
        min (mem (bundlePtr + 12#64)).2.toNat (2 ^ 32) ≤ tbExt.strs.length →
        rowOk ar tbExt idx = true ∧
        match viewAt ar idx with
        | .abs bty body _ =>
            ((extractHolWitness mem bundlePtr tbExt).memo.any fun q =>
              q.kind == 3 && q.src == body && q.env == bty && q.cut == 0) = true
        | _ => True)

/-- Memo entry certification invariant at index `j` of `memoArr` / `memoCertArr` (`R_6: zhMemoSrc`). -/
def MemoEntryCert (mem : Heap) (bundlePtr : BitVec 64) (j : Nat) : Prop :=
  let memoArr := (mem (mem (bundlePtr + 14#64)).1).2
  let memoCertArr := (mem (bundlePtr + 2#64)).2
  let itemPtr := (mem (memoArr + BitVec.ofNat 64 j)).2
  let tabPtr  := (mem (memoCertArr + BitVec.ofNat 64 j)).2
  let (_, mw0, mw1, mw2) := readHash4 mem itemPtr
  let (m2_m3, _, _, _) := readHash4 mem (itemPtr + 2#64)
  j < (extractHolMemo mem bundlePtr).length →
    readHash4 mem tabPtr = (mw0, mw1, mw2 &&& 0xFFFFFFFF#64, 0#64) ∧
    (MemoTablePinned mem bundlePtr →
     EnvTableSorted mem bundlePtr →
     ∀ tbExt : Tables,
       tablesOk (extractHolArena mem bundlePtr) tbExt = true →
       memoOk (extractHolWitness mem bundlePtr tbExt) j (decodeHolMRow mw0 mw1 mw2 m2_m3) = true)

/-- Trace-scoped step entry certification invariant at index `k` of `stepArr` / `stepCertArr` (`R_7: zhStepSrc`). -/
def StepEntryCert (H : Sponge64) (QRun : Block64 → Prop) (mem : Heap) (bundlePtr : BitVec 64) (k : Nat) : Prop :=
  let nS := (((mem (bundlePtr + 13#64)).2 >>> 32) &&& 0xFFFF#64).toNat
  let stepArr := (mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1
  let stepCertArr := (mem (bundlePtr + 3#64)).1
  let itemPtr := (mem (stepArr + BitVec.ofNat 64 k)).2
  let tabPtr  := (mem (stepCertArr + BitVec.ofNat 64 k)).2
  let (_, rule_aux, p0_p1, hyps_concl) := readHash4 mem itemPtr
  let (o1_o2, o3_o4, _, _) := readHash4 mem (itemPtr + 2#64)
  k < nS →
    readHash4 mem tabPtr = (hyps_concl &&& 0xFFFFFFFF#64, hyps_concl >>> 32, 0#64, 0#64) ∧
    (MemoTablePinned mem bundlePtr →
     StepTablePinned mem bundlePtr →
     ∀ tbExt : Tables,
       let D := extractHolDag mem bundlePtr tbExt
       let semAt := extractHolSemAt mem bundlePtr
       stepOk D k (decodeHolStep mem bundlePtr k rule_aux p0_p1 hyps_concl o1_o2 o3_o4) = true ∧
       ((rule_aux &&& 0xFFFFFFFF#64) = 10#64 →
         let thDepth := ((mem (bundlePtr + 13#64)).1 &&& 0xFF#64).toNat
         let rawAux := (rule_aux >>> 32).toNat
         let (ah, ac) := holAxiomPairAt mem bundlePtr k
         ah < D.w.ar.length ∧ ac < D.w.ar.length ∧ rawAux < 2 ^ thDepth ∧
         ∃ path : List Hash256, path.length = thDepth ∧
           let pblk := hashPairBlock (semAt ah) (semAt ac)
           let axSeq := hashPair H (semAt ah) (semAt ac)
           let lblk : Block64 := (domHolLeaf, BitVec.ofNat 64 rawAux,
             axSeq.1, axSeq.2.1, axSeq.2.2.1, axSeq.2.2.2, 0#64, 0#64)
           let leaf := H lblk
           QRun pblk ∧
           QRun lblk ∧
           (∀ b ∈ merkleClimbBlocks H leaf rawAux path, QRun b) ∧
           merkleClimb H leaf rawAux path = readHash4 mem bundlePtr))

/-- Bit `j` of the 64-bit literal `2 ^ k` is clear for `j ≠ k`. -/
theorem getLsbD_two_pow_ne {k j : Nat} (hk : k < 64) (hj : j ≠ k) :
    (BitVec.ofNat 64 (2 ^ k)).getLsbD j = false := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  simp [Ne.symm hj]

theorem encodeHolEnvKey64_parts (isFv : Bool) (envId key32 : Nat)
    (hEnv : envId < 2 ^ 30) (hKey : key32 < 2 ^ 32) :
    (encodeHolEnvKey64 isFv envId key32 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 key32 ∧
    (encodeHolEnvKey64 isFv envId key32 >>> 32) =
      ((BitVec.ofNat 64 envId &&& 0x3FFFFFFF#64) |||
        (0x40000000#64 ||| (if isFv then 0x80000000#64 else 0#64))) := by
  unfold encodeHolEnvKey64
  dsimp only
  have hm32 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  have hm30 : (0x3FFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 30 - 1) := by decide
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm32]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      getLsbD_mask_pow2 32 i (by decide) hi, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_of_lt_of_le hKey hpow)]
      simp [h32]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm32, hm30]
    simp only [getLsbD_ushiftRight_add, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft]
    by_cases h32 : i < 32
    · have hi32 : i + 32 < 64 := by omega
      have hge32 : ¬ (i + 32 < 32) := by omega
      rw [getLsbD_mask_pow2 32 (i + 32) (by decide) hi32]
      simp [hi32, hge32, Nat.add_sub_cancel]
    · have hge64 : ¬ (i + 32 < 64) := by omega
      rw [getLsbD_mask_pow2 30 i (by decide) hi]
      have hge30 : ¬ (i < 30) := by omega
      have hc0 : (0x40000000#64 : BitVec 64).getLsbD i = false :=
        getLsbD_ofNat_false_of_lt hi (Nat.lt_of_lt_of_le (by decide : 0x40000000 < 2 ^ 32)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hc1 : (if isFv then 0x80000000#64 else (0#64 : BitVec 64)).getLsbD i = false := by
        cases isFv
        · simp
        · exact getLsbD_ofNat_false_of_lt hi (Nat.lt_of_lt_of_le (by decide : 0x80000000 < 2 ^ 32)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hge64, hge30, hc0, hc1, BitVec.getLsbD_of_ge (BitVec.ofNat 64 key32) (i + 32) (by omega)]

theorem decodeRawEnvEntry_encode (isFv : Bool) (envId key32 : Nat) (val : BitVec 64)
    (hEnv : envId < 2 ^ 30) (hKey : key32 < 2 ^ 32) :
    decodeRawEnvEntry (encodeHolEnvKey64 isFv envId key32) val =
      { isFv := isFv, envId := envId, key32 := key32, val := val.toNat } := by
  obtain ⟨hLo, hHi⟩ := encodeHolEnvKey64_parts isFv envId key32 hEnv hKey
  unfold decodeRawEnvEntry
  dsimp only
  rw [hLo, hHi]
  have hK : (BitVec.ofNat 64 key32).toNat = key32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let hiBv := (BitVec.ofNat 64 envId &&& 0x3FFFFFFF#64) |||
    (0x40000000#64 ||| (if isFv then 0x80000000#64 else 0#64))
  have hm30 : (0x3FFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 30 - 1) := by decide
  have hEBv : (hiBv &&& 0x3FFFFFFF#64) = BitVec.ofNat 64 envId := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [hiBv]
    rw [hm30]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, getLsbD_mask_pow2 30 i (by decide) hi]
    by_cases h30 : i < 30
    · have hc0 : (0x40000000#64 : BitVec 64).getLsbD i = false :=
        getLsbD_two_pow_ne (k := 30) (by decide) (by omega)
      have hc1 : (if isFv then 0x80000000#64 else (0#64 : BitVec 64)).getLsbD i = false := by
        cases isFv
        · simp
        · exact getLsbD_two_pow_ne (k := 31) (by decide) (by omega)
      simp [h30, hc0, hc1]
    · have hpow : 2 ^ 30 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_of_lt_of_le hEnv hpow)]
      simp [h30]
  have hE : (hiBv.toNat &&& 0x3FFFFFFF) = envId := by
    have : (hiBv &&& 0x3FFFFFFF#64).toNat = hiBv.toNat &&& 0x3FFFFFFF := by
      rw [BitVec.toNat_and]; rfl
    rw [← this, hEBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hFBv : (hiBv >>> 31) = if isFv then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [hiBv]
    rw [hm30]
    simp only [getLsbD_ushiftRight_add, BitVec.getLsbD_or, BitVec.getLsbD_and]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.zero_add, getLsbD_mask_pow2 30 31 (by decide) (by decide)]
      cases isFv <;> simp +decide
    · by_cases h33 : i + 31 < 64
      · rw [getLsbD_mask_pow2 30 (i + 31) (by decide) h33]
        have hge30 : ¬ (i + 31 < 30) := by omega
        have hpow32 : 2 ^ 32 ≤ 2 ^ (i + 31) := Nat.pow_le_pow_right (by decide) (by omega)
        have hc0 : (0x40000000#64 : BitVec 64).getLsbD (i + 31) = false :=
          getLsbD_ofNat_false_of_lt h33 (Nat.lt_of_lt_of_le (by decide : 0x40000000 < 2 ^ 32) hpow32)
        have hc1 : (if isFv then 0x80000000#64 else (0#64 : BitVec 64)).getLsbD (i + 31) = false := by
          cases isFv
          · simp
          · exact getLsbD_ofNat_false_of_lt h33 (Nat.lt_of_lt_of_le (by decide : 0x80000000 < 2 ^ 32) hpow32)
        have hrhs : (if isFv then (1#64 : BitVec 64) else 0#64).getLsbD i = false := by
          have hpow1 : 1 < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          cases isFv
          · simp
          · exact getLsbD_ofNat_false_of_lt hi hpow1
        simp only [hc0, hc1, hrhs]
        simp [h33, hge30]
      · have hrhs : (if isFv then (1#64 : BitVec 64) else 0#64).getLsbD i = false := by
          have hpow1 : 1 < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          cases isFv
          · simp
          · exact getLsbD_ofNat_false_of_lt hi hpow1
        have hge : 64 ≤ i + 31 := by omega
        simp [hrhs, BitVec.getLsbD_of_ge _ _ hge]
  have hF : decide ((hiBv.toNat >>> 31) ≠ 0) = isFv := by
    have : (hiBv >>> 31).toNat = hiBv.toNat >>> 31 := BitVec.toNat_ushiftRight hiBv 31
    rw [← this, hFBv]
    cases isFv <;> decide
  rw [hK, hE, hF]

theorem encodeHolEnvKey64_strict_sentinel_bounds (isFv : Bool) (envId key32 : Nat)
    (hEnv : envId < 2 ^ 30) (hKey : key32 < 2 ^ 32)
    (hNotMax : isFv = false ∨ key32 < 65536) :
    0 < (encodeHolEnvKey64 isFv envId key32).toNat ∧
    (encodeHolEnvKey64 isFv envId key32).toNat < 0xFFFFFFFFFFFFFFFF := by
  let q := encodeHolEnvKey64 isFv envId key32
  have hNe0 : q ≠ 0#64 := by
    intro h0
    have hb := congrArg (·.getLsbD 62) h0
    dsimp only [q, encodeHolEnvKey64] at hb
    cases isFv <;>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        show (62 < 64) by decide, show ¬ (62 < 32) by decide,
        show (0x40000000#64 : BitVec 64).getLsbD 30 = true by decide,
        Bool.true_or, Bool.or_true, BitVec.getLsbD_zero] at hb <;>
      exact absurd hb (by simp)
  have hNeMax : q ≠ 0xFFFFFFFFFFFFFFFF#64 := by
    intro hM
    rcases hNotMax with rfl | hK16
    · have hb := congrArg (·.getLsbD 63) hM
      dsimp only [q, encodeHolEnvKey64] at hb
      have h0 : (0xFFFFFFFF#64 : BitVec 64).getLsbD 63 = false := by decide
      have h1 : (0x3FFFFFFF#64 : BitVec 64).getLsbD 31 = false := by decide
      have h2 : (0x40000000#64 : BitVec 64).getLsbD 31 = false := by decide
      have h3 : (0#64 : BitVec 64).getLsbD 31 = false := by decide
      have h4 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD 63 = true := by decide
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        show (63 < 64) by decide, show ¬ (63 < 32) by decide, h0, h1, h2, h3, h4] at hb
      exact absurd hb (by simp)
    · have hb := congrArg (·.getLsbD 16) hM
      dsimp only [q, encodeHolEnvKey64] at hb
      have hkFalse : (BitVec.ofNat 64 key32).getLsbD 16 = false :=
        getLsbD_ofNat_false_of_lt (by decide) hK16
      have h4 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD 16 = true := by decide
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        show (16 < 64) by decide, show (16 < 32) by decide, hkFalse, h4] at hb
      exact absurd hb (by simp)
  have hqLt : q.toNat < 2 ^ 64 := q.isLt
  have hPos : 0 < q.toNat := by
    by_cases hz : q.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq hz) hNe0
    · omega
  have hMaxVal : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have hLtMax : q.toNat < 0xFFFFFFFFFFFFFFFF := by
    change q.toNat < 2 ^ 64 - 1
    by_cases hm : q.toNat = 2 ^ 64 - 1
    · exact absurd (BitVec.eq_of_toNat_eq (hm.trans hMaxVal.symm)) hNeMax
    · omega
  exact ⟨hPos, hLtMax⟩

theorem decodeRawEnvEntry_key_eq {key64 val : BitVec 64}
    (hTagBit : ((key64 >>> 32) >>> 30) &&& 1#64 = 1#64) :
    let e := decodeRawEnvEntry key64 val
    e.envId < 2 ^ 30 ∧ e.key32 < 2 ^ 32 ∧
    key64 = encodeHolEnvKey64 e.isFv e.envId e.key32 := by
  dsimp only [decodeRawEnvEntry]
  have hE : ((key64 >>> 32).toNat &&& 0x3FFFFFFF) < 2 ^ 30 := by
    rw [show (0x3FFFFFFF : Nat) = 2 ^ 30 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hK : (key64 &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨hE, hK, ?_⟩
  have hBit62 : key64.getLsbD 62 = true := by
    have hb := congrArg (·.getLsbD 0) hTagBit
    simpa [BitVec.getLsbD_and, getLsbD_ushiftRight_add] using hb
  have hm32 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  have hm30 : (0x3FFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 30 - 1) := by decide
  have hLoBv : BitVec.ofNat 64 (key64 &&& 0xFFFFFFFF#64).toNat = (key64 &&& 0xFFFFFFFF#64) :=
    bv64_ofNat_toNat _
  have hEBv : BitVec.ofNat 64 ((key64 >>> 32).toNat &&& 0x3FFFFFFF) = ((key64 >>> 32) &&& 0x3FFFFFFF#64) := by
    have : ((key64 >>> 32) &&& 0x3FFFFFFF#64).toNat = (key64 >>> 32).toNat &&& 0x3FFFFFFF := by
      rw [BitVec.toNat_and]; rfl
    rw [← this, bv64_ofNat_toNat]
  have hIsFvEq : decide (((key64 >>> 32).toNat >>> 31) ≠ 0) = key64.getLsbD 63 := by
    have h63 : ((key64 >>> 32) >>> 31) = if key64.getLsbD 63 then 1#64 else 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_ushiftRight_add]
      by_cases hi0 : i = 0
      · subst hi0; cases hb63 : key64.getLsbD 63 <;> simp [hb63]
      · have hge : ¬ (i + 31 + 32 < 64) := by omega
        have hrhs : (if key64.getLsbD 63 then (1#64 : BitVec 64) else 0#64).getLsbD i = false := by
          have hpow1 : 1 < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          cases key64.getLsbD 63
          · simp
          · exact getLsbD_ofNat_false_of_lt hi hpow1
        rw [hrhs, BitVec.getLsbD_of_ge _ _ (by omega)]
    have hToN : ((key64 >>> 32) >>> 31).toNat = (key64 >>> 32).toNat >>> 31 :=
      BitVec.toNat_ushiftRight (key64 >>> 32) 31
    rw [← hToN, h63]
    cases key64.getLsbD 63 <;> decide
  unfold encodeHolEnvKey64
  dsimp only
  rw [hLoBv, hEBv, hIsFvEq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hm32, hm30]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    getLsbD_ushiftRight_add, getLsbD_mask_pow2 32 i (by decide) hi]
  by_cases h32 : i < 32
  · simp [h32]
  · simp only [h32, decide_false, Bool.and_false, Bool.false_or, hi, decide_true, Bool.true_and]
    rw [getLsbD_mask_pow2 30 (i - 32) (by decide) (by omega)]
    by_cases h62 : i < 62
    · have hlt30 : i - 32 < 30 := by omega
      have hSubAdd : i - 32 + 32 = i := by omega
      have hc0 : (0x40000000#64 : BitVec 64).getLsbD (i - 32) = false :=
        getLsbD_two_pow_ne (k := 30) (by decide) (by omega)
      have hc1 : (if key64.getLsbD 63 then 0x80000000#64 else (0#64 : BitVec 64)).getLsbD (i - 32) = false := by
        cases key64.getLsbD 63
        · simp
        · exact getLsbD_two_pow_ne (k := 31) (by decide) (by omega)
      simp only [hc0, hc1]
      simp [hlt30, hSubAdd]
    · by_cases hi62 : i = 62
      · subst hi62
        rw [hBit62]
        cases key64.getLsbD 63 <;> decide
      · have hi63 : i = 63 := by omega
        subst hi63
        cases hb63 : key64.getLsbD 63 <;> simp [hb63] <;> decide



section ZkHolEnvOkAndFindTheorems

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

private theorem foldl_max_bound (f : RawEnvEntry → Bool) :
    ∀ (es : List RawEnvEntry) (init : Nat),
      (∀ e ∈ es, f e = true → init ≤ es.foldl (fun m x => if f x then max m (x.envId + 1) else m) init ∧
        e.envId < es.foldl (fun m x => if f x then max m (x.envId + 1) else m) init) ∧
      init ≤ es.foldl (fun m x => if f x then max m (x.envId + 1) else m) init
  | [], init => ⟨(fun _ h => nomatch h), Nat.le_refl _⟩
  | x :: xs, init => by
    let next := if f x then max init (x.envId + 1) else init
    obtain ⟨ih1, ih2⟩ := foldl_max_bound f xs next
    have hInitLe : init ≤ next := by
      dsimp only [next]; split <;> omega
    refine ⟨fun e he hfe => ?_, Nat.le_trans hInitLe ih2⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · have hx : e.envId < next := by dsimp only [next]; rw [hfe]; simp; omega
      exact ⟨Nat.le_trans hInitLe ih2, Nat.lt_of_lt_of_le hx ih2⟩
    · obtain ⟨_, hlt⟩ := ih1 e hmem hfe
      exact ⟨Nat.le_trans hInitLe ih2, hlt⟩

private theorem find?_eq_some_of_mem_unique {α : Type} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, x ∈ xs → p x = true → (∀ y ∈ xs, p y = true → y = x) →
      xs.find? p = some x
  | [], h, _, _ => nomatch h
  | y :: ys, hmem, hpx, huniq => by
    simp only [List.find?_cons]
    cases hpy : p y
    · rcases List.mem_cons.mp hmem with rfl | htail
      · rw [hpx] at hpy; simp at hpy
      · exact find?_eq_some_of_mem_unique htail hpx (fun z hz hpz => huniq z (List.mem_cons_of_mem _ hz) hpz)
    · rw [huniq y List.mem_cons_self hpy]

private theorem find?_eq_none_of_all_false {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, (∀ y ∈ xs, p y = false) → xs.find? p = none
  | [], _ => rfl
  | y :: ys, hall => by
    simp only [List.find?_cons, hall y List.mem_cons_self]
    exact find?_eq_none_of_all_false (fun z hz => hall z (List.mem_cons_of_mem _ hz))

theorem envsOk_of_envTableSorted {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hSort : EnvTableSorted mem bundlePtr)
    (hStrs : min (mem (bundlePtr + 12#64)).2.toNat (2 ^ 32) ≤ tbExt.strs.length) :
    envsOk (extractHolWitness mem bundlePtr tbExt) = true := by
  obtain ⟨_, _, _, _, hEntries⟩ := hSort
  unfold envsOk extractHolWitness extractHolTyEnvs extractHolFvEnvs
  dsimp only
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · intro env henv
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨eid, _, rfl⟩ := List.mem_map.mp henv
    obtain ⟨e, heFilt, rfl⟩ := List.mem_map.mp hp
    obtain ⟨heMem, hePred⟩ := List.mem_filter.mp heFilt
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hePred
    obtain ⟨k, hkRange, hkEq⟩ := List.mem_map.mp heMem
    rw [List.mem_range] at hkRange
    have hCert := hEntries (k + 1) (by omega) (by omega) (by omega)
    dsimp only [decodeRawEnvEntry] at hkEq
    have hIsFv : decide ((((mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 (k + 1))).2).1 >>> 32).toNat >>> 31) ≠ 0) = false := by
      rw [← hePred.1, ← hkEq]
    obtain ⟨hkNStrs, hk32, hValTy⟩ := hCert.2.2.1 hIsFv
    have hkLtExt : e.key32 < tbExt.strs.length := by
      have : e.key32 = ((mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 (k + 1))).2).1 &&& 0xFFFFFFFF#64).toNat := by
        rw [← hkEq]
      rw [this]; omega
    have hValEq : e.val = (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 (k + 1))).2).2.toNat := by
      rw [← hkEq]
    rw [Bool.and_eq_true, decide_eq_true_eq, hValEq]
    exact ⟨hkLtExt, hValTy⟩
  · intro env henv
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨eid, _, rfl⟩ := List.mem_map.mp henv
    obtain ⟨e, heFilt, rfl⟩ := List.mem_map.mp hp
    obtain ⟨heMem, hePred⟩ := List.mem_filter.mp heFilt
    simp only [Bool.and_eq_true] at hePred
    obtain ⟨k, hkRange, hkEq⟩ := List.mem_map.mp heMem
    rw [List.mem_range] at hkRange
    have hCert := hEntries (k + 1) (by omega) (by omega) (by omega)
    dsimp only [decodeRawEnvEntry] at hkEq
    have hIsFv : decide ((((mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 (k + 1))).2).1 >>> 32).toNat >>> 31) ≠ 0) = true := by
      rw [← hePred.1, ← hkEq]
    obtain ⟨_, fn, fty, hKeyFv, hValTm, hValTy, hValRng⟩ := hCert.2.2.2 hIsFv
    have hKeyEq : e.key32 = ((mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 (k + 1))).2).1 &&& 0xFFFFFFFF#64).toNat := by
      rw [← hkEq]
    have hValEq : e.val = (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 (k + 1))).2).2.toNat := by
      rw [← hkEq]
    rw [hKeyEq, hValEq, hKeyFv]
    simp [hValTm, hValTy, hValRng]

theorem envTableSorted_lookTy_hit {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hSort : EnvTableSorted mem bundlePtr)
    {eid s eIdx : Nat} {vLo : BitVec 64}
    (hEid : eid < 2 ^ 30) (hS : s < 2 ^ 32)
    (heIdx : eIdx < ((mem (bundlePtr + 13#64)).2 >>> 48).toNat)
    (hKeyHit : (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 eIdx)).2).1 =
      encodeHolEnvKey64 false eid s)
    (hValHit : (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 eIdx)).2).2 = vLo) :
    lookTy (extractHolWitness mem bundlePtr tbExt) eid s = some (s, vLo.toNat) := by
  obtain ⟨hGe2, hK0, hKLast, hAdj, hEntries⟩ := hSort
  let nEnvAll := ((mem (bundlePtr + 13#64)).2 >>> 48).toNat
  let envCertArr := (mem (bundlePtr + 3#64)).2
  let envKey := fun i : Nat => (mem (mem (envCertArr + BitVec.ofNat 64 i)).2).1
  obtain ⟨hPos, hLtMax⟩ := encodeHolEnvKey64_strict_sentinel_bounds false eid s hEid hS (Or.inl rfl)
  have heNe0 : eIdx ≠ 0 := by
    intro h0; subst h0; change envKey 0 = _ at hKeyHit; rw [show envKey 0 = 0#64 from hK0] at hKeyHit
    rw [← hKeyHit] at hPos; simp at hPos
  have heNeLast : eIdx ≠ nEnvAll - 1 := by
    intro hL; subst hL; change envKey (nEnvAll - 1) = _ at hKeyHit
    rw [show envKey (nEnvAll - 1) = 0xFFFFFFFFFFFFFFFF#64 from hKLast] at hKeyHit
    rw [← hKeyHit] at hLtMax; simp at hLtMax
  have heBounds : 0 < eIdx ∧ eIdx + 1 < nEnvAll := ⟨by omega, by omega⟩
  let eTarget : RawEnvEntry := { isFv := false, envId := eid, key32 := s, val := vLo.toNat }
  have heMem : eTarget ∈ extractRawEnvEntries mem bundlePtr := by
    unfold extractRawEnvEntries
    refine List.mem_map.mpr ⟨eIdx - 1, List.mem_range.mpr (by omega), ?_⟩
    have hk1 : eIdx - 1 + 1 = eIdx := by omega
    rw [hk1]
    dsimp only
    rw [hKeyHit, hValHit, decodeRawEnvEntry_encode false eid s vLo hEid hS]
  have hEidLt : eid < (extractHolTyEnvs mem bundlePtr).length := by
    unfold extractHolTyEnvs
    rw [List.length_map, List.length_range]
    exact ((foldl_max_bound (fun e => !e.isFv) (extractRawEnvEntries mem bundlePtr) 0).1 eTarget heMem rfl).2
  unfold lookTy tyEnvAt extractHolWitness
  dsimp only
  have hGetEnv : (extractHolTyEnvs mem bundlePtr)[eid]? =
      some (((extractRawEnvEntries mem bundlePtr).filter (fun e => !e.isFv && e.envId == eid)).map
        (fun e => (e.key32, e.val))) := by
    unfold extractHolTyEnvs
    rw [List.getElem?_map, List.getElem?_range (by simpa [extractHolTyEnvs] using hEidLt)]
    rfl
  rw [hGetEnv, Option.getD_some]
  refine find?_eq_some_of_mem_unique ?_ (by simp) ?_
  · refine List.mem_map.mpr ⟨eTarget, List.mem_filter.mpr ⟨heMem, by simp [eTarget]⟩, rfl⟩
  · intro y hy hpy
    rw [beq_iff_eq] at hpy
    obtain ⟨ey, heyFilt, rfl⟩ := List.mem_map.mp hy
    obtain ⟨heyMem, heyPred⟩ := List.mem_filter.mp heyFilt
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at heyPred
    obtain ⟨ky, hkyRange, hkyEq⟩ := List.mem_map.mp heyMem
    rw [List.mem_range] at hkyRange
    have hCertY := hEntries (ky + 1) (by omega) (by omega) (by omega)
    have hKeyYEq : envKey (ky + 1) = encodeHolEnvKey64 false eid s := by
      have h1 : envKey (ky + 1) = encodeHolEnvKey64 (decide (((envKey (ky + 1) >>> 32).toNat >>> 31) ≠ 0))
          ((envKey (ky + 1) >>> 32).toNat &&& 0x3FFFFFFF) (envKey (ky + 1) &&& 0xFFFFFFFF#64).toNat :=
        hCertY.1
      have hDec : decodeRawEnvEntry (envKey (ky + 1)) (mem (mem (envCertArr + BitVec.ofNat 64 (ky + 1))).2).2 = ey := hkyEq
      have hF : decide (((envKey (ky + 1) >>> 32).toNat >>> 31) ≠ 0) = false := by
        rw [← heyPred.1, ← hDec]; rfl
      have hE : ((envKey (ky + 1) >>> 32).toNat &&& 0x3FFFFFFF) = eid := by
        rw [← heyPred.2, ← hDec]; rfl
      have hS' : (envKey (ky + 1) &&& 0xFFFFFFFF#64).toNat = s := by
        rw [← hpy, ← hDec]; rfl
      rw [hF, hE, hS'] at h1; exact h1
    have hIdxEq : ky + 1 = eIdx :=
      strictMono_inj (f := fun i => (envKey i).toNat) hAdj (by omega) heIdx
        (by rw [hKeyYEq, show envKey eIdx = encodeHolEnvKey64 false eid s from hKeyHit])
    subst hIdxEq
    rw [← hkyEq]
    dsimp only
    rw [hKeyHit, hValHit, decodeRawEnvEntry_encode false eid s vLo hEid hS]

theorem envTableSorted_lookTy_miss {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hSort : EnvTableSorted mem bundlePtr)
    {eid s eIdx : Nat}
    (hEid : eid < 2 ^ 30) (hS : s < 2 ^ 32)
    (heIdx1 : eIdx + 1 < ((mem (bundlePtr + 13#64)).2 >>> 48).toNat)
    (hLo : (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 eIdx)).2).1.toNat <
      (encodeHolEnvKey64 false eid s).toNat)
    (hHi : (encodeHolEnvKey64 false eid s).toNat <
      (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 (eIdx + 1))).2).1.toNat) :
    lookTy (extractHolWitness mem bundlePtr tbExt) eid s = none := by
  obtain ⟨_, _, _, hAdj, hEntries⟩ := hSort
  let nEnvAll := ((mem (bundlePtr + 13#64)).2 >>> 48).toNat
  let envCertArr := (mem (bundlePtr + 3#64)).2
  let envKey := fun i : Nat => (mem (mem (envCertArr + BitVec.ofNat 64 i)).2).1
  have hNoKey := strictMono_gap_miss (f := fun i => (envKey i).toNat) hAdj heIdx1 hLo hHi
  unfold lookTy tyEnvAt extractHolWitness
  dsimp only
  cases hGet : (extractHolTyEnvs mem bundlePtr)[eid]? with
  | none => rfl
  | some lst =>
    rw [Option.getD_some]
    unfold extractHolTyEnvs at hGet
    rw [List.getElem?_map] at hGet
    cases hR : (List.range _)[eid]? with
    | none => rw [hR] at hGet; simp at hGet
    | some eid' =>
      rw [hR] at hGet
      have hEidEq : eid = eid' := by
        obtain ⟨_, hEq⟩ := List.getElem?_eq_some_iff.mp hR
        simpa using hEq
      subst hEidEq
      simp only [Option.map_some, Option.some.injEq] at hGet
      subst hGet
      refine find?_eq_none_of_all_false ?_
      intro y hy
      cases hpy : (y.1 == s)
      · rfl
      · exfalso
        rw [beq_iff_eq] at hpy
        obtain ⟨ey, heyFilt, rfl⟩ := List.mem_map.mp hy
        obtain ⟨heyMem, heyPred⟩ := List.mem_filter.mp heyFilt
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at heyPred
        obtain ⟨ky, hkyRange, hkyEq⟩ := List.mem_map.mp heyMem
        rw [List.mem_range] at hkyRange
        have hCertY := hEntries (ky + 1) (by omega) (by omega) (by omega)
        have hKeyYEq : envKey (ky + 1) = encodeHolEnvKey64 false eid s := by
          have h1 : envKey (ky + 1) = encodeHolEnvKey64 (decide (((envKey (ky + 1) >>> 32).toNat >>> 31) ≠ 0))
              ((envKey (ky + 1) >>> 32).toNat &&& 0x3FFFFFFF) (envKey (ky + 1) &&& 0xFFFFFFFF#64).toNat :=
            hCertY.1
          have hF : decide (((envKey (ky + 1) >>> 32).toNat >>> 31) ≠ 0) = false := by
            rw [← heyPred.1, ← hkyEq]; rfl
          have hE : ((envKey (ky + 1) >>> 32).toNat &&& 0x3FFFFFFF) = eid := by
            rw [← heyPred.2, ← hkyEq]; rfl
          have hS' : (envKey (ky + 1) &&& 0xFFFFFFFF#64).toNat = s := by
            rw [← hpy, ← hkyEq]; rfl
          rw [hF, hE, hS'] at h1; exact h1
        exact hNoKey (ky + 1) (by omega) (congrArg BitVec.toNat hKeyYEq)

theorem envTableSorted_lookFv_hit {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hSort : EnvTableSorted mem bundlePtr)
    (hT : tablesOk (extractHolArena mem bundlePtr) tbExt = true)
    {eid src vn vty eIdx : Nat} {vLo : BitVec 64}
    (hEid : eid < 2 ^ 30)
    (hSrc : src < (extractHolArena mem bundlePtr).length)
    (hViewSrc : viewAt (extractHolArena mem bundlePtr) src = .fvar vn vty)
    (heIdx : eIdx < ((mem (bundlePtr + 13#64)).2 >>> 48).toNat)
    (hKeyHit : (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 eIdx)).2).1 =
      encodeHolEnvKey64 true eid src)
    (hValHit : (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 eIdx)).2).2 = vLo) :
    lookFv (extractHolWitness mem bundlePtr tbExt) eid vn vty = some (src, vLo.toNat) := by
  obtain ⟨hGe2, hK0, hKLast, hAdj, hEntries⟩ := hSort
  have hSrc16 : src < 65536 := by
    rw [extractHolArena_length] at hSrc
    have : (((mem (bundlePtr + 13#64)).2) &&& 0xFFFF#64).toNat < 65536 := by
      rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
      omega
    omega
  have hSrc32 : src < 2 ^ 32 := by omega
  let nEnvAll := ((mem (bundlePtr + 13#64)).2 >>> 48).toNat
  let envCertArr := (mem (bundlePtr + 3#64)).2
  let envKey := fun i : Nat => (mem (mem (envCertArr + BitVec.ofNat 64 i)).2).1
  obtain ⟨hPos, hLtMax⟩ := encodeHolEnvKey64_strict_sentinel_bounds true eid src hEid hSrc32 (Or.inr hSrc16)
  have heNe0 : eIdx ≠ 0 := by
    intro h0; subst h0; change envKey 0 = _ at hKeyHit; rw [show envKey 0 = 0#64 from hK0] at hKeyHit
    rw [← hKeyHit] at hPos; simp at hPos
  have heNeLast : eIdx ≠ nEnvAll - 1 := by
    intro hL; subst hL; change envKey (nEnvAll - 1) = _ at hKeyHit
    rw [show envKey (nEnvAll - 1) = 0xFFFFFFFFFFFFFFFF#64 from hKLast] at hKeyHit
    rw [← hKeyHit] at hLtMax; simp at hLtMax
  let eTarget : RawEnvEntry := { isFv := true, envId := eid, key32 := src, val := vLo.toNat }
  have heMem : eTarget ∈ extractRawEnvEntries mem bundlePtr := by
    unfold extractRawEnvEntries
    refine List.mem_map.mpr ⟨eIdx - 1, List.mem_range.mpr (by omega), ?_⟩
    have hk1 : eIdx - 1 + 1 = eIdx := by omega
    rw [hk1]
    dsimp only
    rw [hKeyHit, hValHit, decodeRawEnvEntry_encode true eid src vLo hEid hSrc32]
  have hEidLt : eid < (extractHolFvEnvs mem bundlePtr).length := by
    unfold extractHolFvEnvs
    rw [List.length_map, List.length_range]
    exact ((foldl_max_bound (fun e => e.isFv) (extractRawEnvEntries mem bundlePtr) 0).1 eTarget heMem rfl).2
  unfold lookFv fvEnvAt extractHolWitness
  dsimp only
  have hGetEnv : (extractHolFvEnvs mem bundlePtr)[eid]? =
      some (((extractRawEnvEntries mem bundlePtr).filter (fun e => e.isFv && e.envId == eid)).map
        (fun e => (e.key32, e.val))) := by
    unfold extractHolFvEnvs
    rw [List.getElem?_map, List.getElem?_range (by simpa [extractHolFvEnvs] using hEidLt)]
    rfl
  rw [hGetEnv, Option.getD_some]
  refine find?_eq_some_of_mem_unique ?_ (by simp [hViewSrc]) ?_
  · refine List.mem_map.mpr ⟨eTarget, List.mem_filter.mpr ⟨heMem, by simp [eTarget]⟩, rfl⟩
  · intro y hy hpy
    rw [beq_iff_eq] at hpy
    obtain ⟨ey, heyFilt, rfl⟩ := List.mem_map.mp hy
    obtain ⟨heyMem, heyPred⟩ := List.mem_filter.mp heyFilt
    simp only [Bool.and_eq_true, beq_iff_eq] at heyPred
    have hKeyEqSrc : ey.key32 = src :=
      (view_inj hT (by rw [hViewSrc]; simp) (hViewSrc.trans hpy.symm)).symm
    obtain ⟨ky, hkyRange, hkyEq⟩ := List.mem_map.mp heyMem
    rw [List.mem_range] at hkyRange
    have hCertY := hEntries (ky + 1) (by omega) (by omega) (by omega)
    have hKeyYEq : envKey (ky + 1) = encodeHolEnvKey64 true eid src := by
      have h1 : envKey (ky + 1) = encodeHolEnvKey64 (decide (((envKey (ky + 1) >>> 32).toNat >>> 31) ≠ 0))
          ((envKey (ky + 1) >>> 32).toNat &&& 0x3FFFFFFF) (envKey (ky + 1) &&& 0xFFFFFFFF#64).toNat :=
        hCertY.1
      have hF : decide (((envKey (ky + 1) >>> 32).toNat >>> 31) ≠ 0) = true := by
        rw [← heyPred.1, ← hkyEq]; rfl
      have hE : ((envKey (ky + 1) >>> 32).toNat &&& 0x3FFFFFFF) = eid := by
        rw [← heyPred.2, ← hkyEq]; rfl
      have hS' : (envKey (ky + 1) &&& 0xFFFFFFFF#64).toNat = src := by
        rw [← hKeyEqSrc, ← hkyEq]; rfl
      rw [hF, hE, hS'] at h1; exact h1
    have hIdxEq : ky + 1 = eIdx :=
      strictMono_inj (f := fun i => (envKey i).toNat) hAdj (by omega) heIdx
        (by rw [hKeyYEq, show envKey eIdx = encodeHolEnvKey64 true eid src from hKeyHit])
    subst hIdxEq
    rw [← hkyEq]
    dsimp only
    rw [hKeyHit, hValHit, decodeRawEnvEntry_encode true eid src vLo hEid hSrc32]

theorem envTableSorted_lookFv_miss {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hSort : EnvTableSorted mem bundlePtr)
    (hT : tablesOk (extractHolArena mem bundlePtr) tbExt = true)
    {eid src vn vty eIdx : Nat}
    (hEid : eid < 2 ^ 30)
    (hSrc : src < (extractHolArena mem bundlePtr).length)
    (hViewSrc : viewAt (extractHolArena mem bundlePtr) src = .fvar vn vty)
    (heIdx1 : eIdx + 1 < ((mem (bundlePtr + 13#64)).2 >>> 48).toNat)
    (hLo : (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 eIdx)).2).1.toNat <
      (encodeHolEnvKey64 true eid src).toNat)
    (hHi : (encodeHolEnvKey64 true eid src).toNat <
      (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 (eIdx + 1))).2).1.toNat) :
    lookFv (extractHolWitness mem bundlePtr tbExt) eid vn vty = none := by
  obtain ⟨_, _, _, hAdj, hEntries⟩ := hSort
  let envCertArr := (mem (bundlePtr + 3#64)).2
  let envKey := fun i : Nat => (mem (mem (envCertArr + BitVec.ofNat 64 i)).2).1
  have hNoKey := strictMono_gap_miss (f := fun i => (envKey i).toNat) hAdj heIdx1 hLo hHi
  unfold lookFv fvEnvAt extractHolWitness
  dsimp only
  cases hGet : (extractHolFvEnvs mem bundlePtr)[eid]? with
  | none => rfl
  | some lst =>
    rw [Option.getD_some]
    unfold extractHolFvEnvs at hGet
    rw [List.getElem?_map] at hGet
    cases hR : (List.range _)[eid]? with
    | none => rw [hR] at hGet; simp at hGet
    | some eid' =>
      rw [hR] at hGet
      have hEidEq : eid = eid' := by
        obtain ⟨_, hEq⟩ := List.getElem?_eq_some_iff.mp hR
        simpa using hEq
      subst hEidEq
      simp only [Option.map_some, Option.some.injEq] at hGet
      subst hGet
      refine find?_eq_none_of_all_false ?_
      intro y hy
      cases hpy : (viewAt (extractHolArena mem bundlePtr) y.1 == View.fvar vn vty)
      · rfl
      · exfalso
        rw [beq_iff_eq] at hpy
        obtain ⟨ey, heyFilt, rfl⟩ := List.mem_map.mp hy
        obtain ⟨heyMem, heyPred⟩ := List.mem_filter.mp heyFilt
        simp only [Bool.and_eq_true, beq_iff_eq] at heyPred
        have hKeyEqSrc : ey.key32 = src :=
          (view_inj hT (by rw [hViewSrc]; simp) (hViewSrc.trans hpy.symm)).symm
        obtain ⟨ky, hkyRange, hkyEq⟩ := List.mem_map.mp heyMem
        rw [List.mem_range] at hkyRange
        have hCertY := hEntries (ky + 1) (by omega) (by omega) (by omega)
        have hKeyYEq : envKey (ky + 1) = encodeHolEnvKey64 true eid src := by
          have h1 : envKey (ky + 1) = encodeHolEnvKey64 (decide (((envKey (ky + 1) >>> 32).toNat >>> 31) ≠ 0))
              ((envKey (ky + 1) >>> 32).toNat &&& 0x3FFFFFFF) (envKey (ky + 1) &&& 0xFFFFFFFF#64).toNat :=
            hCertY.1
          have hF : decide (((envKey (ky + 1) >>> 32).toNat >>> 31) ≠ 0) = true := by
            rw [← heyPred.1, ← hkyEq]; rfl
          have hE : ((envKey (ky + 1) >>> 32).toNat &&& 0x3FFFFFFF) = eid := by
            rw [← heyPred.2, ← hkyEq]; rfl
          have hS' : (envKey (ky + 1) &&& 0xFFFFFFFF#64).toNat = src := by
            rw [← hKeyEqSrc, ← hkyEq]; rfl
          rw [hF, hE, hS'] at h1; exact h1
        exact hNoKey (ky + 1) (by omega) (congrArg BitVec.toNat hKeyYEq)

end ZkHolEnvOkAndFindTheorems

section ZkHolMemoAndStepHelpers

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol

theorem extractHolMemo_length (mem : Heap) (bundlePtr : BitVec 64) :
    (extractHolMemo mem bundlePtr).length = (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat := by
  simp [extractHolMemo]

theorem extractHolMemo_getElem? {mem : Heap} {bundlePtr : BitVec 64} {p : BitVec 64}
    (hp : p.toNat < (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat) :
    (extractHolMemo mem bundlePtr)[p.toNat]? =
      some (let itemPtr := (mem ((mem (mem (bundlePtr + 14#64)).1).2 + p)).2
            let (_, mw0, mw1, mw2) := readHash4 mem itemPtr
            let (m2_m3, _, _, _) := readHash4 mem (itemPtr + 2#64)
            decodeHolMRow mw0 mw1 mw2 m2_m3) := by
  unfold extractHolMemo
  rw [List.getElem?_map, List.getElem?_range hp]
  simp [bv64_ofNat_toNat]

theorem memoPinned_row_fields {mem : Heap} {bundlePtr p : BitVec 64} {tbExt : Tables}
    (hPin : MemoTablePinned mem bundlePtr)
    (hp : p.toNat < (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat) :
    let recPtr := (mem ((mem (bundlePtr + 2#64)).2 + p)).2
    let (pmw0, pmw1, pDst, _) := readHash4 mem recPtr
    ∃ q : MRow,
      (extractHolWitness mem bundlePtr tbExt).memo[p.toNat]? = some q ∧
      q.kind = (pmw0 &&& 0xFFFFFFFF#64).toNat ∧
      q.cut = (pmw0 >>> 32).toNat ∧
      q.src = (pmw1 &&& 0xFFFFFFFF#64).toNat ∧
      q.env = normalizeMemoEnv q.kind (pmw1 >>> 32) ∧
      q.dst = pDst.toNat ∧
      dstAt (extractHolWitness mem bundlePtr tbExt) p.toNat = pDst.toNat := by
  dsimp only
  have hP := hPin p.toNat hp
  dsimp only at hP
  rw [bv64_ofNat_toNat] at hP
  have hGet := extractHolMemo_getElem? hp
  refine ⟨_, hGet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).1 =
        (readHash4 mem (mem ((mem (mem (bundlePtr + 14#64)).1).2 + p)).2).2.1 :=
      congrArg Prod.fst hP
    rw [h0]; rfl
  · have h0 : (readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).1 =
        (readHash4 mem (mem ((mem (mem (bundlePtr + 14#64)).1).2 + p)).2).2.1 :=
      congrArg Prod.fst hP
    rw [h0]; rfl
  · have h1 : (readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.1 =
        (readHash4 mem (mem ((mem (mem (bundlePtr + 14#64)).1).2 + p)).2).2.2.1 :=
      congrArg (fun x => x.2.1) hP
    rw [h1]; rfl
  · have h1 : (readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.1 =
        (readHash4 mem (mem ((mem (mem (bundlePtr + 14#64)).1).2 + p)).2).2.2.1 :=
      congrArg (fun x => x.2.1) hP
    rw [h1]; rfl
  · have h2 : (readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.2.1 =
        ((readHash4 mem (mem ((mem (mem (bundlePtr + 14#64)).1).2 + p)).2).2.2.2 &&& 0xFFFFFFFF#64) :=
      congrArg (fun x => x.2.2.1) hP
    rw [h2]; rfl
  · unfold dstAt
    change (match (extractHolMemo mem bundlePtr)[p.toNat]? with | some q => q.dst | none => 0) = _
    rw [hGet]
    have h2 : (readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.2.1 =
        ((readHash4 mem (mem ((mem (mem (bundlePtr + 14#64)).1).2 + p)).2).2.2.2 &&& 0xFFFFFFFF#64) :=
      congrArg (fun x => x.2.2.1) hP
    rw [h2]; rfl

theorem ptrOk_of_memoPinned {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hPin : MemoTablePinned mem bundlePtr)
    {j : Nat} {p : BitVec 64} {expK expS expE expC : BitVec 64}
    (hj : j < (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat)
    (hpj : p.toNat < j)
    (hK : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).1 &&& 0xFFFFFFFF#64) = expK)
    (hC : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).1 >>> 32) = expC)
    (hS : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.1 &&& 0xFFFFFFFF#64) = expS)
    (hE : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.1 >>> 32) = expE) :
    ptrOk (extractHolWitness mem bundlePtr tbExt) j p.toNat expK.toNat expS.toNat
      (normalizeMemoEnv expK.toNat expE) expC.toNat = true ∧
    dstAt (extractHolWitness mem bundlePtr tbExt) p.toNat =
      (readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.2.1.toNat := by
  subst hK hC hS hE
  obtain ⟨q, hq, qk, qc, qs, qe, _, qdst⟩ :=
    memoPinned_row_fields (tbExt := tbExt) hPin (Nat.lt_trans hpj hj)
  refine ⟨?_, qdst⟩
  unfold ptrOk
  rw [hq]
  rw [qk] at qe
  simp [hpj, qk, qc, qs, qe, readHash4]

theorem obN_of_memoPinned {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hPin : MemoTablePinned mem bundlePtr)
    {p expK expS expE expC : BitVec 64}
    (hp : p.toNat < (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat)
    (hK : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).1 &&& 0xFFFFFFFF#64) = expK)
    (hC : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).1 >>> 32) = expC)
    (hS : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.1 &&& 0xFFFFFFFF#64) = expS)
    (hE : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.1 >>> 32) = expE) :
    obN (extractHolDag mem bundlePtr tbExt) p.toNat expK.toNat expS.toNat
      (normalizeMemoEnv expK.toNat expE) expC.toNat = true := by
  subst hK hC hS hE
  obtain ⟨q, hq, qk, qc, qs, qe, _, _⟩ := memoPinned_row_fields (tbExt := tbExt) hPin hp
  unfold obN extractHolDag
  dsimp only
  rw [hq]
  rw [qk] at qe
  simp [qk, qc, qs, qe, readHash4]

theorem obD_of_memoPinned {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hPin : MemoTablePinned mem bundlePtr)
    {p expK expS expE expC expD : BitVec 64}
    (hp : p.toNat < (((mem (bundlePtr + 13#64)).2 >>> 16) &&& 0xFFFF#64).toNat)
    (hK : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).1 &&& 0xFFFFFFFF#64) = expK)
    (hC : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).1 >>> 32) = expC)
    (hS : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.1 &&& 0xFFFFFFFF#64) = expS)
    (hE : ((readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.1 >>> 32) = expE)
    (hD : (readHash4 mem (mem ((mem (bundlePtr + 2#64)).2 + p)).2).2.2.1 = expD) :
    obD (extractHolDag mem bundlePtr tbExt) p.toNat expK.toNat expS.toNat
      (normalizeMemoEnv expK.toNat expE) expC.toNat expD.toNat = true := by
  subst hK hC hS hE hD
  obtain ⟨q, hq, qk, qc, qs, qe, qd, _⟩ := memoPinned_row_fields (tbExt := tbExt) hPin hp
  unfold obD extractHolDag
  dsimp only
  rw [hq]
  rw [qk] at qe
  simp [qk, qc, qs, qe, qd, readHash4]

theorem stepAt_of_stepPinned {mem : Heap} {bundlePtr p : BitVec 64} {tbExt : Tables}
    (hStepPin : StepTablePinned mem bundlePtr)
    (hp : p.toNat < (((mem (bundlePtr + 13#64)).2 >>> 32) &&& 0xFFFF#64).toNat) :
    let recPtr := (mem ((mem (bundlePtr + 3#64)).1 + p)).2
    (stepAt (extractHolDag mem bundlePtr tbExt) p.toNat).hyps = (readHash4 mem recPtr).1.toNat ∧
    (stepAt (extractHolDag mem bundlePtr tbExt) p.toNat).concl = (readHash4 mem recPtr).2.1.toNat := by
  dsimp only
  have hS := hStepPin p.toNat hp
  dsimp only at hS
  rw [bv64_ofNat_toNat] at hS
  unfold stepAt extractHolDag
  dsimp only
  rw [List.getElem?_map, List.getElem?_range hp]
  dsimp only [Option.map_some, Option.getD_some, decodeHolStep]
  rw [bv64_ofNat_toNat]
  have h1 : (readHash4 mem (mem ((mem (bundlePtr + 3#64)).1 + p)).2).1 =
      ((readHash4 mem (mem ((mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1 + p)).2).2.2.2 &&& 0xFFFFFFFF#64) :=
    congrArg Prod.fst hS
  have h2 : (readHash4 mem (mem ((mem (bundlePtr + 3#64)).1 + p)).2).2.1 =
      ((readHash4 mem (mem ((mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1 + p)).2).2.2.2 >>> 32) :=
    congrArg (fun x => x.2.1) hS
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- `tablesOk ar tbExt = true` from `extendHolTables_props` + `arenaOk` + `NodeCanonicalFields` + `R_5: hol_sort`. -/
theorem tablesOk_of_holSort {mem : Heap} {bundlePtr : BitVec 64} {tbExt : Tables}
    (hEq0 : tbExt.names[NAME_EQ]? = some eqName)
    (hAr1 : tbExt.names[NAME_ARROW]? = some arrowName)
    (hBo2 : tbExt.names[NAME_BOOL]? = some boolName)
    (hNdN : tbExt.names.Nodup)
    (hNdS : tbExt.strs.Nodup)
    (hArena : arenaOk (extractHolArena mem bundlePtr) tbExt = true)
    (hNodes : ∀ i < (extractHolArena mem bundlePtr).length,
      let recPtr := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 i)).2
      (((mem recPtr).1 >>> 24) &&& 0xFF#64) = 0#64 ∧
      NodeCanonicalFields (decodeHolNode (mem recPtr).1 (mem recPtr).2))
    {idxs : List Nat}
    (hLen : idxs.length = (extractHolArena mem bundlePtr).length)
    (hInB : ∀ o ∈ idxs, o < (extractHolArena mem bundlePtr).length)
    (hSorted : StrictlySorted128 (idxs.map fun o =>
      let r := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 o)).2
      ((mem r).1.toNat, (mem r).2.toNat))) :
    tablesOk (extractHolArena mem bundlePtr) tbExt = true := by
  let ar := extractHolArena mem bundlePtr
  let wordPair := fun o : Nat =>
    let r := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 o)).2
    ((mem r).1.toNat, (mem r).2.toNat)
  have hPairsNodup : (idxs.map wordPair).Nodup := strictlySorted128_nodup hSorted
  have hIdxsNodup : idxs.Nodup := by
    -- `l.map f` Nodup implies `l.Nodup`:
    have mapNodup : ∀ (l : List Nat), (l.map wordPair).Nodup → l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hm
        obtain ⟨hxNot, hTail⟩ := List.nodup_cons.mp hm
        exact List.nodup_cons.mpr ⟨fun hmem => hxNot (List.mem_map_of_mem hmem), ih hTail⟩
    exact mapNodup idxs hPairsNodup
  have hSurj : ∀ i < ar.length, i ∈ idxs :=
    nodup_lt_mem_all hIdxsNodup hLen hInB
  -- Prove `(ar.map Node.view).Nodup` via index injectivity:
  have hViewInj : ∀ i j, (hi : i < ar.length) → (hj : j < ar.length) →
      ar[i].view = ar[j].view → i = j := by
    intro i j hi hj hv
    have hArElem : ∀ u (hu : u < ar.length),
        ar[u] = decodeHolNode (mem (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 u)).2).1
                              (mem (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 u)).2).2 := by
      intro u hu
      have hg : ar[u]? = some ar[u] := List.getElem?_eq_getElem hu
      unfold ar extractHolArena at hg
      rw [List.getElem?_map, List.getElem?_range (by simpa [ar, extractHolArena_length] using hu)] at hg
      exact (Option.some.inj hg).symm
    obtain ⟨hPadi, hCani⟩ := hNodes i hi
    obtain ⟨hPadj, hCanj⟩ := hNodes j hj
    have hCi : NodeCanonicalFields ar[i] := hArElem i hi ▸ hCani
    have hCj : NodeCanonicalFields ar[j] := hArElem j hj ▸ hCanj
    have hRngEq : ar[i].rng = ar[j].rng := arenaOk_rng_eq_of_view_eq hArena hi hj hCi hCj hv
    have hOkI : ar[i].view ≠ .bad := by
      intro hb
      have hr := arenaOk_row hArena hi
      have hvb : viewAt (extractHolArena mem bundlePtr) i = .bad := by
        simp only [viewAt, List.getElem?_eq_getElem (l := extractHolArena mem bundlePtr) hi]
        exact hb
      unfold rowOk at hr
      rw [hvb] at hr
      simp at hr
    have hPackEq : packNodeWords ar[i] = packNodeWords ar[j] :=
      packNodeWords_eq_of_view_eq hOkI hRngEq (nodeCanonical_unused_eq hCi hCj) hv
    have hWP_i : packNodeWords ar[i] = wordPair i := by
      rw [hArElem i hi, packNodeWords_decodeHolNode hPadi]
    have hWP_j : packNodeWords ar[j] = wordPair j := by
      rw [hArElem j hj, packNodeWords_decodeHolNode hPadj]
    have hPairEq : wordPair i = wordPair j := hWP_i.symm.trans (hPackEq.trans hWP_j)
    obtain ⟨ki, hki⟩ := List.getElem?_of_mem (hSurj i hi)
    obtain ⟨kj, hkj⟩ := List.getElem?_of_mem (hSurj j hj)
    have hmi : (idxs.map wordPair)[ki]? = some (wordPair i) := by rw [List.getElem?_map, hki]; rfl
    have hmj : (idxs.map wordPair)[kj]? = some (wordPair i) := by rw [hPairEq, List.getElem?_map, hkj]; rfl
    have hkEq : ki = kj := nodup_getElem?_inj hPairsNodup hmi hmj
    subst hkEq
    exact Option.some.inj (hki.symm.trans hkj)
  have hMapViewNodup : (ar.map Node.view).Nodup := by
    have nodupByGetElem : ∀ (m : Nat) (l : List View),
        l.length = m →
        (∀ a b (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b) →
        l.Nodup := by
      intro m
      induction m with
      | zero =>
        intro l hl _; cases l with | nil => exact List.nodup_nil | cons _ _ => simp at hl
      | succ m ih =>
        intro l hl hinj
        cases l with
        | nil => simp at hl
        | cons v vs =>
          refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih vs (by simp at hl; omega) ?_⟩
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem
            obtain ⟨hkLt, hkEq⟩ := List.getElem?_eq_some_iff.mp hk
            have h0k := hinj 0 (k + 1) (by simp) (by simp; omega) (by simpa using hkEq.symm)
            omega
          · intro a b ha hb hab
            have h1 := hinj (a + 1) (b + 1) (by simp; omega) (by simp; omega) (by simpa using hab)
            omega
    refine nodupByGetElem ar.length (ar.map Node.view) (List.length_map _) ?_
    intro a b ha hb hab
    rw [List.length_map] at ha hb
    simp only [List.getElem_map] at hab
    exact hViewInj a b ha hb hab
  unfold tablesOk
  simp [hEq0, hAr1, hBo2, hNdN, hNdS]
  exact hMapViewNodup

end ZkHolMemoAndStepHelpers



open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol



/-- Trace-scoped root summary invariant established by `zhRootSrc` (`R_0`). -/
def ZkHolRootContract (H : Sponge64) (QRun : Block64 → Prop) (mem : Heap) (hdrPtr modeFlag ret : BitVec 64) : Prop :=
  let (tr0, tr1, tr2, tr3) := readHash4 mem hdrPtr
  let (tr4, tr5, _, bundlePtr) := readHash4 mem (hdrPtr + 2#64)
  let (gh0, gh1, gh2, gh3) := readHash4 mem (hdrPtr + 4#64)
  let (gh4, gh5, targetStepIdx, _) := readHash4 mem (hdrPtr + 6#64)
  let thMerkleRoot := readHash4 mem bundlePtr
  let (td0, td1, td2, td3) := readHash4 mem (bundlePtr + 6#64)
  let (td4, td5, _, _) := readHash4 mem (bundlePtr + 8#64)
  let (nPorts, _) := mem (bundlePtr + 10#64)
  let (nNames, nStrs) := mem (bundlePtr + 12#64)
  let (depthsWord, countsWord) := mem (bundlePtr + 13#64)
  let thDepth := (depthsWord &&& 0xFF#64).toNat
  let nA := (countsWord &&& 0xFFFF#64).toNat
  let nM := ((countsWord >>> 16) &&& 0xFFFF#64).toNat
  let nS := ((countsWord >>> 32) &&& 0xFFFF#64).toNat
  let nEnvAll := (countsWord >>> 48).toNat
  let stepCertArr := (mem (bundlePtr + 3#64)).1
  let tStepRec := (mem (stepCertArr + targetStepIdx)).2
  let (tHyps, tConcl, _, _) := readHash4 mem tStepRec
  let semAt := extractHolSemAt mem bundlePtr
  thDepth < 30 ∧
  0 < nA ∧ 0 < nS ∧ 2 ≤ nEnvAll ∧
  targetStepIdx.toNat < nS ∧
  tHyps.toNat < nA ∧ tConcl.toNat < nA ∧
  (let nsPacked := (nNames &&& 0xFFFFFFFF#64) ||| (nStrs <<< 32)
   let tf := H (domHolRoot ^^^ 2#64, nsPacked, td0, td1, td2, td3, td4, td5)
   let thBlk : Block64 := (domHolRoot, depthsWord &&& 0xFF#64, nsPacked, tf.1,
     thMerkleRoot.1, thMerkleRoot.2.1, thMerkleRoot.2.2.1, thMerkleRoot.2.2.2)
   let calcTh := H thBlk
   let thi := H (domHolRoot ^^^ 1#64,
     thMerkleRoot.1, thMerkleRoot.2.1, thMerkleRoot.2.2.1, thMerkleRoot.2.2.2,
     tf.2.1, tf.2.2.1, tf.2.2.2 ^^^ calcTh.1)
   QRun thBlk ∧
   calcTh = (tr0, tr1, tr2, tr3) ∧
   tr4 = thi.1 ∧
   tr5 = ((thi.2.1 &&& 0xFFFFFFFFFFFFFF00#64) ||| ((depthsWord &&& 0xFF#64) &&& 0xFF#64))) ∧
  (∀ i < nA, NodeEntryCert H QRun mem bundlePtr i) ∧
  (∀ j < nM, MemoEntryCert mem bundlePtr j) ∧
  (∀ k < nS, StepEntryCert H QRun mem bundlePtr k) ∧
  EnvTableSorted mem bundlePtr ∧
  (∃ sortIdxs : List Nat,
    sortIdxs.length = nA ∧
    (∀ o ∈ sortIdxs, o < nA) ∧
    StrictlySorted128 (sortIdxs.map fun o =>
      let r := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 o)).2
      ((mem r).1.toNat, (mem r).2.toNat))) ∧
  (let gBlk := hashPairBlock (semAt tHyps.toNat) (semAt tConcl.toNat)
   let calcGoal := hashPair H (semAt tHyps.toNat) (semAt tConcl.toNat)
   let ghi := H (domZoleanGoal ^^^ 1#64,
     calcGoal.1, calcGoal.2.1, calcGoal.2.2.1, calcGoal.2.2.2, 0#64, 0#64, 0#64)
   QRun gBlk ∧
   calcGoal = (gh0, gh1, gh2, gh3) ∧
   gh4 = ghi.1 ∧
   gh5 = ghi.2.1) ∧
  (nPorts = 0#64 →
    let p := H (domZoleanPre, tr0, tr1, tr2, tr3, tr4, tr5, depthsWord &&& 0xFF#64)
    let bp := H (p.1, p.2.1, p.2.2.1, p.2.2.2, 0#64, 0#64, 0#64, 0#64)
    let bph := H (bp.1, bp.2.1, bp.2.2.1, bp.2.2.2, 0#64, 0#64, depthsWord &&& 0xFF#64, 0#64)
    let bg := H (domZoleanGoal, gh0, gh1, gh2, gh3, gh4, gh5, modeFlag)
    readHash4 mem ret = hashPair H bph bg)

/-- Whole-book trace-scoped relational contract table `BookContracts zkHolSemBook` across `R_0 .. R_11`. -/
def zkHolContracts (H : Sponge64) (QRun : Block64 → Prop) : BookContracts zkHolSemBook
  | 0, mem, hdrPtr, modeFlag, [], ret =>
      ZkHolRootContract H QRun mem hdrPtr modeFlag ret
  | 1, mem, curPtr, stPtr, [], ret =>
      ∃ path : List Hash256,
        path.length = ((mem stPtr).1 &&& 0xFFFF#64).toNat ∧
        ((mem stPtr).1 >>> 16).toNat < 2 ^ path.length ∧
        (∀ b ∈ merkleClimbBlocks H (readHash4 mem curPtr) ((mem stPtr).1 >>> 16).toNat path, QRun b) ∧
        readHash4 mem ret =
          merkleClimb H (readHash4 mem curPtr) ((mem stPtr).1 >>> 16).toNat path
  | 2, mem, leafPtr, reqPtr, [], _ =>
      ∃ path : List Hash256,
        path.length = ((mem reqPtr).1 &&& 0xFFFF#64).toNat ∧
        ((mem reqPtr).1 >>> 16).toNat < 2 ^ path.length ∧
        (∀ b ∈ merkleClimbBlocks H (readHash4 mem leafPtr) ((mem reqPtr).1 >>> 16).toNat path, QRun b) ∧
        merkleClimb H (readHash4 mem leafPtr) ((mem reqPtr).1 >>> 16).toNat path =
          readHash4 mem (mem (reqPtr ^^^ 1#64)).1
  | 3, mem, a0, bundlePtr, [], _ =>
      let kind := (a0 &&& 0xFF#64).toNat
      let depth := ((a0 >>> 8) &&& 0xFF#64).toNat
      let baseIdx := ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat
      let (depthsWord, countsWord) := mem (bundlePtr + 13#64)
      let fullDepth :=
        if kind = 0 then ((depthsWord >>> 8) &&& 0xFF#64).toNat
        else if kind = 1 then ((depthsWord >>> 16) &&& 0xFF#64).toNat
        else if kind = 2 then ((depthsWord >>> 24) &&& 0xFF#64).toNat
        else ((depthsWord >>> 32) &&& 0xFF#64).toNat
      let cnt :=
        if kind = 0 then (countsWord &&& 0xFFFF#64).toNat
        else if kind = 1 then ((countsWord >>> 16) &&& 0xFFFF#64).toNat
        else if kind = 2 then ((countsWord >>> 32) &&& 0xFFFF#64).toNat
        else (countsWord >>> 48).toNat
      kind < 4 ∧ depth < 30 ∧ fullDepth < 30 ∧ depth ≤ fullDepth ∧ cnt ≤ 2 ^ fullDepth ∧
      (∀ i, baseIdx ≤ i → i < min cnt (baseIdx + 2 ^ depth) →
        (kind = 0 → NodeEntryCert H QRun mem bundlePtr i) ∧
        (kind = 1 → MemoEntryCert mem bundlePtr i) ∧
        (kind = 2 → StepEntryCert H QRun mem bundlePtr i) ∧
        (kind = 3 → EnvEntryCert mem bundlePtr i))
  | 4, mem, itemPtr, bundlePtr, [], ret =>
      let (hdr, w0, w1, _) := readHash4 mem itemPtr
      let myIdx := (hdr &&& 0xFFFFFFFF#64).toNat
      ∃ hdrOut semOut : BitVec 64,
        mem ret = (hdrOut, semOut) ∧
        readHash4 mem hdrOut = (w0, w1, 0#64, 0#64) ∧
        (let tabPtr := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 myIdx)).2
         readHash4 mem tabPtr = (w0, w1, 0#64, 0#64) →
         readHash4 mem (tabPtr + 2#64) = readHash4 mem semOut →
         NodeEntryCert H QRun mem bundlePtr myIdx)
  | 5, mem, idxCnt, stPtr, [], _ =>
      let idx := (idxCnt &&& 0xFFFFFFFF#64).toNat
      let nA  := (idxCnt >>> 32).toNat
      let (_, pb) := mem stPtr
      let (prevPtr, bundlePtr) := mem pb
      let wordPairAt := fun o : Nat =>
        let r := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 o)).2
        ((mem r).1.toNat, (mem r).2.toNat)
      idx ≤ nA →
        ∃ idxs : List Nat,
          idxs.length = nA - idx ∧
          (∀ o ∈ idxs, o < nA) ∧
          StrictlySorted128 (idxs.map wordPairAt) ∧
          (0 < idx → ∀ o, idxs.head? = some o →
            lexLt128 ((mem prevPtr).1.toNat, (mem prevPtr).2.toNat) (wordPairAt o))
  | 6, mem, itemPtr, bundlePtr, [], ret =>
      let (hdr, mw0, mw1, mw2) := readHash4 mem itemPtr
      let myIdx := (hdr &&& 0xFFFFFFFF#64).toNat
      readHash4 mem ret = (mw0, mw1, mw2 &&& 0xFFFFFFFF#64, 0#64) ∧
      (let tabPtr := (mem ((mem (bundlePtr + 2#64)).2 + BitVec.ofNat 64 myIdx)).2
       readHash4 mem tabPtr = (mw0, mw1, mw2 &&& 0xFFFFFFFF#64, 0#64) →
       itemPtr = (mem ((mem (mem (bundlePtr + 14#64)).1).2 + BitVec.ofNat 64 myIdx)).2 →
       MemoEntryCert mem bundlePtr myIdx)
  | 7, mem, itemPtr, bundlePtr, [], ret =>
      let (hdr, _, _, hyps_concl) := readHash4 mem itemPtr
      let myIdx := (hdr &&& 0xFFFFFFFF#64).toNat
      readHash4 mem ret = (hyps_concl &&& 0xFFFFFFFF#64, hyps_concl >>> 32, 0#64, 0#64) ∧
      (let tabPtr := (mem ((mem (bundlePtr + 3#64)).1 + BitVec.ofNat 64 myIdx)).2
       readHash4 mem tabPtr = (hyps_concl &&& 0xFFFFFFFF#64, hyps_concl >>> 32, 0#64, 0#64) →
       itemPtr = (mem ((mem ((mem (bundlePtr + 14#64)).1 + 1#64)).1 + BitVec.ofNat 64 myIdx)).2 →
       StepEntryCert H QRun mem bundlePtr myIdx)
  | 8, mem, cIdx, bundlePtr, [], ret =>
      ∃ l r al : Nat,
        l < 2 ^ 32 ∧ r < 2 ^ 32 ∧ al < 2 ^ 32 ∧
        eqParts (extractHolArena mem bundlePtr) cIdx.toNat = some (l, r, al) ∧
        readHash4 mem ret = (BitVec.ofNat 64 l, BitVec.ofNat 64 r, BitVec.ofNat 64 al, 0#64)
  | 9, mem, itemPtr, bundlePtr, [], ret =>
      let (hdr, key64, val, _) := readHash4 mem itemPtr
      let myIdx := (hdr &&& 0xFFFFFFFF#64).toNat
      readHash4 mem ret = (key64, val, 0#64, 0#64) ∧
      (let tabPtr := (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 myIdx)).2
       readHash4 mem tabPtr = (key64, val, 0#64, 0#64) →
       EnvEntryCert mem bundlePtr myIdx)
  | 10, mem, idxCnt, stPtr, [], _ =>
      let idx := (idxCnt &&& 0xFFFFFFFF#64).toNat
      let nAll := (idxCnt >>> 32).toNat
      let (prevKey, bundlePtr) := mem stPtr
      let envKey := fun i : Nat => (mem (mem ((mem (bundlePtr + 3#64)).2 + BitVec.ofNat 64 i)).2).1
      (idx = 0 ∧ 0 < nAll → envKey 0 = 0#64) ∧
      (idx < nAll → envKey (nAll - 1) = 0xFFFFFFFFFFFFFFFF#64) ∧
      (0 < idx ∧ idx < nAll → prevKey.toNat < (envKey idx).toNat) ∧
      (∀ j, idx ≤ j → j + 1 < nAll → (envKey j).toNat < (envKey (j + 1)).toNat)
  | _, _, _, _, _, _ => True

/-- Helper decoding `viewAt ar idx` from tag value `0 .. 10` at `recPtr`. -/
theorem viewAt_of_tag {mem : Heap} {bundlePtr idx : BitVec 64}
    (hLt : idx.toNat < ((mem (bundlePtr + 13#64)).2 &&& 0xFFFF#64).toNat) :
    let ar := extractHolArena mem bundlePtr
    let r := (mem ((mem (bundlePtr + 2#64)).1 + idx)).2
    let w0 := (mem r).1
    let w1 := (mem r).2
    (((w0 &&& 0xFF#64) = 0#64 → viewAt ar idx.toNat = .tyvar (w0 >>> 32).toNat) ∧
     ((w0 &&& 0xFF#64) = 1#64 → viewAt ar idx.toNat = .tyop0 (w0 >>> 32).toNat) ∧
     ((w0 &&& 0xFF#64) = 2#64 → viewAt ar idx.toNat = .tyop1 (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat) ∧
     ((w0 &&& 0xFF#64) = 3#64 → viewAt ar idx.toNat = .tyop2 (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat (w1 >>> 32).toNat) ∧
     ((w0 &&& 0xFF#64) = 4#64 → viewAt ar idx.toNat = .const (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat) ∧
     ((w0 &&& 0xFF#64) = 5#64 → viewAt ar idx.toNat = .fvar (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat) ∧
     ((w0 &&& 0xFF#64) = 6#64 → viewAt ar idx.toNat = .bvar (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat) ∧
     ((w0 &&& 0xFF#64) = 7#64 → viewAt ar idx.toNat = .app (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat (w1 >>> 32).toNat) ∧
     ((w0 &&& 0xFF#64) = 8#64 → viewAt ar idx.toNat = .abs (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat (w1 >>> 32).toNat) ∧
     ((w0 &&& 0xFF#64) = 9#64 → viewAt ar idx.toNat = .hnil) ∧
     ((w0 &&& 0xFF#64) = 10#64 → viewAt ar idx.toNat = .hcons (w0 >>> 32).toNat (w1 &&& 0xFFFFFFFF#64).toNat)) := by
  have hv := (viewAt_extractHolArena hLt).1
  have d := decodeHolNode_fields (mem (mem ((mem (bundlePtr + 2#64)).1 + idx)).2).1
    (mem (mem ((mem (bundlePtr + 2#64)).1 + idx)).2).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro ht; rw [hv]; unfold Node.view; rw [d.1, ht]; simp [d.2.2.1, d.2.2.2.1, d.2.2.2.2])


end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.envsOk_of_envTableSorted
  PanZk.ZkLean.SemVmBookSound.envTableSorted_lookTy_hit
  PanZk.ZkLean.SemVmBookSound.envTableSorted_lookTy_miss
  PanZk.ZkLean.SemVmBookSound.envTableSorted_lookFv_hit
  PanZk.ZkLean.SemVmBookSound.envTableSorted_lookFv_miss
  PanZk.ZkLean.SemVmBookSound.tablesOk_of_holSort
