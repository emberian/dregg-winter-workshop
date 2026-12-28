-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfTwoLayouts.Sound
import SolanaLift.SolanaSquaredCustodySbpf
import SolanaLift.SbpfZkExec.RuntimeCfg
import SolanaLift.SbpfZkExec.Decode
import SolanaLift.SbpfZkExec.EveryLayer
import SolanaLift.Ran.Run
import SolanaLift.Refine.Serialize
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Runtime soundness of the Joined sBPF Evidence Book (`sbpfEvidenceBook`)

Bridges the PanZk whole-book theorem `PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts.sbpfEvidenceBook_sound`
all the way to `SolanaLift.SolanaSquared.Received`, `Discharge.ok` / `Discharge.Hashed` under
`withMarkedRuns`, and the `EvidenceBatch` / `Closing.Joined` contract consumed by `ClosingBook`
region 20 (`SolanaSquaredSbpfClosing` / `SolanaSquaredCustodySbpf` ->
`SolanaSquaredTop.settled_batch_is_the_runtimes`).

**Scope**: the book is `PanZk.Zkvm.SbpfTwoLayouts.Book`, which the general evidence book has replaced; for that one the
theorem is still owed. It covers the two instruction layouts (sBPF v3 counter, sBPF v0 SPL Token
`TransferChecked`), **no CPI**, and **no failed calls** (`exit_code == 0`). In `BookSays`,
the fuel hypothesis `fi.toNat + 256 < 2 ^ 31` is discharged at `hslots` by the emitted
verifier descriptor's fixed fuel word (`2 ^ 29` on the host).

* `programRootSpec_eq_sparseProgDigest`, `executionRootSpec_eq_sparseRoot`: the outer book's
  `programRoot` and `executionRoot` match `SbpfSparseSound.sparseProgDigest` and
  `SbpfSparseSound.sparseRoot` bit-for-bit (including `gaps = spl` for sBPF v0 `spl_token.so`
  vs sBPF v3 `crossing-counter-sbf` and manifest-bound `stackLen` matching `MainnetBench.scenarioVm`).
* `joinedRun_to_bookRun`: lifts every `JoinedRun` backed by `SparseLifted` + a certified deployed
  ELF (`DeployedSparse`) into an actual `SolanaLift.SolanaSquared.BookRun (compToH H)`.
* `joinedRun_received`: proves `Svm.serializeParameters = .ok sr` with `sr.buffer = expandBytes`,
  establishes `StatesRun` (with `tape = []`, `HasWord` across active input, 10 KiB zero gaps,
  zero-initialized stack, and zero-initialized heap), and proves that for every `s'` with
  `Ends st (entryBytes ...) s'`, `Svm.deserializeParameters` succeeds and yields the exact
  ledger writes in `stOf tx slot feeW items` (`Received`).
* `readingOf` + `readingOf_readsRun`: concrete, constructive marks-aware `Reading` matching Rust
  `step_account_of(a, &aside.marks)` (with `solana-squared.account/v1` in the general case).
* `Deployed` + `ManifestClash` + `entry_matches_deployed`: binds one fixed deployment at `inst0`
  to its two certified ELF images up to a located Keccak-p12 collision between the 11 concrete
  states of `d` and states queried on `sponge`.
* `sbpfEvidenceBook_discharges`, `sbpfEvidenceBook_discharges_deployed`, `sbpfEvidenceBook_joined`,
  `sbpfEvidenceBook_tree_runs`, `applyAll_markedRan`, `sbpfEvidenceBook_tree_settles`: discharges
  `Closing.Joined` and proves tree-level runtime settlement at `inst0`.
-/

namespace SolanaLift.SolanaSquared.SbpfEvidence

open Svm Trjitt SolanaLift.Refine SolanaLift.SbpfZkExec SolanaLift.Cpi
open SolanaLift.SolanaSquared
open SolanaLift.PartialConservation (tokenBalance)
open PanZk.Zkvm PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem (Dig)
open PanZk.Zkvm.SbpfChipletSound (Stmt Touched HasWord wordLen regsDigest)
open PanZk.Zkvm.SbpfSparseSound (sparseProgDigest sparseRoot rowChain touchedDigest tapeChain tapeDigest numTouched
  codeTag roTag treeTop sparseSeed openRoot sparseRootOf)
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Exec Action SvmStatement Evidence statementOf)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg D50 Word EvItem Discharge ChainIn chain chainFrom
  evBlocks stOf feeW emptyData wallet tokens wide nar nar_wide goodSol orderedAs recAt dgAt IsComp
  headDg headD50 absorbed twoBlocks solanaBlocks instanceBlocks spill Seen)
open PanZk.Zkvm.SolanaSquared.Closing (EvidenceBatch ExecutionBatch ledgerVk)
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt instAt settledAt outsAt)
open PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts

set_option autoImplicit false

/-! ## 1. Digest bridge: `programRootSpec` & `executionRootSpec` = `sparseProgDigest` & `sparseRoot` -/

theorem leavesSpec_codeTag (st : Stmt) (hc : st.code.length < 2 ^ 31) :
    leavesSpec st.numSlots 3 <<< 1 = codeTag st := by
  have hn : st.numSlots.toNat = st.code.length := by
    simp only [Stmt.numSlots, BitVec.toNat_ofNat]; omega
  rw [leavesSpec_code (by omega), hn]
  unfold codeTag SbpfSparseSound.codeDepth
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hle : SbpfSparseSound.depthOf ((st.code.length + 7) / 8) ≤ 32 :=
    SbpfSparseSound.depthOf_le (by omega)
  have hp : 2 ^ SbpfSparseSound.depthOf ((st.code.length + 7) / 8) ≤ 2 ^ 32 :=
    Nat.pow_le_pow_right (by decide) hle
  rw [Nat.mod_eq_of_lt (show 2 ^ SbpfSparseSound.depthOf ((st.code.length + 7) / 8) < 2 ^ 64 by omega),
    show 2 ^ SbpfSparseSound.depthOf ((st.code.length + 7) / 8) <<< 1 =
      2 * 2 ^ SbpfSparseSound.depthOf ((st.code.length + 7) / 8) by
      rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]]

theorem leavesSpec_roTag (st : Stmt) (hr : st.ro.length < 2 ^ 31) :
    leavesSpec st.roLen 6 + (leavesSpec st.roLen 6 <<< 1) = roTag st := by
  have hn : st.roLen.toNat = st.ro.length := by
    simp only [Stmt.roLen, BitVec.toNat_ofNat]; omega
  rw [leavesSpec_ro (by omega), hn]
  unfold roTag SbpfSparseSound.roDepth
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hle : SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) ≤ 32 :=
    SbpfSparseSound.depthOf_le (by omega)
  have hp : 2 ^ SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) ≤ 2 ^ 32 :=
    Nat.pow_le_pow_right (by decide) hle
  rw [Nat.mod_eq_of_lt (show 2 ^ SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) < 2 ^ 64 by omega),
    show 2 ^ SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) <<< 1 =
      2 * 2 ^ SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) by
      rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm],
    Nat.mod_eq_of_lt (by omega : 2 * 2 ^ SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) < 2 ^ 64),
    show 2 ^ SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) +
      2 * 2 ^ SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) =
      3 * 2 ^ SbpfSparseSound.depthOf ((st.ro.length + 63) / 64) by omega]

theorem programRootSpec_eq_sparseProgDigest (H : Comp) (st : Stmt)
    (hc : st.code.length < 2 ^ 31) (hr : st.ro.length < 2 ^ 31) :
    dgToDig (programRootSpec H (leavesSpec st.numSlots 3 <<< 1) st.ver.toWord st.numSlots st.entry st.roLen
      st.textVaddr st.roVaddr (leavesSpec st.roLen 6 + (leavesSpec st.roLen 6 <<< 1)) st.gapsW
      (digToDg (treeTop st (compToH H)).1) (digToDg (treeTop st (compToH H)).2)) =
    sparseProgDigest st (compToH H) := by
  rw [leavesSpec_codeTag st hc, leavesSpec_roTag st hr]
  rfl

theorem tapeCells_nil_eq : SbpfWordSem.tapeCells [] = [(0#64, 0#64)] := rfl

theorem executionRootSpec_eq_sparseRoot (H : Comp) (st : Stmt)
    (hregs : st.regs 1 = 0x400000000#64 ∧ (∀ i, 2 ≤ i → i ≤ 9 → st.regs i = 0#64) ∧ st.regs 10 = 0x200001000#64)
    (hheap : st.heapLen = 32768#64) (hheight : st.height = 1#64)
    (htape : st.tape = []) (hexit : st.exitCode = 0#64) :
    dgToDig (executionRootSpec H
      (digToDg (sparseProgDigest st (compToH H)))
      (digToDg (touchedDigest st (compToH H)))
      st.stackLen st.inputLen st.cuUsed (numTouched st)) =
    sparseRoot st (compToH H) SbpfChipletSound.zeroD := by
  obtain ⟨hr1, hrmid, hr10⟩ := hregs
  have h2 := hrmid 2 (by decide) (by decide)
  have h3 := hrmid 3 (by decide) (by decide)
  have h4 := hrmid 4 (by decide) (by decide)
  have h5 := hrmid 5 (by decide) (by decide)
  have h6 := hrmid 6 (by decide) (by decide)
  have h7 := hrmid 7 (by decide) (by decide)
  have h8 := hrmid 8 (by decide) (by decide)
  have h9 := hrmid 9 (by decide) (by decide)
  have hregsEq : st.regsD (compToH H) =
      dgToDig (H (H (H ⟨SbpfZkExec.domSbpfRegs, 0x400000000#64, 0#64, 0#64⟩ Dg.zero)
        ⟨0#64, 0#64, 0x200001000#64, 0#64⟩) ⟨st.stackLen, 32768#64, st.inputLen, 1#64⟩) := by
    simp only [Stmt.regsD, regsDigest, hr1, h2, h3, h4, h5, h6, h7, h8, h9, hr10, hheap, hheight, compToH,
      digToDg_dgToDig, Dg.zero]
    rfl
  have htapeEq : tapeDigest st (compToH H) =
      dgToDig (H (H ⟨SbpfChiplets.domSbpfCalls, 0#64, 0#64, 0#64⟩ Dg.zero)
        ⟨1#64, SbpfChiplets.domSbpfCalls, 0#64, 0#64⟩) := by
    simp only [tapeDigest, tapeChain, htape, tapeCells_nil_eq, SbpfSparseSound.cellChain,
      SbpfChipletSound.callsBlock, List.length_singleton, compToH, Dg.zero]
    rfl
  unfold sparseRoot openRoot sparseRootOf executionRootSpec
  rw [hregsEq, htapeEq, hexit]
  simp only [compToH, digToDg_dgToDig, Dg.zero, SbpfChipletSound.zeroD]
  rfl

/-! ## 2. Byte / Word / Pubkey serialization primitives -/

private theorem uint8_eq_of_toBitVec_eq {a b : UInt8} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a; cases b; cases h; rfl

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  uint8_eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

/-- Byte `k` (0..7) of a little-endian 64-bit word. -/
def byteOfWord (w : Word) (k : Nat) : UInt8 :=
  UInt8.ofBitVec ((w >>> (8 * k)).setWidth 8)

/-- First `len` little-endian bytes of a list of 64-bit words (zero-extended beyond `ws`). -/
def wordsToBytes (ws : List Word) (len : Nat) : ByteArray :=
  ⟨((List.range len).map fun i => byteOfWord (ws.getD (i / 8) 0#64) (i % 8)).toArray⟩

theorem wordsToBytes_size (ws : List Word) (len : Nat) : (wordsToBytes ws len).size = len := by
  rw [wordsToBytes, ← ByteArray.size_data]; simp

theorem wordsToBytes_get! (ws : List Word) (len i : Nat) (hi : i < len) :
    (wordsToBytes ws len).get! i = byteOfWord (ws.getD (i / 8) 0#64) (i % 8) := by
  show (wordsToBytes ws len).data[i]! = _
  rw [getElem!_pos _ _ (by simp [wordsToBytes, hi])]
  simp [wordsToBytes]

theorem byteArray_ext_get! {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i < a.size, a.get! i = b.get! i) : a = b :=
  SolanaLift.Cpi.ba_ext hsz h

theorem get!_append_ba (a b : ByteArray) (i : Nat) :
    (a ++ b).get! i = if i < a.size then a.get! i else b.get! (i - a.size) := by
  by_cases h1 : i < a.size
  · rw [ite_eq_left h1, SolanaLift.Cpi.get_append a b i (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : i < a.size + b.size
    · rw [SolanaLift.Cpi.get_append a b i h2, ite_eq_right h1]
    · show (a ++ b).data[i]! = b.data[i - a.size]!
      rw [getElem!_neg _ _ (by rw [ByteArray.size_data, ByteArray.size_append]; omega),
          getElem!_neg _ _ (by rw [ByteArray.size_data]; omega)]

theorem get!_extract_ba (b : ByteArray) (s e i : Nat) (he : e ≤ b.size) (hi : i < e - s) :
    (b.extract s e).get! i = b.get! (s + i) :=
  SolanaLift.Cpi.get_extract b s e i (by omega)

theorem zeros_get! (n i : Nat) : (Svm.Bytes.zeros n).get! i = 0 := by
  show (Array.replicate n (0 : UInt8))[i]! = 0
  by_cases hi : i < n
  · rw [getElem!_pos _ _ (by simpa using hi)]; simp
  · rw [getElem!_neg _ _ (by simpa using hi)]; rfl

private theorem pushZeroBytes_get! (k : Nat) (buf : ByteArray) (i : Nat)
    (hbuf : ∀ j, buf.get! j = 0) :
    (Trjitt.ElfReloc.pushZeroBytes k buf).get! i = 0 := by
  induction k generalizing buf with
  | zero => exact hbuf i
  | succ k ih =>
    apply ih
    intro j
    show (buf.data.push 0)[j]! = 0
    by_cases hlt : j < buf.data.size
    · rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_lt hlt,
          ← getElem!_pos buf.data j hlt]
      exact hbuf j
    · by_cases heq : j = buf.data.size
      · subst heq
        rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]
      · rw [getElem!_neg _ _ (by rw [Array.size_push]; omega)]; rfl

theorem zeroByteArray_get! (n i : Nat) : (Trjitt.Sbpf.zeroByteArray n).get! i = 0 :=
  pushZeroBytes_get! n (ByteArray.emptyWithCapacity n) i fun j => by
    show (ByteArray.emptyWithCapacity n).data[j]! = 0
    rw [getElem!_neg _ _ (by have h0 : (ByteArray.emptyWithCapacity n).data.size = 0 := rfl; omega)]; rfl

/-- A 32-byte Solana `Pubkey` from a 4-word `Dg`. -/
def pubkeyOfDg (d : Dg) : Pubkey :=
  ⟨wordsToBytes d.words 32, wordsToBytes_size d.words 32⟩

theorem pubkeyOfDg_zero : pubkeyOfDg Dg.zero = Pubkey.zero := by
  have hbytes : (pubkeyOfDg Dg.zero).bytes = Pubkey.zero.bytes := by
    apply byteArray_ext_get! (by rw [Pubkey.size_eq, Pubkey.size_eq])
    intro i hi
    have hi32 : i < 32 := by rw [Pubkey.size_eq] at hi; exact hi
    have h : ∀ j < 32, (pubkeyOfDg Dg.zero).bytes.get! j = Pubkey.zero.bytes.get! j := by decide
    exact h i hi32
  cases h1 : pubkeyOfDg Dg.zero with
  | mk b1 s1 =>
    cases h2 : Pubkey.zero with
    | mk b2 s2 =>
      rw [h1, h2] at hbytes
      subst hbytes; rfl

theorem pubkeyOfDg_ofBytes? (d : Dg) : Pubkey.ofBytes? (pubkeyOfDg d).bytes = some (pubkeyOfDg d) := by
  simp [Pubkey.ofBytes?, Pubkey.size_eq]

theorem byteOfWord_eq_div (w : Word) (k : Nat) :
    (byteOfWord w k).toNat = (w.toNat / 2 ^ (8 * k)) % 256 := by
  simp [byteOfWord, UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem byteOfWord_zero (k : Nat) : byteOfWord 0#64 k = 0 := by
  apply uint8_eq_of_toNat_eq
  rw [byteOfWord_eq_div]; simp

private theorem ba_set!_size (b : ByteArray) (off : Nat) (v : UInt8) :
    (b.set! off v).size = b.size := by
  rw [← ByteArray.size_data, ← ByteArray.size_data]
  show (b.data.set! off v).size = b.data.size
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem storeLE_get! : ∀ (n off v : Nat) (b : ByteArray) (j : Nat), j < b.size →
    (Svm.storeLE b off v n).get! j =
      if off ≤ j ∧ j < off + n then UInt8.ofNat ((v / 256 ^ (j - off)) % 256) else b.get! j
  | 0, _, _, _, _, _ => by
    simp only [Svm.storeLE, Nat.add_zero]
    split
    · omega
    · rfl
  | n + 1, off, v, b, j, hj => by
    rw [Svm.storeLE, storeLE_get! n (off + 1) (v / 256) (b.set! off _) j (by rw [ba_set!_size]; exact hj)]
    by_cases h1 : off + 1 ≤ j ∧ j < off + 1 + n
    · have h2 : off ≤ j ∧ j < off + (n + 1) := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
      have hdiv : v / 256 / 256 ^ (j - (off + 1)) = v / 256 ^ (j - off) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (j - (off + 1)).succ = j - off by omega]
      rw [hdiv]
    · rw [ite_eq_right h1]
      by_cases he : j = off
      · subst he
        have h2 : j ≤ j ∧ j < j + (n + 1) := by omega
        rw [ite_eq_left h2]
        have hj' : j < b.data.size := by rwa [ByteArray.size_data]
        show (b.data.set! j (UInt8.ofNat (v % 256)))[j]! = _
        rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by simpa using hj'),
            Array.getElem_setIfInBounds_self, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      · have h2 : ¬ (off ≤ j ∧ j < off + (n + 1)) := by omega
        rw [ite_eq_right h2]
        have hj' : j < b.data.size := by rwa [ByteArray.size_data]
        show (b.data.set! off (UInt8.ofNat (v % 256)))[j]! = b.data[j]!
        rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by simpa using hj'), getElem!_pos b.data j hj']
        exact Array.getElem_setIfInBounds_ne (by simpa using hj') (Ne.symm he)

theorem u64le_get! (v : Nat) (k : Nat) (hk : k < 8) :
    (Svm.Bytes.u64le v).get! k = byteOfWord (BitVec.ofNat 64 v) k := by
  unfold Svm.Bytes.u64le Svm.Bytes.le
  rw [storeLE_get! 8 0 v (Svm.Bytes.zeros 8) k (by simpa [Svm.Bytes.zeros, Svm.Bytes.size_mk] using hk)]
  simp only [Nat.zero_le, hk, and_self, ↓reduceIte, Nat.sub_zero]
  apply uint8_eq_of_toNat_eq
  rw [byteOfWord_eq_div, UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  have hpow : 256 ^ k = 2 ^ (8 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [hpow, Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have hdvd : 2 ^ (8 * k) * 256 ∣ 2 ^ 64 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hmod : (v % 2 ^ 64) / 2 ^ (8 * k) % 256 = (v / 2 ^ (8 * k)) % 256 := by
    have hpos : 0 < 2 ^ (8 * k) := Nat.pow_pos (by decide)
    have h1 := Nat.div_add_mod v (2 ^ 64)
    have hmul : 2 ^ 64 * (v / 2 ^ 64) = 2 ^ (8 * k) * (256 * (q * (v / 2 ^ 64))) := by
      rw [hq, Nat.mul_assoc, Nat.mul_assoc]
    have h2 : v = 2 ^ (8 * k) * (256 * (q * (v / 2 ^ 64))) + v % 2 ^ 64 := by omega
    have h3 : v / 2 ^ (8 * k) = (2 ^ (8 * k) * (256 * (q * (v / 2 ^ 64))) + v % 2 ^ 64) / 2 ^ (8 * k) :=
      congrArg (· / 2 ^ (8 * k)) h2
    rw [Nat.mul_add_div hpos] at h3
    rw [h3, Nat.mul_add_mod]
  exact hmod.symm

theorem loadLE_eight_word (b : ByteArray) (off : Nat) (w : Word)
    (hb : ∀ k < 8, b.get! (off + k) = byteOfWord w k) :
    Svm.loadLE b off 8 = w.toNat := by
  have hstep : ∀ k < 8, (b.get! (off + k)).toNat = (w.toNat / 2 ^ (8 * k)) % 256 := fun k hk => by
    rw [hb k hk, byteOfWord_eq_div]
  simp only [Svm.loadLE]
  have h0 := hstep 0 (by decide); simp only [Nat.add_zero] at h0
  have h1 := hstep 1 (by decide); have h2 := hstep 2 (by decide); have h3 := hstep 3 (by decide)
  have h4 := hstep 4 (by decide); have h5 := hstep 5 (by decide); have h6 := hstep 6 (by decide); have h7 := hstep 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hw := w.isLt
  omega

private theorem bv_or_add {w : Nat} (a b : BitVec w) (s : Nat) (ha : a.toNat < 2 ^ s)
    (hb : 2 ^ s ∣ b.toNat) (hsum : a.toNat + b.toNat < 2 ^ w) :
    (a ||| b).toNat = a.toNat + b.toNat := by
  obtain ⟨q, hq⟩ := hb
  have hland : (a &&& b) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hw
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < s
    · have hy : b.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hw, BitVec.getElem_eq_testBit_toNat, hq]
        have hdv : 2 ^ i ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
        have hd : (2 ^ s * q) / 2 ^ i = 2 ^ (s - i) * q := by
          rw [Nat.mul_comm (2 ^ s), Nat.mul_div_assoc _ hdv, Nat.pow_div (by omega) (by decide), Nat.mul_comm]
        have h2 : 2 ^ (s - i) = 2 * 2 ^ (s - i - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, h2, Nat.mul_assoc]
      simp [hy]
    · have hx : a.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hw, BitVec.getElem_eq_testBit_toNat]
        have : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : a.toNat < 2 ^ i)]
      simp [hx]
  rw [← BitVec.add_eq_or_of_and_eq_zero a b hland, BitVec.toNat_add, Nat.mod_eq_of_lt hsum]

private theorem readU32LE_toNat (b : ByteArray) (i : Nat) :
    (Trjitt.Sbpf.readU32LE b i).toNat =
      (b.get! i).toNat + 256 * ((b.get! (i + 1)).toNat + 256 * ((b.get! (i + 2)).toNat + 256 * (b.get! (i + 3)).toNat)) := by
  unfold Trjitt.Sbpf.readU32LE
  have hsh : ∀ (x : UInt8) (s : UInt32), s.toNat ≤ 24 → (x.toUInt32 <<< s).toBitVec.toNat = x.toNat * 2 ^ s.toNat := by
    intro x s hs
    have hx := x.toNat_lt
    show (x.toUInt32 <<< s).toNat = _
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (by omega : s.toNat < 32), Nat.shiftLeft_eq]
    have hmul : x.toNat * 2 ^ s.toNat ≤ 255 * 2 ^ 24 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hs)
    exact Nat.mod_eq_of_lt (by omega)
  have h0 : (b.get! i).toUInt32.toBitVec.toNat = (b.get! i).toNat := UInt8.toNat_toUInt32 (b.get! i)
  have h1 : ((b.get! (i + 1)).toUInt32 <<< 8).toBitVec.toNat = (b.get! (i + 1)).toNat * 2 ^ 8 := hsh _ 8 (by decide)
  have h2 : ((b.get! (i + 2)).toUInt32 <<< 16).toBitVec.toNat = (b.get! (i + 2)).toNat * 2 ^ 16 := hsh _ 16 (by decide)
  have h3 : ((b.get! (i + 3)).toUInt32 <<< 24).toBitVec.toNat = (b.get! (i + 3)).toNat * 2 ^ 24 := hsh _ 24 (by decide)
  have c0 := (b.get! i).toNat_lt; have c1 := (b.get! (i + 1)).toNat_lt
  have c2 := (b.get! (i + 2)).toNat_lt; have c3 := (b.get! (i + 3)).toNat_lt
  let acc1 := (b.get! i).toUInt32.toBitVec ||| ((b.get! (i + 1)).toUInt32 <<< 8).toBitVec
  let acc2 := acc1 ||| ((b.get! (i + 2)).toUInt32 <<< 16).toBitVec
  let acc3 := acc2 ||| ((b.get! (i + 3)).toUInt32 <<< 24).toBitVec
  have s1 : acc1.toNat = (b.get! i).toUInt32.toBitVec.toNat + ((b.get! (i + 1)).toUInt32 <<< 8).toBitVec.toNat :=
    bv_or_add _ _ 8 (by omega) ⟨(b.get! (i + 1)).toNat, by rw [h1, Nat.mul_comm]⟩ (by omega)
  have s2 : acc2.toNat = acc1.toNat + ((b.get! (i + 2)).toUInt32 <<< 16).toBitVec.toNat :=
    bv_or_add acc1 _ 16 (by omega) ⟨(b.get! (i + 2)).toNat, by rw [h2, Nat.mul_comm]⟩ (by omega)
  have s3 : acc3.toNat = acc2.toNat + ((b.get! (i + 3)).toUInt32 <<< 24).toBitVec.toNat :=
    bv_or_add acc2 _ 24 (by omega) ⟨(b.get! (i + 3)).toNat, by rw [h3, Nat.mul_comm]⟩ (by omega)
  change acc3.toNat = _
  omega

theorem readU64LE_eq_loadLE (b : ByteArray) (off : Nat) :
    (Trjitt.Sbpf.readU64LE b off).toNat = Svm.loadLE b off 8 := by
  unfold Trjitt.Sbpf.readU64LE
  have hlo : (Trjitt.Sbpf.readU32LE b off).toUInt64.toBitVec.toNat = (Trjitt.Sbpf.readU32LE b off).toNat :=
    UInt32.toNat_toUInt64 _
  have hhi : ((Trjitt.Sbpf.readU32LE b (off + 4)).toUInt64 <<< 32).toBitVec.toNat =
      (Trjitt.Sbpf.readU32LE b (off + 4)).toNat * 2 ^ 32 := by
    show ((Trjitt.Sbpf.readU32LE b (off + 4)).toUInt64 <<< 32).toNat = _
    have hlt := (Trjitt.Sbpf.readU32LE b (off + 4)).toNat_lt
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
      show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hltLo := (Trjitt.Sbpf.readU32LE b off).toNat_lt
  have hltHi := (Trjitt.Sbpf.readU32LE b (off + 4)).toNat_lt
  have hcomb : ((Trjitt.Sbpf.readU32LE b off).toUInt64.toBitVec |||
      ((Trjitt.Sbpf.readU32LE b (off + 4)).toUInt64 <<< 32).toBitVec).toNat =
      (Trjitt.Sbpf.readU32LE b off).toNat + (Trjitt.Sbpf.readU32LE b (off + 4)).toNat * 2 ^ 32 := by
    have s := bv_or_add (Trjitt.Sbpf.readU32LE b off).toUInt64.toBitVec
      ((Trjitt.Sbpf.readU32LE b (off + 4)).toUInt64 <<< 32).toBitVec 32
      (by omega) ⟨(Trjitt.Sbpf.readU32LE b (off + 4)).toNat, by rw [hhi, Nat.mul_comm]⟩ (by omega)
    omega
  change ((Trjitt.Sbpf.readU32LE b off).toUInt64.toBitVec |||
      ((Trjitt.Sbpf.readU32LE b (off + 4)).toUInt64 <<< 32).toBitVec).toNat = _
  rw [hcomb, readU32LE_toNat b off, readU32LE_toNat b (off + 4)]
  simp only [Svm.loadLE, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem readU64LE_eight_word (b : ByteArray) (off : Nat) (w : Word)
    (hb : ∀ k < 8, b.get! (off + k) = byteOfWord w k) :
    (Trjitt.Sbpf.readU64LE b off).toBitVec = w := by
  apply BitVec.eq_of_toNat_eq
  show (Trjitt.Sbpf.readU64LE b off).toNat = w.toNat
  rw [readU64LE_eq_loadLE, loadLE_eight_word b off w hb]

theorem mintSupply_wordsToBytes (ws : List Word) :
    SolanaLift.SolanaSquared.mintSupply ⟨0, wordsToBytes ws 82, Pubkey.zero, false⟩ =
      ((ws.getD 4 0#64 >>> 32) ||| (ws.getD 5 0#64 <<< 32)).toNat := by
  unfold SolanaLift.SolanaSquared.mintSupply
  rw [readU64LE_eq_loadLE]
  have hlo : ∀ k < 4, (wordsToBytes ws 82).get! (36 + k) = byteOfWord ((ws.getD 4 0#64 >>> 32) ||| (ws.getD 5 0#64 <<< 32)) k := by
    intro k hk
    rw [wordsToBytes_get! ws 82 (36 + k) (by omega)]
    rw [show (36 + k) / 8 = 4 by omega, show (36 + k) % 8 = 4 + k by omega]
    apply uint8_eq_of_toBitVec_eq
    simp only [byteOfWord, UInt8.toBitVec_ofBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hlt32 : 8 * k + i < 32 := by omega
    simp [hlt32, show 32 + (8 * k + i) = 8 * (4 + k) + i by omega]
  have hhi : ∀ k, 4 ≤ k → k < 8 → (wordsToBytes ws 82).get! (36 + k) = byteOfWord ((ws.getD 4 0#64 >>> 32) ||| (ws.getD 5 0#64 <<< 32)) k := by
    intro k hk1 hk2
    rw [wordsToBytes_get! ws 82 (36 + k) (by omega)]
    rw [show (36 + k) / 8 = 5 by omega, show (36 + k) % 8 = k - 4 by omega]
    apply uint8_eq_of_toBitVec_eq
    simp only [byteOfWord, UInt8.toBitVec_ofBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hge64 : 64 ≤ 32 + (8 * k + i) := by omega
    rw [BitVec.getLsbD_of_ge _ _ hge64]
    have hnl : ¬ 8 * k + i < 32 := by omega
    simp [hnl, show 8 * k + i - 32 = 8 * (k - 4) + i by omega, show 8 * k + i < 64 by omega]
  exact loadLE_eight_word (wordsToBytes ws 82) 36 _ fun k hk =>
    if h : k < 4 then hlo k h else hhi k (by omega) hk

/-! ## 3. Expanded legacy buffer & `inputIndexSpec` segment lemmas -/

/-- The word at 8-byte position `pos` of the expanded legacy buffer (10 KiB zero gaps). -/
def expandWord (gaps : List Nat) (ws : List Word) (pos : Nat) : Word :=
  let idx := inputIndexSpec (BitVec.ofNat 64 pos) gaps
  if idx.2 then 0#64 else ws.getD idx.1.toNat 0#64

def legacyLen (spl : Bool) : Nat :=
  if spl then 8 * (103 + 4 * 1280) + 42 else 8 * (31 + 2 * 1280) + 33

def legacyGaps (spl : Bool) : List Nat :=
  if spl then [33, 56, 89, 101] else [17, 29]

def expandBytes (spl : Bool) (ws : List Word) : ByteArray :=
  ⟨((List.range (legacyLen spl)).map fun i =>
    byteOfWord (expandWord (legacyGaps spl) ws (i / 8)) (i % 8)).toArray⟩

theorem expandBytes_size (spl : Bool) (ws : List Word) :
    (expandBytes spl ws).size = legacyLen spl := by
  rw [expandBytes, ← ByteArray.size_data]; simp

theorem expandBytes_get! (spl : Bool) (ws : List Word) (i : Nat) (hi : i < legacyLen spl) :
    (expandBytes spl ws).get! i = byteOfWord (expandWord (legacyGaps spl) ws (i / 8)) (i % 8) := by
  show (expandBytes spl ws).data[i]! = _
  rw [getElem!_pos _ _ (by simp [expandBytes, hi])]
  simp [expandBytes]

theorem inputIndexSpec_counter {pos : Nat} (hpos : pos < 2 ^ 32) :
    inputIndexSpec (BitVec.ofNat 64 pos) [17, 29] =
      if pos < 17 then (BitVec.ofNat 64 pos, false)
      else if pos < 17 + 1280 then (BitVec.ofNat 64 pos, true)
      else if pos < 29 + 1280 then (BitVec.ofNat 64 (pos - 1280), false)
      else if pos < 29 + 2 * 1280 then (BitVec.ofNat 64 (pos - 1280), true)
      else (BitVec.ofNat 64 (pos - 2 * 1280), false) := by
  have hsub : ∀ k, k ≤ pos → BitVec.ofNat 64 pos - BitVec.ofNat 64 k = BitVec.ofNat 64 (pos - k) := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [inputIndexSpec, inputIndexGoSpec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]
  by_cases h1 : pos < 17
  · simp [h1, show ¬ 17 ≤ pos by omega, show ¬ 1297 ≤ pos by omega, show ¬ 1309 ≤ pos by omega, show ¬ 2589 ≤ pos by omega]
  · by_cases h2 : pos < 17 + 1280
    · simp [h1, h2, show 17 ≤ pos by omega, show ¬ 1297 ≤ pos by omega, show ¬ 1309 ≤ pos by omega, show ¬ 2589 ≤ pos by omega]
    · by_cases h3 : pos < 29 + 1280
      · simp [h1, h2, h3, show 1297 ≤ pos by omega, show ¬ 1309 ≤ pos by omega, show ¬ 2589 ≤ pos by omega, hsub 1280 (by omega)]
      · by_cases h4 : pos < 29 + 2 * 1280
        · simp [h1, h2, h3, h4, show 1297 ≤ pos by omega, show 1309 ≤ pos by omega, show ¬ 2589 ≤ pos by omega, hsub 1280 (by omega)]
        · simp [h1, h2, h3, h4, show 2589 ≤ pos by omega, hsub 2560 (by omega)]

theorem inputIndexSpec_spl {pos : Nat} (hpos : pos < 2 ^ 32) :
    inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101] =
      if pos < 33 then (BitVec.ofNat 64 pos, false)
      else if pos < 33 + 1280 then (BitVec.ofNat 64 pos, true)
      else if pos < 56 + 1280 then (BitVec.ofNat 64 (pos - 1280), false)
      else if pos < 56 + 2 * 1280 then (BitVec.ofNat 64 (pos - 1280), true)
      else if pos < 89 + 2 * 1280 then (BitVec.ofNat 64 (pos - 2 * 1280), false)
      else if pos < 89 + 3 * 1280 then (BitVec.ofNat 64 (pos - 2 * 1280), true)
      else if pos < 101 + 3 * 1280 then (BitVec.ofNat 64 (pos - 3 * 1280), false)
      else if pos < 101 + 4 * 1280 then (BitVec.ofNat 64 (pos - 3 * 1280), true)
      else (BitVec.ofNat 64 (pos - 4 * 1280), false) := by
  have hsub : ∀ k, k ≤ pos → BitVec.ofNat 64 pos - BitVec.ofNat 64 k = BitVec.ofNat 64 (pos - k) := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [inputIndexSpec, inputIndexGoSpec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]
  by_cases h1 : pos < 33
  · simp [h1, show ¬ 33 ≤ pos by omega, show ¬ 1313 ≤ pos by omega, show ¬ 1336 ≤ pos by omega, show ¬ 2616 ≤ pos by omega, show ¬ 2649 ≤ pos by omega, show ¬ 3929 ≤ pos by omega, show ¬ 3941 ≤ pos by omega, show ¬ 5221 ≤ pos by omega]
  · by_cases h2 : pos < 33 + 1280
    · simp [h1, h2, show 33 ≤ pos by omega, show ¬ 1313 ≤ pos by omega, show ¬ 1336 ≤ pos by omega, show ¬ 2616 ≤ pos by omega, show ¬ 2649 ≤ pos by omega, show ¬ 3929 ≤ pos by omega, show ¬ 3941 ≤ pos by omega, show ¬ 5221 ≤ pos by omega]
    · by_cases h3 : pos < 56 + 1280
      · simp [h1, h2, h3, show 1313 ≤ pos by omega, show ¬ 1336 ≤ pos by omega, show ¬ 2616 ≤ pos by omega, show ¬ 2649 ≤ pos by omega, show ¬ 3929 ≤ pos by omega, show ¬ 3941 ≤ pos by omega, show ¬ 5221 ≤ pos by omega, hsub 1280 (by omega)]
      · by_cases h4 : pos < 56 + 2 * 1280
        · simp [h1, h2, h3, h4, show 1313 ≤ pos by omega, show 1336 ≤ pos by omega, show ¬ 2616 ≤ pos by omega, show ¬ 2649 ≤ pos by omega, show ¬ 3929 ≤ pos by omega, show ¬ 3941 ≤ pos by omega, show ¬ 5221 ≤ pos by omega, hsub 1280 (by omega)]
        · by_cases h5 : pos < 89 + 2 * 1280
          · simp [h1, h2, h3, h4, h5, show 2616 ≤ pos by omega, show ¬ 2649 ≤ pos by omega, show ¬ 3929 ≤ pos by omega, show ¬ 3941 ≤ pos by omega, show ¬ 5221 ≤ pos by omega, hsub 2560 (by omega)]
          · by_cases h6 : pos < 89 + 3 * 1280
            · simp [h1, h2, h3, h4, h5, h6, show 2616 ≤ pos by omega, show 2649 ≤ pos by omega, show ¬ 3929 ≤ pos by omega, show ¬ 3941 ≤ pos by omega, show ¬ 5221 ≤ pos by omega, hsub 2560 (by omega)]
            · by_cases h7 : pos < 101 + 3 * 1280
              · simp [h1, h2, h3, h4, h5, h6, h7, show 3929 ≤ pos by omega, show ¬ 3941 ≤ pos by omega, show ¬ 5221 ≤ pos by omega, hsub 3840 (by omega)]
              · by_cases h8 : pos < 101 + 4 * 1280
                · simp [h1, h2, h3, h4, h5, h6, h7, h8, show 3929 ≤ pos by omega, show 3941 ≤ pos by omega, show ¬ 5221 ≤ pos by omega, hsub 3840 (by omega)]
                · simp [h1, h2, h3, h4, h5, h6, h7, h8, show 5221 ≤ pos by omega, hsub 5120 (by omega)]

private theorem inputIndexSpec_counter_lt {pos : Nat} (hpos : pos < 36 + 2 * 1280)
    (hng : (inputIndexSpec (BitVec.ofNat 64 pos) [17, 29]).2 = false) :
    (inputIndexSpec (BitVec.ofNat 64 pos) [17, 29]).1.toNat < 36 := by
  rw [inputIndexSpec_counter (by omega)] at hng ⊢
  by_cases h1 : pos < 17
  · simp [h1, BitVec.toNat_ofNat]; omega
  · by_cases h2 : pos < 17 + 1280
    · simp [h1, h2] at hng
    · by_cases h3 : pos < 29 + 1280
      · simp [h1, h2, h3, BitVec.toNat_ofNat]; omega
      · by_cases h4 : pos < 29 + 2 * 1280
        · simp [h1, h2, h3, h4] at hng
        · simp [h1, h2, h3, h4, BitVec.toNat_ofNat]; omega

private theorem inputIndexSpec_spl_lt {pos : Nat} (hpos : pos < 109 + 4 * 1280)
    (hng : (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).2 = false) :
    (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).1.toNat < 109 := by
  rw [inputIndexSpec_spl (by omega)] at hng ⊢
  by_cases h1 : pos < 33
  · simp [h1, BitVec.toNat_ofNat]; omega
  · by_cases h2 : pos < 33 + 1280
    · simp [h1, h2] at hng
    · by_cases h3 : pos < 56 + 1280
      · simp [h1, h2, h3, BitVec.toNat_ofNat]; omega
      · by_cases h4 : pos < 56 + 2 * 1280
        · simp [h1, h2, h3, h4] at hng
        · by_cases h5 : pos < 89 + 2 * 1280
          · simp [h1, h2, h3, h4, h5, BitVec.toNat_ofNat]; omega
          · by_cases h6 : pos < 89 + 3 * 1280
            · simp [h1, h2, h3, h4, h5, h6] at hng
            · by_cases h7 : pos < 101 + 3 * 1280
              · simp [h1, h2, h3, h4, h5, h6, h7, BitVec.toNat_ofNat]; omega
              · by_cases h8 : pos < 101 + 4 * 1280
                · simp [h1, h2, h3, h4, h5, h6, h7, h8] at hng
                · simp [h1, h2, h3, h4, h5, h6, h7, h8, BitVec.toNat_ofNat]; omega

private theorem inputIndexSpec_counter_eq16 {pos : Nat} (hpos : pos < 2 ^ 32)
    (hng : (inputIndexSpec (BitVec.ofNat 64 pos) [17, 29]).2 = false)
    (heq : (inputIndexSpec (BitVec.ofNat 64 pos) [17, 29]).1.toNat = 16) : pos = 16 := by
  rw [inputIndexSpec_counter hpos] at hng heq
  by_cases h1 : pos < 17
  · simp [h1, BitVec.toNat_ofNat] at heq; omega
  · by_cases h2 : pos < 17 + 1280
    · simp [h1, h2] at hng
    · by_cases h3 : pos < 29 + 1280
      · simp [h1, h2, h3, BitVec.toNat_ofNat] at heq; omega
      · by_cases h4 : pos < 29 + 2 * 1280
        · simp [h1, h2, h3, h4] at hng
        · simp [h1, h2, h3, h4, BitVec.toNat_ofNat] at heq; omega

private theorem inputIndexSpec_spl_eq20 {pos : Nat} (hpos : pos < 2 ^ 32)
    (hng : (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).2 = false)
    (heq : (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).1.toNat = 20) : pos = 20 := by
  rw [inputIndexSpec_spl hpos] at hng heq
  by_cases h1 : pos < 33
  · simp [h1, BitVec.toNat_ofNat] at heq; omega
  · by_cases h2 : pos < 33 + 1280
    · simp [h1, h2] at hng
    · by_cases h3 : pos < 56 + 1280
      · simp [h1, h2, h3, BitVec.toNat_ofNat] at heq; omega
      · by_cases h4 : pos < 56 + 2 * 1280
        · simp [h1, h2, h3, h4] at hng
        · by_cases h5 : pos < 89 + 2 * 1280
          · simp [h1, h2, h3, h4, h5, BitVec.toNat_ofNat] at heq; omega
          · by_cases h6 : pos < 89 + 3 * 1280
            · simp [h1, h2, h3, h4, h5, h6] at hng
            · by_cases h7 : pos < 101 + 3 * 1280
              · simp [h1, h2, h3, h4, h5, h6, h7, BitVec.toNat_ofNat] at heq; omega
              · by_cases h8 : pos < 101 + 4 * 1280
                · simp [h1, h2, h3, h4, h5, h6, h7, h8] at hng
                · simp [h1, h2, h3, h4, h5, h6, h7, h8, BitVec.toNat_ofNat] at heq; omega

private theorem inputIndexSpec_spl_eq76 {pos : Nat} (hpos : pos < 2 ^ 32)
    (hng : (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).2 = false)
    (heq : (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).1.toNat = 76) : pos = 76 + 2 * 1280 := by
  rw [inputIndexSpec_spl hpos] at hng heq
  by_cases h1 : pos < 33
  · simp [h1, BitVec.toNat_ofNat] at heq; omega
  · by_cases h2 : pos < 33 + 1280
    · simp [h1, h2] at hng
    · by_cases h3 : pos < 56 + 1280
      · simp [h1, h2, h3, BitVec.toNat_ofNat] at heq; omega
      · by_cases h4 : pos < 56 + 2 * 1280
        · simp [h1, h2, h3, h4] at hng
        · by_cases h5 : pos < 89 + 2 * 1280
          · simp [h1, h2, h3, h4, h5, BitVec.toNat_ofNat] at heq; omega
          · by_cases h6 : pos < 89 + 3 * 1280
            · simp [h1, h2, h3, h4, h5, h6] at hng
            · by_cases h7 : pos < 101 + 3 * 1280
              · simp [h1, h2, h3, h4, h5, h6, h7, BitVec.toNat_ofNat] at heq; omega
              · by_cases h8 : pos < 101 + 4 * 1280
                · simp [h1, h2, h3, h4, h5, h6, h7, h8] at hng
                · simp [h1, h2, h3, h4, h5, h6, h7, h8, BitVec.toNat_ofNat] at heq; omega

theorem header_get! (signer writable : Bool) (k own : Dg) (lam dlen : Word) (i : Nat) (hi : i < 88) :
    (AlignedRecord.header signer writable false (pubkeyOfDg k) (pubkeyOfDg own) lam.toNat dlen.toNat).get! i =
      byteOfWord
        (([BitVec.ofNat 64 (0xff + (if signer then 0x100 else 0) + (if writable then 0x10000 else 0))] ++
          k.words ++ own.words ++ [lam, dlen]).getD (i / 8) 0#64) (i % 8) := by
  unfold AlignedRecord.header Serialize.flag
  simp only [get!_append_ba, ByteArray.size_append,
    show (ByteArray.mk #[0xff]).size = 1 by rfl,
    show (ByteArray.mk #[if signer then 1 else 0]).size = 1 by cases signer <;> rfl,
    show (ByteArray.mk #[if writable then 1 else 0]).size = 1 by cases writable <;> rfl,
    show (ByteArray.mk #[if false then 1 else 0]).size = 1 by rfl,
    Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Pubkey.size_eq,
    show (Svm.Bytes.u64le lam.toNat).size = 8 by simp [Svm.Bytes.u64le, Svm.Bytes.le, Svm.Bytes.zeros, Svm.Bytes.size_mk],
    Nat.reduceAdd]
  by_cases h8 : i < 8
  · have hd : i / 8 = 0 := by omega
    have hm : i % 8 = i := Nat.mod_eq_of_lt h8
    have hlt40 : i < 40 := by omega
    have hlt72 : i < 72 := by omega
    have hlt80 : i < 80 := by omega
    simp only [hlt80, hlt72, hlt40, h8, ↓reduceIte, hd, hm, List.cons_append, List.getD_cons_zero]
    clear k own lam dlen hd hm hlt40 hlt72 hlt80
    cases signer <;> cases writable <;> (revert i h8; decide)
  · by_cases h40 : i < 40
    · have hk : ¬ i < 8 ∧ i < 40 ∧ i < 72 ∧ i < 80 := by omega
      simp only [hk, ↓reduceIte, pubkeyOfDg, wordsToBytes_get! _ 32 (i - 8) (by omega)]
      have hd1 : (i - 8) / 8 + 1 = i / 8 := by omega
      have hm1 : (i - 8) % 8 = i % 8 := by omega
      rw [hm1, ← hd1]
      have hlt4 : (i - 8) / 8 < 4 := by omega
      rcases k with ⟨a, b, c, d⟩
      generalize (i - 8) / 8 = q at hlt4
      rcases q with _ | _ | _ | _ | q <;> first | rfl | omega
    · by_cases h72 : i < 72
      · have hk : ¬ i < 40 ∧ i < 72 ∧ i < 80 := by omega
        simp only [hk, ↓reduceIte, pubkeyOfDg, wordsToBytes_get! _ 32 (i - 40) (by omega)]
        have hd1 : (i - 40) / 8 + 5 = i / 8 := by omega
        have hm1 : (i - 40) % 8 = i % 8 := by omega
        rw [hm1, ← hd1]
        have hlt4 : (i - 40) / 8 < 4 := by omega
        rcases own with ⟨a, b, c, d⟩
        rcases k with ⟨ka, kb, kc, kd⟩
        generalize (i - 40) / 8 = q at hlt4
        rcases q with _ | _ | _ | _ | q <;> first | rfl | omega
      · by_cases h80 : i < 80
        · have hk : ¬ i < 72 ∧ i < 80 := by omega
          simp only [hk, ↓reduceIte, u64le_get! lam.toNat (i - 72) (by omega), BitVec.ofNat_toNat]
          rw [show i / 8 = 9 by omega, show i % 8 = i - 72 by omega]
          rcases k with ⟨ka, kb, kc, kd⟩; rcases own with ⟨oa, ob, oc, od⟩; rfl
        · have hk : ¬ i < 80 := by omega
          simp only [hk, ↓reduceIte, u64le_get! dlen.toNat (i - 80) (by omega), BitVec.ofNat_toNat]
          rw [show i / 8 = 10 by omega, show i % 8 = i - 80 by omega]
          rcases k with ⟨ka, kb, kc, kd⟩; rcases own with ⟨oa, ob, oc, od⟩; rfl

/-! ## 4. Environment, deployed ELF, and ledger reading contracts -/

/-- Legacy contiguous-ABI runtime environment (`features = 0`, 32 KiB heap). -/
structure LegacyEnv (env : ExecEnv) : Prop where
  noVas : env.features.active .virtual_address_space_adjustments = false
  noDirect : env.features.active .account_data_direct_mapping = false
  noDirectPtr : env.features.active .direct_account_pointers_in_program_input = false
  noR2 : env.features.active .provide_instruction_data_offset_in_vm_r2 = false
  heap : env.heapSize = 32768

/-- A certified deployed ELF matching one of the two manifest entries in `entry` (`spl = false`: v3 counter,
`spl = true`: v0 SPL Token), with `gaps = spl` (`Svm.Program.stackGaps`), `scenarioVm` stack size `stk`,
and loader `.text` virtual address `textVaddr` (word 17 of `program/v2`). -/
structure DeployedSparse (H : Comp) (env : ExecEnv) (spl : Bool) (imgWords : List Word) (stk textVaddr : Word) where
  elf : ByteArray
  rc : RuntimeCertificate env.features elf
  code : List Word
  ro : SbpfWordSem.ByteList
  code_pos : 0 < code.length
  code_lt : code.length < 2 ^ 31
  code_eq : code = (List.range (rc.image.text.size / 8)).map fun i =>
    (Trjitt.Sbpf.readU64LE rc.image.text (8 * i)).toBitVec
  ro_lt : ro.length < 2 ^ 31
  entry : Word
  entry_lt : entry.toNat < code.length
  entry_eq : rc.prog.entryPc = entry.toNat
  ver_eq : rc.image.version.lowerRodataVaddr = !spl
  ro_size_eq : rc.loaded.rodataSz = ro.length
  ro_bytes : ∀ k, (hk : k < ro.length) →
    ((rc.loaded.image.extract 0 rc.loaded.rodataSz).get! k).toBitVec = ro[k]
  stack_eq :
    let hasCalls := rc.prog.insns.any fun o => match o with
      | some (.callImm _) | some (.callReg _) => true
      | _ => false
    (if !hasCalls then 4096 else if rc.image.version.stackFrameGaps then 131072 else 65536) = stk.toNat
  shape_eq : imgWords.take 4 =
    [if spl then 0#64 else 3#64, BitVec.ofNat 64 code.length, entry, BitVec.ofNat 64 ro.length]
  roots_eq :
    let st0 : Stmt := {
      ver := if spl then .v0 else .v3, code, entry, ro
      textVaddr := textVaddr, roVaddr := if spl then 0x100000000#64 else 0#64
      gaps := spl, regs := fun _ => 0#64, stackLen := stk, heapLen := 32768#64
      inputLen := BitVec.ofNat 64 (legacyLen spl), height := 1#64
      dict := [], tape := [], exitCode := 0#64, cuUsed := 0#64, bus := default }
    headDgOf (imgWords.drop 4) = digToDg (treeTop st0 (compToH H)).1 ∧
    headDgOf (imgWords.drop 8) = digToDg (treeTop st0 (compToH H)).2
  between : Between
    { ver := if spl then .v0 else .v3, numSlots := BitVec.ofNat 64 code.length
      textVaddr := textVaddr, gaps := spl
      roVaddr := if spl then 0x100000000#64 else 0#64, roLen := BitVec.ofNat 64 ro.length
      stackLen := stk, heapLen := 32768#64, inputLen := BitVec.ofNat 64 (legacyLen spl), budget := 200000#64 }
    rc.prog.cfg (rc.loaded.toProgram env.features).memCfg
  cfgRel : CfgRel
    { ver := if spl then .v0 else .v3, numSlots := BitVec.ofNat 64 code.length
      textVaddr := textVaddr, gaps := spl
      roVaddr := if spl then 0x100000000#64 else 0#64, roLen := BitVec.ofNat 64 ro.length
      stackLen := stk, heapLen := 32768#64, inputLen := BitVec.ofNat 64 (legacyLen spl), budget := 200000#64 }
    rc.prog
  progOk : ProgOk
    { ver := if spl then .v0 else .v3, numSlots := BitVec.ofNat 64 code.length
      textVaddr := textVaddr, gaps := spl
      roVaddr := if spl then 0x100000000#64 else 0#64, roLen := BitVec.ofNat 64 ro.length
      stackLen := stk, heapLen := 32768#64, inputLen := BitVec.ofNat 64 (legacyLen spl), budget := 200000#64 }
    (fun i => code.getD i.toNat 0#64) rc.prog

/-- How the ledger's `Reading` reads the four account shapes produced by the joined evidence book. -/
structure ReadsRun (H : Comp) (r : Reading) (counterProg : Dg)
    (spl : Bool) (mark : Word) (payer mint : Dg) (mData : List Word) : Prop where
  wallet : ∀ l, r.account ⟨l, .empty, Pubkey.zero, false⟩ = .svm l none (wide emptyData)
  counter : spl = false → ∀ (l : Nat) (val : Word),
    r.account ⟨l, wordsToBytes (payer.words ++ [val]) 40, pubkeyOfDg counterProg, false⟩ =
      .svm l none (wide (guestHashSpec mark counterProg payer val))
  token : spl = true → ∀ (l : Nat) (ws : List Word),
    l < 2 ^ 64 → ws.length = 21 → headDgOf ws = mint → (ws.getD 20 0#64).toNat < 2 ^ 40 →
    r.account ⟨l, wordsToBytes ws 165, pubkeyOfDg tokenIdSpec, false⟩ =
      tokens (BitVec.ofNat 64 l) (chain H [mint, ⟨2#64, 0#64, 0#64, 0#64⟩]).a (ws.getD 8 0#64)
        (dataHashSpec tokenIdSpec (165, ws.set 8 0#64))
  mint_acc : spl = true → ∀ (l : Nat),
    mData.length = 11 → (mData.getD 10 0#64).toNat < 65536 →
    r.account ⟨l, wordsToBytes mData 82, pubkeyOfDg tokenIdSpec, false⟩ =
      .mint l (chain H [mint, ⟨2#64, 0#64, 0#64, 0#64⟩]).a
        (((mData.getD 4 0#64 >>> 32) ||| (mData.getD 5 0#64 <<< 32)).toNat)
        (wide (dataHashSpec tokenIdSpec (82,
          (mData.set 4 (mData.getD 4 0#64 &&& 0xffffffff#64)).set 5 (mData.getD 5 0#64 &&& 0xffffffff00000000#64))))

/-! ## 5. Constructing `Stmt` and `BookRun (compToH H)` from a `JoinedRun` -/

def legacyInitRegs : Nat → Word
  | 1 => 0x400000000#64
  | 10 => 0x200001000#64
  | _ => 0#64

/-- The `SbpfChipletSound.Stmt` proved by one `JoinedRun`. -/
def stmtOfRun {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    {env : ExecEnv}
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64)) : Stmt where
  ver := if run.spl then .v0 else .v3
  code := dep.code
  entry := dep.entry
  ro := dep.ro
  textVaddr := run.hdr.getD 36 0#64
  roVaddr := if run.spl then 0x100000000#64 else 0#64
  gaps := run.spl
  regs := legacyInitRegs
  stackLen := run.stk
  heapLen := 32768#64
  inputLen := run.len
  height := 1#64
  dict := dictRowsFrom mem run.dict 0 run.n.toNat
  tape := []
  exitCode := 0#64
  cuUsed := run.cu
  bus := default

/-- Lift a single `JoinedRun` (backed by `SparseLifted`) and its deployed ELF certificate into
an actual `SolanaLift.SolanaSquared.BookRun (compToH H)`. -/
noncomputable def joinedRun_to_bookRun {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    {env : ExecEnv} (hs : IsComp H Q sponge)
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64)) :
    BookRun (compToH H) :=
  let st := stmtOfRun run dep
  let hfi := run.sparseRan.choose_spec.choose_spec.1
  let hder := run.sparseRan.choose_spec.choose_spec.2
  { st := st
    mem := FpPcsLink.shifted mem run.base
    sponge := sponge
    a0 := 23#64
    a1 := 9#64
    fuelIn := run.sparseRan.choose
    ret := run.sparseRet
    fuelOut := run.sparseRan.choose_spec.choose
    salt := SbpfChipletSound.zeroD
    hash := isHash_of_isComp hs
    sized := {
      some := dep.code_pos
      code := by dsimp only [st, stmtOfRun]; have := dep.code_lt; omega
      ro := by dsimp only [st, stmtOfRun]; have := dep.ro_lt; omega
      dict := by dsimp only [st, stmtOfRun]; rw [dictRowsFrom_length]; exact run.n.isLt
      tape := by dsimp only [st, stmtOfRun]; decide
      records := fun _ h => nomatch h }
    fuel := hfi
    ran := hder
    root := by
      have heven : run.base.getLsbD 0 = false := even_of_and1 run.base_even
      rw [rec4_shifted_eq heven, run.root_eq]
      have hsh : [run.ver, run.hdr.getD 3 0#64, run.hdr.getD 2 0#64, run.hdr.getD 6 0#64] =
          [if run.spl then 0#64 else 3#64, BitVec.ofNat 64 dep.code.length, dep.entry, BitVec.ofNat 64 dep.ro.length] :=
        run.image_shape.symm.trans dep.shape_eq
      simp only [List.cons.injEq, and_true] at hsh
      obtain ⟨_, hslots, hentry, hroLen⟩ := hsh
      have hcfg := run.cfg_words
      have h37 : run.hdr.getD 37 0#64 = if run.spl then 0x100000000#64 else 0#64 := by
        have := congrArg (fun l => l.getD 0 0#64) hcfg
        simpa [List.getD_eq_getElem?_getD] using this
      have hrt : headDgOf run.roots = digToDg (treeTop st (compToH H)).1 ∧
          headDgOf (run.roots.drop 4) = digToDg (treeTop st (compToH H)).2 := by
        have h1 : headDgOf run.roots = headDgOf (run.image.drop 4) := by
          rw [← run.image_roots]
          apply Dg.ext <;> simp [headDgOf, List.getD_eq_getElem?_getD]
        have h2 : headDgOf (run.roots.drop 4) = headDgOf (run.image.drop 8) := by
          rw [← run.image_roots]
          apply Dg.ext <;> simp [headDgOf, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [h1, h2]
        exact dep.roots_eq
      have hprog : dgToDig run.progD = sparseProgDigest st (compToH H) := by
        rw [run.progD_eq, run.codeTag_eq, run.roTag_eq, hslots, hentry, hroLen, h37, hrt.1, hrt.2, run.ver_eq]
        have hver : (if run.spl then 0#64 else 3#64) = st.ver.toWord := by
          dsimp only [st, stmtOfRun]
          by_cases hsp : run.spl = true <;> simp [hsp, SbpfWordSem.Version.toWord]
        have hgaps : (if run.spl then 1#64 else 0#64) = st.gapsW := rfl
        rw [hver, hgaps]
        exact programRootSpec_eq_sparseProgDigest H st dep.code_lt dep.ro_lt
      have hrows : dgToDig (recAt mem run.rowsRet) = touchedDigest st (compToH H) :=
        (run.touches run.n_pos).1
      have hnum : run.n = numTouched st := by
        simp [numTouched, st, stmtOfRun, dictRowsFrom_length, BitVec.ofNat_toNat]
      rw [show run.progD = digToDg (sparseProgDigest st (compToH H)) from by rw [← hprog]; exact (digToDg_dgToDig _).symm,
          show recAt mem run.rowsRet = digToDg (touchedDigest st (compToH H)) from by rw [← hrows]; exact (digToDg_dgToDig _).symm,
          hnum]
      exact executionRootSpec_eq_sparseRoot H st
        ⟨rfl, fun i h1 h2 => by
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega, rfl⟩
        rfl rfl rfl rfl }

/-! ## 6. Deserialize step lemmas for legacy single-buffer ABI (`vasAdjust = false`) -/

theorem instrAcct_of_get? {t : TxnCtx} {instr : InstrInfo} {i : Nat} {ia : InstrAccount} {a : Account}
    (hia : instr.accounts[i]? = some ia) (ha : t.accounts[ia.indexInTxn]? = some a) :
    t.instrAcct? instr i = some (ia.indexInTxn, a) := by
  simp [TxnCtx.instrAcct?, hia, ha]

theorem m_run_bind {α β : Type} (x : Deserialize.M α) (f : α → Deserialize.M β) (t : TxnCtx) :
    ((x >>= f).run).run t =
      match (x.run).run t with
      | (.ok a, t') => ((f a).run).run t'
      | (.error e, t') => (.error e, t') := by
  show (match (x.run).run t with | (r, t') => (ExceptT.bindCont f r).run t') = _
  cases (x.run).run t with
  | mk r t' => cases r <;> rfl

theorem m_run_pure {α : Type} (a : α) (t : TxnCtx) :
    ((pure a : Deserialize.M α).run).run t = (.ok a, t) := rfl

theorem m_run_get (t : TxnCtx) :
    ((get : Deserialize.M TxnCtx).run).run t = (.ok t, t) := rfl

theorem m_run_acctOf (instr : InstrInfo) (i : Nat) (t : TxnCtx) {idx : Nat} {a : Account}
    (h : t.instrAcct? instr i = some (idx, a)) :
    ((Deserialize.acctOf instr i).run).run t = (.ok a, t) := by
  unfold Deserialize.acctOf
  rw [m_run_bind, m_run_get]
  dsimp only
  rw [h]; rfl

theorem m_run_upd (f : TxnCtx → Except InstrError TxnCtx) (t t' : TxnCtx)
    (h : f t = .ok t') :
    ((Deserialize.upd f).run).run t = (.ok (), t') := by
  unfold Deserialize.upd
  rw [m_run_bind, m_run_get]
  dsimp only
  rw [h]; rfl

theorem abiV1Step_legacy_unchanged (cfg : SerializeCfg) (hv : cfg.vasAdjust = false)
    (instr : InstrInfo) (preLens : Array Nat) (buf : ByteArray) (i base : Nat) (seen : Array Nat)
    (t : TxnCtx) (ia : InstrAccount) (a : Account) (hia : instr.accounts[i]? = some ia)
    (hacc : t.accounts[ia.indexInTxn]? = some a) (hseen : seen.contains ia.indexInTxn = false)
    (hpre : preLens.getD i 0 = a.data.size)
    (hlam : loadLE buf (base + AlignedRecord.lamportsOff) 8 = a.lamports)
    (hlen : loadLE buf (base + AlignedRecord.dataLenOff) 8 = a.data.size)
    (hbig : a.data.size ≤ maxPermittedDataLength)
    (hfit : base + AlignedRecord.dataOff + a.data.size ≤ buf.size)
    (hdata : buf.extract (base + AlignedRecord.dataOff) (base + AlignedRecord.dataOff + a.data.size) = a.data)
    (hown : buf.extract (base + AlignedRecord.ownerOff) (base + AlignedRecord.ownerOff + 32) = a.owner.bytes) :
    ((Deserialize.abiV1Step cfg instr preLens buf i (base, seen)).run).run t =
      (.ok (.yield (base + AlignedRecord.dataOff +
        (maxPermittedDataIncrease + a.data.size + (Serialize.alignUp a.data.size bpfAlignOfU128 - a.data.size)) +
        AlignedRecord.rentEpochSize, seen.push ia.indexInTxn)), t) := by
  have hget : instr.accounts.getD i default = ia := by
    rw [Array.getD_eq_getD_getElem?, hia]; rfl
  have hacct := instrAcct_of_get? hia hacc
  have c1 : ¬ (a.data.size - a.data.size > maxPermittedDataIncrease ∨
      a.data.size > maxPermittedDataLength) := by
    simp only [Nat.sub_self]; rintro (h | h) <;> omega
  have hnotgt : ¬ base + AlignedRecord.dataOff + a.data.size > buf.size := by omega
  have hset : t.setAccount ia.indexInTxn { a with data := a.data } = t := by
    cases t with | mk ks accs rd ret st tr ci td =>
      have haccEq : accs.set! ia.indexInTxn { a with data := a.data } = accs := by
        apply Array.ext
        · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        · intro j h1 h2
          have hlt : ia.indexInTxn < accs.size := (Array.getElem?_eq_some_iff.1 hacc).1
          simp only [Array.set!_eq_setIfInBounds]
          by_cases heq : j = ia.indexInTxn
          · subst heq
            rw [Array.getElem_setIfInBounds_self]
            have := Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hacc)
            exact this.symm
          · exact Array.getElem_setIfInBounds_ne (by simpa using h2) (Ne.symm heq)
      simp only [TxnCtx.setAccount, haccEq]
  have hres : t.resizeDelta + ((a.data.size : Int) - (a.data.size : Int)) = t.resizeDelta := by omega
  have htrd : { t with resizeDelta := t.resizeDelta + ((a.data.size : Int) - (a.data.size : Int)) } = t := by
    rw [hres]
  have hownKey : Pubkey.ofBytes? a.owner.bytes = some a.owner := by
    simp [Pubkey.ofBytes?, Pubkey.size_eq]
  unfold Deserialize.abiV1Step
  simp only [hget, hseen, Bool.false_eq_true, ↓reduceIte, Deserialize.u64At, hlam, hlen, hpre,
    c1, hdata, hv, Bool.not_false, hnotgt, Bool.false_and, hown, hownKey]
  rw [m_run_bind, m_run_acctOf instr i t hacct]; dsimp only
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [m_run_bind, m_run_acctOf instr i t hacct]; dsimp only
  rw [m_run_bind, m_run_get]; dsimp only
  cases hcan : t.canDataBeResized instr i a.data.size with
  | error e =>
    simp only [or_self, not_true_eq_false, ↓reduceIte]
    rw [m_run_bind, m_run_acctOf instr i t hacct]; dsimp only
    simp only [not_true_eq_false, ↓reduceIte]
    rw [m_run_pure]
  | ok u =>
    have hsetData : t.setDataFromSlice instr i a.data = .ok t := by
      simp only [TxnCtx.setDataFromSlice, bind, Except.bind, hcan, hacct, htrd, hset, pure, Except.pure]
    rw [m_run_bind, m_run_upd _ t t hsetData]; dsimp only
    rw [m_run_bind, m_run_acctOf instr i t hacct]; dsimp only
    simp only [not_true_eq_false, ↓reduceIte]
    rw [m_run_pure]

theorem abiV1Step_legacy_data (cfg : SerializeCfg) (hv : cfg.vasAdjust = false)
    (instr : InstrInfo) (preLens : Array Nat) (buf : ByteArray) (i base : Nat) (seen : Array Nat)
    (t : TxnCtx) (ia : InstrAccount) (a : Account) (newData : ByteArray)
    (hia : instr.accounts[i]? = some ia) (hacc : t.accounts[ia.indexInTxn]? = some a)
    (hseen : seen.contains ia.indexInTxn = false) (hpre : preLens.getD i 0 = a.data.size)
    (hsize : newData.size = a.data.size) (hwr : ia.isWritable = true)
    (hprog : t.programKey? instr = some a.owner) (hrd : t.resizeDelta = 0)
    (hlam : loadLE buf (base + AlignedRecord.lamportsOff) 8 = a.lamports)
    (hlen : loadLE buf (base + AlignedRecord.dataLenOff) 8 = a.data.size)
    (hbig : a.data.size ≤ maxPermittedDataLength)
    (hfit : base + AlignedRecord.dataOff + a.data.size ≤ buf.size)
    (hdata : buf.extract (base + AlignedRecord.dataOff) (base + AlignedRecord.dataOff + a.data.size) = newData)
    (hown : buf.extract (base + AlignedRecord.ownerOff) (base + AlignedRecord.ownerOff + 32) = a.owner.bytes) :
    ((Deserialize.abiV1Step cfg instr preLens buf i (base, seen)).run).run t =
      (.ok (.yield (base + AlignedRecord.dataOff +
        (maxPermittedDataIncrease + a.data.size + (Serialize.alignUp a.data.size bpfAlignOfU128 - a.data.size)) +
        AlignedRecord.rentEpochSize, seen.push ia.indexInTxn)),
       t.setAccount ia.indexInTxn { a with data := newData }) := by
  have hget : instr.accounts.getD i default = ia := by
    rw [Array.getD_eq_getD_getElem?, hia]; rfl
  have hacct := instrAcct_of_get? hia hacc
  have hinstAcc : t.instrAccount? instr i = some a := by
    simp [TxnCtx.instrAccount?, hia, hacc]
  have hcanChg : t.canDataBeChanged instr i = .ok () := by
    simp [TxnCtx.canDataBeChanged, hia, hinstAcc, hprog, hwr]
  have hcanRes : t.canDataBeResized instr i a.data.size = .ok () := by
    have hnb : ¬ a.data.size > maxPermittedDataLength := by omega
    have h0 : ¬ (0 : Int) + ((a.data.size : Int) - (a.data.size : Int)) > maxAccountDataAllocsPerTxn := by
      unfold maxAccountDataAllocsPerTxn; omega
    simp only [TxnCtx.canDataBeResized, hacct, hnb, hrd, h0, hcanChg, ↓reduceIte]
  have hcanRes' : t.canDataBeResized instr i newData.size = .ok () := by rw [hsize]; exact hcanRes
  have hres : t.resizeDelta + ((newData.size : Int) - (a.data.size : Int)) = t.resizeDelta := by rw [hsize]; omega
  have htrd : { t with resizeDelta := t.resizeDelta + ((newData.size : Int) - (a.data.size : Int)) } = t := by
    rw [hres]
  let t' := t.setAccount ia.indexInTxn { a with data := newData }
  have hsetData : t.setDataFromSlice instr i newData = .ok t' := by
    simp only [TxnCtx.setDataFromSlice, bind, Except.bind, hcanRes', hacct, htrd, pure, Except.pure, t']
  have hacct' : t'.instrAcct? instr i = some (ia.indexInTxn, { a with data := newData }) := by
    have hlt : ia.indexInTxn < t.accounts.size := (Array.getElem?_eq_some_iff.1 hacc).1
    have hlt' : ia.indexInTxn < (t.accounts.setIfInBounds ia.indexInTxn { a with data := newData }).size := by
      rw [Array.size_setIfInBounds]; exact hlt
    simp only [t', TxnCtx.instrAcct?, TxnCtx.setAccount, hia, Option.bind_some, Array.set!_eq_setIfInBounds,
      Array.getElem?_eq_getElem hlt', Array.getElem_setIfInBounds_self, Option.map_some]
  have c1 : ¬ (a.data.size - a.data.size > maxPermittedDataIncrease ∨
      a.data.size > maxPermittedDataLength) := by
    simp only [Nat.sub_self]; rintro (h | h) <;> omega
  have hnotgt : ¬ base + AlignedRecord.dataOff + a.data.size > buf.size := by omega
  have hownKey : Pubkey.ofBytes? a.owner.bytes = some a.owner := by
    simp [Pubkey.ofBytes?, Pubkey.size_eq]
  unfold Deserialize.abiV1Step
  simp only [hget, hseen, Bool.false_eq_true, ↓reduceIte, Deserialize.u64At, hlam, hlen, hpre,
    c1, hdata, hv, Bool.not_false, hnotgt, Bool.false_and, hown, hownKey]
  rw [m_run_bind, m_run_acctOf instr i t hacct]; dsimp only
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [m_run_bind, m_run_acctOf instr i t hacct]; dsimp only
  rw [m_run_bind, m_run_get]; dsimp only
  rw [hcanRes, m_run_bind, m_run_upd _ t t' hsetData]; dsimp only
  rw [m_run_bind, m_run_acctOf instr i t' hacct']; dsimp only
  simp only [not_true_eq_false, ↓reduceIte]
  rw [m_run_pure]

/-! ## 7. `JoinedRun` -> `Received` (serialization, `StatesRun`, and deserialization) -/

/-- Byte `j` of `inputOf (st.cfg budget) s'` on any non-gap, non-flags compact word `c` equals
`byteOfWord (b[c]) (j % 8)`, whether or not word `j / 8` was touched during the run. -/
private theorem ends_input_byte {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {tabV0 tabV3 : Word} {env : ExecEnv}
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64))
    {sr : Serialized} (hsr : sr.buffer = expandBytes run.spl run.proj.a)
    (_henv : LegacyEnv env)
    {s' : SbpfWordSem.St} (ends : Ends (stmtOfRun run dep) (entryBytes env dep.rc sr (stmtOfRun run dep) 200000#64) s')
    {j : Nat} (hj : j < legacyLen run.spl)
    (hnotGap : (inputIndexSpec (BitVec.ofNat 64 (j / 8)) (legacyGaps run.spl)).2 = false)
    (hcompactLt : (inputIndexSpec (BitVec.ofNat 64 (j / 8)) (legacyGaps run.spl)).1.toNat < if run.spl then 109 else 36)
    (hmut : (if run.spl then [1, 20, 34, 57, 76, 90] else [1, 16, 18]).contains
        (inputIndexSpec (BitVec.ofNat 64 (j / 8)) (legacyGaps run.spl)).1.toNat = true →
      ∃ w ∈ (stmtOfRun run dep).dict, w.addr = BitVec.ofNat 64 (0x400000000 + 8 * (j / 8))) :
    (inputOf ((stmtOfRun run dep).cfg 200000#64) s').get! j =
      byteOfWord (run.proj.b.getD (inputIndexSpec (BitVec.ofNat 64 (j / 8)) (legacyGaps run.spl)).1.toNat 0#64) (j % 8) := by
  let st := stmtOfRun run dep
  have hlen : st.inputLen.toNat = legacyLen run.spl := by
    show run.len.toNat = legacyLen run.spl
    rw [run.len_eq]; cases run.spl <;> decide
  have hsmall : st.inputLen.toNat < 2 ^ 32 := by rw [hlen]; cases run.spl <;> decide
  have hj' : j < st.inputLen.toNat := by omega
  have hget : (inputOf (st.cfg 200000#64) s').get! j =
      UInt8.ofBitVec (s'.mem (SbpfWordSem.inputBase + BitVec.ofNat 64 j)) := by
    have hsz : (inputOf (st.cfg 200000#64) s').size = st.inputLen.toNat := by
      show ((SbpfWordSem.readBytes _ _ _).map UInt8.ofBitVec).toArray.size = _
      simp [SbpfWordSem.readBytes, Stmt.cfg]
    show (inputOf (st.cfg 200000#64) s').data[j]! = _
    rw [getElem!_pos _ _ (by rw [ByteArray.size_data, hsz]; exact hj')]
    simp [inputOf, ofByteList, SbpfWordSem.readBytes, Stmt.cfg, List.getElem_range]
  rw [hget]
  let idx := inputIndexSpec (BitVec.ofNat 64 (j / 8)) (legacyGaps run.spl)
  have halign : SbpfWordSem.alignW (SbpfWordSem.inputBase + BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (0x400000000 + 8 * (j / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [SbpfWordSem.alignW_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : SbpfWordSem.inputBase.toNat = 0x400000000 := rfl
    rw [this]; omega
  by_cases htouch : ∃ w ∈ st.dict, w.addr = BitVec.ofNat 64 (0x400000000 + 8 * (j / 8))
  · obtain ⟨w, hw, haddr⟩ := htouch
    obtain ⟨k, hk, heq⟩ := wordLen_covers hj' hsmall
    have hkj : k = j % 8 := by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_add, halign, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      have : SbpfWordSem.inputBase.toNat = 0x400000000 := rfl
      have hkl : k < 8 := by unfold wordLen at hk; split at hk <;> omega
      omega
    rw [heq, halign, ← haddr, hkj]
    rw [ends.after w hw (j % 8) (by rw [← hkj, haddr, ← halign]; exact hk)]
    -- Identify `w.after` from `TouchesOk`.
    have hmemDict : ∃ i < run.n.toNat, w = dictRowAt mem run.dict i := by
      have hgo : ∀ (i m : Nat), w ∈ dictRowsFrom mem run.dict i m → ∃ t, i ≤ t ∧ t < i + m ∧ w = dictRowAt mem run.dict t := by
        intro i m; induction m generalizing i with
        | zero => intro hm; cases hm
        | succ m ih =>
          intro hm
          rcases List.mem_cons.1 hm with rfl | hm
          · exact ⟨i, Nat.le_refl _, by omega, rfl⟩
          · obtain ⟨t, h1, h2, h3⟩ := ih (i + 1) hm
            exact ⟨t, by omega, by omega, h3⟩
      obtain ⟨t, _, ht, he⟩ := hgo 0 run.n.toNat hw
      exact ⟨t, by omega, he⟩
    obtain ⟨i, hi, rfl⟩ := hmemDict
    have htm := (run.touches run.n_pos).2 i (Nat.zero_le _) hi
    unfold touchMatches at htm
    have hhi32 : (dictRowAt mem run.dict i).addr >>> 32 = 4#64 := by
      rw [haddr]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      cases run.spl <;> (simp only [legacyLen] at hj; omega)
    have hpos : ((dictRowAt mem run.dict i).addr &&& 0xffffffff#64) >>> 3 = BitVec.ofNat 64 (j / 8) := by
      have hjLt : j < 2 ^ 20 := by
        by_cases hsp : run.spl = true
        · rw [legacyLen, ite_eq_left hsp] at hj; omega
        · rw [legacyLen, ite_eq_right hsp] at hj; omega
      rw [haddr]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 17179869184 + 8 * (j / 8) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j / 8 < 2 ^ 64),
        Nat.shiftRight_eq_div_pow, show (4294967295 : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hsplDec : decide (run.ver = 0#64) = run.spl := by
      rw [run.ver_eq]; cases run.spl <;> decide
    have hact : (decide ((dictRowAt mem run.dict i).addr >>> 32 = 4#64) &&
        !(inputIndexSpec (((dictRowAt mem run.dict i).addr &&& 0xffffffff#64) >>> 3)
          (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).2 &&
        decide ((inputIndexSpec (((dictRowAt mem run.dict i).addr &&& 0xffffffff#64) >>> 3)
          (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).1.toNat <
          if decide (run.ver = 0#64) then 109 else 36)) = true := by
      rw [hhi32, hpos, hsplDec]
      simp only [decide_true, Bool.true_and]
      change (!idx.2 && decide (idx.1.toNat < if run.spl then 109 else 36)) = true
      rw [hnotGap, decide_eq_true hcompactLt]; rfl
    have hafter := (htm.1 hact).2
    rw [hpos, hsplDec] at hafter
    have hmemB := (run.proj.mem_ab idx.1.toNat hcompactLt).2.1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmemB
    dsimp only [idx, legacyGaps] at hmemB ⊢
    rw [hafter, ← hmemB]; rfl
  · -- Untouched word: `Ends.rest` says byte equals `entryBytes`, and `hmut` says it is not mutable so `a[c] = b[c]`.
    have hnotMut : ¬ (if run.spl then [1, 20, 34, 57, 76, 90] else [1, 16, 18]).contains idx.1.toNat = true :=
      fun hm => htouch (hmut hm)
    have heqAB := (run.proj.mem_ab idx.1.toNat hcompactLt)
    have hba : run.proj.a.getD idx.1.toNat 0#64 = run.proj.b.getD idx.1.toNat 0#64 := by
      rw [heqAB.1, heqAB.2.1, heqAB.2.2 hnotMut]
    have hrest := ends.rest (SbpfWordSem.inputBase + BitVec.ofNat 64 j) fun w hw hne =>
      htouch ⟨w, hw, hne.trans halign⟩
    rw [hrest]
    -- Evaluate `entryBytes` at `0x400000000 + j`.
    have hent : entryBytes env dep.rc sr st 200000#64 (SbpfWordSem.inputBase + BitVec.ofNat 64 j) =
        (sr.buffer.get! j).toBitVec := by
      unfold entryBytes guestBytes MainnetBench.scenarioVm
      have ha : (SbpfWordSem.inputBase + BitVec.ofNat 64 j).toNat = 0x400000000 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : SbpfWordSem.inputBase.toNat = 0x400000000 := rfl
        rw [this]; omega
      rw [ha]
      have h1 : ¬ (0x400000000 + j) < SbpfWordSem.heapBase.toNat := by show ¬ _ < 0x300000000; omega
      have h2 : ¬ (0x400000000 + j) < SbpfWordSem.inputBase.toNat := by show ¬ _ < 0x400000000; omega
      simp only [h1, h2, ↓reduceIte]
      rw [show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl, Nat.add_sub_cancel_left]
    rw [hent, UInt8.ofBitVec_toBitVec, hsr, expandBytes_get! run.spl run.proj.a j hj]
    unfold expandWord
    change idx.2 = false at hnotGap
    change byteOfWord (if idx.2 then 0#64 else run.proj.a.getD idx.1.toNat 0#64) (j % 8) = _
    simp only [hnotGap, Bool.false_eq_true, ↓reduceIte, hba]; rfl

/-- Every touched word in `st.dict` matches `guestBytes` of `Refine.fullRoVm` before the run. -/
private theorem dict_hasWord_entry {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {tabV0 tabV3 : Word} {env : ExecEnv}
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64))
    {sr : Serialized} (hsr : sr.buffer = expandBytes run.spl run.proj.a)
    {j : Sbpf.VmState}
    (hj : j = Refine.fullRoVm dep.rc sr.buffer (Int64.ofInt 200000) 0) :
    ∀ w ∈ (stmtOfRun run dep).dict, HasWord (stmtOfRun run dep).inputLen (guestBytes (stmtOfRun run dep).gaps j.mem) w.addr w.before := by
  intro w hw
  have hmemDict : ∃ i < run.n.toNat, w = dictRowAt mem run.dict i := by
    have hgo : ∀ (i m : Nat), w ∈ dictRowsFrom mem run.dict i m → ∃ t, i ≤ t ∧ t < i + m ∧ w = dictRowAt mem run.dict t := by
      intro i m; induction m generalizing i with
      | zero => intro hm; cases hm
      | succ m ih =>
        intro hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨i, Nat.le_refl _, by omega, rfl⟩
        · obtain ⟨t, h1, h2, h3⟩ := ih (i + 1) hm
          exact ⟨t, by omega, by omega, h3⟩
    obtain ⟨t, _, ht, he⟩ := hgo 0 run.n.toNat hw
    exact ⟨t, by omega, he⟩
  obtain ⟨i, hi, rfl⟩ := hmemDict
  have htm := (run.touches run.n_pos).2 i (Nat.zero_le _) hi
  unfold touchMatches at htm
  have halign : (dictRowAt mem run.dict i).addr.toNat % 8 = 0 := by
    show ((mem _).1 &&& ~~~7#64).toNat % 8 = 0
    rw [BitVec.toNat_and, show (~~~7#64 : Word).toNat = 2 ^ 64 - 8 by decide,
      ← Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.and_assoc,
      show (2 ^ 64 - 8) &&& 7 = 0 by decide, Nat.and_zero]
  have hsplDec : decide (run.ver = 0#64) = run.spl := by
    rw [run.ver_eq]; cases run.spl <;> decide
  have hlen : (stmtOfRun run dep).inputLen.toNat = legacyLen run.spl := by
    show run.len.toNat = legacyLen run.spl
    rw [run.len_eq]; cases run.spl <;> decide
  intro k hk
  have hk8 : k < 8 := by unfold wordLen at hk; split at hk <;> omega
  let a := (dictRowAt mem run.dict i).addr
  change a.toNat % 8 = 0 at halign
  change k < wordLen (stmtOfRun run dep).inputLen a at hk
  have haK : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    have haLt := a.isLt
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hIn : a >>> 32 = 4#64
  · have haHi : a.toNat / 2 ^ 32 = 4 := by
      have := congrArg BitVec.toNat hIn
      rwa [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
    have haRange : 0x400000000 ≤ a.toNat ∧ a.toNat < 0x500000000 := by omega
    have hposNat : ((a &&& 0xffffffff#64) >>> 3).toNat = (a.toNat - 0x400000000) / 8 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_and, show (0xffffffff#64 : Word).toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; omega
    have hposEq : (a &&& 0xffffffff#64) >>> 3 = BitVec.ofNat 64 ((a.toNat - 0x400000000) / 8) := by
      apply BitVec.eq_of_toNat_eq; rw [hposNat, BitVec.toNat_ofNat]; omega
    have hgb : guestBytes (stmtOfRun run dep).gaps j.mem (a + BitVec.ofNat 64 k) =
        (sr.buffer.get! (a.toNat - 0x400000000 + k)).toBitVec := by
      rw [hj]; unfold guestBytes Refine.fullRoVm MainnetBench.scenarioVm
      change (if (a + BitVec.ofNat 64 k).toNat < SbpfWordSem.heapBase.toNat then _
              else if (a + BitVec.ofNat 64 k).toNat < SbpfWordSem.inputBase.toNat then _
              else _) = _
      have h1 : ¬ (a + BitVec.ofNat 64 k).toNat < SbpfWordSem.heapBase.toNat := by
        rw [haK]; show ¬ _ < 0x300000000; omega
      have h2 : ¬ (a + BitVec.ofNat 64 k).toNat < SbpfWordSem.inputBase.toNat := by
        rw [haK]; show ¬ _ < 0x400000000; omega
      simp only [h1, h2, ↓reduceIte]
      rw [haK, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl,
        show a.toNat + k - 0x400000000 = a.toNat - 0x400000000 + k by omega]
    rw [hgb, hsr]
    let pos := (a.toNat - 0x400000000) / 8
    have hdivK : (a.toNat - 0x400000000 + k) / 8 = pos := by omega
    have hmodK : (a.toNat - 0x400000000 + k) % 8 = k := by omega
    by_cases hltLen : a.toNat - 0x400000000 + k < legacyLen run.spl
    · rw [expandBytes_get! run.spl run.proj.a _ hltLen, hdivK, hmodK]
      unfold expandWord
      let idx := inputIndexSpec (BitVec.ofNat 64 pos) (legacyGaps run.spl)
      have hidxLt : idx.2 = false → idx.1.toNat < if run.spl then 109 else 36 := by
        intro hnf
        by_cases hsp : run.spl = true
        · simp only [idx, legacyGaps, legacyLen, hsp, ↓reduceIte] at hnf hltLen ⊢
          exact inputIndexSpec_spl_lt (by omega) hnf
        · have hsp' : run.spl = false := Bool.eq_false_iff.2 hsp
          simp only [idx, legacyGaps, legacyLen, hsp', Bool.false_eq_true, ↓reduceIte] at hnf hltLen ⊢
          exact inputIndexSpec_counter_lt (by omega) hnf
      cases hpad : idx.2
      · have hltC := hidxLt hpad
        have hact : (decide (a >>> 32 = 4#64) && !(inputIndexSpec ((a &&& 0xffffffff#64) >>> 3)
            (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).2 &&
            decide ((inputIndexSpec ((a &&& 0xffffffff#64) >>> 3)
              (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).1.toNat <
              if decide (run.ver = 0#64) then 109 else 36)) = true := by
          rw [hIn, hposEq, hsplDec]
          change (true && !idx.2 && decide (idx.1.toNat < if run.spl then 109 else 36)) = true
          rw [hpad, decide_eq_true hltC]; rfl
        have hbef := (htm.1 hact).1
        rw [hposEq, hsplDec] at hbef
        have hmA := (run.proj.mem_ab idx.1.toNat hltC).1
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmA
        change (byteOfWord (if idx.2 then 0#64 else run.proj.a.getD idx.1.toNat 0#64) k).toBitVec = _
        simp only [hpad, Bool.false_eq_true, ↓reduceIte]
        rw [hmA]
        dsimp only [idx, legacyGaps]
        rw [← hbef]
        simp only [byteOfWord, UInt8.toBitVec_ofBitVec]
      · have hact : (decide (a >>> 32 = 4#64) && !(inputIndexSpec ((a &&& 0xffffffff#64) >>> 3)
            (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).2 &&
            decide ((inputIndexSpec ((a &&& 0xffffffff#64) >>> 3)
              (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).1.toNat <
              if decide (run.ver = 0#64) then 109 else 36)) = false := by
          rw [hIn, hposEq, hsplDec]
          change (true && !idx.2 && _) = false
          rw [hpad]; rfl
        have hbef := htm.2 hact
        change (byteOfWord (if idx.2 then 0#64 else run.proj.a.getD idx.1.toNat 0#64) k).toBitVec = _
        simp only [hpad, ↓reduceIte, hbef, byteOfWord_zero]; simp
    · -- Past end of `sr.buffer`: `expandBytes.get!` is `0`, and `active` is `false` (either gap or `idx.1 ≥ lim`).
      have h0b : (expandBytes run.spl run.proj.a).get! (a.toNat - 0x400000000 + k) = 0 := by
        show (expandBytes run.spl run.proj.a).data[a.toNat - 0x400000000 + k]! = 0
        rw [getElem!_neg _ _ (by simpa [expandBytes] using hltLen)]; rfl
      rw [h0b]
      have hposGe : legacyLen run.spl ≤ a.toNat - 0x400000000 := by
        unfold wordLen at hk
        rw [hlen, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl] at hk
        change a.toNat % 8 = 0 at halign
        split at hk <;> omega
      have hact : (decide (a >>> 32 = 4#64) && !(inputIndexSpec ((a &&& 0xffffffff#64) >>> 3)
          (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).2 &&
          decide ((inputIndexSpec ((a &&& 0xffffffff#64) >>> 3)
            (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).1.toNat <
            if decide (run.ver = 0#64) then 109 else 36)) = false := by
        rw [hIn, hposEq, hsplDec]
        cases hsp : run.spl
        · simp only [legacyLen, hsp, Bool.false_eq_true, ↓reduceIte] at hposGe ⊢
          have hI := inputIndexSpec_counter (pos := pos) (by omega)
          rw [hI]
          simp [show ¬ pos < 17 by omega, show ¬ pos < 17 + 1280 by omega,
            show ¬ pos < 29 + 1280 by omega, show ¬ pos < 29 + 2 * 1280 by omega,
            BitVec.toNat_ofNat]; omega
        · simp only [legacyLen, hsp, ↓reduceIte] at hposGe ⊢
          have hI := inputIndexSpec_spl (pos := pos) (by omega)
          rw [hI]
          simp [show ¬ pos < 33 by omega, show ¬ pos < 33 + 1280 by omega,
            show ¬ pos < 56 + 1280 by omega, show ¬ pos < 56 + 2 * 1280 by omega,
            show ¬ pos < 89 + 2 * 1280 by omega, show ¬ pos < 89 + 3 * 1280 by omega,
            show ¬ pos < 101 + 3 * 1280 by omega, show ¬ pos < 101 + 4 * 1280 by omega,
            BitVec.toNat_ofNat]; omega
      have hbef := htm.2 hact
      rw [hbef]; simp
  · -- Outside input region (`a >>> 32 ≠ 4`): `active = false` -> `w.before = 0`, and stack/heap/oob are all `0`.
    have hact : (decide (a >>> 32 = 4#64) && !(inputIndexSpec ((a &&& 0xffffffff#64) >>> 3)
        (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).2 &&
        decide ((inputIndexSpec ((a &&& 0xffffffff#64) >>> 3)
          (if decide (run.ver = 0#64) then [33, 56, 89, 101] else [17, 29])).1.toNat <
          if decide (run.ver = 0#64) then 109 else 36)) = false := by
      simp [hIn]
    have hbef := htm.2 hact
    rw [hbef, hj]
    unfold guestBytes Refine.fullRoVm MainnetBench.scenarioVm
    change (if (a + BitVec.ofNat 64 k).toNat < SbpfWordSem.heapBase.toNat then _
            else if (a + BitVec.ofNat 64 k).toNat < SbpfWordSem.inputBase.toNat then _
            else _) = _
    by_cases h1 : (a + BitVec.ofNat 64 k).toNat < SbpfWordSem.heapBase.toNat
    · simp only [h1, ↓reduceIte, zeroByteArray_get!]; simp
    · by_cases h2 : (a + BitVec.ofNat 64 k).toNat < SbpfWordSem.inputBase.toNat
      · simp only [h1, h2, ↓reduceIte, zeroByteArray_get!]; simp
      · simp only [h1, h2, ↓reduceIte]
        have hge5 : 0x500000000 ≤ a.toNat := by
          have h1' : 0x400000000 ≤ a.toNat + k := by
            rw [← haK]; exact Nat.le_of_not_lt (by simpa [SbpfWordSem.inputBase] using h2)
          have hne4 : a.toNat / 2 ^ 32 ≠ 4 := fun h => hIn (by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; exact h)
          omega
        have hoob : ¬ (a + BitVec.ofNat 64 k).toNat - SbpfWordSem.inputBase.toNat < sr.buffer.size := by
          rw [haK, hsr, expandBytes_size, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl]
          by_cases hsp : run.spl = true
          · rw [legacyLen, ite_eq_left hsp]; omega
          · rw [legacyLen, ite_eq_right hsp]; omega
        have h0 : sr.buffer.get! ((a + BitVec.ofNat 64 k).toNat - SbpfWordSem.inputBase.toNat) = 0 := by
          show sr.buffer.data[_]! = 0
          rw [getElem!_neg _ _ (by rw [ByteArray.size_data]; exact hoob)]; rfl
        rw [h0]; simp

private theorem mkStates_of_run {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    {env : ExecEnv} (hs : IsComp H Q sponge) (henv : LegacyEnv env)
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64))
    (t : TxnCtx) (instr : InstrInfo) (sr : Serialized)
    (hser : serializeParameters (SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (hinp : sr.inputRegions t instr = #[wholeInput sr.buffer])
    (hreg : sr.regions = #[wholeRegion sr.buffer.size])
    (hbuf : sr.buffer = expandBytes run.spl run.proj.a)
    (hsh : t.stackHeight = 1) :
    StatesRun env 0 dep.rc t instr 200000 sr (joinedRun_to_bookRun hs run dep).st 200000#64 [] (entryCtx env t instr sr) := by
  let b := joinedRun_to_bookRun hs run dep
  let st := b.st
  have hlenSt : st.inputLen.toNat = legacyLen run.spl := by
    show run.len.toNat = legacyLen run.spl
    rw [run.len_eq]; by_cases hsp : run.spl = true <;> simp [hsp, legacyLen]
  have hsz : sr.buffer.size = legacyLen run.spl := by rw [hbuf, expandBytes_size]
  have hstCfg : st.cfg 200000#64 =
      { ver := if run.spl then .v0 else .v3, numSlots := BitVec.ofNat 64 dep.code.length
        textVaddr := run.hdr.getD 36 0#64, gaps := run.spl
        roVaddr := if run.spl then 0x100000000#64 else 0#64, roLen := BitVec.ofNat 64 dep.ro.length
        stackLen := run.stk, heapLen := 32768#64, inputLen := BitVec.ofNat 64 (legacyLen run.spl), budget := 200000#64 } := by
    unfold st b joinedRun_to_bookRun stmtOfRun Stmt.cfg Stmt.numSlots Stmt.roLen
    simp only [run.len_eq]; by_cases hsp : run.spl = true <;> simp [hsp, legacyLen]
  let c : SvmSyscalls.SyscallCfg := SvmSyscalls.SyscallCfg.ofProgram dep.rc.prog
  let sc : SbpfWordSem.SysCfg := sysCfgOf c
  let j : Sbpf.VmState := Refine.fullRoVm dep.rc sr.buffer (Int64.ofInt 200000) 0
  have hroLe : dep.rc.loaded.rodataSz ≤ dep.rc.loaded.image.size := by
    have hro := dep.rc.rodata
    simp only [Refine.rodataB, Bool.and_eq_true, decide_eq_true_eq] at hro
    exact hro.1.1.2
  have hheapCost : heapCost env.heapSize = 0 := by rw [henv.heap]; decide
  refine {
    serialized := hser
    input := hinp
    regions := hreg
    small := by rw [hsz]; cases run.spl <;> decide
    noVas := henv.noVas
    cu_lt := by decide
    heap := by rw [henv.heap]; exact Nat.le_refl _
    heapMax := by rw [henv.heap]; decide
    units := by rw [hheapCost]; decide
    covers := run.cu_le
    between := by rw [hstCfg]; exact dep.between
    cfgRel := by rw [hstCfg]; exact dep.cfgRel
    prog := by rw [hstCfg]; exact dep.progOk
    height := by rw [hsh]; rfl
    entry := ⟨sc, c, j, entryMemory dep.rc.loaded env.heapSize sr.buffer t.resizeDelta,
      sysCfgOf_rel (fun _ => rfl), rfl, rfl, hsh.symm, rfl,
      Or.inr (by simp [j, henv.noR2]),
      { stack_vaddr := rfl
        stack_size := by
          show (Trjitt.Sbpf.zeroByteArray _).size = run.stk.toNat
          rw [Trjitt.Sbpf.zeroByteArray_size]
          exact dep.stack_eq
        stack_writable := rfl
        heap_vaddr := rfl
        heap_size := by simp [j, Refine.fullRoVm, MainnetBench.scenarioVm, joinedRun_to_bookRun, stmtOfRun, Stmt.cfg]
        heap_writable := rfl
        input_vaddr := rfl
        input_size := by show sr.buffer.data.size = _; rw [ByteArray.size_data, hsz, ← hlenSt]; rfl
        input_writable := rfl
        ro_vaddr := by
          show (UInt64.ofNat (Refine.roBase dep.rc.image)).toBitVec = _
          unfold Refine.roBase
          rw [dep.ver_eq]
          dsimp only [joinedRun_to_bookRun, stmtOfRun, Stmt.cfg]
          cases run.spl <;> decide
        ro_size := by
          show (dep.rc.loaded.image.extract 0 dep.rc.loaded.rodataSz).size = (BitVec.ofNat 64 dep.ro.length).toNat
          rw [ByteArray.size_extract, Nat.min_eq_left hroLe, Nat.sub_zero, dep.ro_size_eq,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := dep.ro_lt; omega)]
        ext := rfl },
      by show dep.rc.prog.entryPc < 2 ^ 64; rw [dep.entry_eq]; have := dep.entry_lt; have := dep.code_lt; omega,
      by intro k hk
         unfold guestRo
         have hrv : j.mem.rodata.vaddr.toBitVec = st.roVaddr := by
           show (UInt64.ofNat (Refine.roBase dep.rc.image)).toBitVec = _
           unfold Refine.roBase
           rw [dep.ver_eq]
           dsimp only [st, b, joinedRun_to_bookRun, stmtOfRun]
           cases run.spl <;> decide
         have hroLen : (joinedRun_to_bookRun hs run dep).st.ro.length = dep.ro.length := rfl
         rw [hrv, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by have := dep.ro_lt; omega)]
         exact dep.ro_bytes k hk,
      { r0 := rfl
        regs := fun i hi1 hi2 => by
          have hbump := dep.rc.version
          dsimp only [initSt, st, b, joinedRun_to_bookRun, stmtOfRun, legacyInitRegs]
          simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, hbump, Bool.false_eq_true, ↓reduceIte]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega
        pc := by
          unfold initSt; simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, dep.entry_eq, BitVec.ofNat_toNat]; rfl
        cu := rfl
        frames := rfl
        mem := rfl },
      dict_hasWord_entry run dep hbuf rfl,
      Shape.refl _,
      rfl⟩
    records := rfl
    invokes := fun _ h => nomatch h
    callees := fun _ h => nomatch h }

theorem zeros_size (n : Nat) : (Bytes.zeros n).size = n := by
  simp [Bytes.zeros, Bytes.size_mk]

theorem u64le_size (v : Nat) : (Bytes.u64le v).size = 8 := by
  simp [Bytes.u64le, Bytes.le, Bytes.zeros, Bytes.size_mk]

theorem record_get! (hdr data pad rent : ByteArray) (u : Nat) :
    (hdr ++ data ++ pad ++ rent).get! u =
    if u < hdr.size then hdr.get! u
    else if u < hdr.size + data.size then data.get! (u - hdr.size)
    else if u < hdr.size + data.size + pad.size then pad.get! (u - hdr.size - data.size)
    else rent.get! (u - hdr.size - data.size - pad.size) := by
  rw [get!_append_ba, ByteArray.size_append, ByteArray.size_append]
  by_cases h3 : u < hdr.size + data.size + pad.size
  · rw [ite_eq_left h3, get!_append_ba, ByteArray.size_append]
    by_cases h2 : u < hdr.size + data.size
    · rw [ite_eq_left h2, get!_append_ba]
      by_cases h1 : u < hdr.size
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ u < hdr.size), ite_eq_right h2, ite_eq_left h3]
      congr 1; omega
  · rw [ite_eq_right h3, ite_eq_right (by omega : ¬ u < hdr.size),
      ite_eq_right (by omega : ¬ u < hdr.size + data.size), ite_eq_right h3]
    congr 1; omega

private theorem headDgOf_words (xs : List Word) (k : Nat) :
    (headDgOf (xs.drop k)).words =
      [xs.getD k 0#64, xs.getD (k + 1) 0#64, xs.getD (k + 2) 0#64, xs.getD (k + 3) 0#64] := by
  simp [headDgOf, Dg.words, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem expandBytes_congr {b1 b2 : Bool} (hb : b1 = b2) (xs : List Word) :
    expandBytes b1 xs = expandBytes b2 xs := by
  subst hb; rfl

private theorem counter_trailer_arith {i : Nat} (hlo : ¬ i < 8 + 10376 + 10336) (hhi : i < 20761) :
    i - 20720 < 41 ∧ (i / 8 - 2 * 1280) % 2 ^ 64 = i / 8 - 2 * 1280 ∧
    (i - 20720) % 8 = i % 8 ∧ 30 + (i - 20720) / 8 = i / 8 - 2 * 1280 := by
  refine ⟨by omega, Nat.mod_eq_of_lt (by omega), by omega, by omega⟩

private theorem spl_trailer_arith {i : Nat} (hlo : ¬ i < 8 + 10504 + 10424 + 10504 + 10336) (hhi : i < 41826) :
    i - 41776 < 50 ∧ (i / 8 - 4 * 1280) % 2 ^ 64 = i / 8 - 4 * 1280 ∧
    (i - 41776) % 8 = i % 8 ∧ 102 + (i - 41776) / 8 = i / 8 - 4 * 1280 := by
  refine ⟨by omega, Nat.mod_eq_of_lt (by omega), by omega, by omega⟩

private theorem mod64_of_lt {n : Nat} (h : n < 1000) : n % 2 ^ 64 = n :=
  Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem mod64_sub_le {i a : Nat} (h : i < 100000) : (i / 8 - a) % 2 ^ 64 = i / 8 - a :=
  Nat.mod_eq_of_lt (by omega)

private theorem sub_mod8 {i k : Nat} (hk : k % 8 = 0) (h : k ≤ i) : (i - k) % 8 = i % 8 := by omega

private theorem list_drop_getD (xs : List Word) (m k : Nat) :
    (xs.drop m).getD k 0#64 = xs.getD (m + k) 0#64 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem array_not_contains {arr : Array Nat} {x : Nat} (h : x ∉ arr.toList) :
    arr.contains x = false := by
  cases hc : arr.contains x with
  | false => rfl
  | true => exact absurd (Array.mem_def.1 (Array.contains_iff_mem.1 hc)) h

private theorem counter_tail_bytes (amtW : Word) (hamtLt : amtW.toNat < 256) (prog : Dg)
    (j : Nat) (hj : j < 41) :
    (Bytes.u64le 1 ++ ByteArray.mk #[UInt8.ofNat amtW.toNat] ++ (pubkeyOfDg prog).bytes).get! j =
    byteOfWord ((packSpec [(8, [1#64]), (1, [amtW]), (32, prog.words)]).2.getD (j / 8) 0#64) (j % 8) := by
  have hpv : (packSpec [(8, [1#64]), (1, [amtW]), (32, prog.words)]).2 =
      [1#64,
       (amtW &&& 0xff#64) ||| (prog.a <<< 8),
       (prog.a >>> 56) ||| (prog.b <<< 8),
       (prog.b >>> 56) ||| (prog.c <<< 8),
       (prog.c >>> 56) ||| (prog.d <<< 8),
       prog.d >>> 56] := by
    rcases prog with ⟨p0, p1, p2, p3⟩
    have hmask : amtW &&& 0xff#64 = amtW := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0xff#64 : Word).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hamtLt]
    have hxorLt : ∀ (x y : Word), x.toNat < 256 → x ^^^ (y <<< 8) = x ||| (y <<< 8) := by
      intro x y hx
      apply BitVec.eq_of_getLsbD_eq; intro b hb64
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases hb : b < 8
      · simp [hb]
      · have hx0 : x.getLsbD b = false := by
          rw [BitVec.getLsbD_eq_getElem hb64, BitVec.getElem_eq_testBit_toNat]
          have : 2 ^ 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : x.toNat < 2 ^ b)]
        simp [hx0]
    have hxor56 : ∀ (x y : Word), (x >>> 56) ^^^ (y <<< 8) = (x >>> 56) ||| (y <<< 8) := by
      intro x y
      refine hxorLt (x >>> 56) y ?_
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := x.isLt; omega
    simp [Dg.words, packSpec, packPartsSpec, packWordsSpec, setSpec, setXorSpec,
      hmask, hxorLt amtW p0 hamtLt, hxor56]
  rw [hpv]
  simp only [get!_append_ba, ByteArray.size_append, u64le_size,
    show (ByteArray.mk #[UInt8.ofNat amtW.toNat]).size = 1 by rfl]
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte, show j < 9 by omega, u64le_get! 1 j hj8, show j / 8 = 0 by omega,
      Nat.mod_eq_of_lt hj8]; rfl
  · by_cases hj9 : j < 9
    · have hj8e : j = 8 := by omega
      subst hj8e
      simp only [show ¬ (8 < 8) by decide, show 8 < 9 by decide, ↓reduceIte, Nat.sub_self,
        show (8 : Nat) / 8 = 1 by decide, show (8 : Nat) % 8 = 0 by decide, List.getD_cons_succ, List.getD_cons_zero]
      show UInt8.ofNat amtW.toNat = byteOfWord _ 0
      apply uint8_eq_of_toNat_eq
      rw [UInt8.toNat_ofNat', byteOfWord_eq_div]
      have h0 : (((amtW &&& 0xff#64) ||| (prog.a <<< 8)) >>> 0).setWidth 8 = amtW.setWidth 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
          BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, Nat.zero_add, hb, decide_true,
          Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
        have hff : ∀ b < 8, (0xff#64 : Word).getLsbD b = true := by decide
        simp [hff b hb]
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero,
        Nat.mod_eq_of_lt (by omega : amtW.toNat < 2 ^ 8)] at this
      rw [Nat.mod_eq_of_lt hamtLt]
      simpa [Nat.pow_zero, Nat.div_one, show 256 = 2 ^ 8 by decide] using this.symm
    · simp only [hj9, ↓reduceIte, pubkeyOfDg, wordsToBytes_get! _ 32 (j - 9) (by omega)]
      have hbyte : ∀ (x y : Word) (k : Nat), k < 8 →
          byteOfWord ((x >>> 56) ||| (y <<< 8)) k =
          if k = 0 then byteOfWord x 7 else byteOfWord y (k - 1) := by
        intro x y k hk
        apply uint8_eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        by_cases hk0 : k = 0
        · subst hk0
          simp only [ite_true, byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Nat.mul_zero, Nat.zero_add,
            hb, decide_true, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
        · simp only [hk0, ite_false, byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
            hb, show 8 * k + b < 64 by omega, decide_true, Bool.true_and, show 64 ≤ 56 + (8 * k + b) by omega,
            BitVec.getLsbD_of_ge, Bool.false_or, show ¬ (8 * k + b < 8) by omega,
            decide_false, Bool.not_false]
          congr 1; omega
      have hbyte1 : ∀ (a0 y : Word) (k : Nat), 1 ≤ k → k < 8 →
          byteOfWord ((a0 &&& 0xff#64) ||| (y <<< 8)) k = byteOfWord y (k - 1) := by
        intro a0 y k hk1 hk2
        apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
        have hff : (0xff#64 : Word).getLsbD (8 * k + b) = false := by
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show (255 : Nat) < 2 ^ (8 * k + b) by
            have : 2 ^ 8 ≤ 2 ^ (8 * k + b) := Nat.pow_le_pow_right (by decide) (by omega); omega)]
        simp only [byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
          hb, show 8 * k + b < 64 by omega, decide_true, Bool.true_and, hff, Bool.and_false, Bool.false_or,
          show ¬ (8 * k + b < 8) by omega, decide_false, Bool.not_false]
        congr 1; omega
      rcases prog with ⟨p0, p1, p2, p3⟩
      have hbyte5 : byteOfWord (p3 >>> 56) 0 = byteOfWord p3 7 := by
        apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [byteOfWord]
      have : j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨ j / 8 = 4 ∨ j / 8 = 5 := by omega
      rcases this with hq | hq | hq | hq | hq
      · rw [hq, show (j - 9) / 8 = 0 by omega, show (j - 9) % 8 = j % 8 - 1 by omega]
        exact (hbyte1 amtW p0 (j % 8) (by omega) (by omega)).symm
      · rw [hq]; simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hbyte p0 p1 (j % 8) (by omega)]
        by_cases hm0 : j % 8 = 0
        · rw [ite_eq_left hm0, show (j - 9) / 8 = 0 by omega, show (j - 9) % 8 = 7 by omega]; rfl
        · rw [ite_eq_right hm0, show (j - 9) / 8 = 1 by omega, show (j - 9) % 8 = j % 8 - 1 by omega]; rfl
      · rw [hq]; simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hbyte p1 p2 (j % 8) (by omega)]
        by_cases hm0 : j % 8 = 0
        · rw [ite_eq_left hm0, show (j - 9) / 8 = 1 by omega, show (j - 9) % 8 = 7 by omega]; rfl
        · rw [ite_eq_right hm0, show (j - 9) / 8 = 2 by omega, show (j - 9) % 8 = j % 8 - 1 by omega]; rfl
      · rw [hq]; simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hbyte p2 p3 (j % 8) (by omega)]
        by_cases hm0 : j % 8 = 0
        · rw [ite_eq_left hm0, show (j - 9) / 8 = 2 by omega, show (j - 9) % 8 = 7 by omega]; rfl
        · rw [ite_eq_right hm0, show (j - 9) / 8 = 3 by omega, show (j - 9) % 8 = j % 8 - 1 by omega]; rfl
      · have hj40 : j = 40 := by omega
        subst hj40
        simpa [Dg.words] using hbyte5.symm

set_option maxHeartbeats 400000 in
private theorem spl_tail_bytes (amtW decW : Word) (hdecLt : decW.toNat < 256) (prog : Dg)
    (j : Nat) (hj : j < 50) :
    (Bytes.u64le 10 ++ (ByteArray.mk #[12] ++ Bytes.u64le amtW.toNat ++ ByteArray.mk #[UInt8.ofNat decW.toNat]) ++
      (pubkeyOfDg prog).bytes).get! j =
    byteOfWord ((packSpec [(8, [10#64]), packSpec [(1, [12#64]), (8, [amtW]), (1, [decW])],
      (32, prog.words)]).2.getD (j / 8) 0#64) (j % 8) := by
  have hpv : (packSpec [(8, [10#64]), packSpec [(1, [12#64]), (8, [amtW]), (1, [decW])], (32, prog.words)]).2 =
      [10#64,
       12#64 ||| (amtW <<< 8),
       (amtW >>> 56) ||| ((decW &&& 0xff#64) <<< 8) ||| (prog.a <<< 16),
       (prog.a >>> 48) ||| (prog.b <<< 16),
       (prog.b >>> 48) ||| (prog.c <<< 16),
       (prog.c >>> 48) ||| (prog.d <<< 16),
       prog.d >>> 48] := by
    rcases prog with ⟨p0, p1, p2, p3⟩
    have hdecM : decW &&& 0xff#64 = decW := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0xff#64 : Word).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hdecLt]
    have hxorS : ∀ (s : Nat) (x y : Word), x.toNat < 2 ^ s → x ^^^ (y <<< s) = x ||| (y <<< s) := by
      intro s x y hx
      apply BitVec.eq_of_getLsbD_eq; intro b hb64
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases hb : b < s
      · simp [hb]
      · have hx0 : x.getLsbD b = false := by
          rw [BitVec.getLsbD_eq_getElem hb64, BitVec.getElem_eq_testBit_toNat]
          have : 2 ^ s ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : x.toNat < 2 ^ b)]
        simp [hx0]
    have hxor56 : (amtW >>> 56) ^^^ (decW <<< 8) = (amtW >>> 56) ||| (decW <<< 8) :=
      hxorS 8 (amtW >>> 56) decW (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := amtW.isLt; omega)
    have hxor16a : ((amtW >>> 56) ||| (decW <<< 8)) ^^^ (p0 <<< 16) =
        ((amtW >>> 56) ||| (decW <<< 8)) ||| (p0 <<< 16) := by
      refine hxorS 16 _ p0 ?_
      have h1 : (amtW >>> 56).toNat < 2 ^ 16 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := amtW.isLt; omega
      have h2 : (decW <<< 8).toNat < 2 ^ 16 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : decW.toNat * 2 ^ 8 < 2 ^ 64)]; omega
      exact Nat.or_lt_two_pow h1 h2
    have hxor48 : ∀ (x y : Word), (x >>> 48) ^^^ (y <<< 16) = (x >>> 48) ||| (y <<< 16) := by
      intro x y
      refine hxorS 16 (x >>> 48) y ?_
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := x.isLt; omega
    have hinner : packSpec [(1, [12#64]), (8, [amtW]), (1, [decW])] =
        (10, [12#64 ||| (amtW <<< 8), (amtW >>> 56) ||| (decW <<< 8)]) := by
      simp [packSpec, packPartsSpec, packWordsSpec, setSpec, setXorSpec,
        hxorS 8 12#64 amtW (by decide), hxor56]
    rw [hinner]
    simp [Dg.words, packSpec, packPartsSpec, packWordsSpec, setSpec, setXorSpec,
      hdecM, hxor16a, hxor48]
  rw [hpv]
  simp only [get!_append_ba, ByteArray.size_append, u64le_size,
    show (ByteArray.mk #[12]).size = 1 by rfl,
    show (ByteArray.mk #[UInt8.ofNat decW.toNat]).size = 1 by rfl]
  have h16 : ∀ (x y : Word) (k : Nat), k < 8 →
      byteOfWord ((x >>> 48) ||| (y <<< 16)) k =
      if k < 2 then byteOfWord x (6 + k) else byteOfWord y (k - 2) := by
    intro x y k hk
    apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
    by_cases hk2 : k < 2
    · simp only [ite_eq_left hk2, byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        hb, decide_true, Bool.true_and, show 8 * k + b < 16 by omega, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.or_false]
      congr 1; omega
    · simp only [ite_eq_right hk2, byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        hb, show 8 * k + b < 64 by omega, decide_true, Bool.true_and, show 64 ≤ 48 + (8 * k + b) by omega,
        BitVec.getLsbD_of_ge, Bool.false_or, show ¬ (8 * k + b < 16) by omega,
        decide_false, Bool.not_false]
      congr 1; omega
  by_cases hj8 : j < 8
  · simp only [hj8, show j < 8 + (1 + 8 + 1) by omega, ↓reduceIte, u64le_get! 10 j hj8,
      show j / 8 = 0 by omega, Nat.mod_eq_of_lt hj8]; rfl
  · by_cases hj9 : j = 8
    · subst hj9
      simp only [show ¬ (8 < 8) by decide, show 8 < 8 + (1 + 8 + 1) by decide, show 8 - 8 < 1 by decide,
        show 8 - 8 < 1 + 8 by decide, ↓reduceIte, show (8 : Nat) / 8 = 1 by decide,
        show (8 : Nat) % 8 = 0 by decide, List.getD_cons_succ, List.getD_cons_zero]
      show (12 : UInt8) = byteOfWord _ 0
      apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Nat.mul_zero, Nat.zero_add,
        hb, decide_true, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
      have h12b : ∀ b < 8, (12 : UInt8).toBitVec.getLsbD b = (12#64 : Word).getLsbD b := by decide
      exact h12b b hb
    · by_cases hj16 : j < 16
      · simp only [show ¬ j < 8 by omega, show j < 8 + (1 + 8 + 1) by omega, show ¬ j - 8 < 1 by omega,
          show j - 8 < 1 + 8 by omega, ↓reduceIte, u64le_get! amtW.toNat (j - 8 - 1) (by omega),
          BitVec.ofNat_toNat, BitVec.setWidth_eq, show j / 8 = 1 by omega, List.getD_cons_succ, List.getD_cons_zero]
        apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
        have h12All : ∀ n < 64, 8 ≤ n → (12#64 : Word).getLsbD n = false := by decide
        have h12 : (12#64 : Word).getLsbD (8 * (j % 8) + b) = false := h12All _ (by omega) (by omega)
        simp only [byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hb, show 8 * (j % 8) + b < 64 by omega,
          decide_true, Bool.true_and, h12, Bool.false_or,
          show ¬ (8 * (j % 8) + b < 8) by omega, decide_false, Bool.not_false]
        rw [show 8 * (j - 8 - 1) + b = 8 * (j % 8) + b - 8 by omega]
      · by_cases hj17 : j = 16
        · subst hj17
          simp only [show ¬ (16 < 8) by decide, show 16 < 8 + (1 + 8 + 1) by decide,
            show ¬ (16 - 8 < 1) by decide, show 16 - 8 < 1 + 8 by decide, ↓reduceIte,
            u64le_get! amtW.toNat 7 (by decide), BitVec.ofNat_toNat, BitVec.setWidth_eq,
            show (16 : Nat) / 8 = 2 by decide, show (16 : Nat) % 8 = 0 by decide,
            List.getD_cons_succ, List.getD_cons_zero]
          apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
            BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Nat.mul_zero, Nat.zero_add,
            hb, show b < 16 by omega, decide_true, Bool.true_and, Bool.not_true,
            Bool.and_false, Bool.false_and, Bool.or_false]
        · by_cases hj18 : j = 17
          · subst hj18
            simp only [show ¬ (17 < 8) by decide, show 17 < 8 + (1 + 8 + 1) by decide,
              show ¬ (17 - 8 < 1 + 8) by decide, ↓reduceIte,
              show (17 : Nat) / 8 = 2 by decide, show (17 : Nat) % 8 = 1 by decide,
              List.getD_cons_succ, List.getD_cons_zero]
            show UInt8.ofNat decW.toNat = byteOfWord _ 1
            apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
            have hff : (0xff#64 : Word).getLsbD (8 * 1 + b - 8) = true := by
              have hffAll : ∀ b < 8, (0xff#64 : Word).getLsbD b = true := by decide
              rw [show 8 * 1 + b - 8 = b by omega]; exact hffAll b hb
            simp only [byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
              BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
              hb, show 8 * 1 + b < 64 by omega, decide_true, Bool.true_and, show 64 ≤ 56 + (8 * 1 + b) by omega,
              BitVec.getLsbD_of_ge, Bool.false_or, show ¬ (8 * 1 + b < 8) by omega,
              show 8 * 1 + b < 16 by omega, decide_false, Bool.not_false, Bool.not_true,
              Bool.and_false, Bool.false_and, Bool.or_false, hff, Bool.and_true]
            rw [show UInt8.toBitVec (UInt8.ofNat decW.toNat) = decW.setWidth 8 by
              apply BitVec.eq_of_toNat_eq
              simp [UInt8.toNat_ofNat', BitVec.toNat_setWidth],
              BitVec.getLsbD_setWidth]
            simp [hb, show 8 * 1 + b - 8 = b by omega]
          · simp only [show ¬ j < 8 + (1 + 8 + 1) by omega, ↓reduceIte,
              pubkeyOfDg, wordsToBytes_get! _ 32 (j - 18) (by omega)]
            rcases prog with ⟨p0, p1, p2, p3⟩
            have hq : j / 8 = 2 ∨ j / 8 = 3 ∨ j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 := by omega
            rcases hq with hq | hq | hq | hq | hq
            · rw [hq, show (j - 18) / 8 = 0 by omega, show (j - 18) % 8 = j % 8 - 2 by omega]
              simp only [List.getD_cons_succ, List.getD_cons_zero, Dg.words]
              apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
              have hffAll : ∀ n < 64, 8 ≤ n → (0xff#64 : Word).getLsbD n = false := by decide
              have hff : (0xff#64 : Word).getLsbD (8 * (j % 8) + b - 8) = false := hffAll _ (by omega) (by omega)
              simp only [byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
                BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
                hb, show 8 * (j % 8) + b < 64 by omega, decide_true, Bool.true_and,
                show 64 ≤ 56 + (8 * (j % 8) + b) by omega,
                BitVec.getLsbD_of_ge, Bool.false_or, show ¬ (8 * (j % 8) + b < 8) by omega,
                show ¬ (8 * (j % 8) + b < 16) by omega, hff, Bool.and_false, decide_false,
                Bool.not_false, Bool.false_or]
              rw [show 8 * (j % 8 - 2) + b = 8 * (j % 8) + b - 16 by omega]
            · rw [hq]; simp only [List.getD_cons_succ, List.getD_cons_zero, Dg.words]
              rw [h16 p0 p1 (j % 8) (by omega)]
              by_cases hm2 : j % 8 < 2
              · rw [ite_eq_left hm2, show (j - 18) / 8 = 0 by omega, show (j - 18) % 8 = 6 + j % 8 by omega]; rfl
              · rw [ite_eq_right hm2, show (j - 18) / 8 = 1 by omega, show (j - 18) % 8 = j % 8 - 2 by omega]; rfl
            · rw [hq]; simp only [List.getD_cons_succ, List.getD_cons_zero, Dg.words]
              rw [h16 p1 p2 (j % 8) (by omega)]
              by_cases hm2 : j % 8 < 2
              · rw [ite_eq_left hm2, show (j - 18) / 8 = 1 by omega, show (j - 18) % 8 = 6 + j % 8 by omega]; rfl
              · rw [ite_eq_right hm2, show (j - 18) / 8 = 2 by omega, show (j - 18) % 8 = j % 8 - 2 by omega]; rfl
            · rw [hq]; simp only [List.getD_cons_succ, List.getD_cons_zero, Dg.words]
              rw [h16 p2 p3 (j % 8) (by omega)]
              by_cases hm2 : j % 8 < 2
              · rw [ite_eq_left hm2, show (j - 18) / 8 = 2 by omega, show (j - 18) % 8 = 6 + j % 8 by omega]; rfl
              · rw [ite_eq_right hm2, show (j - 18) / 8 = 3 by omega, show (j - 18) % 8 = j % 8 - 2 by omega]; rfl
            · rw [hq]; simp only [List.getD_cons_succ, List.getD_cons_zero, Dg.words]
              rw [show (j - 18) / 8 = 3 by omega, show (j - 18) % 8 = 6 + j % 8 by omega]
              apply uint8_eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
              simp only [byteOfWord, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
                hb, decide_true, Bool.true_and]
              congr 1; omega

set_option maxHeartbeats 800000 in
private theorem joinedRun_received_counter {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    {env : ExecEnv} {r : Reading} (hs : IsComp H Q sponge) (henv : LegacyEnv env)
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64))
    (hspl : run.spl = false)
    (hread : ReadsRun H r run.proj.counter_prog run.spl (mem (run.p + 2#64)).2 run.proj.payer
      (headDgOf (run.proj.a.drop 35)) ((run.proj.a.drop 45).take 11)) :
    ∃ name ws t₀ o,
      Received (compToH H) env r (stOf run.proj.tx run.proj.slot feeW run.proj.items)
        [joinedRun_to_bookRun hs run dep] name ws t₀ o := by
  let b := joinedRun_to_bookRun hs run dep
  let st := b.st
  let p := run.proj
  have hcfgVas : (SerializeCfg.ofFeatures env.features).vasAdjust = false := henv.noVas
  have hcfgPtr : (SerializeCfg.ofFeatures env.features).directAccountPointers = false := henv.noDirectPtr
  have hlenSt : st.inputLen.toNat = legacyLen run.spl := by
    show run.len.toNat = legacyLen run.spl
    rw [run.len_eq, hspl]; decide
  have hfeeVal : (feeW : Word).toNat = 5000 := by decide
  have hfeeAdd : p.payer_lam.toNat + 5000 = (p.payer_lam + feeW).toNat := by
    have := p.payer_fee_lt.2
    rw [BitVec.toNat_add, hfeeVal]
    have hl := p.payer_chk.lam_lt
    rw [← p.payer_lam_eq] at hl
    omega
  have hbr := p.branch
  simp only [hspl, Bool.false_eq_true, ↓reduceIte] at hbr
  obtain ⟨hamtPos, hamtLt, hixEq, hw0Lt, hw0Addr, hcntChk, hcntOwn, hitemsEq⟩ := hbr
  have hlenA : p.a.length = 36 := by simpa [hspl] using p.len_a
  have hlenB : p.b.length = 36 := by simpa [hspl] using p.len_b
  have hpayerChk : AccountChecked p.a 18 0 0x101ff Dg.zero := by simpa [hspl] using p.payer_chk
  have hpayerEq : p.payer = headDgOf (p.a.drop 19) := by simpa [hspl] using p.payer_eq
  have hpayerLam : p.payer_lam = p.a.getD 27 0#64 := by simpa [hspl] using p.payer_lam_eq
  have hnumAcc : p.a.getD 0 0#64 = 2#64 := by simpa [hspl] using p.num_accounts
  have htailEq : p.a.drop 30 = (packSpec [(8, [1#64]), (1, [(mem (run.p + 3#64)).1]), (32, p.program.words)]).2 := by
    have ht := p.tail_eq; simp only [hspl, Bool.false_eq_true, ↓reduceIte, hixEq] at ht; exact ht
  let amtW := (mem (run.p + 3#64)).1
  let payer0 : Account := ⟨(p.payer_lam + feeW).toNat, .empty, Pubkey.zero, false⟩
  let payer1 : Account := ⟨p.payer_lam.toNat, .empty, Pubkey.zero, false⟩
  let src0 : Account := ⟨(p.a.getD 10 0#64).toNat, wordsToBytes (p.a.drop 12) 40, pubkeyOfDg p.program, false⟩
  let src1 : Account := ⟨(p.a.getD 10 0#64).toNat, wordsToBytes (p.b.drop 12) 40, pubkeyOfDg p.program, false⟩
  let progAcc : Account := ⟨0, .empty, Pubkey.bpfLoader, true⟩
  let instr : InstrInfo := {
    programIdx := 2
    accounts := #[⟨1, 0, true, false⟩, ⟨0, 1, true, true⟩]
    data := ByteArray.mk #[UInt8.ofNat amtW.toNat] }
  let t₀ : TxnCtx := {
    keys := #[pubkeyOfDg p.payer, pubkeyOfDg p.src, pubkeyOfDg p.program]
    accounts := #[payer0, src0, progAcc]
    stack := [⟨instr, 0⟩] }
  let t : TxnCtx := { t₀ with accounts := #[payer1, src0, progAcc] }
  let name : Nat → PanZk.Zkvm.SolanaSquared.Key := fun i =>
    if i = 0 then wide p.payer else wide p.src
  have hres : Resolves t instr := by
    intro i hi _
    have : i = 0 ∨ i = 1 := by simp [instr] at hi; omega
    rcases this with rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨sr, hser, hinp, hreg, hbufRaw, _, hpreSz, hpreAt⟩ :=
    serialize_legacy (SerializeCfg.ofFeatures env.features) hcfgVas t instr (pubkeyOfDg p.program) (show 2 ≤ maxInstrAccounts by decide) rfl hres
  -- Prove `sr.buffer = expandBytes false p.a`.
  have hbuf : sr.buffer = expandBytes false p.a := by
    rw [hbufRaw]
    have htail0 : legacyTail (SerializeCfg.ofFeatures env.features).directAccountPointers t instr = .empty := by
      simp [legacyTail, hcfgPtr]
    rw [htail0, ByteArray.append_empty]
    -- Unfold `legacyRecords t instr 2` into `src0` (10376 B) ++ `payer1` (10336 B).
    have hrec0 : legacyRecord t instr 0 =
        AlignedRecord.header false true false (pubkeyOfDg p.src) (pubkeyOfDg p.program) src0.lamports 40 ++
        src0.data ++ Bytes.zeros 10240 ++ Bytes.u64le (2 ^ 64 - 1) := by
      simp [legacyRecord, instr, t, t₀, Serialize.duplicateOf, src0, wordsToBytes_size,
        Bytes.alignUp, bpfAlignOfU128, maxPermittedDataIncrease]
    have hrec1 : legacyRecord t instr 1 =
        AlignedRecord.header true true false (pubkeyOfDg p.payer) Pubkey.zero payer1.lamports 0 ++
        .empty ++ Bytes.zeros 10240 ++ Bytes.u64le (2 ^ 64 - 1) := by
      simp [legacyRecord, instr, t, t₀, Serialize.duplicateOf, Serialize.indexByte, payer1,
        Bytes.alignUp, bpfAlignOfU128, maxPermittedDataIncrease]
    have hrecs : legacyRecords t instr 2 = legacyRecord t instr 0 ++ legacyRecord t instr 1 := by
      simp [legacyRecords, ByteArray.empty_append]
    have hsz0 : (legacyRecord t instr 0).size = 10376 := by
      rw [hrec0]; simp only [ByteArray.size_append, AlignedRecord.header_size, src0, wordsToBytes_size,
        zeros_size, u64le_size]
    have hsz1 : (legacyRecord t instr 1).size = 10336 := by
      rw [hrec1]; simp only [ByteArray.size_append, AlignedRecord.header_size, ByteArray.size_empty,
        zeros_size, u64le_size]
    have hszAll : (Bytes.u64le 2 ++ legacyRecords t instr 2 ++ Bytes.u64le 1 ++ instr.data ++ (pubkeyOfDg p.program).bytes).size =
        legacyLen false := by
      rw [hrecs]; simp only [ByteArray.size_append, hsz0, hsz1, u64le_size, instr,
        show (ByteArray.mk #[UInt8.ofNat amtW.toNat]).size = 1 by rfl, Pubkey.size_eq, legacyLen]; decide
    have hszAcc : instr.accounts.size = 2 := rfl
    have hszDat : instr.data.size = 1 := rfl
    rw [hszAcc, hszDat]
    apply byteArray_ext_get! (by rw [expandBytes_size]; exact hszAll)
    intro i hi
    have hiL : i < legacyLen false := by rwa [hszAll] at hi
    have hi100k : i < 100000 := Nat.lt_trans hiL (by decide)
    rw [expandBytes_get! false p.a i hiL]
    unfold expandWord legacyGaps
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx := inputIndexSpec_counter (pos := i / 8) (by simp [legacyLen] at hiL; omega)
    rw [hidx]
    -- Dispatch all segments of `Bytes.u64le 2 ++ legacyRecord 0 ++ legacyRecord 1 ++ tail`.
    have hreassoc : (Bytes.u64le 2 ++ legacyRecords t instr 2 ++ Bytes.u64le 1 ++ instr.data ++ (pubkeyOfDg p.program).bytes).get! i =
        if i < 8 then (Bytes.u64le 2).get! i
        else if i < 8 + 10376 then (legacyRecord t instr 0).get! (i - 8)
        else if i < 8 + 10376 + 10336 then (legacyRecord t instr 1).get! (i - 8 - 10376)
        else (Bytes.u64le 1 ++ instr.data ++ (pubkeyOfDg p.program).bytes).get! (i - 20720) := by
      rw [hrecs]
      simp only [ByteArray.append_assoc]
      by_cases b0 : i < 8
      · rw [get!_append_ba, u64le_size, ite_eq_left b0, ite_eq_left b0]
      · rw [get!_append_ba, u64le_size, ite_eq_right b0, ite_eq_right b0]
        by_cases b1 : i < 8 + 10376
        · rw [get!_append_ba, hsz0, ite_eq_left (by omega), ite_eq_left b1]
        · rw [get!_append_ba, hsz0, ite_eq_right (by omega), ite_eq_right b1]
          by_cases b2 : i < 8 + 10376 + 10336
          · rw [get!_append_ba, hsz1, ite_eq_left (by omega), ite_eq_left b2]
          · rw [get!_append_ba, hsz1, ite_eq_right (by omega), ite_eq_right b2]
            rw [show i - 8 - 10376 - 10336 = i - 20720 by omega]
    rw [hreassoc]
    have hsh0 : (AlignedRecord.header false true false (pubkeyOfDg p.src) (pubkeyOfDg p.program) src0.lamports 40).size = 88 :=
      AlignedRecord.header_size ..
    have hsh1 : (AlignedRecord.header true true false (pubkeyOfDg p.payer) Pubkey.zero payer1.lamports 0).size = 88 :=
      AlignedRecord.header_size ..
    have hszD0 : src0.data.size = 40 := wordsToBytes_size _ 40
    by_cases c0 : i < 8
    · rw [ite_eq_left c0, ite_eq_left (show i / 8 < 17 by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, show i / 8 = 0 by omega,
        u64le_get! 2 i c0, show (0#64 : Word).toNat = 0 from rfl, hnumAcc, Nat.mod_eq_of_lt c0]
    · by_cases c1 : i < 8 + 10376
      · rw [ite_eq_right c0, ite_eq_left c1, hrec0, record_get!, hsh0, hszD0, zeros_size]
        generalize hu : i - 8 = u
        by_cases u1 : u < 88
        · rw [ite_eq_left u1, ite_eq_left (show i / 8 < 17 by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i / 8 < 2 ^ 64)]
          rw [show src0.lamports = (p.a.getD 10 0#64).toNat from rfl,
              show (40 : Nat) = (40#64 : Word).toNat from rfl,
              header_get! false true p.src p.program (p.a.getD 10 0#64) 40#64 u u1,
              show u % 8 = i % 8 by omega]
          congr 1
          have hfl := hcntChk.flags_eq; have hown := hcntChk.owner_eq; have hdl := hcntChk.len_eq
          have hsrc := p.src_eq
          have hq : u / 8 < 11 := by omega
          rw [show i / 8 = u / 8 + 1 by omega]
          generalize u / 8 = q at hq
          rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
          · exact hfl.symm
          · rw [hsrc, headDgOf_words]; rfl
          · rw [hsrc, headDgOf_words]; rfl
          · rw [hsrc, headDgOf_words]; rfl
          · rw [hsrc, headDgOf_words]; rfl
          · rw [← hown, headDgOf_words]; rfl
          · rw [← hown, headDgOf_words]; rfl
          · rw [← hown, headDgOf_words]; rfl
          · rw [← hown, headDgOf_words]; rfl
          · rfl
          · exact hdl.symm
        · by_cases u2 : u < 88 + 40
          · rw [ite_eq_right u1, ite_eq_left u2, ite_eq_left (show i / 8 < 17 by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i / 8 < 2 ^ 64)]
            show (wordsToBytes (p.a.drop 12) 40).get! (u - 88) = _
            rw [wordsToBytes_get! _ 40 (u - 88) (by omega), show (u - 88) % 8 = i % 8 by omega]
            simp [List.getD_eq_getElem?_getD, show 12 + (u - 88) / 8 = i / 8 by omega]
          · by_cases u3 : u < 88 + 40 + 10240
            · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_left u3,
                ite_eq_right (show ¬ i / 8 < 17 by omega), ite_eq_left (show i / 8 < 17 + 1280 by omega)]
              simp only [↓reduceIte, zeros_get!, byteOfWord_zero]
            · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_right u3,
                ite_eq_right (show ¬ i / 8 < 17 by omega), ite_eq_right (show ¬ i / 8 < 17 + 1280 by omega),
                ite_eq_left (show i / 8 < 29 + 1280 by omega)]
              simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                show (i / 8 - 1280) % 2 ^ 64 = 17 by omega]
              rw [show u - 88 - 40 - 10240 = i % 8 by omega, u64le_get! (2 ^ 64 - 1) (i % 8) (by omega)]
              have hre := hcntChk.rent_eq
              simp only [show 1 + 11 + (40 + 7) / 8 = 17 by decide] at hre
              rw [hre]
      · by_cases c2 : i < 8 + 10376 + 10336
        · rw [ite_eq_right c0, ite_eq_right c1, ite_eq_left c2]
          let u := i - 8 - 10376
          change (legacyRecord t instr 1).get! u = _
          rw [hrec1, record_get!, hsh1, ByteArray.size_empty, zeros_size]
          by_cases u1 : u < 88
          · rw [ite_eq_left u1, ite_eq_right (show ¬ i / 8 < 17 by omega),
              ite_eq_right (show ¬ i / 8 < 17 + 1280 by omega), ite_eq_left (show i / 8 < 29 + 1280 by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, mod64_sub_le hi100k]
            have hhd := header_get! true true p.payer Dg.zero p.payer_lam 0#64 u u1
            rw [pubkeyOfDg_zero] at hhd
            have huMod : u % 8 = i % 8 := by
              show (i - 8 - 10376) % 8 = i % 8
              rw [Nat.sub_sub]; exact sub_mod8 (by decide) (by omega)
            rw [show payer1.lamports = p.payer_lam.toNat from rfl, show (0 : Nat) = (0#64 : Word).toNat from rfl,
              hhd, huMod]
            apply congrArg (fun w => byteOfWord w (i % 8))
            have hfl := hpayerChk.flags_eq; have hown := hpayerChk.owner_eq; have hdl := hpayerChk.len_eq
            have hq : u / 8 < 11 := by omega
            have hqi : i / 8 - 1280 = u / 8 + 18 := by
              show i / 8 - 1280 = (i - 8 - 10376) / 8 + 18; omega
            rw [hqi]
            generalize u / 8 = q at hq
            rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
            · exact hfl.symm
            · rw [hpayerEq, headDgOf_words]; rfl
            · rw [hpayerEq, headDgOf_words]; rfl
            · rw [hpayerEq, headDgOf_words]; rfl
            · rw [hpayerEq, headDgOf_words]; rfl
            · rw [← hown, headDgOf_words]; rfl
            · rw [← hown, headDgOf_words]; rfl
            · rw [← hown, headDgOf_words]; rfl
            · rw [← hown, headDgOf_words]; rfl
            · exact hpayerLam
            · exact hdl.symm
          · by_cases u2 : u < 88 + 10240
            · rw [ite_eq_right u1, ite_eq_right (show ¬ u < 88 + 0 by omega),
                ite_eq_left (show u < 88 + 0 + 10240 by omega),
                ite_eq_right (show ¬ i / 8 < 17 by omega), ite_eq_right (show ¬ i / 8 < 17 + 1280 by omega),
                ite_eq_right (show ¬ i / 8 < 29 + 1280 by omega), ite_eq_left (show i / 8 < 29 + 2 * 1280 by omega)]
              simp only [↓reduceIte, zeros_get!, byteOfWord_zero]
            · rw [ite_eq_right u1, ite_eq_right (show ¬ u < 88 + 0 by omega),
                ite_eq_right (show ¬ u < 88 + 0 + 10240 by omega),
                ite_eq_right (show ¬ i / 8 < 17 by omega), ite_eq_right (show ¬ i / 8 < 17 + 1280 by omega),
                ite_eq_right (show ¬ i / 8 < 29 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 29 + 2 * 1280 by omega)]
              simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                show (i / 8 - 2 * 1280) % 2 ^ 64 = 29 by omega]
              rw [show u - 88 - 0 - 10240 = i % 8 by omega, u64le_get! (2 ^ 64 - 1) (i % 8) (by omega)]
              have hre := hpayerChk.rent_eq
              simp only [show 18 + 11 + (0 + 7) / 8 = 29 by decide] at hre
              rw [hre]
        · -- Trailer (41 bytes starting at `8 * (30 + 2 * 1280) = 20720`).
          rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2,
            ite_eq_right (show ¬ i / 8 < 17 by omega), ite_eq_right (show ¬ i / 8 < 17 + 1280 by omega),
            ite_eq_right (show ¬ i / 8 < 29 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 29 + 2 * 1280 by omega)]
          obtain ⟨hj41, hmod, hrem, hidxEq⟩ := counter_trailer_arith c2 hiL
          rw [counter_tail_bytes amtW hamtLt p.program (i - 20720) hj41, ← htailEq]
          simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, hmod, hrem,
            List.getD_eq_getElem?_getD, List.getElem?_drop, hidxEq]
  -- Now assemble `Received`.
  refine ⟨name, [0, 1], t₀, _,
    Received.mk (tape := []) (payer := 0) List.mem_cons_self (fun _ h => nomatch h)
      (fun _ => mkStates_of_run hs henv run dep t instr sr hser hinp hreg (hbuf.trans (expandBytes_congr hspl.symm p.a)) rfl)
      ⟨⟨payer0, rfl, by show 5000 ≤ (p.payer_lam + feeW).toNat; omega,
        by show some payer1 = some { payer0 with lamports := payer0.lamports - feeW.toNat }
           simp only [payer1, payer0, hfeeVal, ← hfeeAdd, Nat.add_sub_cancel]⟩,
       fun j hj => by cases j with | zero => exact absurd rfl hj | succ k => simp [t, t₀]⟩
      ?_ ?_⟩
  · -- `before`: `stOf.before = [payer0, src0]`
    have hsrcData0 : wordsToBytes (List.drop 12 p.a) 40 = wordsToBytes (p.payer.words ++ [p.a.getD 16 0#64]) 40 := by
      apply byteArray_ext_get! (by simp [wordsToBytes_size])
      intro j hj
      have hj40 : j < 40 := by simpa [wordsToBytes_size] using hj
      rw [wordsToBytes_get! _ 40 j hj40, wordsToBytes_get! _ 40 j hj40]
      congr 1
      have hq : j / 8 < 5 := by omega
      generalize j / 8 = q at hq
      rcases q with _ | _ | _ | _ | _ | q <;> try omega
      · rw [list_drop_getD, ← hcntOwn, headDgOf_words]; rfl
      · rw [list_drop_getD, ← hcntOwn, headDgOf_words]; rfl
      · rw [list_drop_getD, ← hcntOwn, headDgOf_words]; rfl
      · rw [list_drop_getD, ← hcntOwn, headDgOf_words]; rfl
      · rw [list_drop_getD]; rfl
    have hr0 := hread.wallet (p.payer_lam + feeW).toNat
    have hr1 := hread.counter hspl (p.a.getD 10 0#64).toNat (p.a.getD 16 0#64)
    have hcntProg : p.program = p.counter_prog := by
      rw [p.program_eq, p.counter_eq, hspl]; rfl
    have ht0_0 : t₀.accounts[0]?.getD default = payer0 := rfl
    have ht0_1 : t₀.accounts[1]?.getD default = src0 := rfl
    have hitems' : run.proj.items = _ := hitemsEq
    rw [← hcntProg] at hr1
    change r.account { lamports := (p.a.getD 10 0#64).toNat, data := wordsToBytes (p.payer.words ++ [p.a.getD 16 0#64]) 40, owner := pubkeyOfDg p.program, executable := false } =
      SolanaSquared.Account.svm (p.a.getD 10 0#64).toNat none
        (wide (guestHashSpec (mem (run.p + 2#64)).2 p.program p.payer (p.a.getD 16 0#64))) at hr1
    simp only [stOf, hitems', List.filterMap, EvItem.write?, List.map, acct, name,
      show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ht0_0, ht0_1, payer0, src0, hsrcData0, hr0, hr1, wallet]
  · -- `after`: for every `s'` with `Ends st (entryBytes ...) s'`, `deserializeParameters` yields `[payer1, src1]`.
    intro s' ends
    let buf := inputOf (st.cfg 200000#64) s'
    have hbufSz : buf.size = legacyLen false := by
      show ((SbpfWordSem.readBytes _ _ _).map UInt8.ofBitVec).toArray.size = _
      simp [SbpfWordSem.readBytes, Stmt.cfg, hlenSt, hspl]
    have hmut : ∀ {j : Nat}, j < legacyLen false →
        (inputIndexSpec (BitVec.ofNat 64 (j / 8)) [17, 29]).2 = false →
        (inputIndexSpec (BitVec.ofNat 64 (j / 8)) [17, 29]).1.toNat ≠ 1 →
        (inputIndexSpec (BitVec.ofNat 64 (j / 8)) [17, 29]).1.toNat ≠ 18 →
        buf.get! j = byteOfWord (p.b.getD (inputIndexSpec (BitVec.ofNat 64 (j / 8)) [17, 29]).1.toNat 0#64) (j % 8) := by
      intro j hj hng hne1 hne18
      have hlt36 : (inputIndexSpec (BitVec.ofNat 64 (j / 8)) [17, 29]).1.toNat < 36 :=
        inputIndexSpec_counter_lt (by simp [legacyLen] at hj; omega) hng
      have he := ends_input_byte run dep (hbuf.trans (expandBytes_congr hspl.symm p.a)) henv ends
        (by rwa [hspl]) (by simpa [legacyGaps, hspl] using hng)
        (by simpa [legacyGaps, hspl] using hlt36) fun hm => ?_
      · simpa only [buf, st, b, p, joinedRun_to_bookRun, legacyGaps, hspl, Bool.false_eq_true, ↓reduceIte] using he
      · simp only [hspl, Bool.false_eq_true, ↓reduceIte, legacyGaps, List.contains_cons, List.contains_nil,
          Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm
        have hc16 : (inputIndexSpec (BitVec.ofNat 64 (j / 8)) [17, 29]).1.toNat = 16 := by
          rcases hm with h | h | h
          · exact absurd h hne1
          · exact h
          · exact absurd h hne18
        have hj16 : j / 8 = 16 :=
          inputIndexSpec_counter_eq16 (by simp [legacyLen] at hj; omega) hng hc16
        refine ⟨dictRowAt mem run.dict (mem (run.p + 4#64)).1.toNat, ?_, by rw [hj16]; exact hw0Addr⟩
        have hgo : ∀ (i m k : Nat), i ≤ k → k < i + m → dictRowAt mem run.dict k ∈ dictRowsFrom mem run.dict i m := by
          intro i m; induction m generalizing i with
          | zero => intro _ _ h; omega
          | succ m ih =>
            intro k h1 h2
            by_cases he : k = i
            · subst he; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih (i + 1) k (by omega) (by omega))
        exact hgo 0 run.n.toNat _ (Nat.zero_le _) (by omega)
    have hbufB : ∀ (pos k : Nat), k < 8 → 8 * pos + k < legacyLen false →
        (inputIndexSpec (BitVec.ofNat 64 pos) [17, 29]).2 = false →
        (inputIndexSpec (BitVec.ofNat 64 pos) [17, 29]).1.toNat ≠ 1 →
        (inputIndexSpec (BitVec.ofNat 64 pos) [17, 29]).1.toNat ≠ 18 →
        buf.get! (8 * pos + k) = byteOfWord (p.b.getD (inputIndexSpec (BitVec.ofNat 64 pos) [17, 29]).1.toNat 0#64) k := by
      intro pos k hk hlt hng h1 h18
      have := hmut hlt (by rwa [show (8 * pos + k) / 8 = pos by omega])
        (by rwa [show (8 * pos + k) / 8 = pos by omega])
        (by rwa [show (8 * pos + k) / 8 = pos by omega])
      simpa [show (8 * pos + k) / 8 = pos by omega, show (8 * pos + k) % 8 = k by omega] using this
    have habEq : ∀ c < 36, c ≠ 1 → c ≠ 16 → c ≠ 18 → p.b.getD c 0#64 = p.a.getD c 0#64 := by
      intro c hc h1 h16 h18
      have hm := p.mem_ab c (by simpa [hspl] using hc)
      rw [hm.1, hm.2.1]
      exact (hm.2.2 (by simp [hspl, h1, h16, h18])).symm
    -- Step 0 (`src0` -> `src1`) and Step 1 (`payer1` unchanged) in `Deserialize.abiV1`.
    have hs0 := abiV1Step_legacy_data (SerializeCfg.ofFeatures env.features) hcfgVas instr sr.preLens buf 0 8 #[] t
      ⟨1, 0, true, false⟩ src0 src1.data rfl rfl (array_not_contains (by decide))
      (by rw [hpreAt 0 (by show 0 < 2; decide)]; simp [legacyPreLen, instr, t, Serialize.duplicateOf])
      (by simp [src0, src1, wordsToBytes_size]) rfl rfl rfl
      (by show loadLE buf 80 8 = (p.a.getD 10 0#64).toNat
          exact loadLE_eight_word buf 80 (p.a.getD 10 0#64) fun k hk => by
            rw [show 80 + k = 8 * 10 + k by omega,
                hbufB 10 k hk (by simp [legacyLen]; omega) (by decide) (by decide) (by decide),
                inputIndexSpec_counter (by decide : 10 < 2 ^ 32)]
            simp only [show 10 < 17 by decide, ↓reduceIte, show (10#64 : Word).toNat = 10 by decide,
              habEq 10 (by decide) (by decide) (by decide) (by decide)])
      (by show loadLE buf 88 8 = src0.data.size
          have hdl := hcntChk.len_eq
          have := loadLE_eight_word buf 88 40#64 fun k hk => by
            rw [show 88 + k = 8 * 11 + k by omega,
                hbufB 11 k hk (by simp [legacyLen]; omega) (by decide) (by decide) (by decide),
                inputIndexSpec_counter (by decide : 11 < 2 ^ 32)]
            simp only [show 11 < 17 by decide, ↓reduceIte, show (11#64 : Word).toNat = 11 by decide,
              habEq 11 (by decide) (by decide) (by decide) (by decide), hdl]
          simpa [src0, wordsToBytes_size] using this)
      (by simp [src0, wordsToBytes_size, maxPermittedDataLength])
      (by simp only [AlignedRecord.dataOff, hbufSz, src0, wordsToBytes_size, legacyLen]; decide)
      (by change buf.extract 96 136 = src1.data
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, src1, wordsToBytes_size, legacyLen])
          intro j hj
          have hj40 : j < 40 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf 96 136 j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 96 + j = 8 * (12 + j / 8) + j % 8 by omega,
              hbufB (12 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_counter (by omega), ite_eq_left (by omega)])
                (by rw [inputIndexSpec_counter (by omega), ite_eq_left (by omega)]; simp [BitVec.toNat_ofNat]; omega)
                (by rw [inputIndexSpec_counter (by omega), ite_eq_left (by omega)]; simp [BitVec.toNat_ofNat]; omega),
              show src1.data = wordsToBytes (p.b.drop 12) 40 from rfl,
              wordsToBytes_get! (p.b.drop 12) 40 j hj40,
              inputIndexSpec_counter (by omega)]
          simp only [show 12 + j / 8 < 17 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            mod64_of_lt (by omega : 12 + j / 8 < 1000), list_drop_getD])
      (by change buf.extract 48 80 = (pubkeyOfDg p.program).bytes
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, Pubkey.size_eq, legacyLen])
          intro j hj
          have hj32 : j < 32 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf 48 80 j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 48 + j = 8 * (6 + j / 8) + j % 8 by omega,
              hbufB (6 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_counter (by omega), ite_eq_left (by omega)])
                (by rw [inputIndexSpec_counter (by omega), ite_eq_left (by omega)]; simp [BitVec.toNat_ofNat]; omega)
                (by rw [inputIndexSpec_counter (by omega), ite_eq_left (by omega)]; simp [BitVec.toNat_ofNat]; omega)]
          simp only [pubkeyOfDg, wordsToBytes_get! _ 32 j hj32]
          congr 1
          rw [inputIndexSpec_counter (by omega)]
          simp only [show 6 + j / 8 < 17 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            mod64_of_lt (by omega : 6 + j / 8 < 1000), habEq (6 + j / 8) (by omega) (by omega) (by omega) (by omega)]
          have hown := hcntChk.owner_eq
          have hq : j / 8 < 4 := by omega
          generalize j / 8 = q at hq
          rcases q with _ | _ | _ | _ | q <;> first | (rw [← hown, headDgOf_words]; rfl) | omega)
    let t' := t.setAccount 1 src1
    have hs1 := abiV1Step_legacy_unchanged (SerializeCfg.ofFeatures env.features) hcfgVas instr sr.preLens buf 1 10384 #[1] t'
      ⟨0, 1, true, true⟩ payer1 rfl (by rfl) (array_not_contains (by decide))
      (by rw [hpreAt 1 (by show 1 < 2; decide)]; simp [legacyPreLen, instr, t, Serialize.duplicateOf, Serialize.indexByte])
      (by show loadLE buf (10384 + 72) 8 = p.payer_lam.toNat
          exact loadLE_eight_word buf (10384 + 72) p.payer_lam fun k hk => by
            rw [show 10384 + 72 + k = 8 * (27 + 1280) + k by omega,
                hbufB (27 + 1280) k hk (by simp [legacyLen]; omega) (by decide) (by decide) (by decide),
                inputIndexSpec_counter (by decide : 27 + 1280 < 2 ^ 32)]
            simp only [show ¬ (27 + 1280 < 17) by decide, show ¬ (27 + 1280 < 17 + 1280) by decide,
              show 27 + 1280 < 29 + 1280 by decide, ↓reduceIte,
              show (BitVec.ofNat 64 (27 + 1280 - 1280)).toNat = 27 by decide,
              habEq 27 (by decide) (by decide) (by decide) (by decide), hpayerLam])
      (by show loadLE buf (10384 + 80) 8 = payer1.data.size
          have hdl := hpayerChk.len_eq
          have := loadLE_eight_word buf (10384 + 80) 0#64 fun k hk => by
            rw [show 10384 + 80 + k = 8 * (28 + 1280) + k by omega,
                hbufB (28 + 1280) k hk (by simp [legacyLen]; omega) (by decide) (by decide) (by decide),
                inputIndexSpec_counter (by decide : 28 + 1280 < 2 ^ 32)]
            simp only [show ¬ (28 + 1280 < 17) by decide, show ¬ (28 + 1280 < 17 + 1280) by decide,
              show 28 + 1280 < 29 + 1280 by decide, ↓reduceIte,
              show (BitVec.ofNat 64 (28 + 1280 - 1280)).toNat = 28 by decide,
              habEq 28 (by decide) (by decide) (by decide) (by decide), hdl]
          simpa [payer1] using this)
      (by simp [payer1, maxPermittedDataLength])
      (by simp only [AlignedRecord.dataOff, hbufSz, payer1, ByteArray.size_empty, legacyLen]; decide)
      (by change buf.extract 10472 10472 = .empty
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, legacyLen])
          intro j hj; simp at hj)
      (by change buf.extract (10384 + 40) (10384 + 72) = Pubkey.zero.bytes
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, Pubkey.size_eq, legacyLen])
          intro j hj
          have hj32 : j < 32 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf (10384 + 40) (10384 + 72) j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 10384 + 40 + j = 8 * (23 + 1280 + j / 8) + j % 8 by omega,
              hbufB (23 + 1280 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_counter (by omega)]; simp [show ¬ 23 + 1280 + j / 8 < 17 by omega, show ¬ 23 + 1280 + j / 8 < 17 + 1280 by omega, show 23 + 1280 + j / 8 < 29 + 1280 by omega])
                (by rw [inputIndexSpec_counter (by omega)]; simp [show ¬ 23 + 1280 + j / 8 < 17 by omega, show ¬ 23 + 1280 + j / 8 < 17 + 1280 by omega, show 23 + 1280 + j / 8 < 29 + 1280 by omega, BitVec.toNat_ofNat]; omega)
                (by rw [inputIndexSpec_counter (by omega)]; simp [show ¬ 23 + 1280 + j / 8 < 17 by omega, show ¬ 23 + 1280 + j / 8 < 17 + 1280 by omega, show 23 + 1280 + j / 8 < 29 + 1280 by omega, BitVec.toNat_ofNat]; omega),
              ← pubkeyOfDg_zero]
          simp only [pubkeyOfDg, wordsToBytes_get! _ 32 j hj32]
          congr 1
          rw [inputIndexSpec_counter (by omega)]
          simp only [show ¬ (23 + 1280 + j / 8 < 17) by omega, show ¬ (23 + 1280 + j / 8 < 17 + 1280) by omega,
            show 23 + 1280 + j / 8 < 29 + 1280 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            show (23 + 1280 + j / 8 - 1280) % 2 ^ 64 = 23 + j / 8 by omega,
            habEq (23 + j / 8) (by omega) (by omega) (by omega) (by omega)]
          have hown := hpayerChk.owner_eq
          have hq : j / 8 < 4 := by omega
          generalize j / 8 = q at hq
          rcases q with _ | _ | _ | _ | q <;> first | (rw [← hown, headDgOf_words]; rfl) | omega)
    have hdes : deserializeParameters (SerializeCfg.ofFeatures env.features) t instr false sr.preLens buf = (.ok (), t') := by
      unfold deserializeParameters Deserialize.abiV1
      simp only [Bool.false_eq_true, ite_false]
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      have hsz2 : instr.accounts.size = 2 := rfl
      rw [hsz2]
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        List.range'_succ, List.range'_zero, Nat.zero_add, List.forIn_cons, List.forIn_nil]
      have hstep0 : ((Deserialize.abiV1Step (SerializeCfg.ofFeatures env.features) instr sr.preLens buf 0 (8, #[])).run).run t =
          (.ok (.yield (10384, #[1])), t') := by
        simpa [src0, wordsToBytes_size, Serialize.alignUp, bpfAlignOfU128, maxPermittedDataIncrease,
          AlignedRecord.dataOff, AlignedRecord.dataLenOff, AlignedRecord.lamportsOff,
          AlignedRecord.ownerOff, AlignedRecord.keyOff, AlignedRecord.rentEpochSize, t', src1] using hs0
      have hstep1 : ((Deserialize.abiV1Step (SerializeCfg.ofFeatures env.features) instr sr.preLens buf 1 (10384, #[1])).run).run t' =
          (.ok (.yield (20720, #[1, 0])), t') := by
        simpa [payer1, Serialize.alignUp, bpfAlignOfU128, maxPermittedDataIncrease,
          AlignedRecord.dataOff, AlignedRecord.dataLenOff, AlignedRecord.lamportsOff,
          AlignedRecord.ownerOff, AlignedRecord.keyOff, AlignedRecord.rentEpochSize] using hs1
      rw [m_run_bind, m_run_bind, hstep0]; dsimp only
      rw [m_run_bind, hstep1]; dsimp only
      rw [m_run_pure]; dsimp only
      exact m_run_pure () t'
    have hret : returned env.features sr.preLens instr (st.cfg 200000#64) t s' =
        { txn := t', cu := 200000 - run.cu.toNat, result := .ok () } := by
      unfold returned
      rw [ends.exitCode, show st.exitCode = 0#64 from rfl]
      simp only [↓reduceIte]
      rw [hdes, ends.cu]; rfl
    rw [show (entryCtx env t instr sr).txn = t from rfl, hret]
    refine ⟨rfl, ?_⟩
    have hsrcData1 : wordsToBytes (List.drop 12 p.b) 40 = wordsToBytes (p.payer.words ++ [p.b.getD 16 0#64]) 40 := by
      apply byteArray_ext_get! (by simp [wordsToBytes_size])
      intro j hj
      have hj40 : j < 40 := by simpa [wordsToBytes_size] using hj
      rw [wordsToBytes_get! _ 40 j hj40, wordsToBytes_get! _ 40 j hj40]
      congr 1
      have hq : j / 8 < 5 := by omega
      generalize j / 8 = q at hq
      rcases q with _ | _ | _ | _ | _ | q <;> try omega
      · rw [list_drop_getD, habEq 12 (by decide) (by decide) (by decide) (by decide), ← hcntOwn, headDgOf_words]; rfl
      · rw [list_drop_getD, habEq 13 (by decide) (by decide) (by decide) (by decide), ← hcntOwn, headDgOf_words]; rfl
      · rw [list_drop_getD, habEq 14 (by decide) (by decide) (by decide) (by decide), ← hcntOwn, headDgOf_words]; rfl
      · rw [list_drop_getD, habEq 15 (by decide) (by decide) (by decide) (by decide), ← hcntOwn, headDgOf_words]; rfl
      · rw [list_drop_getD]; rfl
    have hr0 := hread.wallet p.payer_lam.toNat
    have hr1 := hread.counter hspl (p.a.getD 10 0#64).toNat (p.b.getD 16 0#64)
    have hcntProg : p.program = p.counter_prog := by
      rw [p.program_eq, p.counter_eq, hspl]; rfl
    have ht'_0 : t'.accounts[0]?.getD default = payer1 := rfl
    have ht'_1 : t'.accounts[1]?.getD default = src1 := rfl
    have hitems' : run.proj.items = _ := hitemsEq
    rw [← hcntProg] at hr1
    change r.account { lamports := (p.a.getD 10 0#64).toNat, data := wordsToBytes (p.payer.words ++ [p.b.getD 16 0#64]) 40, owner := pubkeyOfDg p.program, executable := false } =
      SolanaSquared.Account.svm (p.a.getD 10 0#64).toNat none
        (wide (guestHashSpec (mem (run.p + 2#64)).2 p.program p.payer (p.b.getD 16 0#64))) at hr1
    simp only [stOf, hitems', List.filterMap, EvItem.write?, List.map, writesOf, changes,
      acct, name, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ht'_0, ht'_1,
      payer1, src1, hsrcData1, hr0, hr1, wallet]

set_option maxHeartbeats 1200000 in
private theorem joinedRun_received_spl {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    {env : ExecEnv} {r : Reading} (hs : IsComp H Q sponge) (henv : LegacyEnv env)
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64))
    (hspl : run.spl = true)
    (hprogTok : run.spl = true → run.proj.program = tokenIdSpec)
    (hread : ReadsRun H r run.proj.counter_prog run.spl (mem (run.p + 2#64)).2 run.proj.payer
      (headDgOf (run.proj.a.drop 35)) ((run.proj.a.drop 45).take 11)) :
    ∃ name ws t₀ o,
      Received (compToH H) env r (stOf run.proj.tx run.proj.slot feeW run.proj.items)
        [joinedRun_to_bookRun hs run dep] name ws t₀ o := by
  let b := joinedRun_to_bookRun hs run dep
  let st := b.st
  let p := run.proj
  have hcfgVas : (SerializeCfg.ofFeatures env.features).vasAdjust = false := henv.noVas
  have hcfgPtr : (SerializeCfg.ofFeatures env.features).directAccountPointers = false := henv.noDirectPtr
  have hlenSt : st.inputLen.toNat = legacyLen run.spl := by
    show run.len.toNat = legacyLen run.spl
    rw [run.len_eq, hspl]; decide
  have hfeeVal : (feeW : Word).toNat = 5000 := by decide
  have hfeeAdd : p.payer_lam.toNat + 5000 = (p.payer_lam + feeW).toNat := by
    have := p.payer_fee_lt.2
    rw [BitVec.toNat_add, hfeeVal]
    have hl := p.payer_chk.lam_lt
    rw [← p.payer_lam_eq] at hl
    omega
  have hbr := p.branch
  simp only [hspl, ↓reduceIte] at hbr
  obtain ⟨hdecLt, hixEq, hw0Lt, hw0Addr, hw1Lt, hw1Addr, _, _, hsrcOwn,
    hsChk, hsMint, hs20, hs13, hs14, hsA, hsB,
    hdChk, hdMint, hd20, hd13, hd14, hdA, hdB,
    hmChk, hmSup, hm10, hitemsEq⟩ := hbr
  have hlenA : p.a.length = 109 := by simpa [hspl] using p.len_a
  have hlenB : p.b.length = 109 := by simpa [hspl] using p.len_b
  have hpayerChk : AccountChecked p.a 90 0 0x101ff Dg.zero := by simpa [hspl] using p.payer_chk
  have hpayerEq : p.payer = headDgOf (p.a.drop 91) := by simpa [hspl] using p.payer_eq
  have hpayerLam : p.payer_lam = p.a.getD 99 0#64 := by simpa [hspl] using p.payer_lam_eq
  have hnumAcc : p.a.getD 0 0#64 = 4#64 := by simpa [hspl] using p.num_accounts
  let amtW := (mem (run.p + 3#64)).1
  let decW := (mem (run.p + 3#64)).2
  let mintD := headDgOf (p.a.drop 35)
  let dstD := headDgOf (p.a.drop 58)
  let sData0 := (p.a.drop 12).take 21
  let sData1 := (p.b.drop 12).take 21
  let dData0 := (p.a.drop 68).take 21
  let dData1 := (p.b.drop 68).take 21
  let mData0 := (p.a.drop 45).take 11
  have htailEq : p.a.drop 102 =
      (packSpec [(8, [10#64]), packSpec [(1, [12#64]), (8, [amtW]), (1, [decW])], (32, p.program.words)]).2 := by
    have ht := p.tail_eq
    simp only [hspl, ↓reduceIte, hixEq] at ht
    have hix1 : (packSpec [(1, [12#64]), (8, [amtW]), (1, [decW])]).1 = 10 := rfl
    rwa [hix1] at ht
  let payer0 : Account := ⟨(p.payer_lam + feeW).toNat, .empty, Pubkey.zero, false⟩
  let payer1 : Account := ⟨p.payer_lam.toNat, .empty, Pubkey.zero, false⟩
  let src0 : Account := ⟨(p.a.getD 10 0#64).toNat, wordsToBytes sData0 165, pubkeyOfDg p.program, false⟩
  let src1 : Account := ⟨(p.a.getD 10 0#64).toNat, wordsToBytes sData1 165, pubkeyOfDg p.program, false⟩
  let dst0 : Account := ⟨(p.a.getD 66 0#64).toNat, wordsToBytes dData0 165, pubkeyOfDg p.program, false⟩
  let dst1 : Account := ⟨(p.a.getD 66 0#64).toNat, wordsToBytes dData1 165, pubkeyOfDg p.program, false⟩
  let mint0 : Account := ⟨(p.a.getD 43 0#64).toNat, wordsToBytes mData0 82, pubkeyOfDg p.program, false⟩
  let progAcc : Account := ⟨0, .empty, Pubkey.bpfLoader, true⟩
  let ixData : ByteArray := ByteArray.mk #[12] ++ Bytes.u64le amtW.toNat ++ ByteArray.mk #[UInt8.ofNat decW.toNat]
  let instr : InstrInfo := {
    programIdx := 4
    accounts := #[⟨1, 0, true, false⟩, ⟨3, 1, false, false⟩, ⟨2, 2, true, false⟩, ⟨0, 3, true, true⟩]
    data := ixData }
  let t₀ : TxnCtx := {
    keys := #[pubkeyOfDg p.payer, pubkeyOfDg p.src, pubkeyOfDg dstD, pubkeyOfDg mintD, pubkeyOfDg p.program]
    accounts := #[payer0, src0, dst0, mint0, progAcc]
    stack := [⟨instr, 0⟩] }
  let t : TxnCtx := { t₀ with accounts := #[payer1, src0, dst0, mint0, progAcc] }
  let name : Nat → PanZk.Zkvm.SolanaSquared.Key := fun i =>
    match i with
    | 0 => wide p.payer
    | 1 => wide p.src
    | 2 => wide dstD
    | _ => wide mintD
  have hres : Resolves t instr := by
    intro i hi _
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [instr] at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hdup2 : Serialize.duplicateOf instr.accounts 2 ⟨2, 2, true, false⟩ = none := by
    show Serialize.duplicateOf #[⟨1, 0, true, false⟩, ⟨3, 1, false, false⟩, ⟨2, 2, true, false⟩, ⟨0, 3, true, true⟩] 2 ⟨2, 2, true, false⟩ = none
    decide
  have hdup3 : Serialize.duplicateOf instr.accounts 3 ⟨0, 3, true, true⟩ = none := by
    show Serialize.duplicateOf #[⟨1, 0, true, false⟩, ⟨3, 1, false, false⟩, ⟨2, 2, true, false⟩, ⟨0, 3, true, true⟩] 3 ⟨0, 3, true, true⟩ = none
    decide
  obtain ⟨sr, hser, hinp, hreg, hbufRaw, _, hpreSz, hpreAt⟩ :=
    serialize_legacy (SerializeCfg.ofFeatures env.features) hcfgVas t instr (pubkeyOfDg p.program) (show 4 ≤ maxInstrAccounts by decide) rfl hres
  -- Prove `sr.buffer = expandBytes true p.a`.
  have hbuf : sr.buffer = expandBytes true p.a := by
    rw [hbufRaw]
    have htail0 : legacyTail (SerializeCfg.ofFeatures env.features).directAccountPointers t instr = .empty := by
      simp [legacyTail, hcfgPtr]
    rw [htail0, ByteArray.append_empty]
    have hrec0 : legacyRecord t instr 0 =
        AlignedRecord.header false true false (pubkeyOfDg p.src) (pubkeyOfDg p.program) src0.lamports 165 ++
        src0.data ++ Bytes.zeros 10243 ++ Bytes.u64le (2 ^ 64 - 1) := by
      simp [legacyRecord, instr, t, t₀, Serialize.duplicateOf, src0, wordsToBytes_size,
        Bytes.alignUp, bpfAlignOfU128, maxPermittedDataIncrease]
    have hrec1 : legacyRecord t instr 1 =
        AlignedRecord.header false false false (pubkeyOfDg mintD) (pubkeyOfDg p.program) mint0.lamports 82 ++
        mint0.data ++ Bytes.zeros 10246 ++ Bytes.u64le (2 ^ 64 - 1) := by
      simp [legacyRecord, instr, t, t₀, Serialize.duplicateOf, Serialize.indexByte, mint0, wordsToBytes_size,
        Bytes.alignUp, bpfAlignOfU128, maxPermittedDataIncrease]
    have hrec2 : legacyRecord t instr 2 =
        AlignedRecord.header false true false (pubkeyOfDg dstD) (pubkeyOfDg p.program) dst0.lamports 165 ++
        dst0.data ++ Bytes.zeros 10243 ++ Bytes.u64le (2 ^ 64 - 1) := by
      unfold legacyRecord
      have hia2 : instr.accounts.getD 2 default = ⟨2, 2, true, false⟩ := rfl
      rw [hia2]; dsimp only; rw [hdup2]
      simp [t, t₀, dst0, wordsToBytes_size, Bytes.alignUp, bpfAlignOfU128, maxPermittedDataIncrease]
    have hrec3 : legacyRecord t instr 3 =
        AlignedRecord.header true true false (pubkeyOfDg p.payer) Pubkey.zero payer1.lamports 0 ++
        .empty ++ Bytes.zeros 10240 ++ Bytes.u64le (2 ^ 64 - 1) := by
      unfold legacyRecord
      have hia3 : instr.accounts.getD 3 default = ⟨0, 3, true, true⟩ := rfl
      rw [hia3]; dsimp only; rw [hdup3]
      simp [t, t₀, payer1, Bytes.alignUp, bpfAlignOfU128, maxPermittedDataIncrease]
    have hrecs : legacyRecords t instr 4 =
        legacyRecord t instr 0 ++ legacyRecord t instr 1 ++ legacyRecord t instr 2 ++ legacyRecord t instr 3 := by
      simp [legacyRecords, ByteArray.empty_append]
    have hsz0 : (legacyRecord t instr 0).size = 10504 := by
      rw [hrec0]; simp only [ByteArray.size_append, AlignedRecord.header_size, src0, wordsToBytes_size,
        zeros_size, u64le_size]
    have hsz1 : (legacyRecord t instr 1).size = 10424 := by
      rw [hrec1]; simp only [ByteArray.size_append, AlignedRecord.header_size, mint0, wordsToBytes_size,
        zeros_size, u64le_size]
    have hsz2 : (legacyRecord t instr 2).size = 10504 := by
      rw [hrec2]; simp only [ByteArray.size_append, AlignedRecord.header_size, dst0, wordsToBytes_size,
        zeros_size, u64le_size]
    have hsz3 : (legacyRecord t instr 3).size = 10336 := by
      rw [hrec3]; simp only [ByteArray.size_append, AlignedRecord.header_size, ByteArray.size_empty,
        zeros_size, u64le_size]
    have hszIx : ixData.size = 10 := by
      simp only [ixData, ByteArray.size_append, u64le_size,
        show (ByteArray.mk #[12]).size = 1 by rfl,
        show (ByteArray.mk #[UInt8.ofNat decW.toNat]).size = 1 by rfl]
    have hszAll : (Bytes.u64le 4 ++ legacyRecords t instr 4 ++ Bytes.u64le 10 ++ ixData ++ (pubkeyOfDg p.program).bytes).size =
        legacyLen true := by
      rw [hrecs]; simp only [ByteArray.size_append, hsz0, hsz1, hsz2, hsz3, hszIx, u64le_size,
        Pubkey.size_eq, legacyLen]; decide
    have hszAcc : instr.accounts.size = 4 := rfl
    have hszDat : instr.data.size = 10 := hszIx
    rw [hszAcc, hszDat]
    change (Bytes.u64le 4 ++ legacyRecords t instr 4 ++ Bytes.u64le 10 ++ ixData ++ (pubkeyOfDg p.program).bytes) = _
    apply byteArray_ext_get! (by rw [expandBytes_size]; exact hszAll)
    intro i hi
    have hiL : i < legacyLen true := by rwa [hszAll] at hi
    have hi100k : i < 100000 := Nat.lt_trans hiL (by decide)
    rw [expandBytes_get! true p.a i hiL]
    unfold expandWord legacyGaps
    simp only [↓reduceIte]
    have hidx := inputIndexSpec_spl (pos := i / 8) (by simp [legacyLen] at hiL; omega)
    rw [hidx]
    -- Helper for padded data (165 B + 3 zero pad = 168 B = 21 words; 82 B + 6 zero pad = 88 B = 11 words).
    have hpadWord : ∀ (w : Word) (n k : Nat), w.toNat < 2 ^ (8 * n) → n ≤ k → k < 8 → byteOfWord w k = 0 := by
      intro w n k hw hnk _
      apply uint8_eq_of_toNat_eq; rw [byteOfWord_eq_div]
      have : 2 ^ (8 * n) ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.div_eq_of_lt (by omega : w.toNat < 2 ^ (8 * k))]
    -- Dispatch the 4 account records + count + trailer by byte range of `i`.
    have hreassoc : (Bytes.u64le 4 ++ legacyRecords t instr 4 ++ Bytes.u64le 10 ++ ixData ++ (pubkeyOfDg p.program).bytes).get! i =
        if i < 8 then (Bytes.u64le 4).get! i
        else if i < 8 + 10504 then (legacyRecord t instr 0).get! (i - 8)
        else if i < 8 + 10504 + 10424 then (legacyRecord t instr 1).get! (i - 8 - 10504)
        else if i < 8 + 10504 + 10424 + 10504 then (legacyRecord t instr 2).get! (i - 8 - 10504 - 10424)
        else if i < 8 + 10504 + 10424 + 10504 + 10336 then (legacyRecord t instr 3).get! (i - 8 - 10504 - 10424 - 10504)
        else (Bytes.u64le 10 ++ ixData ++ (pubkeyOfDg p.program).bytes).get! (i - 41776) := by
      rw [hrecs]
      simp only [ByteArray.append_assoc]
      by_cases b0 : i < 8
      · rw [get!_append_ba, u64le_size, ite_eq_left b0, ite_eq_left b0]
      · rw [get!_append_ba, u64le_size, ite_eq_right b0, ite_eq_right b0]
        by_cases b1 : i < 8 + 10504
        · rw [get!_append_ba, hsz0, ite_eq_left (by omega), ite_eq_left b1]
        · rw [get!_append_ba, hsz0, ite_eq_right (by omega), ite_eq_right b1]
          by_cases b2 : i < 8 + 10504 + 10424
          · rw [get!_append_ba, hsz1, ite_eq_left (by omega), ite_eq_left b2]
          · rw [get!_append_ba, hsz1, ite_eq_right (by omega), ite_eq_right b2]
            by_cases b3 : i < 8 + 10504 + 10424 + 10504
            · rw [get!_append_ba, hsz2, ite_eq_left (by omega), ite_eq_left b3]
            · rw [get!_append_ba, hsz2, ite_eq_right (by omega), ite_eq_right b3]
              by_cases b4 : i < 8 + 10504 + 10424 + 10504 + 10336
              · rw [get!_append_ba, hsz3, ite_eq_left (by omega), ite_eq_left b4]
              · rw [get!_append_ba, hsz3, ite_eq_right (by omega), ite_eq_right b4]
                rw [show i - 8 - 10504 - 10424 - 10504 - 10336 = i - 41776 by omega]
    rw [hreassoc]
    by_cases c0 : i < 8
    · rw [ite_eq_left c0, ite_eq_left (show i / 8 < 33 by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, show i / 8 = 0 by omega,
        u64le_get! 4 i c0, show (0#64 : Word).toNat = 0 from rfl, hnumAcc, Nat.mod_eq_of_lt c0]
    · by_cases c1 : i < 8 + 10504
      · -- Record 0: `src0` (offset 8, compact 1..33, gap at 33..1313)
        have hsh : (AlignedRecord.header false true false (pubkeyOfDg p.src) (pubkeyOfDg p.program) src0.lamports 165).size = 88 :=
          AlignedRecord.header_size ..
        have hsd : src0.data.size = 165 := wordsToBytes_size _ 165
        rw [ite_eq_right c0, ite_eq_left c1, hrec0, record_get!, hsh, hsd, zeros_size]
        generalize hu : i - 8 = u
        by_cases u1 : u < 88
        · rw [ite_eq_left u1, ite_eq_left (show i / 8 < 33 by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i / 8 < 2 ^ 64)]
          rw [show src0.lamports = (p.a.getD 10 0#64).toNat from rfl, show (165 : Nat) = (165#64 : Word).toNat from rfl,
            header_get! false true p.src p.program (p.a.getD 10 0#64) 165#64 u u1, show u % 8 = i % 8 by omega]
          congr 1
          have hfl := hsChk.flags_eq; have hown := hsChk.owner_eq; have hdl := hsChk.len_eq; have hsrc := p.src_eq
          have hq : u / 8 < 11 := by omega
          rw [show i / 8 = u / 8 + 1 by omega]
          generalize u / 8 = q at hq
          rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
          · exact hfl.symm
          · rw [hsrc, headDgOf_words]; rfl
          · rw [hsrc, headDgOf_words]; rfl
          · rw [hsrc, headDgOf_words]; rfl
          · rw [hsrc, headDgOf_words]; rfl
          · rw [← hown, headDgOf_words]; rfl
          · rw [← hown, headDgOf_words]; rfl
          · rw [← hown, headDgOf_words]; rfl
          · rw [← hown, headDgOf_words]; rfl
          · rfl
          · exact hdl.symm
        · by_cases u2 : u < 88 + 165
          · rw [ite_eq_right u1, ite_eq_left u2, ite_eq_left (show i / 8 < 33 by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
              mod64_of_lt (show i / 8 < 1000 by omega)]
            show (wordsToBytes sData0 165).get! (u - 88) = _
            rw [wordsToBytes_get! sData0 165 (u - 88) (by omega), show (u - 88) % 8 = i % 8 by omega]
            apply congrArg (fun w => byteOfWord w (i % 8))
            simp [sData0, List.getD_eq_getElem?_getD, List.getElem?_drop,
              show (u - 88) / 8 < 21 by omega, show 12 + (u - 88) / 8 = i / 8 by omega]
          · by_cases u3 : u < 88 + 168
            · -- Alignment padding: bytes 5..7 of compact word 32 (`sData0[20] < 2^40`).
              rw [ite_eq_right u1, ite_eq_right u2, ite_eq_left (show u < 88 + 165 + 10243 by omega),
                ite_eq_left (show i / 8 < 33 by omega)]
              simp only [Bool.false_eq_true, ↓reduceIte, zeros_get!, BitVec.toNat_ofNat,
                show i / 8 % 2 ^ 64 = 32 by omega]
              have h32 : (p.a.getD 32 0#64).toNat < 2 ^ (8 * 5) := by
                simpa [sData0, List.getD_eq_getElem?_getD, List.getElem?_take] using hs20
              exact (hpadWord (p.a.getD 32 0#64) 5 (i % 8) h32 (by omega) (by omega)).symm
            · by_cases u4 : u < 88 + 165 + 10243
              · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_left u4,
                  ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_left (show i / 8 < 33 + 1280 by omega)]
                simp only [↓reduceIte, zeros_get!, byteOfWord_zero]
              · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_right u4,
                  ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                  ite_eq_left (show i / 8 < 56 + 1280 by omega)]
                simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                  show (i / 8 - 1280) % 2 ^ 64 = 33 by omega]
                rw [show u - 88 - 165 - 10243 = i % 8 by omega, u64le_get! (2 ^ 64 - 1) (i % 8) (by omega)]
                have hre := hsChk.rent_eq; simp only [show 1 + 11 + (165 + 7) / 8 = 33 by decide] at hre
                rw [hre]
      · by_cases c2 : i < 8 + 10504 + 10424
        · -- Record 1: `mint0` (offset 10512 = 8 * (34 + 1280), compact 34..56, gap at 56..1336)
          have hsh : (AlignedRecord.header false false false (pubkeyOfDg mintD) (pubkeyOfDg p.program) mint0.lamports 82).size = 88 :=
            AlignedRecord.header_size ..
          have hsd : mint0.data.size = 82 := wordsToBytes_size _ 82
          rw [ite_eq_right c0, ite_eq_right c1, ite_eq_left c2]
          let u := i - 8 - 10504
          change (legacyRecord t instr 1).get! u = _
          rw [hrec1, record_get!, hsh, hsd, zeros_size]
          by_cases u1 : u < 88
          · rw [ite_eq_left u1, ite_eq_right (show ¬ i / 8 < 33 by omega),
              ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega), ite_eq_left (show i / 8 < 56 + 1280 by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, mod64_sub_le hi100k]
            have huMod : u % 8 = i % 8 := by
              show (i - 8 - 10504) % 8 = i % 8; rw [Nat.sub_sub]; exact sub_mod8 (by decide) (by omega)
            rw [show mint0.lamports = (p.a.getD 43 0#64).toNat from rfl, show (82 : Nat) = (82#64 : Word).toNat from rfl,
              header_get! false false mintD p.program (p.a.getD 43 0#64) 82#64 u u1, huMod]
            apply congrArg (fun w => byteOfWord w (i % 8))
            have hfl := hmChk.flags_eq; have hown := hmChk.owner_eq; have hdl := hmChk.len_eq
            have hq : u / 8 < 11 := by omega
            have hqi : i / 8 - 1280 = u / 8 + 34 := by
              show i / 8 - 1280 = (i - 8 - 10504) / 8 + 34; omega
            rw [hqi]
            generalize u / 8 = q at hq
            rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
            · exact hfl.symm
            · dsimp only [mintD]; rw [headDgOf_words]; rfl
            · dsimp only [mintD]; rw [headDgOf_words]; rfl
            · dsimp only [mintD]; rw [headDgOf_words]; rfl
            · dsimp only [mintD]; rw [headDgOf_words]; rfl
            · rw [← hown, headDgOf_words p.a (34 + 5)]; rfl
            · rw [← hown, headDgOf_words p.a (34 + 5)]; rfl
            · rw [← hown, headDgOf_words p.a (34 + 5)]; rfl
            · rw [← hown, headDgOf_words p.a (34 + 5)]; rfl
            · rfl
            · exact hdl.symm
          · by_cases u2 : u < 88 + 82
            · rw [ite_eq_right u1, ite_eq_left u2, ite_eq_right (show ¬ i / 8 < 33 by omega),
                ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega), ite_eq_left (show i / 8 < 56 + 1280 by omega)]
              simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, mod64_sub_le hi100k]
              have huMod : (u - 88) % 8 = i % 8 := by
                show (i - 8 - 10504 - 88) % 8 = i % 8
                rw [Nat.sub_sub, Nat.sub_sub]; exact sub_mod8 (by decide) (by omega)
              have hdu : u - 88 < 82 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt u1) u2
              have hq11 : (u - 88) / 8 < 11 := Nat.div_lt_of_lt_mul (Nat.lt_trans hdu (by decide : 82 < 8 * 11))
              show (wordsToBytes mData0 82).get! (u - 88) = _
              rw [wordsToBytes_get! mData0 82 (u - 88) hdu, huMod]
              apply congrArg (fun w => byteOfWord w (i % 8))
              have hqi : 45 + (u - 88) / 8 = i / 8 - 1280 := by
                show 45 + (i - 8 - 10504 - 88) / 8 = i / 8 - 1280; omega
              simp [mData0, List.getD_eq_getElem?_getD, List.getElem?_drop, hq11, hqi]
            · by_cases u3 : u < 88 + 88
              · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_left (show u < 88 + 82 + 10246 by omega),
                  ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                  ite_eq_left (show i / 8 < 56 + 1280 by omega)]
                simp only [Bool.false_eq_true, ↓reduceIte, zeros_get!, BitVec.toNat_ofNat,
                  show (i / 8 - 1280) % 2 ^ 64 = 55 by omega]
                have h55 : (p.a.getD 55 0#64).toNat < 2 ^ (8 * 2) := by
                  simpa [mData0, List.getD_eq_getElem?_getD, List.getElem?_take] using hm10
                exact (hpadWord (p.a.getD 55 0#64) 2 (i % 8) h55 (by omega) (by omega)).symm
              · by_cases u4 : u < 88 + 82 + 10246
                · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_left u4,
                    ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega), ite_eq_left (show i / 8 < 56 + 2 * 1280 by omega)]
                  simp only [↓reduceIte, zeros_get!, byteOfWord_zero]
                · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_right u4,
                    ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega),
                    ite_eq_left (show i / 8 < 89 + 2 * 1280 by omega)]
                  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                    show (i / 8 - 2 * 1280) % 2 ^ 64 = 56 by omega]
                  rw [show u - 88 - 82 - 10246 = i % 8 by omega, u64le_get! (2 ^ 64 - 1) (i % 8) (by omega)]
                  have hre := hmChk.rent_eq; simp only [show 34 + 11 + (82 + 7) / 8 = 56 by decide] at hre
                  rw [hre]
        · by_cases c3 : i < 8 + 10504 + 10424 + 10504
          · -- Record 2: `dst0` (offset 20936 = 8 * (57 + 2 * 1280), compact 57..89)
            have hsh : (AlignedRecord.header false true false (pubkeyOfDg dstD) (pubkeyOfDg p.program) dst0.lamports 165).size = 88 :=
              AlignedRecord.header_size ..
            have hsd : dst0.data.size = 165 := wordsToBytes_size _ 165
            rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
            let u := i - 8 - 10504 - 10424
            change (legacyRecord t instr 2).get! u = _
            rw [hrec2, record_get!, hsh, hsd, zeros_size]
            by_cases u1 : u < 88
            · rw [ite_eq_left u1, ite_eq_right (show ¬ i / 8 < 33 by omega),
                ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega),
                ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega), ite_eq_left (show i / 8 < 89 + 2 * 1280 by omega)]
              simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, mod64_sub_le hi100k]
              have huMod : u % 8 = i % 8 := by
                show (i - 8 - 10504 - 10424) % 8 = i % 8
                rw [Nat.sub_sub, Nat.sub_sub]; exact sub_mod8 (by decide) (by omega)
              rw [show dst0.lamports = (p.a.getD 66 0#64).toNat from rfl, show (165 : Nat) = (165#64 : Word).toNat from rfl,
                header_get! false true dstD p.program (p.a.getD 66 0#64) 165#64 u u1, huMod]
              apply congrArg (fun w => byteOfWord w (i % 8))
              have hfl := hdChk.flags_eq; have hown := hdChk.owner_eq; have hdl := hdChk.len_eq
              have hq : u / 8 < 11 := by omega
              have hqi : i / 8 - 2 * 1280 = u / 8 + 57 := by
                show i / 8 - 2 * 1280 = (i - 8 - 10504 - 10424) / 8 + 57; omega
              rw [hqi]
              generalize u / 8 = q at hq
              rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
              · exact hfl.symm
              · dsimp only [dstD]; rw [headDgOf_words]; rfl
              · dsimp only [dstD]; rw [headDgOf_words]; rfl
              · dsimp only [dstD]; rw [headDgOf_words]; rfl
              · dsimp only [dstD]; rw [headDgOf_words]; rfl
              · rw [← hown, headDgOf_words p.a (57 + 5)]; rfl
              · rw [← hown, headDgOf_words p.a (57 + 5)]; rfl
              · rw [← hown, headDgOf_words p.a (57 + 5)]; rfl
              · rw [← hown, headDgOf_words p.a (57 + 5)]; rfl
              · rfl
              · exact hdl.symm
            · by_cases u2 : u < 88 + 165
              · rw [ite_eq_right u1, ite_eq_left u2, ite_eq_right (show ¬ i / 8 < 33 by omega),
                  ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega),
                  ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega), ite_eq_left (show i / 8 < 89 + 2 * 1280 by omega)]
                simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, mod64_sub_le hi100k]
                have huMod : (u - 88) % 8 = i % 8 := by
                  show (i - 8 - 10504 - 10424 - 88) % 8 = i % 8
                  rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]; exact sub_mod8 (by decide) (by omega)
                have hdu : u - 88 < 165 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt u1) u2
                have hq21 : (u - 88) / 8 < 21 := Nat.div_lt_of_lt_mul (Nat.lt_trans hdu (by decide : 165 < 8 * 21))
                show (wordsToBytes dData0 165).get! (u - 88) = _
                rw [wordsToBytes_get! dData0 165 (u - 88) hdu, huMod]
                apply congrArg (fun w => byteOfWord w (i % 8))
                have hqi : 68 + (u - 88) / 8 = i / 8 - 2 * 1280 := by
                  show 68 + (i - 8 - 10504 - 10424 - 88) / 8 = i / 8 - 2 * 1280; omega
                simp [dData0, List.getD_eq_getElem?_getD, List.getElem?_drop, hq21, hqi]
              · by_cases u3 : u < 88 + 168
                · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_left (show u < 88 + 165 + 10243 by omega),
                    ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega),
                    ite_eq_left (show i / 8 < 89 + 2 * 1280 by omega)]
                  simp only [Bool.false_eq_true, ↓reduceIte, zeros_get!, BitVec.toNat_ofNat,
                    show (i / 8 - 2 * 1280) % 2 ^ 64 = 88 by omega]
                  have h88 : (p.a.getD 88 0#64).toNat < 2 ^ (8 * 5) := by
                    simpa [dData0, List.getD_eq_getElem?_getD, List.getElem?_take] using hd20
                  exact (hpadWord (p.a.getD 88 0#64) 5 (i % 8) h88 (by omega) (by omega)).symm
                · by_cases u4 : u < 88 + 165 + 10243
                  · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_left u4,
                      ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                      ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega),
                      ite_eq_right (show ¬ i / 8 < 89 + 2 * 1280 by omega), ite_eq_left (show i / 8 < 89 + 3 * 1280 by omega)]
                    simp only [↓reduceIte, zeros_get!, byteOfWord_zero]
                  · rw [ite_eq_right u1, ite_eq_right u2, ite_eq_right u4,
                      ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                      ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega),
                      ite_eq_right (show ¬ i / 8 < 89 + 2 * 1280 by omega), ite_eq_right (show ¬ i / 8 < 89 + 3 * 1280 by omega),
                      ite_eq_left (show i / 8 < 101 + 3 * 1280 by omega)]
                    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                      show (i / 8 - 3 * 1280) % 2 ^ 64 = 89 by omega]
                    rw [show u - 88 - 165 - 10243 = i % 8 by omega, u64le_get! (2 ^ 64 - 1) (i % 8) (by omega)]
                    have hre := hdChk.rent_eq; simp only [show 57 + 11 + (165 + 7) / 8 = 89 by decide] at hre
                    rw [hre]
          · by_cases c4 : i < 8 + 10504 + 10424 + 10504 + 10336
            · -- Record 3: `payer1` (offset 31440 = 8 * (90 + 3 * 1280), compact 90..101)
              have hsh : (AlignedRecord.header true true false (pubkeyOfDg p.payer) Pubkey.zero payer1.lamports 0).size = 88 :=
                AlignedRecord.header_size ..
              rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
              let u := i - 8 - 10504 - 10424 - 10504
              change (legacyRecord t instr 3).get! u = _
              rw [hrec3, record_get!, hsh, ByteArray.size_empty, zeros_size]
              by_cases u1 : u < 88
              · rw [ite_eq_left u1, ite_eq_right (show ¬ i / 8 < 33 by omega),
                  ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega),
                  ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega), ite_eq_right (show ¬ i / 8 < 89 + 2 * 1280 by omega),
                  ite_eq_right (show ¬ i / 8 < 89 + 3 * 1280 by omega), ite_eq_left (show i / 8 < 101 + 3 * 1280 by omega)]
                simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, mod64_sub_le hi100k]
                have hhd := header_get! true true p.payer Dg.zero p.payer_lam 0#64 u u1
                rw [pubkeyOfDg_zero] at hhd
                have huMod : u % 8 = i % 8 := by
                  show (i - 8 - 10504 - 10424 - 10504) % 8 = i % 8
                  rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]; exact sub_mod8 (by decide) (by omega)
                rw [show payer1.lamports = p.payer_lam.toNat from rfl, show (0 : Nat) = (0#64 : Word).toNat from rfl,
                  hhd, huMod]
                apply congrArg (fun w => byteOfWord w (i % 8))
                have hfl := hpayerChk.flags_eq; have hown := hpayerChk.owner_eq; have hdl := hpayerChk.len_eq
                have hq : u / 8 < 11 := by omega
                have hqi : i / 8 - 3 * 1280 = u / 8 + 90 := by
                  show i / 8 - 3 * 1280 = (i - 8 - 10504 - 10424 - 10504) / 8 + 90; omega
                rw [hqi]
                generalize u / 8 = q at hq
                rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
                · exact hfl.symm
                · rw [hpayerEq, headDgOf_words]; rfl
                · rw [hpayerEq, headDgOf_words]; rfl
                · rw [hpayerEq, headDgOf_words]; rfl
                · rw [hpayerEq, headDgOf_words]; rfl
                · rw [← hown, headDgOf_words]; rfl
                · rw [← hown, headDgOf_words]; rfl
                · rw [← hown, headDgOf_words]; rfl
                · rw [← hown, headDgOf_words]; rfl
                · exact hpayerLam
                · exact hdl.symm
              · by_cases u2 : u < 88 + 10240
                · rw [ite_eq_right u1, ite_eq_right (show ¬ u < 88 + 0 by omega),
                    ite_eq_left (show u < 88 + 0 + 10240 by omega),
                    ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 89 + 2 * 1280 by omega), ite_eq_right (show ¬ i / 8 < 89 + 3 * 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 101 + 3 * 1280 by omega), ite_eq_left (show i / 8 < 101 + 4 * 1280 by omega)]
                  simp only [↓reduceIte, zeros_get!, byteOfWord_zero]
                · rw [ite_eq_right u1, ite_eq_right (show ¬ u < 88 + 0 by omega),
                    ite_eq_right (show ¬ u < 88 + 0 + 10240 by omega),
                    ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 89 + 2 * 1280 by omega), ite_eq_right (show ¬ i / 8 < 89 + 3 * 1280 by omega),
                    ite_eq_right (show ¬ i / 8 < 101 + 3 * 1280 by omega), ite_eq_right (show ¬ i / 8 < 101 + 4 * 1280 by omega)]
                  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                    show (i / 8 - 4 * 1280) % 2 ^ 64 = 101 by omega]
                  rw [show u - 88 - 0 - 10240 = i % 8 by omega, u64le_get! (2 ^ 64 - 1) (i % 8) (by omega)]
                  have hre := hpayerChk.rent_eq; simp only [show 90 + 11 + (0 + 7) / 8 = 101 by decide] at hre
                  rw [hre]
            · -- Trailer (50 bytes starting at `41776 = 8 * (102 + 4 * 1280)`).
              rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4,
                ite_eq_right (show ¬ i / 8 < 33 by omega), ite_eq_right (show ¬ i / 8 < 33 + 1280 by omega),
                ite_eq_right (show ¬ i / 8 < 56 + 1280 by omega), ite_eq_right (show ¬ i / 8 < 56 + 2 * 1280 by omega),
                ite_eq_right (show ¬ i / 8 < 89 + 2 * 1280 by omega), ite_eq_right (show ¬ i / 8 < 89 + 3 * 1280 by omega),
                ite_eq_right (show ¬ i / 8 < 101 + 3 * 1280 by omega), ite_eq_right (show ¬ i / 8 < 101 + 4 * 1280 by omega)]
              obtain ⟨hj50, hmod, hrem, hidxEq⟩ := spl_trailer_arith c4 hiL
              rw [spl_tail_bytes amtW decW hdecLt p.program (i - 41776) hj50, ← htailEq]
              simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, hmod, hrem,
                List.getD_eq_getElem?_getD, List.getElem?_drop, hidxEq]
  -- Now assemble `Received` for SPL Token `TransferChecked`.
  have hptok : p.program = tokenIdSpec := hprogTok hspl
  refine ⟨name, [0, 1, 2, 3], t₀, _,
    Received.mk (tape := []) (payer := 0) List.mem_cons_self (fun _ h => nomatch h)
      (fun _ => mkStates_of_run hs henv run dep t instr sr hser hinp hreg (hbuf.trans (expandBytes_congr hspl.symm p.a)) rfl)
      ⟨⟨payer0, rfl, by show 5000 ≤ (p.payer_lam + feeW).toNat; omega,
        by show some payer1 = some { payer0 with lamports := payer0.lamports - feeW.toNat }
           simp only [payer1, payer0, hfeeVal, ← hfeeAdd, Nat.add_sub_cancel]⟩,
       fun j hj => by cases j with | zero => exact absurd rfl hj | succ k => simp [t, t₀]⟩
      ?_ ?_⟩
  · -- `before`: `stOf.before = [payer0, src0, dst0, mint0]`
    have hr0 := hread.wallet (p.payer_lam + feeW).toNat
    have hr1 := hread.token hspl (p.a.getD 10 0#64).toNat sData0 (p.a.getD 10 0#64).isLt (by simp [sData0, hlenA]) hsMint hs20
    have hr2 := hread.token hspl (p.a.getD 66 0#64).toNat dData0 (p.a.getD 66 0#64).isLt (by simp [dData0, hlenA]) hdMint hd20
    have hr3 : r.account { lamports := (p.a.getD 43 0#64).toNat, data := wordsToBytes mData0 82, owner := pubkeyOfDg tokenIdSpec, executable := false } =
        SolanaSquared.Account.mint (p.a.getD 43 0#64).toNat (chain H [mintD, ⟨2#64, 0#64, 0#64, 0#64⟩]).a
          (((mData0.getD 4 0#64 >>> 32) ||| (mData0.getD 5 0#64 <<< 32)).toNat)
          (wide (dataHashSpec tokenIdSpec (82, (mData0.set 4 (mData0.getD 4 0#64 &&& 0xFFFFFFFF#64)).set 5
            (mData0.getD 5 0#64 &&& 0xFFFFFFFF00000000#64)))) :=
      hread.mint_acc hspl (p.a.getD 43 0#64).toNat
        (by simp only [List.length_take, List.length_drop, show run.proj.a.length = 109 from hlenA]; decide) hm10
    have ht0_0 : t₀.accounts[0]?.getD default = payer0 := rfl
    have ht0_1 : t₀.accounts[1]?.getD default = src0 := rfl
    have ht0_2 : t₀.accounts[2]?.getD default = dst0 := rfl
    have ht0_3 : t₀.accounts[3]?.getD default = mint0 := rfl
    have hitems' : run.proj.items = _ := hitemsEq
    simp only [stOf, hitems', List.filterMap, EvItem.write?, List.map, acct, name,
      ht0_0, ht0_1, ht0_2, ht0_3, payer0, src0, dst0, mint0, hptok, hr0, hr1, hr2, hr3,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, List.cons.injEq, and_true]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · congr 2; simp [sData0, List.getD_eq_getElem?_getD, List.getElem?_drop]; rfl
    · congr 2; simp [dData0, List.getD_eq_getElem?_getD, List.getElem?_drop]; rfl
  · -- `after`: for every `s'` with `Ends st (entryBytes ...) s'`, `deserializeParameters` yields `[payer1, src1, dst1, mint0]`.
    intro s' ends
    let buf := inputOf (st.cfg 200000#64) s'
    have hbufSz : buf.size = legacyLen true := by
      show ((SbpfWordSem.readBytes _ _ _).map UInt8.ofBitVec).toArray.size = _
      simp [SbpfWordSem.readBytes, Stmt.cfg, hlenSt, hspl]
    have hbufB : ∀ (pos k : Nat), k < 8 → 8 * pos + k < legacyLen true →
        (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).2 = false →
        (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).1.toNat ∉ [1, 34, 57, 90] →
        buf.get! (8 * pos + k) = byteOfWord (p.b.getD (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).1.toNat 0#64) k := by
      intro pos k hk hlt hng hnf
      have hlt109 : (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).1.toNat < 109 :=
        inputIndexSpec_spl_lt (by simp [legacyLen] at hlt; omega) hng
      have he := ends_input_byte run dep (hbuf.trans (expandBytes_congr hspl.symm p.a)) henv ends
        (by rwa [hspl])
        (by simpa [legacyGaps, hspl, show (8 * pos + k) / 8 = pos by omega] using hng)
        (by simpa [legacyGaps, hspl, show (8 * pos + k) / 8 = pos by omega] using hlt109) fun hm => ?_
      · simpa only [buf, st, b, p, joinedRun_to_bookRun, legacyGaps, hspl, ↓reduceIte,
          show (8 * pos + k) / 8 = pos by omega, show (8 * pos + k) % 8 = k by omega] using he
      · simp only [hspl, ↓reduceIte, legacyGaps, show (8 * pos + k) / 8 = pos by omega,
          List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnf
        have hgo : ∀ (i m r : Nat), i ≤ r → r < i + m → dictRowAt mem run.dict r ∈ dictRowsFrom mem run.dict i m := by
          intro i m; induction m generalizing i with
          | zero => intro _ _ h; omega
          | succ m ih =>
            intro r h1 h2
            by_cases hr : r = i
            · subst hr; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih (i + 1) r (by omega) (by omega))
        have hcase : (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).1.toNat = 20 ∨
            (inputIndexSpec (BitVec.ofNat 64 pos) [33, 56, 89, 101]).1.toNat = 76 := by
          rcases hm with h | h | h | h | h | h
          · exact absurd h hnf.1
          · exact .inl h
          · exact absurd h hnf.2.1
          · exact absurd h hnf.2.2.1
          · exact .inr h
          · exact absurd h hnf.2.2.2
        rcases hcase with h20 | h76
        · have hp20 : pos = 20 :=
            inputIndexSpec_spl_eq20 (by simp [legacyLen] at hlt; omega) hng h20
          exact ⟨dictRowAt mem run.dict (mem (run.p + 4#64)).1.toNat, hgo 0 run.n.toNat _ (Nat.zero_le _) (by omega),
            by rw [show (8 * pos + k) / 8 = pos by omega, hp20]; exact hw0Addr⟩
        · have hp76 : pos = 76 + 2 * 1280 :=
            inputIndexSpec_spl_eq76 (by simp [legacyLen] at hlt; omega) hng h76
          exact ⟨dictRowAt mem run.dict (mem (run.p + 4#64)).2.toNat, hgo 0 run.n.toNat _ (Nat.zero_le _) (by omega),
            by rw [show (8 * pos + k) / 8 = pos by omega, hp76]; exact hw1Addr⟩
    have habEq : ∀ c < 109, c ∉ [1, 20, 34, 57, 76, 90] → p.b.getD c 0#64 = p.a.getD c 0#64 := by
      intro c hc hnc
      have hm := p.mem_ab c (by simpa [hspl] using hc)
      rw [hm.1, hm.2.1]
      have : ¬ [1, 20, 34, 57, 76, 90].contains c = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnc
        simp [hnc]
      exact (hm.2.2 (by simpa [hspl] using this)).symm
    -- Run the 4 `Deserialize.abiV1Step` calls (`src0 -> src1`, `mint0`, `dst0 -> dst1`, `payer1`).
    have hs0 := abiV1Step_legacy_data (SerializeCfg.ofFeatures env.features) hcfgVas instr sr.preLens buf 0 8 #[] t
      ⟨1, 0, true, false⟩ src0 src1.data rfl rfl (array_not_contains (by decide))
      (by rw [hpreAt 0 (by show 0 < 4; decide)]; simp [legacyPreLen, instr, t, Serialize.duplicateOf])
      (by simp [src0, src1, wordsToBytes_size]) rfl rfl rfl
      (by show loadLE buf 80 8 = (p.a.getD 10 0#64).toNat
          exact loadLE_eight_word buf 80 (p.a.getD 10 0#64) fun k hk => by
            rw [show 80 + k = 8 * 10 + k by omega,
                hbufB 10 k hk (by simp [legacyLen]; omega) (by decide) (by decide),
                inputIndexSpec_spl (by decide : 10 < 2 ^ 32)]
            simp only [show 10 < 33 by decide, ↓reduceIte, show (10#64 : Word).toNat = 10 by decide,
              habEq 10 (by decide) (by decide)])
      (by show loadLE buf 88 8 = src0.data.size
          have hdl := hsChk.len_eq
          have := loadLE_eight_word buf 88 165#64 fun k hk => by
            rw [show 88 + k = 8 * 11 + k by omega,
                hbufB 11 k hk (by simp [legacyLen]; omega) (by decide) (by decide),
                inputIndexSpec_spl (by decide : 11 < 2 ^ 32)]
            simp only [show 11 < 33 by decide, ↓reduceIte, show (11#64 : Word).toNat = 11 by decide,
              habEq 11 (by decide) (by decide), hdl]
          simpa [src0, wordsToBytes_size] using this)
      (by simp [src0, wordsToBytes_size, maxPermittedDataLength])
      (by simp only [AlignedRecord.dataOff, hbufSz, src0, wordsToBytes_size, legacyLen]; decide)
      (by change buf.extract 96 261 = src1.data
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, src1, wordsToBytes_size, legacyLen])
          intro j hj
          have hj165 : j < 165 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf 96 261 j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 96 + j = 8 * (12 + j / 8) + j % 8 by omega,
              hbufB (12 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_spl (by omega), ite_eq_left (by omega)])
                (by rw [inputIndexSpec_spl (by omega), ite_eq_left (by omega)]; simp [BitVec.toNat_ofNat]; omega),
              show src1.data = wordsToBytes sData1 165 from rfl,
              wordsToBytes_get! sData1 165 j hj165,
              inputIndexSpec_spl (by omega)]
          simp only [show 12 + j / 8 < 33 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            mod64_of_lt (by omega : 12 + j / 8 < 1000)]
          congr 1; simp [sData1, List.getD_eq_getElem?_getD, List.getElem?_drop, show j / 8 < 21 by omega])
      (by change buf.extract 48 80 = (pubkeyOfDg p.program).bytes
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, Pubkey.size_eq, legacyLen])
          intro j hj
          have hj32 : j < 32 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf 48 80 j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 48 + j = 8 * (6 + j / 8) + j % 8 by omega,
              hbufB (6 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_spl (by omega), ite_eq_left (by omega)])
                (by rw [inputIndexSpec_spl (by omega), ite_eq_left (by omega)]; simp [BitVec.toNat_ofNat]; omega)]
          simp only [pubkeyOfDg, wordsToBytes_get! _ 32 j hj32]
          congr 1
          rw [inputIndexSpec_spl (by omega)]
          simp only [show 6 + j / 8 < 33 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            mod64_of_lt (by omega : 6 + j / 8 < 1000), habEq (6 + j / 8) (by omega) (by simp; omega)]
          have hown := hsChk.owner_eq
          have hq : j / 8 < 4 := by omega
          generalize j / 8 = q at hq
          rcases q with _ | _ | _ | _ | q <;> first | (rw [← hown, headDgOf_words]; rfl) | omega)
    let t1 := t.setAccount 1 src1
    have hs1 := abiV1Step_legacy_unchanged (SerializeCfg.ofFeatures env.features) hcfgVas instr sr.preLens buf 1 10512 #[1] t1
      ⟨3, 1, false, false⟩ mint0 rfl (by rfl) (array_not_contains (by decide))
      (by rw [hpreAt 1 (by show 1 < 4; decide)]; simp [legacyPreLen, instr, t, Serialize.duplicateOf, Serialize.indexByte])
      (by show loadLE buf (10512 + 72) 8 = (p.a.getD 43 0#64).toNat
          exact loadLE_eight_word buf (10512 + 72) (p.a.getD 43 0#64) fun k hk => by
            rw [show 10512 + 72 + k = 8 * (43 + 1280) + k by omega,
                hbufB (43 + 1280) k hk (by simp [legacyLen]; omega) (by decide) (by decide),
                inputIndexSpec_spl (by decide : 43 + 1280 < 2 ^ 32)]
            simp only [show ¬ (43 + 1280 < 33) by decide, show ¬ (43 + 1280 < 33 + 1280) by decide,
              show 43 + 1280 < 56 + 1280 by decide, ↓reduceIte,
              show (BitVec.ofNat 64 (43 + 1280 - 1280)).toNat = 43 by decide,
              habEq 43 (by decide) (by decide)])
      (by show loadLE buf (10512 + 80) 8 = mint0.data.size
          have hdl := hmChk.len_eq
          have := loadLE_eight_word buf (10512 + 80) 82#64 fun k hk => by
            rw [show 10512 + 80 + k = 8 * (44 + 1280) + k by omega,
                hbufB (44 + 1280) k hk (by simp [legacyLen]; omega) (by decide) (by decide),
                inputIndexSpec_spl (by decide : 44 + 1280 < 2 ^ 32)]
            simp only [show ¬ (44 + 1280 < 33) by decide, show ¬ (44 + 1280 < 33 + 1280) by decide,
              show 44 + 1280 < 56 + 1280 by decide, ↓reduceIte,
              show (BitVec.ofNat 64 (44 + 1280 - 1280)).toNat = 44 by decide,
              habEq 44 (by decide) (by decide), hdl]
          simpa [mint0, wordsToBytes_size] using this)
      (by simp [mint0, wordsToBytes_size, maxPermittedDataLength])
      (by simp only [AlignedRecord.dataOff, hbufSz, mint0, wordsToBytes_size, legacyLen]; decide)
      (by change buf.extract (10512 + 88) (10512 + 88 + 82) = mint0.data
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, mint0, wordsToBytes_size, legacyLen])
          intro j hj
          have hj82 : j < 82 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf (10512 + 88) (10512 + 88 + 82) j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 10512 + 88 + j = 8 * (45 + 1280 + j / 8) + j % 8 by omega,
              hbufB (45 + 1280 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 45 + 1280 + j / 8 < 33 by omega, show ¬ 45 + 1280 + j / 8 < 33 + 1280 by omega, show 45 + 1280 + j / 8 < 56 + 1280 by omega])
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 45 + 1280 + j / 8 < 33 by omega, show ¬ 45 + 1280 + j / 8 < 33 + 1280 by omega, show 45 + 1280 + j / 8 < 56 + 1280 by omega, BitVec.toNat_ofNat]; omega),
              show mint0.data = wordsToBytes mData0 82 from rfl,
              wordsToBytes_get! mData0 82 j hj82,
              inputIndexSpec_spl (by omega)]
          simp only [show ¬ 45 + 1280 + j / 8 < 33 by omega, show ¬ 45 + 1280 + j / 8 < 33 + 1280 by omega,
            show 45 + 1280 + j / 8 < 56 + 1280 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            show (45 + 1280 + j / 8 - 1280) % 2 ^ 64 = 45 + j / 8 by omega,
            habEq (45 + j / 8) (by omega) (by simp; omega)]
          congr 1; simp [mData0, List.getD_eq_getElem?_getD, List.getElem?_drop, show j / 8 < 11 by omega])
      (by change buf.extract (10512 + 40) (10512 + 72) = (pubkeyOfDg p.program).bytes
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, Pubkey.size_eq, legacyLen])
          intro j hj
          have hj32 : j < 32 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf (10512 + 40) (10512 + 72) j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 10512 + 40 + j = 8 * (39 + 1280 + j / 8) + j % 8 by omega,
              hbufB (39 + 1280 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 39 + 1280 + j / 8 < 33 by omega, show ¬ 39 + 1280 + j / 8 < 33 + 1280 by omega, show 39 + 1280 + j / 8 < 56 + 1280 by omega])
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 39 + 1280 + j / 8 < 33 by omega, show ¬ 39 + 1280 + j / 8 < 33 + 1280 by omega, show 39 + 1280 + j / 8 < 56 + 1280 by omega, BitVec.toNat_ofNat]; omega)]
          simp only [pubkeyOfDg, wordsToBytes_get! _ 32 j hj32]
          congr 1
          rw [inputIndexSpec_spl (by omega)]
          simp only [show ¬ 39 + 1280 + j / 8 < 33 by omega, show ¬ 39 + 1280 + j / 8 < 33 + 1280 by omega,
            show 39 + 1280 + j / 8 < 56 + 1280 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            show (39 + 1280 + j / 8 - 1280) % 2 ^ 64 = 39 + j / 8 by omega,
            habEq (39 + j / 8) (by omega) (by simp; omega)]
          have hown := hmChk.owner_eq
          have hq : j / 8 < 4 := by omega
          generalize j / 8 = q at hq
          rcases q with _ | _ | _ | _ | q <;> first | (rw [← hown, headDgOf_words]; rfl) | omega)
    have hs2 := abiV1Step_legacy_data (SerializeCfg.ofFeatures env.features) hcfgVas instr sr.preLens buf 2 20936 #[1, 3] t1
      ⟨2, 2, true, false⟩ dst0 dst1.data rfl (by rfl) (array_not_contains (by decide))
      (by rw [hpreAt 2 (by show 2 < 4; decide)]; unfold legacyPreLen
          rw [show instr.accounts.getD 2 default = ⟨2, 2, true, false⟩ from rfl]; dsimp only; rw [hdup2]; rfl)
      (by simp [dst0, dst1, wordsToBytes_size]) rfl rfl rfl
      (by show loadLE buf (20936 + 72) 8 = (p.a.getD 66 0#64).toNat
          exact loadLE_eight_word buf (20936 + 72) (p.a.getD 66 0#64) fun k hk => by
            rw [show 20936 + 72 + k = 8 * (66 + 2 * 1280) + k by omega,
                hbufB (66 + 2 * 1280) k hk (by simp [legacyLen]; omega) (by decide) (by decide),
                inputIndexSpec_spl (by decide : 66 + 2 * 1280 < 2 ^ 32)]
            simp only [show ¬ (66 + 2 * 1280 < 33) by decide, show ¬ (66 + 2 * 1280 < 33 + 1280) by decide,
              show ¬ (66 + 2 * 1280 < 56 + 1280) by decide, show ¬ (66 + 2 * 1280 < 56 + 2 * 1280) by decide,
              show 66 + 2 * 1280 < 89 + 2 * 1280 by decide, ↓reduceIte,
              show (BitVec.ofNat 64 (66 + 2 * 1280 - 2 * 1280)).toNat = 66 by decide,
              habEq 66 (by decide) (by decide)])
      (by show loadLE buf (20936 + 80) 8 = dst0.data.size
          have hdl := hdChk.len_eq
          have := loadLE_eight_word buf (20936 + 80) 165#64 fun k hk => by
            rw [show 20936 + 80 + k = 8 * (67 + 2 * 1280) + k by omega,
                hbufB (67 + 2 * 1280) k hk (by simp [legacyLen]; omega) (by decide) (by decide),
                inputIndexSpec_spl (by decide : 67 + 2 * 1280 < 2 ^ 32)]
            simp only [show ¬ (67 + 2 * 1280 < 33) by decide, show ¬ (67 + 2 * 1280 < 33 + 1280) by decide,
              show ¬ (67 + 2 * 1280 < 56 + 1280) by decide, show ¬ (67 + 2 * 1280 < 56 + 2 * 1280) by decide,
              show 67 + 2 * 1280 < 89 + 2 * 1280 by decide, ↓reduceIte,
              show (BitVec.ofNat 64 (67 + 2 * 1280 - 2 * 1280)).toNat = 67 by decide,
              habEq 67 (by decide) (by decide), hdl]
          simpa [dst0, wordsToBytes_size] using this)
      (by simp [dst0, wordsToBytes_size, maxPermittedDataLength])
      (by simp only [AlignedRecord.dataOff, hbufSz, dst0, wordsToBytes_size, legacyLen]; decide)
      (by change buf.extract (20936 + 88) (20936 + 88 + 165) = dst1.data
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, dst1, wordsToBytes_size, legacyLen])
          intro j hj
          have hj165 : j < 165 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf (20936 + 88) (20936 + 88 + 165) j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 20936 + 88 + j = 8 * (68 + 2 * 1280 + j / 8) + j % 8 by omega,
              hbufB (68 + 2 * 1280 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 68 + 2 * 1280 + j / 8 < 33 by omega, show ¬ 68 + 2 * 1280 + j / 8 < 33 + 1280 by omega, show ¬ 68 + 2 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 68 + 2 * 1280 + j / 8 < 56 + 2 * 1280 by omega, show 68 + 2 * 1280 + j / 8 < 89 + 2 * 1280 by omega])
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 68 + 2 * 1280 + j / 8 < 33 by omega, show ¬ 68 + 2 * 1280 + j / 8 < 33 + 1280 by omega, show ¬ 68 + 2 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 68 + 2 * 1280 + j / 8 < 56 + 2 * 1280 by omega, show 68 + 2 * 1280 + j / 8 < 89 + 2 * 1280 by omega, BitVec.toNat_ofNat]; omega),
              show dst1.data = wordsToBytes dData1 165 from rfl,
              wordsToBytes_get! dData1 165 j hj165,
              inputIndexSpec_spl (by omega)]
          simp only [show ¬ 68 + 2 * 1280 + j / 8 < 33 by omega, show ¬ 68 + 2 * 1280 + j / 8 < 33 + 1280 by omega,
            show ¬ 68 + 2 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 68 + 2 * 1280 + j / 8 < 56 + 2 * 1280 by omega,
            show 68 + 2 * 1280 + j / 8 < 89 + 2 * 1280 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            show (68 + 2 * 1280 + j / 8 - 2 * 1280) % 2 ^ 64 = 68 + j / 8 by omega]
          congr 1; simp [dData1, List.getD_eq_getElem?_getD, List.getElem?_drop, show j / 8 < 21 by omega])
      (by change buf.extract (20936 + 40) (20936 + 72) = (pubkeyOfDg p.program).bytes
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, Pubkey.size_eq, legacyLen])
          intro j hj
          have hj32 : j < 32 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf (20936 + 40) (20936 + 72) j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 20936 + 40 + j = 8 * (62 + 2 * 1280 + j / 8) + j % 8 by omega,
              hbufB (62 + 2 * 1280 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 62 + 2 * 1280 + j / 8 < 33 by omega, show ¬ 62 + 2 * 1280 + j / 8 < 33 + 1280 by omega, show ¬ 62 + 2 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 62 + 2 * 1280 + j / 8 < 56 + 2 * 1280 by omega, show 62 + 2 * 1280 + j / 8 < 89 + 2 * 1280 by omega])
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 62 + 2 * 1280 + j / 8 < 33 by omega, show ¬ 62 + 2 * 1280 + j / 8 < 33 + 1280 by omega, show ¬ 62 + 2 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 62 + 2 * 1280 + j / 8 < 56 + 2 * 1280 by omega, show 62 + 2 * 1280 + j / 8 < 89 + 2 * 1280 by omega, BitVec.toNat_ofNat]; omega)]
          simp only [pubkeyOfDg, wordsToBytes_get! _ 32 j hj32]
          congr 1
          rw [inputIndexSpec_spl (by omega)]
          simp only [show ¬ 62 + 2 * 1280 + j / 8 < 33 by omega, show ¬ 62 + 2 * 1280 + j / 8 < 33 + 1280 by omega,
            show ¬ 62 + 2 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 62 + 2 * 1280 + j / 8 < 56 + 2 * 1280 by omega,
            show 62 + 2 * 1280 + j / 8 < 89 + 2 * 1280 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            show (62 + 2 * 1280 + j / 8 - 2 * 1280) % 2 ^ 64 = 62 + j / 8 by omega,
            habEq (62 + j / 8) (by omega) (by simp; omega)]
          have hown := hdChk.owner_eq
          have hq : j / 8 < 4 := by omega
          generalize j / 8 = q at hq
          rcases q with _ | _ | _ | _ | q <;> first | (rw [← hown, headDgOf_words]; rfl) | omega)
    let t2 := t1.setAccount 2 dst1
    have hs3 := abiV1Step_legacy_unchanged (SerializeCfg.ofFeatures env.features) hcfgVas instr sr.preLens buf 3 31440 #[1, 3, 2] t2
      ⟨0, 3, true, true⟩ payer1 rfl (by rfl) (array_not_contains (by decide))
      (by rw [hpreAt 3 (by show 3 < 4; decide)]; unfold legacyPreLen
          rw [show instr.accounts.getD 3 default = ⟨0, 3, true, true⟩ from rfl]; dsimp only; rw [hdup3]; rfl)
      (by show loadLE buf (31440 + 72) 8 = p.payer_lam.toNat
          exact loadLE_eight_word buf (31440 + 72) p.payer_lam fun k hk => by
            rw [show 31440 + 72 + k = 8 * (99 + 3 * 1280) + k by omega,
                hbufB (99 + 3 * 1280) k hk (by simp [legacyLen]; omega) (by decide) (by decide),
                inputIndexSpec_spl (by decide : 99 + 3 * 1280 < 2 ^ 32)]
            simp only [show ¬ (99 + 3 * 1280 < 33) by decide, show ¬ (99 + 3 * 1280 < 33 + 1280) by decide,
              show ¬ (99 + 3 * 1280 < 56 + 1280) by decide, show ¬ (99 + 3 * 1280 < 56 + 2 * 1280) by decide,
              show ¬ (99 + 3 * 1280 < 89 + 2 * 1280) by decide, show ¬ (99 + 3 * 1280 < 89 + 3 * 1280) by decide,
              show 99 + 3 * 1280 < 101 + 3 * 1280 by decide, ↓reduceIte,
              show (BitVec.ofNat 64 (99 + 3 * 1280 - 3 * 1280)).toNat = 99 by decide,
              habEq 99 (by decide) (by decide), hpayerLam])
      (by show loadLE buf (31440 + 80) 8 = payer1.data.size
          have hdl := hpayerChk.len_eq
          have := loadLE_eight_word buf (31440 + 80) 0#64 fun k hk => by
            rw [show 31440 + 80 + k = 8 * (100 + 3 * 1280) + k by omega,
                hbufB (100 + 3 * 1280) k hk (by simp [legacyLen]; omega) (by decide) (by decide),
                inputIndexSpec_spl (by decide : 100 + 3 * 1280 < 2 ^ 32)]
            simp only [show ¬ (100 + 3 * 1280 < 33) by decide, show ¬ (100 + 3 * 1280 < 33 + 1280) by decide,
              show ¬ (100 + 3 * 1280 < 56 + 1280) by decide, show ¬ (100 + 3 * 1280 < 56 + 2 * 1280) by decide,
              show ¬ (100 + 3 * 1280 < 89 + 2 * 1280) by decide, show ¬ (100 + 3 * 1280 < 89 + 3 * 1280) by decide,
              show 100 + 3 * 1280 < 101 + 3 * 1280 by decide, ↓reduceIte,
              show (BitVec.ofNat 64 (100 + 3 * 1280 - 3 * 1280)).toNat = 100 by decide,
              habEq 100 (by decide) (by decide), hdl]
          simpa [payer1] using this)
      (by simp [payer1, maxPermittedDataLength])
      (by simp only [AlignedRecord.dataOff, hbufSz, payer1, ByteArray.size_empty, legacyLen]; decide)
      (by change buf.extract 31528 31528 = .empty
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, legacyLen])
          intro j hj; simp at hj)
      (by change buf.extract (31440 + 40) (31440 + 72) = Pubkey.zero.bytes
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, Pubkey.size_eq, legacyLen])
          intro j hj
          have hj32 : j < 32 := by rw [ByteArray.size_extract] at hj; simp [hbufSz, legacyLen] at hj; omega
          rw [get!_extract_ba buf (31440 + 40) (31440 + 72) j (by rw [hbufSz]; simp [legacyLen]) (by omega),
              show 31440 + 40 + j = 8 * (95 + 3 * 1280 + j / 8) + j % 8 by omega,
              hbufB (95 + 3 * 1280 + j / 8) (j % 8) (by omega) (by simp [legacyLen]; omega)
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 95 + 3 * 1280 + j / 8 < 33 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 33 + 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 56 + 2 * 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 89 + 2 * 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 89 + 3 * 1280 by omega, show 95 + 3 * 1280 + j / 8 < 101 + 3 * 1280 by omega])
                (by rw [inputIndexSpec_spl (by omega)]; simp [show ¬ 95 + 3 * 1280 + j / 8 < 33 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 33 + 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 56 + 2 * 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 89 + 2 * 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 89 + 3 * 1280 by omega, show 95 + 3 * 1280 + j / 8 < 101 + 3 * 1280 by omega, BitVec.toNat_ofNat]; omega),
              ← pubkeyOfDg_zero]
          simp only [pubkeyOfDg, wordsToBytes_get! _ 32 j hj32]
          congr 1
          rw [inputIndexSpec_spl (by omega)]
          simp only [show ¬ 95 + 3 * 1280 + j / 8 < 33 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 33 + 1280 by omega,
            show ¬ 95 + 3 * 1280 + j / 8 < 56 + 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 56 + 2 * 1280 by omega,
            show ¬ 95 + 3 * 1280 + j / 8 < 89 + 2 * 1280 by omega, show ¬ 95 + 3 * 1280 + j / 8 < 89 + 3 * 1280 by omega,
            show 95 + 3 * 1280 + j / 8 < 101 + 3 * 1280 by omega, ↓reduceIte, BitVec.toNat_ofNat,
            show (95 + 3 * 1280 + j / 8 - 3 * 1280) % 2 ^ 64 = 95 + j / 8 by omega,
            habEq (95 + j / 8) (by omega) (by simp; omega)]
          have hown := hpayerChk.owner_eq
          have hq : j / 8 < 4 := by omega
          generalize j / 8 = q at hq
          rcases q with _ | _ | _ | _ | q <;> first | (rw [← hown, headDgOf_words]; rfl) | omega)
    have hdes : deserializeParameters (SerializeCfg.ofFeatures env.features) t instr false sr.preLens buf = (.ok (), t2) := by
      unfold deserializeParameters Deserialize.abiV1
      simp only [Bool.false_eq_true, ite_false]
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      have hsz4 : instr.accounts.size = 4 := rfl
      rw [hsz4]
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        List.range'_succ, List.range'_zero, Nat.zero_add,
        show (1 : Nat) + 1 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl, List.forIn_cons, List.forIn_nil]
      have hstep0 : ((Deserialize.abiV1Step (SerializeCfg.ofFeatures env.features) instr sr.preLens buf 0 (8, #[])).run).run t =
          (.ok (.yield (10512, #[1])), t1) := by
        simpa [src0, wordsToBytes_size, Serialize.alignUp, bpfAlignOfU128, maxPermittedDataIncrease,
          AlignedRecord.dataOff, AlignedRecord.dataLenOff, AlignedRecord.lamportsOff,
          AlignedRecord.ownerOff, AlignedRecord.keyOff, AlignedRecord.rentEpochSize, t1, src1] using hs0
      have hstep1 : ((Deserialize.abiV1Step (SerializeCfg.ofFeatures env.features) instr sr.preLens buf 1 (10512, #[1])).run).run t1 =
          (.ok (.yield (20936, #[1, 3])), t1) := by
        simpa [mint0, wordsToBytes_size, Serialize.alignUp, bpfAlignOfU128, maxPermittedDataIncrease,
          AlignedRecord.dataOff, AlignedRecord.dataLenOff, AlignedRecord.lamportsOff,
          AlignedRecord.ownerOff, AlignedRecord.keyOff, AlignedRecord.rentEpochSize] using hs1
      have hstep2 : ((Deserialize.abiV1Step (SerializeCfg.ofFeatures env.features) instr sr.preLens buf 2 (20936, #[1, 3])).run).run t1 =
          (.ok (.yield (31440, #[1, 3, 2])), t2) := by
        simpa [dst0, wordsToBytes_size, Serialize.alignUp, bpfAlignOfU128, maxPermittedDataIncrease,
          AlignedRecord.dataOff, AlignedRecord.dataLenOff, AlignedRecord.lamportsOff,
          AlignedRecord.ownerOff, AlignedRecord.keyOff, AlignedRecord.rentEpochSize, t2, dst1] using hs2
      have hstep3 : ((Deserialize.abiV1Step (SerializeCfg.ofFeatures env.features) instr sr.preLens buf 3 (31440, #[1, 3, 2])).run).run t2 =
          (.ok (.yield (41776, #[1, 3, 2, 0])), t2) := by
        simpa [payer1, Serialize.alignUp, bpfAlignOfU128, maxPermittedDataIncrease,
          AlignedRecord.dataOff, AlignedRecord.dataLenOff, AlignedRecord.lamportsOff,
          AlignedRecord.ownerOff, AlignedRecord.keyOff, AlignedRecord.rentEpochSize] using hs3
      rw [m_run_bind, m_run_bind, hstep0]; dsimp only
      rw [m_run_bind, hstep1]; dsimp only
      rw [m_run_bind, hstep2]; dsimp only
      rw [m_run_bind, hstep3]; dsimp only
      rw [m_run_pure]; dsimp only
      exact m_run_pure () t2
    have hret : returned env.features sr.preLens instr (st.cfg 200000#64) t s' =
        { txn := t2, cu := 200000 - run.cu.toNat, result := .ok () } := by
      unfold returned
      rw [ends.exitCode, show st.exitCode = 0#64 from rfl]
      simp only [↓reduceIte]
      rw [hdes, ends.cu]; rfl
    rw [show (entryCtx env t instr sr).txn = t from rfl, hret]
    refine ⟨rfl, ?_⟩
    have hsSet : sData1.set 8 0#64 = sData0.set 8 0#64 := by
      refine List.ext_getElem (by simp [sData0, sData1, hlenA, hlenB]) fun k h1 h2 => ?_
      have hk21 : k < 21 := by simpa [sData1, hlenB] using h1
      by_cases hk8 : k = 8
      · subst hk8; simp
      · simp only [List.getElem_set_ne (Ne.symm hk8), sData0, sData1, List.getElem_take, List.getElem_drop]
        have h := habEq (12 + k) (by omega) (by simp; omega)
        simpa [List.getD_eq_getElem?_getD, hlenA, hlenB, show 12 + k < 109 by omega] using h
    have hdSet : dData1.set 8 0#64 = dData0.set 8 0#64 := by
      refine List.ext_getElem (by simp [dData0, dData1, hlenA, hlenB]) fun k h1 h2 => ?_
      have hk21 : k < 21 := by simpa [dData1, hlenB] using h1
      by_cases hk8 : k = 8
      · subst hk8; simp
      · simp only [List.getElem_set_ne (Ne.symm hk8), dData0, dData1, List.getElem_take, List.getElem_drop]
        have h := habEq (68 + k) (by omega) (by simp; omega)
        simpa [List.getD_eq_getElem?_getD, hlenA, hlenB, show 68 + k < 109 by omega] using h
    have hsMint1 : headDgOf sData1 = mintD := by
      have h0 := habEq 12 (by decide) (by decide); have h1 := habEq 13 (by decide) (by decide)
      have h2 := habEq 14 (by decide) (by decide); have h3 := habEq 15 (by decide) (by decide)
      refine Eq.trans ?_ hsMint
      apply Dg.ext <;> simpa [headDgOf, sData0, sData1, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] using
        (by first | exact h0 | exact h1 | exact h2 | exact h3)
    have hdMint1 : headDgOf dData1 = mintD := by
      have h0 := habEq 68 (by decide) (by decide); have h1 := habEq 69 (by decide) (by decide)
      have h2 := habEq 70 (by decide) (by decide); have h3 := habEq 71 (by decide) (by decide)
      refine Eq.trans ?_ hdMint
      apply Dg.ext <;> simpa [headDgOf, dData0, dData1, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] using
        (by first | exact h0 | exact h1 | exact h2 | exact h3)
    have hs20_1 : (sData1.getD 20 0#64).toNat < 2 ^ 40 := by
      have h := habEq 32 (by decide) (by decide)
      have heq : sData1.getD 20 0#64 = sData0.getD 20 0#64 := by
        simpa [sData0, sData1, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] using h
      rw [heq]; exact hs20
    have hd20_1 : (dData1.getD 20 0#64).toNat < 2 ^ 40 := by
      have h := habEq 88 (by decide) (by decide)
      have heq : dData1.getD 20 0#64 = dData0.getD 20 0#64 := by
        simpa [dData0, dData1, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] using h
      rw [heq]; exact hd20
    have hr0 := hread.wallet p.payer_lam.toNat
    have hr1 := hread.token hspl (p.a.getD 10 0#64).toNat sData1 (p.a.getD 10 0#64).isLt (by simp [sData1, hlenB]) hsMint1 hs20_1
    have hr2 := hread.token hspl (p.a.getD 66 0#64).toNat dData1 (p.a.getD 66 0#64).isLt (by simp [dData1, hlenB]) hdMint1 hd20_1
    have hr3 : r.account { lamports := (p.a.getD 43 0#64).toNat, data := wordsToBytes mData0 82, owner := pubkeyOfDg tokenIdSpec, executable := false } =
        SolanaSquared.Account.mint (p.a.getD 43 0#64).toNat (chain H [mintD, ⟨2#64, 0#64, 0#64, 0#64⟩]).a
          (((mData0.getD 4 0#64 >>> 32) ||| (mData0.getD 5 0#64 <<< 32)).toNat)
          (wide (dataHashSpec tokenIdSpec (82, (mData0.set 4 (mData0.getD 4 0#64 &&& 0xFFFFFFFF#64)).set 5
            (mData0.getD 5 0#64 &&& 0xFFFFFFFF00000000#64)))) :=
      hread.mint_acc hspl (p.a.getD 43 0#64).toNat
        (by simp only [List.length_take, List.length_drop, show run.proj.a.length = 109 from hlenA]; decide) hm10
    have ht2_0 : t2.accounts[0]?.getD default = payer1 := rfl
    have ht2_1 : t2.accounts[1]?.getD default = src1 := rfl
    have ht2_2 : t2.accounts[2]?.getD default = dst1 := rfl
    have ht2_3 : t2.accounts[3]?.getD default = mint0 := rfl
    have hitems' : run.proj.items = _ := hitemsEq
    simp only [stOf, hitems', List.filterMap, EvItem.write?, List.map, writesOf, changes,
      acct, name, ht2_0, ht2_1, ht2_2, ht2_3, payer1, src1, dst1, mint0, hptok,
      hr0, hr1, hr2, hr3, hsSet, hdSet, BitVec.ofNat_toNat, BitVec.setWidth_eq, List.cons.injEq, and_true]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · congr 2; simp [sData1, List.getD_eq_getElem?_getD, List.getElem?_drop]
    · congr 2; simp [dData1, List.getD_eq_getElem?_getD, List.getElem?_drop]


/-- **Runtime receipt for a single `JoinedRun`**: builds the transaction table `(t₀, t, instr)` and
proves `Received (compToH H) env r (stOf run.proj.tx run.proj.slot feeW run.proj.items) [b] name ws t₀ o`
for the `BookRun` `b = joinedRun_to_bookRun hs run dep`. -/
theorem joinedRun_received {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {tabV0 tabV3 : Word}
    {env : ExecEnv} {r : Reading} (hs : IsComp H Q sponge) (henv : LegacyEnv env)
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64))
    (hprogTok : run.spl = true → run.proj.program = tokenIdSpec)
    (hread : ReadsRun H r run.proj.counter_prog run.spl (mem (run.p + 2#64)).2 run.proj.payer
      (headDgOf (run.proj.a.drop 35)) ((run.proj.a.drop 45).take 11)) :
    ∃ name ws t₀ o,
      Received (compToH H) env r (stOf run.proj.tx run.proj.slot feeW run.proj.items)
        [joinedRun_to_bookRun hs run dep] name ws t₀ o := by
  by_cases hspl : run.spl = false
  · exact joinedRun_received_counter hs henv run dep hspl hread
  · exact joinedRun_received_spl hs henv run dep (eq_true_of_ne_false hspl) hprogTok hread

/-! ## 8. Discharging `1..64` `Claim::Evidence` claims for `ClosingBook` region 20 -/

/-- Exact `EvItem.Hashed` lifted from `EvItem.In`. -/
private theorem evItem_hashed_of_in {H : Comp} {Q : Asked} {tx : Dg} {x : EvItem} (h : x.In H Q tx) :
    x.Hashed H Q tx := by
  cases x with
  | write k old new =>
    rcases old with _ | a
    · exact ⟨h.1, h.2.2.1, fun _ ha => by cases ha⟩
    · exact ⟨h.1, h.2.2.1, fun b hb => by cases hb; exact (h.2.2.2 a rfl).2⟩
  | call => exact h
  | exit | sent | posted => trivial

/-- Every `EvItem` emitted by `ProjectOk` satisfies `EvItem.good = true`. -/
private theorem project_items_good {H : Comp} {Q : Asked} {mem : Heap} {spl : Bool} {p dict n ret : Word}
    (pr : ProjectOk H Q mem spl p dict n ret) :
    pr.items.all EvItem.good = true := by
  have hlim : PanZk.Zkvm.SolanaSquared.Book.lim = 2 ^ 62 := rfl
  have hwallet : ∀ w : Word, w.toNat < 2 ^ 62 → goodSol (wallet w) = true := fun w hw => by
    simp [wallet, goodSol, hlim, hw, nar_wide]
  have hbr := pr.branch
  by_cases hsp : spl = false
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hbr
    obtain ⟨_, _, _, _, _, hcntChk, _, hitems⟩ := hbr
    rw [hitems]
    simp only [List.all_cons, List.all_nil, EvItem.good, Option.map_some, Option.getD_some,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    have hp1 : pr.payer_lam.toNat < 2 ^ 62 := by have := pr.payer_chk.lam_lt; rwa [← pr.payer_lam_eq] at this
    have hcntLam : (pr.a.getD 10 0#64).toNat < 2 ^ 62 := hcntChk.lam_lt
    refine ⟨⟨hwallet _ hp1, hwallet _ pr.payer_fee_lt.2⟩, ?_, ?_⟩
    · simp only [goodSol, hlim, Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem?_getD] at hcntLam ⊢
      exact ⟨hcntLam, by rw [nar_wide]⟩
    · simp only [goodSol, hlim, Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem?_getD] at hcntLam ⊢
      exact ⟨hcntLam, by rw [nar_wide]⟩
  · have hsp : spl = true := eq_true_of_ne_false hsp
    simp only [hsp, ↓reduceIte] at hbr
    obtain ⟨_, _, _, _, _, _, hposA, _, _, hsChk, _, _, _, _, hsA, hsB,
      hdChk, _, _, _, _, hdA, hdB, hmChk, hmSup, _, hitems⟩ := hbr
    rw [hitems]
    simp only [List.all_cons, List.all_nil, EvItem.good, Option.map_some, Option.getD_some,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    have hp1 : pr.payer_lam.toNat < 2 ^ 62 := by have := pr.payer_chk.lam_lt; rwa [← pr.payer_lam_eq] at this
    have hsLam : (pr.a.getD 10 0#64).toNat < 2 ^ 62 := hsChk.lam_lt
    have hdLam : (pr.a.getD 66 0#64).toNat < 2 ^ 62 := hdChk.lam_lt
    have hmLam : (pr.a.getD 43 0#64).toNat < 2 ^ 62 := hmChk.lam_lt
    have hne0 : (chain H [headDgOf (pr.a.drop 35), ⟨2#64, 0#64, 0#64, 0#64⟩]).a ≠ PanZk.Zkvm.SolanaSquared.native := by
      intro h0; rw [h0] at hposA; simp [PanZk.Zkvm.SolanaSquared.native] at hposA
    refine ⟨⟨hwallet _ hp1, hwallet _ pr.payer_fee_lt.2⟩,
      ⟨by simp only [tokens, goodSol, hlim, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hsLam, hne0⟩, hsB⟩, by rw [nar_wide]⟩,
       by simp only [tokens, goodSol, hlim, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hsLam, hne0⟩, hsA⟩, by rw [nar_wide]⟩⟩,
      ⟨by simp only [tokens, goodSol, hlim, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hdLam, hne0⟩, hdB⟩, by rw [nar_wide]⟩,
       by simp only [tokens, goodSol, hlim, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hdLam, hne0⟩, hdA⟩, by rw [nar_wide]⟩⟩,
      ⟨by simp only [goodSol, hlim, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hmLam, hne0⟩, hmSup⟩, by rw [nar_wide]⟩,
       by simp only [goodSol, hlim, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hmLam, hne0⟩, hmSup⟩, by rw [nar_wide]⟩⟩⟩

/-- Every `JoinedRun` yields a single valid, hashed `Discharge` entry under `withRuns`. -/
theorem joinedRun_discharge_ok {P : Type} {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {tabV0 tabV3 : Word} {env : ExecEnv} {r : Reading} {be : Backend P} {inst : Dg}
    (hs : IsComp H Q sponge) (henv : LegacyEnv env)
    (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3)
    (dep : DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64))
    (hprogTok : run.spl = true → run.proj.program = tokenIdSpec)
    (hread : ReadsRun H r run.proj.counter_prog run.spl (mem (run.p + 2#64)).2 run.proj.payer
      (headDgOf (run.proj.a.drop 35)) ((run.proj.a.drop 45).take 11)) :
    let d : Discharge (P ⊕ List (BookRun (compToH H))) :=
      .evidence run.proj.tx run.proj.slot feeW run.proj.items (.ordered (.inr [joinedRun_to_bookRun hs run dep]))
    Discharge.ok (H := H) (withRuns (compToH H) env r be) d = true ∧
    d.Hashed H Q inst ∧
    d.claim H inst = run.claim := by
  intro d
  have hrec := joinedRun_received hs henv run dep hprogTok hread
  have hord : orderedAs run.proj.items
      ((.ordered (.inr [joinedRun_to_bookRun hs run dep])) : Evidence (P ⊕ List (BookRun (compToH H)))) = true := by
    simp only [orderedAs, List.any_eq_true]
    exact ⟨.posted, run.proj.items_posted, rfl⟩
  have hevOk : PanZk.Zkvm.SolanaSquared.evidenceOk (withRuns (compToH H) env r be)
      (stOf run.proj.tx run.proj.slot feeW run.proj.items)
      ((.ordered (.inr [joinedRun_to_bookRun hs run dep])) : Evidence (P ⊕ List (BookRun (compToH H)))) = true := by
    classical
    simp only [PanZk.Zkvm.SolanaSquared.evidenceOk, withRuns, Sum.elim_inr, decide_eq_true_eq]
    exact hrec
  refine ⟨?_, ?_, ?_⟩
  · simp only [d, Discharge.ok, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨run.proj.items_nodup, project_items_good run.proj⟩, hord⟩, hevOk⟩
  · refine ⟨run.proj.claim_in, (fun _ _ _ _ _ h => by dsimp only [d] at h; cases h), (fun _ _ _ _ _ h x hx => ?_)⟩
    dsimp only [d] at h; cases h
    exact evItem_hashed_of_in (run.proj.items_in x hx)
  · simp only [d, Discharge.claim, Discharge.blocks, run.claim_eq, run.proj.claim_eq]

/-- **Master end-to-end runtime soundness theorem for `sbpfEvidenceBook`**:
any accepted region-24 (`entry`) run of `sbpfEvidenceBook` on `pre ++ inst` (with fuel `< 2^31 - 256`)
whose runs match certified deployed ELFs (`DeployedSparse`) and the ledger's account reading (`ReadsRun`)
discharges `1..64` ordered `Claim::Evidence` claims into `withRuns (compToH H) env r be`, directly
establishing `PanZk.Zkvm.SolanaSquared.Closing.EvidenceBatch` for `ClosingBook` region 20! -/
theorem sbpfEvidenceBook_discharges {P : Type} {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {env : ExecEnv} {r : Reading} {be : Backend P}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (henv : LegacyEnv env)
    {a0 a1 fi ret fo : Word} {pre inst : Dg} (hfi : fi.toNat + 256 < 2 ^ 31)
    (hder : BookSem sbpfEvidenceBook mem sponge ⟨24#64, a0, a1, fi, ret, fo, 0#64, pre.words ++ inst.words⟩)
    (hruns : ∀ (e : EntryOk H Q mem sponge SparseLifted (fun _ => pre) (fun _ => inst) (fun _ => recAt mem ret) ret),
      ∀ run ∈ e.runs,
        Nonempty (DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64)) ∧
        ReadsRun H r run.proj.counter_prog run.spl (mem (run.p + 2#64)).2 run.proj.payer
          (headDgOf (run.proj.a.drop 35)) ((run.proj.a.drop 45).take 11)) :
    let post := recAt mem (mem ret).1
    let count := (mem (mem ret).2).1
    ∃ bundle : List (Discharge (P ⊕ List (BookRun (compToH H)))),
      EvidenceBatch H Q (withRuns (compToH H) env r be) inst pre post count bundle := by
  have hcs : (pre.words ++ inst.words).length = 8 := by
    rcases pre with ⟨a, b, c, d⟩; rcases inst with ⟨e, f, g, h⟩; rfl
  have hdgPre : dgAt (pre.words ++ inst.words) 0 = pre := by
    rcases pre with ⟨a, b, c, d⟩; rcases inst with ⟨e, f, g, h⟩; rfl
  have hdgInst : dgAt (pre.words ++ inst.words) 4 = inst := by
    rcases pre with ⟨a, b, c, d⟩; rcases inst with ⟨e, f, g, h⟩; rfl
  obtain ⟨e⟩ := sbpfEvidenceBook_sound hs hp hcs hfi hder
  rw [hdgPre, hdgInst] at e
  have htok : ∀ run ∈ e.runs, run.spl = true → run.proj.program = tokenIdSpec := by
    intro run _ hsp
    have hp := run.proj.program_eq
    have h1 : headDgAt mem (if run.spl = true then 20#64 else 11#64) = headDgAt mem 20#64 := by
      rw [hsp]; rfl
    have hspImg : headDgOf e.splImg = headDgAt mem 20#64 := by
      rw [e.splImg_eq]; rfl
    rw [hp, h1, ← hspImg, e.spl_id]
  have hex : ∀ l : List (JoinedRun H Q mem sponge SparseLifted e.tabV0 e.tabV3),
      (∀ run ∈ l, run ∈ e.runs) →
      ∃ ds : List (Discharge (P ⊕ List (BookRun (compToH H)))),
        ds.length = l.length ∧
        (∀ d ∈ ds, ∃ tx slot fee items ev, d = .evidence tx slot fee items ev) ∧
        ds.all (Discharge.ok (H := H) (withRuns (compToH H) env r be)) = true ∧
        (∀ d ∈ ds, d.Hashed H Q inst) ∧
        ds.map (Discharge.claim H inst) = l.map (·.claim) := by
    intro l
    induction l with
    | nil =>
      intro _; exact ⟨[], rfl, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h), rfl⟩
    | cons run rest ih =>
      intro hmem
      have hrun := hmem run List.mem_cons_self
      obtain ⟨⟨dep⟩, hread⟩ := hruns e run hrun
      obtain ⟨hok, hhas, hcl⟩ := joinedRun_discharge_ok (be := be) (inst := inst) hs henv run dep (htok run hrun) hread
      obtain ⟨ds, hlen, hev, hall, hh, hmap⟩ := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
      refine ⟨.evidence run.proj.tx run.proj.slot feeW run.proj.items (.ordered (.inr [joinedRun_to_bookRun hs run dep])) :: ds,
        by simp [hlen], ?_, by simp [hok, hall], ?_, by simp [hcl, hmap]⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨_, _, _, _, _, rfl⟩
        · exact hev d hd
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hhas
        · exact hh d hd
  obtain ⟨bundle, hlen, hev, hall, hhas, hmap⟩ := hex e.runs fun _ h => h
  exact ⟨bundle, {
    positive := by rw [e.out_count]; exact e.count_pos
    bounded := by rw [e.out_count]; exact e.count_le
    size := by rw [e.out_count]; exact hlen.trans e.runs_len
    evidence := hev
    valid := hall
    asked := hhas
    hashed := by rw [hmap]; exact e.chain_in
    endAt := by rw [hmap, e.chain_eq] }⟩

/-- Pure statement semantics of `sbpfEvidenceBook` (`StateAbi { args := 4, outs := 1 }`):
attaches ONLY what a verified proof of `sbpfEvidenceBook` itself attests about its statement
spine `S` — an accepted region-24 (`entry`) run on `pre ++ inst` returning `(settled, count)`
under fuel `< 2 ^ 31 - 256` (discharged at `hslots` by the descriptor's fixed fuel word
`2 ^ 29` on the host) — with ZERO external runtime/ELF/reading assumptions smuggled in. -/
def BookSays (sponge : SpongeRel) (S : Nat → Word) : Prop :=
  ∃ (mem : Heap) (a0 a1 fi ret fo : Word),
    fi.toNat + 256 < 2 ^ 31 ∧
    BookSem sbpfEvidenceBook mem sponge
      ⟨24#64, a0, a1, fi, ret, fo, 0#64,
        (dgS S (nameWords + preAt)).words ++ (dgS S (nameWords + instAt)).words⟩ ∧
    recAt mem (mem ret).1 = dgS S (nameWords + settledAt) ∧
    (mem (mem ret).2).1 = S (nameWords + outsAt)

/-- Every accepted region-24 (`entry`) run of `sbpfEvidenceBook` on an 8-word carry (`pre ++ inst`)
with fuel `< 2 ^ 31 - 256` satisfies `BookSays` at the canonical closing statement `statementAt`. -/
theorem bookSays_of_run {mem : Heap} {sponge : SpongeRel} {rec : SRec}
    (hder : BookSem sbpfEvidenceBook mem sponge rec)
    (hreg : rec.region = 24#64) (hok : rec.status = 0#64)
    (hcs : rec.carry.length = 8) (hfi : rec.fuelIn.toNat + 256 < 2 ^ 31) :
    BookSays sponge (PanZk.Zkvm.SolanaSquared.Closing.statementAt
      (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) [(mem (mem rec.ret).2).1]) := by
  cases rec with
  | mk reg a0 a1 fi ret fo st cs =>
    dsimp only at hreg hok hcs hfi
    subst hreg; subst hok
    have hcarry : cs = (dgAt cs 0).words ++ (dgAt cs 4).words := by
      rcases cs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [dgAt, Dg.words] at hcs ⊢
    refine ⟨mem, a0, a1, fi, ret, fo, hfi, ?_, ?_, rfl⟩
    · have hpre : dgS (PanZk.Zkvm.SolanaSquared.Closing.statementAt
          (dgAt cs 4) (dgAt cs 0) (recAt mem (mem ret).1) [(mem (mem ret).2).1])
          (nameWords + preAt) = dgAt cs 0 := by
        apply Dg.ext <;> rfl
      have hinst : dgS (PanZk.Zkvm.SolanaSquared.Closing.statementAt
          (dgAt cs 4) (dgAt cs 0) (recAt mem (mem ret).1) [(mem (mem ret).2).1])
          (nameWords + instAt) = dgAt cs 4 := by
        apply Dg.ext <;> rfl
      rw [hpre, hinst, ← hcarry]
      exact hder
    · apply Dg.ext <;> rfl

/-! ## 8b. Constructive marks-aware account reading (`readingOf`) -/

/-- Read `k` little-endian 64-bit words from `b` (zero-padded beyond `b.size`). -/
def bytesToWords (b : ByteArray) (k : Nat) : List Word :=
  (List.range k).map fun j => BitVec.ofNat 64 (Svm.loadLE b (8 * j) 8)

/-- Convert a 32-byte `Pubkey` to its 4-word `Dg`. -/
def dgOfPubkey (pk : Pubkey) : Dg :=
  headDgOf (bytesToWords pk.bytes 4)

theorem bytesToWords_length (b : ByteArray) (k : Nat) : (bytesToWords b k).length = k := by
  simp [bytesToWords]

theorem bytesToWords_getD (b : ByteArray) (k j : Nat) (hj : j < k) :
    (bytesToWords b k).getD j 0#64 = BitVec.ofNat 64 (Svm.loadLE b (8 * j) 8) := by
  simp [bytesToWords, List.getD_eq_getElem?_getD, hj]

theorem wordsToBytes_get!_ge (ws : List Word) (len i : Nat) (hi : len ≤ i) :
    (wordsToBytes ws len).get! i = 0 := by
  show (wordsToBytes ws len).data[i]! = 0
  rw [getElem!_neg _ _ (by simp [wordsToBytes]; omega)]; rfl

theorem loadLE_wordsToBytes_full (ws : List Word) (len j : Nat) (hj : 8 * j + 8 ≤ len) :
    Svm.loadLE (wordsToBytes ws len) (8 * j) 8 = (ws.getD j 0#64).toNat := by
  apply loadLE_eight_word
  intro k hk
  rw [wordsToBytes_get! ws len (8 * j + k) (by omega),
    show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]

theorem loadLE_wordsToBytes_tail (ws : List Word) (len j r : Nat)
    (hr : 0 < r) (hr8 : r < 8) (hlen : len = 8 * j + r)
    (hsmall : (ws.getD j 0#64).toNat < 2 ^ (8 * r)) :
    Svm.loadLE (wordsToBytes ws len) (8 * j) 8 = (ws.getD j 0#64).toNat := by
  apply loadLE_eight_word
  intro k hk
  by_cases hkr : k < r
  · rw [wordsToBytes_get! ws len (8 * j + k) (by omega),
      show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
  · rw [wordsToBytes_get!_ge ws len (8 * j + k) (by omega)]
    apply uint8_eq_of_toNat_eq
    rw [byteOfWord_eq_div]
    have hle : 2 ^ (8 * r) ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega : (ws.getD j 0#64).toNat < 2 ^ (8 * k))]; rfl

theorem bytesToWords_wordsToBytes (ws : List Word) (len k : Nat)
    (hlen : ws.length = k) (hk : (len + 7) / 8 = k)
    (htail : len % 8 ≠ 0 → (ws.getD (k - 1) 0#64).toNat < 2 ^ (8 * (len % 8))) :
    bytesToWords (wordsToBytes ws len) k = ws := by
  refine List.ext_getElem (by rw [bytesToWords_length, hlen]) fun j h1 h2 => ?_
  have hjk : j < k := by rw [bytesToWords_length] at h1; exact h1
  have hget : (bytesToWords (wordsToBytes ws len) k)[j] =
      BitVec.ofNat 64 (Svm.loadLE (wordsToBytes ws len) (8 * j) 8) := by
    simp [bytesToWords]
  rw [hget]
  have hwj : ws.getD j 0#64 = ws[j] := by simp [List.getD_eq_getElem?_getD, h2]
  by_cases hfull : 8 * j + 8 ≤ len
  · rw [loadLE_wordsToBytes_full ws len j hfull, hwj, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have hrem : len % 8 ≠ 0 := by omega
    have hjlast : j = k - 1 := by omega
    rw [loadLE_wordsToBytes_tail ws len j (len % 8) (by omega) (by omega) (by omega) (hjlast ▸ htail hrem),
      hwj, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dgOfPubkey_pubkeyOfDg (d : Dg) : dgOfPubkey (pubkeyOfDg d) = d := by
  have hbw : bytesToWords (pubkeyOfDg d).bytes 4 = d.words :=
    bytesToWords_wordsToBytes d.words 32 4 (by rcases d with ⟨_, _, _, _⟩; rfl) (by decide) (fun h => absurd rfl h)
  unfold dgOfPubkey
  rw [hbw]
  rcases d with ⟨_, _, _, _⟩; rfl

theorem dgOfPubkey_zero : dgOfPubkey Pubkey.zero = Dg.zero := by
  rw [← pubkeyOfDg_zero, dgOfPubkey_pubkeyOfDg]

theorem pubkeyOfDg_inj {a b : Dg} (h : pubkeyOfDg a = pubkeyOfDg b) : a = b := by
  have := congrArg dgOfPubkey h
  rwa [dgOfPubkey_pubkeyOfDg, dgOfPubkey_pubkeyOfDg] at this

/-- Concrete, constructive marks-aware `Reading` matching Rust `step_account_of(a, &aside.marks)`:
- 40-byte counter accounts of `counterProg` are hashed with `solana-squared.guest/v1` under `mark`;
- 165-byte SPL Token accounts carry `asset = (chain H [mintInData, ⟨2,0,0,0⟩]).a` and zero out
  the amount word in `solana-squared.account/v1`;
- 82-byte SPL Mint accounts carry `mint = (chain H [mint, ⟨2,0,0,0⟩]).a` and zero out the supply
  bytes in `solana-squared.account/v1`;
- every other account (including empty System wallets, via `dataHash_empty`) is hashed
  with `solana-squared.account/v1` over its `(owner, executable, data)`. -/
def readingOf (H : Comp) (counterProg : Dg) (mark : Word) (mint : Dg) : Reading where
  digest a :=
    if a.owner == pubkeyOfDg counterProg && a.data.size == 40 then
      let ws := bytesToWords a.data 5
      wide (guestHashSpec mark counterProg (headDgOf ws) (ws.getD 4 0#64))
    else if a.owner == pubkeyOfDg tokenIdSpec && a.data.size == 165 then
      let ws := bytesToWords a.data 21
      wide (dataHashSpec tokenIdSpec (165, ws.set 8 0#64))
    else if a.owner == pubkeyOfDg tokenIdSpec && a.data.size == 82 then
      let ws := bytesToWords a.data 11
      let mZero := (ws.set 4 (ws.getD 4 0#64 &&& 0xffffffff#64)).set 5 (ws.getD 5 0#64 &&& 0xffffffff00000000#64)
      wide (dataHashSpec tokenIdSpec (82, mZero))
    else
      let ws := bytesToWords a.data ((a.data.size + 7) / 8)
      wide (headDgOf (framedSpec "solana-squared.account/v1"
        [(32, (dgOfPubkey a.owner).words), (1, [if a.executable then 1#64 else 0#64]), (a.data.size, ws)]))
  asset a :=
    if a.owner == pubkeyOfDg counterProg && a.data.size == 40 then none
    else if a.owner == pubkeyOfDg tokenIdSpec && a.data.size == 165 then
      let ws := bytesToWords a.data 21
      some (chain H [headDgOf ws, ⟨2#64, 0#64, 0#64, 0#64⟩]).a
    else none
  mint a :=
    if a.owner == pubkeyOfDg counterProg && a.data.size == 40 then none
    else if a.owner == pubkeyOfDg tokenIdSpec && a.data.size == 165 then none
    else if a.owner == pubkeyOfDg tokenIdSpec && a.data.size == 82 then
      some (chain H [mint, ⟨2#64, 0#64, 0#64, 0#64⟩]).a
    else none
  blind _ _ := ⟨rfl, rfl, rfl⟩

private theorem tokenBalance_wordsToBytes (l : Nat) (ws : List Word) (own : Pubkey) (ex : Bool)
    (_hlen : ws.length = 21) :
    tokenBalance ⟨l, wordsToBytes ws 165, own, ex⟩ = ws.getD 8 0#64 := by
  unfold tokenBalance
  exact readU64LE_eight_word (wordsToBytes ws 165) 64 (ws.getD 8 0#64) (fun k hk => by
    rw [wordsToBytes_get! ws 165 (64 + k) (by omega),
      show (64 + k) / 8 = 8 by omega, show (64 + k) % 8 = k by omega])

/-- `readingOf` constructively satisfies `ReadsRun` for every run layout, eliminating `ReadsRun`
as an external premise. -/
theorem readingOf_readsRun (H : Comp) (counterProg : Dg)
    (_hcpTok : counterProg ≠ tokenIdSpec) (_hcpZero : counterProg ≠ Dg.zero)
    (spl : Bool) (mark : Word) (payer mint : Dg) (mData : List Word) :
    ReadsRun H (readingOf H counterProg mark mint) counterProg spl mark payer mint mData where
  wallet l := by
    have h0 : (ByteArray.empty).size = 0 := rfl
    have hbw0 : bytesToWords ByteArray.empty 0 = [] := rfl
    unfold Reading.account readingOf
    simp only [h0, hbw0, show ((0 : Nat) == 40) = false by decide, show ((0 : Nat) == 165) = false by decide,
      show ((0 : Nat) == 82) = false by decide, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
      dgOfPubkey_zero, Option.map_none]
    have hempty : headDgOf (framedSpec "solana-squared.account/v1" [(32, Dg.zero.words), (1, [0#64]), (0, [])]) = emptyData :=
      dataHash_empty
    rw [hempty]
  counter _ l val := by
    have hsz : (wordsToBytes (payer.words ++ [val]) 40).size = 40 := wordsToBytes_size _ 40
    have hbw : bytesToWords (wordsToBytes (payer.words ++ [val]) 40) 5 = payer.words ++ [val] :=
      bytesToWords_wordsToBytes (payer.words ++ [val]) 40 5 (by rcases payer with ⟨_, _, _, _⟩; rfl) (by decide) (fun h => absurd rfl h)
    have hhead : headDgOf (payer.words ++ [val]) = payer := by rcases payer with ⟨_, _, _, _⟩; rfl
    have hval : (payer.words ++ [val]).getD 4 0#64 = val := by rcases payer with ⟨_, _, _, _⟩; rfl
    unfold Reading.account readingOf
    simp only [hsz, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_none, hbw, hhead, hval]
  token _ l ws hl hlen hmint h20 := by
    have hsz : (wordsToBytes ws 165).size = 165 := wordsToBytes_size _ 165
    have hbw : bytesToWords (wordsToBytes ws 165) 21 = ws :=
      bytesToWords_wordsToBytes ws 165 21 hlen (by decide) (fun _ => h20)
    have htb : tokenBalance ⟨l, wordsToBytes ws 165, pubkeyOfDg tokenIdSpec, false⟩ = ws.getD 8 0#64 :=
      tokenBalance_wordsToBytes l ws (pubkeyOfDg tokenIdSpec) false hlen
    unfold Reading.account readingOf
    simp only [hsz, show ((165 : Nat) == 40) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Bool.and_self, hbw, hmint, htb, tokens, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    rfl
  mint_acc _ l hmLen hm10 := by
    have hsz : (wordsToBytes mData 82).size = 82 := wordsToBytes_size _ 82
    have hbw : bytesToWords (wordsToBytes mData 82) 11 = mData :=
      bytesToWords_wordsToBytes mData 82 11 hmLen (by decide) (fun _ => hm10)
    have hsup : mintSupply ⟨l, wordsToBytes mData 82, pubkeyOfDg tokenIdSpec, false⟩ =
        ((mData.getD 4 0#64 >>> 32) ||| (mData.getD 5 0#64 <<< 32)).toNat :=
      mintSupply_wordsToBytes mData
    unfold Reading.account readingOf
    simp only [hsz, show ((82 : Nat) == 40) = false by decide, show ((82 : Nat) == 165) = false by decide,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, hbw, hsup]

/-! ## 8c. Marks-aware backend (`withMarkedRuns`), mint-key binding, and standalone `applyAll_markedRan` -/

/-- Every `.mint` account appearing before or after in `sv` sits at address `wide mint`,
so `readingOf`'s `mint` parameter always matches the 82-byte mint account's own key. -/
def MintWritesNamed (mint : Dg) (sv : SvmStatement) : Prop :=
  (∀ x ∈ sv.before, ∀ lam a sup dg, x.2 = some (.mint lam a sup dg) → x.1 = wide mint) ∧
  (∀ x ∈ sv.after, ∀ lam a sup dg, x.2 = .mint lam a sup dg → x.1 = wide mint)

open Classical in
/-- `be`, with executions of the sBPF book as evidence of runs, where each transaction's accounts
are read under the concrete marks-aware reading `readingOf H counterProg mark mint` for that run's
departure mark and mint key (with every `.mint` write tied to `wide mint` via `MintWritesNamed`). -/
noncomputable def withMarkedRuns {P : Type} (H : Comp) (env : ExecEnv) (counterProg : Dg)
    (be : Backend P) : Backend (P ⊕ List (BookRun (compToH H))) where
  builtin st p := p.elim (be.builtin st) fun _ => false
  bytecode st p := p.elim (fun _ => false) fun runs =>
    decide (∃ mark mint name ws t₀ o, MintWritesNamed mint st ∧
      Received (compToH H) env (readingOf H counterProg mark mint) st runs name ws t₀ o)
  ordered st p := p.elim (fun _ => false) fun runs =>
    decide (∃ mark mint name ws t₀ o, MintWritesNamed mint st ∧
      Received (compToH H) env (readingOf H counterProg mark mint) st runs name ws t₀ o)
  leg vk st p := p.elim (be.leg vk st) fun _ => false
  handover vk tx k n next p := p.elim (be.handover vk tx k n next) fun _ => false
  floor f vk p := p.elim (be.floor f vk) fun _ => false
  stuck r d p := p.elim (be.stuck r d) fun _ => false

theorem withMarkedRuns_sigs {P : Type} {H : Comp} {Q : Asked} {env : ExecEnv} {counterProg : Dg}
    {be : Backend P} {inst : Dg} (h : PanZk.Zkvm.SolanaSquared.Book.TakesSigs H Q be inst) :
    PanZk.Zkvm.SolanaSquared.Book.TakesSigs H Q (withMarkedRuns H env counterProg be) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path few still ok :=
    let ⟨p, hp⟩ := h.leg tx key com d0 a d1 before vk nonce slot u ps path few still ok
    ⟨.inl p, hp⟩
  change vk key next n ps path few hu ok :=
    let ⟨p, hp⟩ := h.change vk key next n ps path few hu ok
    ⟨.inl p, hp⟩

/-- What the evidence `runs` for the writes of `e` at state `m` says under `withMarkedRuns`:
for some departure `mark` and mint key `mint` tied to any `.mint` writes in `statementOf m e`,
the runtime's execution succeeded and left the written accounts under `readingOf H counterProg mark mint`. -/
def MarkedRan {P : Type} (H : Comp) (env : ExecEnv) (counterProg : Dg) (m : L2State)
    (e : Exec (P ⊕ List (BookRun (compToH H)))) (runs : List (BookRun (compToH H))) : Prop :=
  ∃ mark mint, MintWritesNamed mint (statementOf m e) ∧
    Ran env (readingOf H counterProg mark mint) m e runs

/-- Every sufficient sub-bundle for this run's marks-aware receipt contains a hash clash. -/
def MarkedRequiredClash (H : Comp) (env : ExecEnv) (counterProg : Dg)
    (sv : SvmStatement) (runs : List (BookRun (compToH H))) : Prop :=
  ∃ mark mint, MintWritesNamed mint sv ∧
    RequiredClash env (readingOf H counterProg mark mint) sv runs

theorem applied_bytecode_is_markedRun {P : Type} {cfg : Config} {H : Comp} {env : ExecEnv}
    {counterProg : Dg} {be : Backend P} {s s' : L2State}
    {e : Exec (P ⊕ List (BookRun (compToH H)))} {runs : List (BookRun (compToH H))}
    (ev : e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs))
    (some_ : e.writes ≠ [])
    (h : PanZk.Zkvm.SolanaSquared.apply cfg (withMarkedRuns H env counterProg be) s (.exec e) = some s') :
    MarkedRan H env counterProg s e runs ∨
      MarkedRequiredClash H env counterProg (statementOf s e) runs := by
  obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears h).2
  have acc := evid.resolve_left some_
  have hdec : ∃ mark mint name ws t₀ o, MintWritesNamed mint (statementOf s e) ∧
      Received (compToH H) env (readingOf H counterProg mark mint) (statementOf s e) runs name ws t₀ o := by
    classical
    rcases ev with ev | ev <;> (
      rw [ev] at acc
      have acc' : decide (∃ mark mint name ws t₀ o, MintWritesNamed mint (statementOf s e) ∧
          Received (compToH H) env (readingOf H counterProg mark mint) (statementOf s e) runs name ws t₀ o) = true := by
        simpa only [PanZk.Zkvm.SolanaSquared.evidenceOk, withMarkedRuns, Sum.elim_inr] using acc
      exact of_decide_eq_true acc')
  obtain ⟨mark, mint, name, ws, t₀, o, hmn, hrec⟩ := hdec
  by_cases hran : Ran env (readingOf H counterProg mark mint) s e runs
  · exact .inl ⟨mark, mint, hmn, hran⟩
  · exact .inr ⟨mark, mint, hmn, requiredClash_of_mismatch ⟨name, ws, t₀, o, hrec⟩ hran⟩

/-- **Where the writes come from, over any list `acts` that applies under `withMarkedRuns`**:
for every transaction with nonempty writes in `acts`, its evidence is a nonempty list of `BookRun`s
and every write comes from `Svm.bpfExecute` under `readingOf H counterProg mark mint` (`MarkedRan`)
or a located `MarkedRequiredClash`. Directly usable by both `sbpfEvidenceBook_tree_settles` and
custody-book theorems over a fixed action list (`Took`). -/
theorem applyAll_markedRan {P : Type} {cfg : Config} {H : Comp} {env : ExecEnv}
    {counterProg : Dg} {be : Backend P} :
    ∀ {acts : List (Action (P ⊕ List (BookRun (compToH H))))} {s s' : L2State},
      PanZk.Zkvm.SolanaSquared.applyAll cfg (withMarkedRuns H env counterProg be) s acts = some s' →
      ∀ pre e post p, acts = pre ++ .exec e :: post →
        e.evidence = .bytecode p ∨ e.evidence = .ordered p → e.writes ≠ [] →
        (∃ m, PanZk.Zkvm.SolanaSquared.applyAll cfg (withMarkedRuns H env counterProg be) s pre = some m) ∧
        (∃ runs, p = .inr runs ∧ runs ≠ []) ∧
        ∀ m, PanZk.Zkvm.SolanaSquared.applyAll cfg (withMarkedRuns H env counterProg be) s pre = some m →
          ∀ runs, p = .inr runs →
            MarkedRan H env counterProg m e runs ∨
            MarkedRequiredClash H env counterProg (statementOf m e) runs
  | [], _, _, _, pre, _, _, _, q, _, _ => by simp at q
  | a :: acts, s, s', h, pre, e, post, p, q, ev, some_ => by
    simp only [PanZk.Zkvm.SolanaSquared.applyAll] at h
    split at h
    · cases h
    rename_i s₁ e₁
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at q
      obtain ⟨rfl, _⟩ := q
      cases p with
      | inl p =>
        obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears e₁).2
        have acc := evid.resolve_left some_
        rcases ev with ev | ev <;> (rw [ev] at acc; cases acc)
      | inr runs =>
        have ran := applied_bytecode_is_markedRun ev some_ e₁
        refine ⟨⟨s, rfl⟩, ⟨runs, rfl, ?_⟩, fun m at_ _ eq => ?_⟩
        · rintro rfl
          rcases ran with ⟨_, _, _, _, _, _, _, rec, _⟩ | ⟨_, _, _, clash⟩
          · cases rec with | mk mem => cases mem
          · obtain ⟨_, mem, _⟩ := clash.broken; cases mem
        · cases Option.some.inj (show some s = some m from at_)
          cases eq
          exact ran
    | cons b pre =>
      simp only [List.cons_append, List.cons.injEq] at q
      obtain ⟨rfl, q⟩ := q
      obtain ⟨⟨m, run⟩, ep, ran⟩ := applyAll_markedRan h pre e post p q ev some_
      refine ⟨⟨m, by simpa only [PanZk.Zkvm.SolanaSquared.applyAll, e₁] using run⟩, ep, fun m' at_ => ran m' ?_⟩
      simpa only [PanZk.Zkvm.SolanaSquared.applyAll, e₁] using at_

/-! ## 8d. Fixed deployment (`Deployed`), located `ManifestClash`, and `has_internal_calls` parity -/

/-- One fixed deployment of `(counterImg, splImg)` committed by `inst0`, carrying real
`DeployedSparse` runtime certificates for both images (`stack_len` is word 16). -/
structure Deployed (H : Comp) (env : ExecEnv) (inst0 : Dg) where
  idWords : List Word
  id_len : idWords.length = 7
  id_g_lt : (idWords.getD 6 0#64).toNat < 2 ^ 16
  bookWords : List Word
  book_len : bookWords.length = 6
  profile : Word
  profile_lt : profile.toNat < 4
  counterImg : List Word
  counter_len : counterImg.length = 18
  counter_v3 : counterImg.getD 4 0#64 = 3#64
  counter_apart : headDgOf counterImg ≠ tokenIdSpec ∧
    headDgOf counterImg ≠ Dg.zero ∧ headDgOf counterImg ≠ bridgeIdSpec
  splImg : List Word
  spl_len : splImg.length = 18
  spl_v0 : splImg.getD 4 0#64 = 0#64
  spl_id : headDgOf splImg = tokenIdSpec
  inst_eq :
    let chWords := framedSpec "solana-squared.chain/v1"
      [(50, idWords), (0, []), (0, []),
       packSpec [(50, programNameSpec counterImg), (50, programNameSpec splImg)],
       (32, tokenIdSpec.words), (1, [profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]
    inst0 = instanceOfOpening idWords chWords bookWords
  counter_cert : DeployedSparse H env false (counterImg.drop 4) (counterImg.getD 16 0#64) (counterImg.getD 17 0#64)
  spl_cert : DeployedSparse H env true (splImg.drop 4) (splImg.getD 16 0#64) (splImg.getD 17 0#64)

/-- The 50-byte `solana-squared.chain/v1` digest committed by `d`. -/
def Deployed.chWords {H : Comp} {env : ExecEnv} {inst0 : Dg} (d : Deployed H env inst0) : List Word :=
  framedSpec "solana-squared.chain/v1"
    [(50, d.idWords), (0, []), (0, []),
     packSpec [(50, programNameSpec d.counterImg), (50, programNameSpec d.splImg)],
     (32, tokenIdSpec.words), (1, [d.profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]

/-- The 11 concrete 25-word Keccak-p12 inputs evaluated when opening `d` in `entry`. -/
def Deployed.keccakStates {H : Comp} {env : ExecEnv} {inst0 : Dg} (d : Deployed H env inst0) : List (List Word) :=
  entryKeccakStates d.idWords d.chWords d.bookWords d.counterImg d.splImg d.profile

/-- A located Keccak-p12 collision between one of the 11 concrete sponge states of the fixed
deployment `d` and a 25-word state actually queried on `sponge` (`sponge (b ++ p12List b)`),
either on the 256-bit squeezed prefix `headDg` or on the 512-bit inner capacity `drop 17`.

Here `sponge` is the relation of what was **asked** in the proofs at hand (as `Q` is for `Broken`):
for the full graph of Keccak-p12 a collision exists by counting (`TransparentDuplex.realSponge` is
such a graph), whereas for any concrete finite set of proof queries (see `Witness.sponge0` below)
`¬ ManifestClash d sponge` holds concretely. -/
def ManifestClash {H : Comp} {env : ExecEnv} {inst0 : Dg}
    (d : Deployed H env inst0) (sponge : SpongeRel) : Prop :=
  ∃ a b : List Word,
    a ∈ d.keccakStates ∧ b.length = 25 ∧ sponge (b ++ p12List b) ∧ a ≠ b ∧
    (headDg (p12List a) = headDg (p12List b) ∨ (p12List a).drop 17 = (p12List b).drop 17)

section ManifestBinding

private theorem xor_list_cancel : ∀ {k x y : List Word},
    x.length = k.length → y.length = k.length →
    List.zipWith (· ^^^ ·) k x = List.zipWith (· ^^^ ·) k y → x = y
  | [], [], [], _, _, _ => rfl
  | a :: ks, b :: xs, c :: ys, hx, hy, heq => by
    simp only [List.zipWith_cons_cons, List.cons.injEq] at heq
    have hbc : b = c := by
      have := congrArg (a ^^^ ·) heq.1
      simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using this
    rw [hbc, xor_list_cancel (by simpa using hx) (by simpa using hy) heq.2]

private theorem drop_append_eq {α : Type} {xs ys : List α} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by simp [h]

private theorem take_append_eq {α : Type} {xs ys : List α} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by simp [h]

private theorem nat_testBit_of_lt {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem bv_getLsbD_ge (x : Word) {i : Nat} (hi : 64 ≤ i) : x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact nat_testBit_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))

private theorem and_ffff_lt (w : Word) : (w &&& 0xffff#64).toNat < 2 ^ 16 := by
  rw [BitVec.toNat_and, show (0xffff#64 : Word).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem absorbSpec_length (len : Nat) (words : List Word) :
    ∀ (m i : Nat) (st : List Word), st.length = 25 → (absorbSpec 31 len words i m st).length = 25
  | 0, _, _, h => h
  | m + 1, i, st, _ => by
    rw [absorbSpec]
    simp only [show ((31 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact absorbSpec_length len words m (i + 1) _ (p12List_length _)

private theorem twoBlocks_eq_of_noClash {H : Comp} {env : ExecEnv} {inst0 : Dg} {sponge : SpongeRel}
    {d : Deployed H env inst0} (noClash : ¬ ManifestClash d sponge)
    {l1 l2 : List Word} (h1 : l1.length = 34) (h2 : l2.length = 34)
    (hin1 : ∀ s ∈ twoBlocksStates l1, s ∈ d.keccakStates)
    (hsp2 : ∀ s ∈ twoBlocksStates l2, s.length = 25 ∧ sponge (s ++ p12List s))
    (heq : headDg (twoBlocks p12List l1) = headDg (twoBlocks p12List l2)) :
    l1 = l2 := by
  let a0 := l1.take 17 ++ List.replicate 8 0#64
  let a1 := absorbed (p12List a0) (l1.drop 17)
  let b0 := l2.take 17 ++ List.replicate 8 0#64
  let b1 := absorbed (p12List b0) (l2.drop 17)
  have ha0 : a0 ∈ d.keccakStates := hin1 a0 (by simp [twoBlocksStates, a0])
  have ha1 : a1 ∈ d.keccakStates := hin1 a1 (by simp [twoBlocksStates, a0, a1])
  have hb0 := hsp2 b0 (by simp [twoBlocksStates, b0])
  have hb1 := hsp2 b1 (by simp [twoBlocksStates, b0, b1])
  have hab1 : a1 = b1 :=
    Classical.byContradiction fun hne => noClash ⟨a1, b1, ha1, hb1.1, hb1.2, hne, .inl heq⟩
  have hza : (List.zipWith (· ^^^ ·) ((p12List a0).take 17) (l1.drop 17)).length = 17 := by
    simp [p12List_length, h1]
  have hzb : (List.zipWith (· ^^^ ·) ((p12List b0).take 17) (l2.drop 17)).length = 17 := by
    simp [p12List_length, h2]
  have hcap : (p12List a0).drop 17 = (p12List b0).drop 17 := by
    have hdrop := congrArg (List.drop 17) hab1
    change (List.zipWith (· ^^^ ·) ((p12List a0).take 17) (l1.drop 17) ++ (p12List a0).drop 17).drop 17 =
      (List.zipWith (· ^^^ ·) ((p12List b0).take 17) (l2.drop 17) ++ (p12List b0).drop 17).drop 17 at hdrop
    rwa [drop_append_eq hza, drop_append_eq hzb] at hdrop
  have hab0 : a0 = b0 :=
    Classical.byContradiction fun hne => noClash ⟨a0, b0, ha0, hb0.1, hb0.2, hne, .inr hcap⟩
  have htake : l1.take 17 = l2.take 17 := by
    have ht := congrArg (List.take 17) hab0
    change (l1.take 17 ++ List.replicate 8 0#64).take 17 = (l2.take 17 ++ List.replicate 8 0#64).take 17 at ht
    rwa [take_append_eq (by simp [h1]), take_append_eq (by simp [h2])] at ht
  have hdrop : l1.drop 17 = l2.drop 17 := by
    have ht := congrArg (List.take 17) hab1
    change (List.zipWith (· ^^^ ·) ((p12List a0).take 17) (l1.drop 17) ++ (p12List a0).drop 17).take 17 =
      (List.zipWith (· ^^^ ·) ((p12List b0).take 17) (l2.drop 17) ++ (p12List b0).drop 17).take 17 at ht
    rw [take_append_eq hza, take_append_eq hzb, hab0] at ht
    exact xor_list_cancel (by simp [p12List_length, h1]) (by simp [p12List_length, h2]) ht
  rw [← List.take_append_drop 17 l1, ← List.take_append_drop 17 l2, htake, hdrop]

private theorem xorListSpec_eq_zipWith : ∀ (blk st : List Word),
    blk.length = 17 → st.length = 25 →
    xorListSpec blk st = List.zipWith (· ^^^ ·) blk (st.take 17) ++ st.drop 17 := by
  intro blk st hblk hst
  have aux : ∀ (xs ys : List Word), xs.length ≤ ys.length →
      xorListSpec xs ys = List.zipWith (· ^^^ ·) xs (ys.take xs.length) ++ ys.drop xs.length := by
    intro xs
    induction xs with
    | nil => intro ys _; simp [xorListSpec]
    | cons x xs ih =>
      intro ys hle
      cases ys with
      | nil => simp at hle
      | cons y ys =>
        simp only [xorListSpec, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
          List.zipWith_cons_cons, List.cons_append]
        exact congrArg ((x ^^^ y) :: ·) (ih ys (by simpa using hle))
  rw [aux blk st (by omega), hblk]

private theorem mkBlockSpec_length (words : List Word) (off : Nat) (last : Bool) :
    ∀ (j m : Nat), (mkBlockSpec words off last j m).length = m
  | _, 0 => rfl
  | j, m + 1 => by simp [mkBlockSpec, mkBlockSpec_length words off last (j + 1) m]

private theorem zipWith_xor_comm : ∀ (a b : List Word),
    List.zipWith (· ^^^ ·) a b = List.zipWith (· ^^^ ·) b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [BitVec.xor_comm, zipWith_xor_comm xs ys]

private theorem xorListSpec_cancel {blk1 blk2 st1 st2 : List Word}
    (hb1 : blk1.length = 17) (hb2 : blk2.length = 17)
    (hs1 : st1.length = 25) (hs2 : st2.length = 25)
    (heq : xorListSpec blk1 st1 = xorListSpec blk2 st2) :
    st1.drop 17 = st2.drop 17 ∧ (st1 = st2 → blk1 = blk2) := by
  have hx1 := xorListSpec_eq_zipWith blk1 st1 hb1 hs1
  have hx2 := xorListSpec_eq_zipWith blk2 st2 hb2 hs2
  have hz1 : (List.zipWith (· ^^^ ·) blk1 (st1.take 17)).length = 17 := by simp [hb1, hs1]
  have hz2 : (List.zipWith (· ^^^ ·) blk2 (st2.take 17)).length = 17 := by simp [hb2, hs2]
  constructor
  · have hd := congrArg (List.drop 17) heq
    rw [hx1, hx2, drop_append_eq hz1, drop_append_eq hz2] at hd
    exact hd
  · intro hst
    subst hst
    have ht := congrArg (List.take 17) heq
    rw [hx1, hx2, take_append_eq hz1, take_append_eq hz2, zipWith_xor_comm blk1, zipWith_xor_comm blk2] at ht
    exact xor_list_cancel (by simp [hb1, hs1]) (by simp [hb2, hs1]) ht

private theorem absorbSpec_succ (len : Nat) (w : List Word) (i n : Nat) (st : List Word) :
    absorbSpec 31 len w i (n + 1) st =
      absorbSpec 31 len w (i + 1) n (p12List (xorListSpec (mkBlockSpec w (17 * i) ((i + 1) * 136 ≥ len) 0 17) st)) := by
  simp only [absorbSpec, show ((31 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]

private theorem absorbStates_succ (len : Nat) (w : List Word) (i n : Nat) (st : List Word) :
    absorbStates 31 len w i (n + 1) st =
      let mix := xorListSpec (mkBlockSpec w (17 * i) ((i + 1) * 136 ≥ len) 0 17) st
      mix :: absorbStates 31 len w (i + 1) n (p12List mix) := by
  simp only [absorbStates, show ((31 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]

private theorem absorbSpec_eq_of_noClash {H : Comp} {env : ExecEnv} {inst0 : Dg} {sponge : SpongeRel}
    {d : Deployed H env inst0} (noClash : ¬ ManifestClash d sponge)
    (len : Nat) (w1 w2 : List Word) :
    ∀ (m i : Nat) (st1 st2 : List Word),
      st1.length = 25 → st2.length = 25 →
      (∀ s ∈ absorbStates 31 len w1 i (m + 1) st1, s ∈ d.keccakStates) →
      (∀ s ∈ absorbStates 31 len w2 i (m + 1) st2, s.length = 25 ∧ sponge (s ++ p12List s)) →
      headDg (absorbSpec 31 len w1 i (m + 1) st1) = headDg (absorbSpec 31 len w2 i (m + 1) st2) →
      st1.drop 17 = st2.drop 17 ∧
        (st1 = st2 → ∀ k < m + 1,
          mkBlockSpec w1 (17 * (i + k)) ((i + k + 1) * 136 ≥ len) 0 17 =
          mkBlockSpec w2 (17 * (i + k)) ((i + k + 1) * 136 ≥ len) 0 17) := by
  intro m
  induction m with
  | zero =>
    intro i st1 st2 hst1 hst2 hin1 hsp2 heq
    rw [absorbStates_succ] at hin1 hsp2
    rw [absorbSpec_succ len w1, absorbSpec_succ len w2] at heq
    simp only [absorbSpec] at heq
    have hblk1L : (mkBlockSpec w1 (17 * i) ((i + 1) * 136 ≥ len) 0 17).length = 17 := mkBlockSpec_length w1 _ _ 0 17
    have hblk2L : (mkBlockSpec w2 (17 * i) ((i + 1) * 136 ≥ len) 0 17).length = 17 := mkBlockSpec_length w2 _ _ 0 17
    generalize hbx1 : mkBlockSpec w1 (17 * i) ((i + 1) * 136 ≥ len) 0 17 = blk1 at hin1 heq hblk1L
    generalize hbx2 : mkBlockSpec w2 (17 * i) ((i + 1) * 136 ≥ len) 0 17 = blk2 at hsp2 heq hblk2L
    have hmix1 : xorListSpec blk1 st1 ∈ d.keccakStates := hin1 _ List.mem_cons_self
    have hmix2 := hsp2 (xorListSpec blk2 st2) List.mem_cons_self
    have hmeq : xorListSpec blk1 st1 = xorListSpec blk2 st2 :=
      Classical.byContradiction fun hne => noClash ⟨xorListSpec blk1 st1, xorListSpec blk2 st2, hmix1, hmix2.1, hmix2.2, hne, .inl heq⟩
    obtain ⟨hcap, hblk⟩ := xorListSpec_cancel hblk1L hblk2L hst1 hst2 hmeq
    refine ⟨hcap, fun hst k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; rw [Nat.add_zero, hbx1, hbx2]; exact hblk hst
  | succ m ih =>
    intro i st1 st2 hst1 hst2 hin1 hsp2 heq
    rw [absorbStates_succ] at hin1 hsp2
    rw [absorbSpec_succ len w1, absorbSpec_succ len w2] at heq
    have hblk1L : (mkBlockSpec w1 (17 * i) ((i + 1) * 136 ≥ len) 0 17).length = 17 := mkBlockSpec_length w1 _ _ 0 17
    have hblk2L : (mkBlockSpec w2 (17 * i) ((i + 1) * 136 ≥ len) 0 17).length = 17 := mkBlockSpec_length w2 _ _ 0 17
    generalize hbx1 : mkBlockSpec w1 (17 * i) ((i + 1) * 136 ≥ len) 0 17 = blk1 at hin1 heq hblk1L
    generalize hbx2 : mkBlockSpec w2 (17 * i) ((i + 1) * 136 ≥ len) 0 17 = blk2 at hsp2 heq hblk2L
    generalize hmx1 : xorListSpec blk1 st1 = mix1 at hin1 heq
    generalize hmx2 : xorListSpec blk2 st2 = mix2 at hsp2 heq
    have hmix1 : mix1 ∈ d.keccakStates := hin1 mix1 List.mem_cons_self
    have hmix2 := hsp2 mix2 List.mem_cons_self
    have ⟨hcapNext, hrest⟩ := ih (i + 1) (p12List mix1) (p12List mix2)
      (p12List_length _) (p12List_length _)
      (fun s hs => hin1 s (List.mem_cons_of_mem _ hs))
      (fun s hs => hsp2 s (List.mem_cons_of_mem _ hs))
      heq
    have hmeq : mix1 = mix2 :=
      Classical.byContradiction fun hne => noClash ⟨mix1, mix2, hmix1, hmix2.1, hmix2.2, hne, .inr hcapNext⟩
    obtain ⟨hcap, hblk⟩ := xorListSpec_cancel hblk1L hblk2L hst1 hst2 (hmx1.trans (hmeq.trans hmx2.symm))
    refine ⟨hcap, fun hst k hk => ?_⟩
    cases k with
    | zero => rw [Nat.add_zero, hbx1, hbx2]; exact hblk hst
    | succ k' =>
      have hrec := hrest (congrArg p12List hmeq) k' (by omega)
      simpa only [show i + 1 + k' = i + (k' + 1) by omega] using hrec

private theorem mkBlockSpec_getD (words : List Word) (off : Nat) (last : Bool) :
    ∀ (j m t : Nat), t < m →
      (mkBlockSpec words off last j m).getD t 0#64 =
        if j + t == 16 && last then words.getD (off + j + t) 0#64 ^^^ 0x8000000000000000#64
        else words.getD (off + j + t) 0#64
  | _, 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | j, _ + 1, 0, _ => by simp [mkBlockSpec]
  | j, m + 1, t + 1, ht => by
    have ih := mkBlockSpec_getD words off last (j + 1) m t (by omega)
    simpa [mkBlockSpec, show j + 1 + t = j + (t + 1) by omega,
      show off + (j + 1) + t = off + j + (t + 1) by omega] using ih

private theorem packWordsSpec_len (acc : List Word) :
    ∀ (atB : Nat) (xs : List Word), (packWordsSpec atB xs acc).length = acc.length := by
  have hsx : ∀ i x (l : List Word), (setXorSpec i x l).length = l.length := fun i x l => by
    induction l generalizing i with | nil => simp [setXorSpec] | cons w ws ih => cases i <;> simp [setXorSpec, ih]
  have hss : ∀ i x (l : List Word), (setSpec i x l).length = l.length := fun i x l => by
    induction l generalizing i with | nil => simp [setSpec] | cons w ws ih => cases i <;> simp [setSpec, ih]
  intro atB xs
  induction xs generalizing atB acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [packWordsSpec]
    rw [ih, hss, hsx]

private theorem packPartsSpec_len : ∀ (len : Nat) (ps : List (Nat × List Word)) (acc : List Word),
    (packPartsSpec len ps acc).1 = ps.foldl (fun n p => n + p.1) len ∧
    (packPartsSpec len ps acc).2.length = min ((ps.foldl (fun n p => n + p.1) len + 7) / 8) acc.length
  | len, [], acc => by simp [packPartsSpec]
  | len, (n, xs) :: ps, acc => by
    have ih := packPartsSpec_len (len + n) ps (packWordsSpec len xs acc)
    simpa only [packPartsSpec, List.foldl_cons, packWordsSpec_len] using ih

private theorem packSpec_len (parts : List (Nat × List Word)) :
    (packSpec parts).1 = parts.foldl (fun n p => n + p.1) 0 ∧
    (packSpec parts).2.length = (parts.foldl (fun n p => n + p.1) 0 + 7) / 8 := by
  unfold packSpec
  obtain ⟨h1, h2⟩ := packPartsSpec_len 0 parts (List.replicate ((parts.foldl (fun n p => n + p.1) 0 + 7) / 8 + 1) 0#64)
  refine ⟨h1, ?_⟩
  rw [h2, List.length_replicate]; omega

private theorem framedSpec_packed_eq_of_noClash {H : Comp} {env : ExecEnv} {inst0 : Dg} {sponge : SpongeRel}
    {d : Deployed H env inst0} (noClash : ¬ ManifestClash d sponge)
    (label : String) (p1 p2 : List (Nat × List Word))
    (hsz : (packSpec (framePartsSpec (literalWords label :: p1) ++ [(1, [31#64])])).1 =
           (packSpec (framePartsSpec (literalWords label :: p2) ++ [(1, [31#64])])).1)
    (hin1 : ∀ s ∈ framedStates label p1, s ∈ d.keccakStates)
    (hsp2 : ∀ s ∈ framedStates label p2, s.length = 25 ∧ sponge (s ++ p12List s))
    (heq : headDg (framedSpec label p1) = headDg (framedSpec label p2)) :
    (packSpec (framePartsSpec (literalWords label :: p1) ++ [(1, [31#64])])).2 =
    (packSpec (framePartsSpec (literalWords label :: p2) ++ [(1, [31#64])])).2 := by
  unfold framedSpec spongeSpec at heq
  unfold framedStates spongeStates at hin1 hsp2
  have h1 := packSpec_len (framePartsSpec (literalWords label :: p1) ++ [(1, [31#64])])
  have h2 := packSpec_len (framePartsSpec (literalWords label :: p2) ++ [(1, [31#64])])
  generalize hpk1 : packSpec (framePartsSpec (literalWords label :: p1) ++ [(1, [31#64])]) = pk1 at hsz heq hin1 h1
  generalize hpk2 : packSpec (framePartsSpec (literalWords label :: p2) ++ [(1, [31#64])]) = pk2 at hsz heq hsp2 h2
  rcases pk1 with ⟨len1, w1⟩
  rcases pk2 with ⟨len2, w2⟩
  dsimp only at hsz heq hin1 hsp2 h1 h2
  subst hsz
  have hw1L : w1.length = (len1 + 7) / 8 := by rw [h1.2, ← h1.1]
  have hw2L : w2.length = (len1 + 7) / 8 := by rw [h2.2, ← h2.1]
  have hpos : 0 < (len1 + 135) / 136 := by
    have hge1 : 1 ≤ len1 := by
      rw [h1.1, List.foldl_append]; simp
    omega
  obtain ⟨m, hm⟩ : ∃ m, (len1 + 135) / 136 = m + 1 := ⟨(len1 + 135) / 136 - 1, by omega⟩
  rw [hm] at heq hin1 hsp2
  have htake : ∀ l : List Word, l.length = 25 → headDg (l.take 6 ++ [l.getD 6 0#64 &&& 65535#64]) = headDg l := by
    intro l hl
    match l, hl with
    | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
  have hhead : headDg (absorbSpec 31 len1 w1 0 (m + 1) (List.replicate 25 0#64)) =
      headDg (absorbSpec 31 len1 w2 0 (m + 1) (List.replicate 25 0#64)) := by
    rw [htake _ (absorbSpec_length _ _ _ _ _ (by simp)), htake _ (absorbSpec_length _ _ _ _ _ (by simp))] at heq
    exact heq
  have hblks := (absorbSpec_eq_of_noClash noClash len1 w1 w2 m 0 _ _ (by simp) (by simp) hin1 hsp2 hhead).2 rfl
  dsimp only
  refine List.ext_getElem (by omega) fun idx hi1 hi2 => ?_
  have hidxLt : idx < 17 * (m + 1) := by omega
  have hqLt : idx / 17 < m + 1 := by omega
  have hrLt : idx % 17 < 17 := Nat.mod_lt _ (by decide)
  have hb := congrArg (fun l => l.getD (idx % 17) 0#64) (hblks (idx / 17) hqLt)
  rw [mkBlockSpec_getD w1 _ _ 0 17 (idx % 17) hrLt, mkBlockSpec_getD w2 _ _ 0 17 (idx % 17) hrLt] at hb
  simp only [Nat.zero_add, show 17 * (idx / 17) + 0 + idx % 17 = idx by omega] at hb
  have hw1 : w1.getD idx 0#64 = w1[idx] := by simp [List.getD_eq_getElem?_getD, hi1]
  have hw2 : w2.getD idx 0#64 = w2[idx] := by simp [List.getD_eq_getElem?_getD, hi2]
  rw [hw1, hw2] at hb
  split at hb
  · have := congrArg (· ^^^ 0x8000000000000000#64) hb
    simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
  · exact hb

private theorem bv_eq_of_shift_split {x y : Word} {s : Nat} (hs : 0 < s) (hs64 : s < 64)
    (hlo : x <<< s = y <<< s) (hhi : x >>> (64 - s) = y >>> (64 - s)) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h1 : i < 64 - s
  · have := congrArg (fun v : Word => v.getLsbD (i + s)) hlo
    simp only [BitVec.getLsbD_shiftLeft, show i + s < 64 by omega, decide_true, Bool.true_and,
      show ¬ (i + s < s) by omega, decide_false, Bool.not_false, show i + s - s = i by omega] at this
    exact this
  · have := congrArg (fun v : Word => v.getLsbD (i - (64 - s))) hhi
    simp only [BitVec.getLsbD_ushiftRight, show 64 - s + (i - (64 - s)) = i by omega] at this
    exact this

private theorem xor_shift_split_eq {a b c d : Word} {k j : Nat} (_hk : 0 < k) (_hj : 0 < j) (hkj : k + j = 64)
    (h : a >>> j ^^^ b <<< k = c >>> j ^^^ d <<< k) :
    a >>> j = c >>> j ∧ b <<< k = d <<< k := by
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · by_cases hlt : i < k
    · have := congrArg (fun v : Word => v.getLsbD i) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, show i < k from hlt,
        decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.xor_false] at this
      exact this
    · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
          bv_getLsbD_ge a (by omega), bv_getLsbD_ge c (by omega)]
  · by_cases hlt : i < k
    · simp [BitVec.getLsbD_shiftLeft, hlt]
    · have := congrArg (fun v : Word => v.getLsbD i) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight] at this
      rw [bv_getLsbD_ge a (by omega), bv_getLsbD_ge c (by omega), Bool.false_xor, Bool.false_xor] at this
      exact this

private theorem xor_cancel_right {a b c : Word} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (· ^^^ c) h
  simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this

private theorem spill_inj_with_tail {k j : Nat} (hk : 0 < k) (hj : 0 < j) (hkj : k + j = 64) :
    ∀ {x1 x2 : Word} {l1 l2 : List Word},
      l1.length = l2.length →
      spill k j x1 l1 = spill k j x2 l2 →
      ((match l1.getLast? with | none => x1 | some v => v) : Word) >>> j =
      ((match l2.getLast? with | none => x2 | some v => v) : Word) >>> j →
      l1 = l2
  | _, _, [], [], _, _, _ => rfl
  | _, _, a :: as, b :: bs, hlen, hsp, hlast => by
    simp only [spill, List.cons.injEq] at hsp
    have ⟨_, hlo⟩ := xor_shift_split_eq hk hj hkj hsp.1
    cases as with
    | nil =>
      cases bs with
      | nil =>
        simp only [List.getLast?_singleton] at hlast
        have hab := bv_eq_of_shift_split hk (by omega) hlo (by rwa [show 64 - k = j by omega])
        rw [hab]
      | cons _ _ => simp at hlen
    | cons a' as' =>
      cases bs with
      | nil => simp at hlen
      | cons b' bs' =>
        have hsp2 := hsp.2
        simp only [spill, List.cons.injEq] at hsp2
        have ⟨hhi, _⟩ := xor_shift_split_eq hk hj hkj hsp2.1
        have hab := bv_eq_of_shift_split hk (by omega) hlo (by rwa [show 64 - k = j by omega])
        have hv1 : (a' :: as').getLast? = some ((a' :: as').getLast (by simp)) := List.getLast?_eq_some_getLast (by simp)
        have hv2 : (b' :: bs').getLast? = some ((b' :: bs').getLast (by simp)) := List.getLast?_eq_some_getLast (by simp)
        have hlast' : ((match (a' :: as').getLast? with | none => a | some v => v) : Word) >>> j =
            ((match (b' :: bs').getLast? with | none => b | some v => v) : Word) >>> j := by
          simp only [List.getLast?_cons_cons, hv1, hv2] at hlast ⊢
          exact hlast
        have hrest := spill_inj_with_tail hk hj hkj (by simpa using hlen) hsp.2 hlast'
        rw [hab, hrest]

private theorem instanceBlocks_inj {s1 s2 : D50} {b1 b2 : List Word}
    (_hs1 : s1.g.toNat < 2 ^ 16) (_hs2 : s2.g.toNat < 2 ^ 16)
    (hb1 : b1.length = 6) (hb2 : b2.length = 6)
    (h : instanceBlocks s1 b1 = instanceBlocks s2 b2) : s1 = s2 ∧ b1 = b2 := by
  unfold instanceBlocks at h
  have h1 := congrArg (List.drop 5) h
  simp only [List.append_assoc] at h1
  rw [drop_append_eq (show ([0x1f#64, 0x732d616e616c6f73#64, 0x732e646572617571#64, 0x74736e692d706574#64, 0x3231762f65636e61#64] : List Word).length = 5 by rfl),
      drop_append_eq (show ([0x1f#64, 0x732d616e616c6f73#64, 0x732e646572617571#64, 0x74736e692d706574#64, 0x3231762f65636e61#64] : List Word).length = 5 by rfl)] at h1
  have hspLen : ∀ k j x (l : List Word), (spill k j x l).length = l.length := fun k j x l => by
    induction l generalizing x with | nil => rfl | cons _ _ ih => simp [spill, ih]
  have hsLen1 : (spill 56 8 0#64 s1.words).length = 7 := by rw [hspLen]; rcases s1 with ⟨_,_,_,_,_,_,_⟩; rfl
  have hsLen2 : (spill 56 8 0#64 s2.words).length = 7 := by rw [hspLen]; rcases s2 with ⟨_,_,_,_,_,_,_⟩; rfl
  have hspS : spill 56 8 0#64 s1.words = spill 56 8 0#64 s2.words := by
    have := congrArg (List.take 7) h1
    rwa [take_append_eq hsLen1, take_append_eq hsLen2] at this
  have hrem1 := congrArg (List.drop 7) h1
  rw [drop_append_eq hsLen1, drop_append_eq hsLen2] at hrem1
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrem1
  have hsg : s1.g >>> 8 = s2.g >>> 8 := xor_cancel_right hrem1.1
  have hsW : s1.words = s2.words :=
    spill_inj_with_tail (k := 56) (j := 8) (by decide) (by decide) (by decide)
      (by rcases s1 with ⟨_,_,_,_,_,_,_⟩; rcases s2 with ⟨_,_,_,_,_,_,_⟩; rfl) hspS
      (by rcases s1 with ⟨_,_,_,_,_,_,_⟩; rcases s2 with ⟨_,_,_,_,_,_,_⟩; simp [D50.words, hsg])
  have hsEq : s1 = s2 := by
    rcases s1 with ⟨_,_,_,_,_,_,_⟩; rcases s2 with ⟨_,_,_,_,_,_,_⟩
    simp only [D50.words, List.cons.injEq, and_true] at hsW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsW; rfl
  have hbLen1 : (spill 8 56 0#64 b1).length = 6 := by rw [hspLen, hb1]
  have hbLen2 : (spill 8 56 0#64 b2).length = 6 := by rw [hspLen, hb2]
  have hspB : spill 8 56 0#64 b1 = spill 8 56 0#64 b2 := by
    have := congrArg (List.take 6) hrem1.2
    rwa [take_append_eq hbLen1, take_append_eq hbLen2] at this
  have hbt : b1.getD 5 0#64 >>> 56 = b2.getD 5 0#64 >>> 56 := by
    have := congrArg (List.drop 6) hrem1.2
    rw [drop_append_eq hbLen1, drop_append_eq hbLen2] at this
    simp only [List.cons.injEq] at this
    exact xor_cancel_right this.1
  have hbLast : ((match b1.getLast? with | none => 0#64 | some v => v) : Word) >>> 56 =
      ((match b2.getLast? with | none => 0#64 | some v => v) : Word) >>> 56 := by
    match b1, hb1, b2, hb2 with
    | [_,_,_,_,_,_], _, [_,_,_,_,_,_], _ =>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hbt
      exact hbt
  exact ⟨hsEq, spill_inj_with_tail (k := 8) (j := 56) (by decide) (by decide) (by decide)
    (by omega) hspB hbLast⟩

private theorem solanaBlocks_inj {id1 id2 ch1 ch2 : D50}
    (hid1 : id1.g.toNat < 2 ^ 16) (hid2 : id2.g.toNat < 2 ^ 16)
    (_hch1 : ch1.g.toNat < 2 ^ 16) (_hch2 : ch2.g.toNat < 2 ^ 16)
    (h : solanaBlocks id1 ch1 = solanaBlocks id2 ch2) : id1 = id2 ∧ ch1 = ch2 := by
  unfold solanaBlocks at h
  have h1 := congrArg (List.drop 5) h
  simp only [List.append_assoc] at h1
  rw [drop_append_eq (show ([0x1d#64, 0x732d616e616c6f73#64, 0x732e646572617571#64, 0x616c6f732d706574#64, 0x00003231762f616e#64] : List Word).length = 5 by rfl),
      drop_append_eq (show ([0x1d#64, 0x732d616e616c6f73#64, 0x732e646572617571#64, 0x616c6f732d706574#64, 0x00003231762f616e#64] : List Word).length = 5 by rfl)] at h1
  have hspLen : ∀ k j x (l : List Word), (spill k j x l).length = l.length := fun k j x l => by
    induction l generalizing x with | nil => rfl | cons _ _ ih => simp [spill, ih]
  have hidL1 : ((spill 40 24 0#64 id1.words).take 6).length = 6 := by
    rw [List.length_take, hspLen]; rcases id1 with ⟨_,_,_,_,_,_,_⟩; rfl
  have hidL2 : ((spill 40 24 0#64 id2.words).take 6).length = 6 := by
    rw [List.length_take, hspLen]; rcases id2 with ⟨_,_,_,_,_,_,_⟩; rfl
  have hidTake : (spill 40 24 0#64 id1.words).take 6 = (spill 40 24 0#64 id2.words).take 6 := by
    have := congrArg (List.take 6) h1
    rwa [take_append_eq hidL1, take_append_eq hidL2] at this
  have hrem1 := congrArg (List.drop 6) h1
  rw [drop_append_eq hidL1, drop_append_eq hidL2] at hrem1
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrem1
  have hid6 : (spill 40 24 0#64 id1.words).getD 6 0#64 = (spill 40 24 0#64 id2.words).getD 6 0#64 :=
    xor_cancel_right hrem1.1
  have hspId : spill 40 24 0#64 id1.words = spill 40 24 0#64 id2.words := by
    rcases id1 with ⟨_,_,_,_,_,_,_⟩; rcases id2 with ⟨_,_,_,_,_,_,_⟩
    simp only [D50.words, spill, List.take_succ_cons, List.take_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.cons.injEq, and_true] at hidTake hid6 ⊢
    exact ⟨hidTake.1, hidTake.2.1, hidTake.2.2.1, hidTake.2.2.2.1, hidTake.2.2.2.2.1, hidTake.2.2.2.2.2, hid6⟩
  have hidG : id1.g >>> 24 = id2.g >>> 24 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (by omega : id1.g.toNat < 2 ^ 24), Nat.div_eq_of_lt (by omega : id2.g.toNat < 2 ^ 24)]
  have hidW : id1.words = id2.words :=
    spill_inj_with_tail (k := 40) (j := 24) (by decide) (by decide) (by decide)
      (by rcases id1 with ⟨_,_,_,_,_,_,_⟩; rcases id2 with ⟨_,_,_,_,_,_,_⟩; rfl) hspId
      (by rcases id1 with ⟨_,_,_,_,_,_,_⟩; rcases id2 with ⟨_,_,_,_,_,_,_⟩; simp [D50.words, hidG])
  have hidEq : id1 = id2 := by
    rcases id1 with ⟨_,_,_,_,_,_,_⟩; rcases id2 with ⟨_,_,_,_,_,_,_⟩
    simp only [D50.words, List.cons.injEq, and_true] at hidW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hidW; rfl
  have hchL1 : (spill 56 8 0#64 ch1.words).length = 7 := by rw [hspLen]; rcases ch1 with ⟨_,_,_,_,_,_,_⟩; rfl
  have hchL2 : (spill 56 8 0#64 ch2.words).length = 7 := by rw [hspLen]; rcases ch2 with ⟨_,_,_,_,_,_,_⟩; rfl
  have hspCh : spill 56 8 0#64 ch1.words = spill 56 8 0#64 ch2.words := by
    have := congrArg (List.take 7) hrem1.2
    rwa [take_append_eq hchL1, take_append_eq hchL2] at this
  have hchG : ch1.g >>> 8 = ch2.g >>> 8 := by
    have := congrArg (List.drop 7) hrem1.2
    rw [drop_append_eq hchL1, drop_append_eq hchL2] at this
    simp only [List.cons.injEq] at this
    exact xor_cancel_right this.1
  have hchW : ch1.words = ch2.words :=
    spill_inj_with_tail (k := 56) (j := 8) (by decide) (by decide) (by decide)
      (by rcases ch1 with ⟨_,_,_,_,_,_,_⟩; rcases ch2 with ⟨_,_,_,_,_,_,_⟩; rfl) hspCh
      (by rcases ch1 with ⟨_,_,_,_,_,_,_⟩; rcases ch2 with ⟨_,_,_,_,_,_,_⟩; simp [D50.words, hchG])
  have hchEq : ch1 = ch2 := by
    rcases ch1 with ⟨_,_,_,_,_,_,_⟩; rcases ch2 with ⟨_,_,_,_,_,_,_⟩
    simp only [D50.words, List.cons.injEq, and_true] at hchW
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hchW; rfl
  exact ⟨hidEq, hchEq⟩

/-! ### Bit-level specification of `packSpec` (clean, O(1)-size proofs of `program/v2` and `chain/v1` injectivity) -/

private def bitAt (xs : List Word) (k : Nat) : Bool :=
  (xs.getD (k / 64) 0#64).getLsbD (k % 64)

private def PartClean (p : Nat × List Word) : Prop :=
  p.2.length ≤ (p.1 + 7) / 8 ∧ ∀ k, 8 * p.1 ≤ k → bitAt p.2 k = false

private theorem setXorSpec_getD (i : Nat) (x : Word) (l : List Word) (j : Nat) :
    (setXorSpec i x l).getD j 0#64 =
      if j = i ∧ i < l.length then l.getD i 0#64 ^^^ x else l.getD j 0#64 := by
  induction l generalizing i j with
  | nil => simp [setXorSpec]
  | cons w ws ih =>
    cases i with
    | zero => cases j <;> simp [setXorSpec]
    | succ i =>
      cases j with
      | zero => simp [setXorSpec]
      | succ j => simp only [setXorSpec, List.getD_cons_succ, List.length_cons, Nat.succ.injEq, Nat.succ_lt_succ_iff]; exact ih i j

private theorem setSpec_getD (i : Nat) (x : Word) (l : List Word) (j : Nat) :
    (setSpec i x l).getD j 0#64 =
      if j = i ∧ i < l.length then x else l.getD j 0#64 := by
  induction l generalizing i j with
  | nil => simp [setSpec]
  | cons w ws ih =>
    cases i with
    | zero => cases j <;> simp [setSpec]
    | succ i =>
      cases j with
      | zero => simp [setSpec]
      | succ j => simp only [setSpec, List.getD_cons_succ, List.length_cons, Nat.succ.injEq, Nat.succ_lt_succ_iff]; exact ih i j

private theorem setXorSpec_length (i : Nat) (x : Word) (l : List Word) :
    (setXorSpec i x l).length = l.length := by
  induction l generalizing i with | nil => simp [setXorSpec] | cons _ _ ih => cases i <;> simp [setXorSpec, ih]

private theorem packWord_step_lt (atB : Nat) (x : Word) (acc : List Word) (k : Nat) (hk : k < 8 * atB) :
    let i := atB / 8
    let sh := (atB % 8) * 8
    let lo := if sh == 0 then x else x <<< sh
    let hi := if sh == 0 then 0#64 else x >>> (64 - sh)
    bitAt (setSpec (i + 1) hi (setXorSpec i lo acc)) k = bitAt acc k := by
  dsimp only [bitAt]
  rw [setSpec_getD, setXorSpec_length]
  have hne1 : k / 64 ≠ atB / 8 + 1 := by omega
  simp only [hne1, false_and, ↓reduceIte, setXorSpec_getD]
  split
  · rename_i h
    have hshPos : 0 < (atB % 8) * 8 := by omega
    have hshNe : ((atB % 8) * 8 == 0) = false := by simp; omega
    have hltSh : k % 64 < (atB % 8) * 8 := by omega
    rw [h.1, hshNe]
    simp [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hltSh]
  · rfl

private theorem packWord_step_ge (atB : Nat) (x : Word) (acc : List Word)
    (hfit : atB / 8 + 1 < acc.length) (hzero : ∀ k, 8 * atB ≤ k → bitAt acc k = false)
    (k : Nat) (hk : 8 * atB ≤ k) :
    let i := atB / 8
    let sh := (atB % 8) * 8
    let lo := if sh == 0 then x else x <<< sh
    let hi := if sh == 0 then 0#64 else x >>> (64 - sh)
    bitAt (setSpec (i + 1) hi (setXorSpec i lo acc)) k =
      if k < 8 * atB + 64 then x.getLsbD (k - 8 * atB) else false := by
  dsimp only [bitAt]
  rw [setSpec_getD, setXorSpec_length]
  by_cases h1 : k / 64 = atB / 8 + 1
  · simp only [h1, hfit, and_self, ↓reduceIte]
    by_cases hsh0 : (atB % 8) * 8 = 0
    · have hge : ¬ k < 8 * atB + 64 := by omega
      simp [hsh0, hge]
    · have hshNe : ((atB % 8) * 8 == 0) = false := by simp [hsh0]
      rw [hshNe]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_ushiftRight]
      by_cases hlt : k < 8 * atB + 64
      · simp only [hlt, ↓reduceIte]
        congr 1; omega
      · simp only [hlt, ↓reduceIte]
        exact bv_getLsbD_ge x (by omega)
  · simp only [h1, false_and, ↓reduceIte, setXorSpec_getD]
    by_cases h0 : k / 64 = atB / 8
    · have hlt : k < 8 * atB + 64 := by omega
      have hil : atB / 8 < acc.length := by omega
      simp only [h0, hil, and_self, ↓reduceIte, hlt]
      have hz : (acc.getD (atB / 8) 0#64).getLsbD (k % 64) = false := by
        simpa [bitAt, h0] using hzero k hk
      rw [BitVec.getLsbD_xor, hz, Bool.false_xor]
      by_cases hsh0 : (atB % 8) * 8 = 0
      · simp only [hsh0, beq_self_eq_true, ↓reduceIte]
        congr 1; omega
      · have hshNe : ((atB % 8) * 8 == 0) = false := by simp [hsh0]
        rw [hshNe]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_shiftLeft,
          show k % 64 < 64 by omega, decide_true, Bool.true_and,
          show ¬ k % 64 < (atB % 8) * 8 by omega, decide_false, Bool.not_false]
        congr 1; omega
    · have hge : ¬ k < 8 * atB + 64 := by omega
      simp only [h0, false_and, ↓reduceIte, hge]
      exact hzero k hk

private theorem packWordsSpec_bitAt_lt : ∀ (xs : List Word) (atB : Nat) (acc : List Word) (k : Nat),
    k < 8 * atB → bitAt (packWordsSpec atB xs acc) k = bitAt acc k
  | [], _, _, _, _ => rfl
  | x :: xs, atB, acc, k, hk => by
    simp only [packWordsSpec]
    rw [packWordsSpec_bitAt_lt xs (atB + 8) _ k (by omega)]
    exact packWord_step_lt atB x acc k hk

private theorem packWordsSpec_bitAt_ge : ∀ (xs : List Word) (atB : Nat) (acc : List Word),
    (xs ≠ [] → (atB + 8 * (xs.length - 1)) / 8 + 1 < acc.length) →
    (∀ k, 8 * atB ≤ k → bitAt acc k = false) →
    ∀ k, 8 * atB ≤ k → bitAt (packWordsSpec atB xs acc) k = bitAt xs (k - 8 * atB)
  | [], atB, acc, _, hzero, k, hk => by
    simp only [packWordsSpec, bitAt, List.getD_nil, BitVec.getLsbD_zero]
    exact hzero k hk
  | x :: xs, atB, acc, hfit, hzero, k, hk => by
    simp only [packWordsSpec]
    have hfit0 : atB / 8 + 1 < acc.length := by
      have := hfit (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at this; omega
    have hlen' : (setSpec (atB / 8 + 1) (if (atB % 8) * 8 == 0 then 0#64 else x >>> (64 - (atB % 8) * 8))
        (setXorSpec (atB / 8) (if (atB % 8) * 8 == 0 then x else x <<< ((atB % 8) * 8)) acc)).length = acc.length := by
      have hss : ∀ i v (l : List Word), (setSpec i v l).length = l.length := fun i v l => by
        induction l generalizing i with | nil => simp [setSpec] | cons _ _ ih => cases i <;> simp [setSpec, ih]
      rw [hss, setXorSpec_length]
    by_cases hlt : k < 8 * (atB + 8)
    · rw [packWordsSpec_bitAt_lt xs (atB + 8) _ k hlt, packWord_step_ge atB x acc hfit0 hzero k hk]
      simp only [show k < 8 * atB + 64 by omega, ↓reduceIte, bitAt,
        show (k - 8 * atB) / 64 = 0 by omega, List.getD_cons_zero,
        show (k - 8 * atB) % 64 = k - 8 * atB by omega]
    · have hzero' : ∀ k', 8 * (atB + 8) ≤ k' →
          bitAt (setSpec (atB / 8 + 1) (if (atB % 8) * 8 == 0 then 0#64 else x >>> (64 - (atB % 8) * 8))
            (setXorSpec (atB / 8) (if (atB % 8) * 8 == 0 then x else x <<< ((atB % 8) * 8)) acc)) k' = false := by
        intro k' hk'
        rw [packWord_step_ge atB x acc hfit0 hzero k' (by omega)]
        simp [show ¬ k' < 8 * atB + 64 by omega]
      have hfit' : xs ≠ [] → (atB + 8 + 8 * (xs.length - 1)) / 8 + 1 < acc.length := by
        intro hne
        have := hfit (by simp)
        have hpos : 1 ≤ xs.length := by cases xs with | nil => contradiction | cons _ _ => simp
        simp only [List.length_cons, Nat.add_sub_cancel] at this; omega
      rw [packWordsSpec_bitAt_ge xs (atB + 8) _ (by rw [hlen']; exact hfit') hzero' k (by omega)]
      simp only [bitAt]
      have hdiv : (k - 8 * atB) / 64 = (k - 8 * (atB + 8)) / 64 + 1 := by omega
      have hmod : (k - 8 * atB) % 64 = (k - 8 * (atB + 8)) % 64 := by omega
      rw [hdiv, hmod, List.getD_cons_succ]

private theorem packPartsSpec_bitAt_lt : ∀ (ps : List (Nat × List Word)) (len : Nat) (acc : List Word) (k : Nat),
    k < 8 * len → bitAt (packPartsSpec len ps acc).2 k = bitAt acc k
  | [], len, acc, k, hk => by
    simp only [packPartsSpec, bitAt, List.getD_eq_getElem?_getD, List.getElem?_take,
      show k / 64 < (len + 7) / 8 by omega, ↓reduceIte]
  | (n, xs) :: ps, len, acc, k, hk => by
    simp only [packPartsSpec]
    rw [packPartsSpec_bitAt_lt ps (len + n) (packWordsSpec len xs acc) k (by omega)]
    exact packWordsSpec_bitAt_lt xs len acc k hk

private theorem packPartsSpec_append (len : Nat) (pre post : List (Nat × List Word)) (acc : List Word) :
    packPartsSpec len (pre ++ post) acc =
      packPartsSpec (pre.foldl (fun n p => n + p.1) len) post
        (pre.foldl (fun (st : Nat × List Word) p => (st.1 + p.1, packWordsSpec st.1 p.2 st.2)) (len, acc)).2 := by
  induction pre generalizing len acc with
  | nil => rfl
  | cons p pre ih =>
    rcases p with ⟨n, xs⟩
    simpa [packPartsSpec, List.foldl_cons] using ih (len + n) (packWordsSpec len xs acc)

private theorem foldl_add_shift : ∀ (ps : List (Nat × List Word)) (init : Nat),
    ps.foldl (fun n p => n + p.1) init = init + ps.foldl (fun n p => n + p.1) 0
  | [], init => by simp
  | p :: ps, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift ps (init + p.1), foldl_add_shift ps p.1]; omega

private theorem packPartsSpec_clean_fold (pre : List (Nat × List Word)) :
    ∀ (len : Nat) (acc : List Word),
      (∀ q ∈ pre, PartClean q) →
      (pre.foldl (fun n p => n + p.1) len + 7) / 8 + 1 ≤ acc.length →
      (∀ k, 8 * len ≤ k → bitAt acc k = false) →
      let st := pre.foldl (fun (st : Nat × List Word) p => (st.1 + p.1, packWordsSpec st.1 p.2 st.2)) (len, acc)
      st.1 = pre.foldl (fun n p => n + p.1) len ∧
      st.2.length = acc.length ∧
      ∀ k, 8 * st.1 ≤ k → bitAt st.2 k = false := by
  induction pre with
  | nil => intro len acc _ _ hz; exact ⟨rfl, rfl, hz⟩
  | cons q pre ih =>
    intro len acc hcl hfit hz
    rcases q with ⟨n, xs⟩
    have hq := hcl (n, xs) List.mem_cons_self
    dsimp only [PartClean] at hq
    have hfitQ : xs ≠ [] → (len + 8 * (xs.length - 1)) / 8 + 1 < acc.length := by
      intro hne
      have hpos : 1 ≤ xs.length := by cases xs with | nil => contradiction | cons _ _ => simp
      have hn1 : 1 ≤ n := by have := hq.1; omega
      have htot : len + n ≤ pre.foldl (fun s p => s + p.1) (len + n) := by
        rw [foldl_add_shift]; omega
      simp only [List.foldl_cons] at hfit
      have := hq.1; omega
    have hz' : ∀ k, 8 * (len + n) ≤ k → bitAt (packWordsSpec len xs acc) k = false := by
      intro k hk
      rw [packWordsSpec_bitAt_ge xs len acc hfitQ hz k (by omega)]
      exact hq.2 (k - 8 * len) (by omega)
    have hrec := ih (len + n) (packWordsSpec len xs acc)
      (fun r hr => hcl r (List.mem_cons_of_mem _ hr))
      (by rw [packWordsSpec_len]; simpa [List.foldl_cons] using hfit) hz'
    simpa [List.foldl_cons, packWordsSpec_len] using hrec

private theorem packSpec_read_part (pre : List (Nat × List Word)) (p : Nat × List Word)
    (post : List (Nat × List Word))
    (hpre : ∀ q ∈ pre, PartClean q) (hp : PartClean p) :
    let off := pre.foldl (fun n q => n + q.1) 0
    ∀ r < 8 * p.1, bitAt (packSpec (pre ++ p :: post)).2 (8 * off + r) = bitAt p.2 r := by
  intro off r hr
  unfold packSpec
  rw [packPartsSpec_append 0 pre (p :: post)]
  let total := (pre ++ p :: post).foldl (fun n q => n + q.1) 0
  let acc0 := List.replicate ((total + 7) / 8 + 1) 0#64
  have hpreTot : off + p.1 ≤ total := by
    have : total = off + p.1 + post.foldl (fun n q => n + q.1) 0 := by
      simp only [total, off, List.foldl_append, List.foldl_cons]
      rw [foldl_add_shift post (off + p.1)]
    omega
  have hclPre := packPartsSpec_clean_fold pre 0 acc0 hpre (by simp [acc0]; omega)
    (fun k _ => by simp only [bitAt, acc0, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp)
  let acc1 := (pre.foldl (fun (st : Nat × List Word) q => (st.1 + q.1, packWordsSpec st.1 q.2 st.2)) (0, acc0)).2
  have hacc1L : acc1.length = (total + 7) / 8 + 1 := by rw [hclPre.2.1]; simp [acc0]
  have hacc1Z : ∀ k, 8 * off ≤ k → bitAt acc1 k = false := by
    simpa [hclPre.1] using hclPre.2.2
  change bitAt (packPartsSpec off (p :: post) acc1).2 (8 * off + r) = bitAt p.2 r
  simp only [packPartsSpec]
  rw [packPartsSpec_bitAt_lt post (off + p.1) (packWordsSpec off p.2 acc1) (8 * off + r) (by omega)]
  have hfitP : p.2 ≠ [] → (off + 8 * (p.2.length - 1)) / 8 + 1 < acc1.length := by
    intro hne
    have hpos : 1 ≤ p.2.length := by cases hp2 : p.2 with | nil => exact absurd hp2 hne | cons _ _ => simp
    have hn1 : 1 ≤ p.1 := by have := hp.1; omega
    rw [hacc1L]; have := hp.1; omega
  rw [packWordsSpec_bitAt_ge p.2 off acc1 hfitP hacc1Z (8 * off + r) (by omega), Nat.add_sub_cancel_left]

private theorem packSpec_clean (parts : List (Nat × List Word)) (h : ∀ q ∈ parts, PartClean q) :
    PartClean (packSpec parts) := by
  refine ⟨by rw [(packSpec_len parts).1, (packSpec_len parts).2]; exact Nat.le_refl _, fun k hk => ?_⟩
  rw [(packSpec_len parts).1] at hk
  unfold packSpec
  have hfold := packPartsSpec_clean_fold parts 0
    (List.replicate ((parts.foldl (fun n q => n + q.1) 0 + 7) / 8 + 1) 0#64) h (by simp)
    (fun k' _ => by simp only [bitAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp)
  have hrew := packPartsSpec_append 0 parts [] (List.replicate ((parts.foldl (fun n q => n + q.1) 0 + 7) / 8 + 1) 0#64)
  simp only [List.append_nil, packPartsSpec] at hrew
  rw [hrew]
  dsimp only [bitAt]
  by_cases hlt : k / 64 < (parts.foldl (fun n q => n + q.1) 0 + 7) / 8
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt, ↓reduceIte]
    have hz := hfold.2.2 k (by rw [hfold.1]; exact hk)
    simpa [bitAt, List.getD_eq_getElem?_getD] using hz
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take, hlt]

private theorem partClean_word (w : Word) : PartClean (8, [w]) := by
  refine ⟨by simp, fun k hk => ?_⟩
  dsimp only at hk
  simp only [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : [w].length ≤ k / 64),
    Option.getD_none, BitVec.getLsbD_zero]

private theorem partClean_empty : PartClean (0, []) :=
  ⟨by decide, fun k _ => by simp [bitAt]⟩

private theorem partClean_four (ws : List Word) (h : ws.length = 4) : PartClean (32, ws) := by
  refine ⟨by dsimp only; omega, fun k hk => ?_⟩
  dsimp only at hk
  simp only [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ws.length ≤ k / 64),
    Option.getD_none, BitVec.getLsbD_zero]

private theorem partClean_d50 (ws : List Word) (hl : ws.length = 7) (hg : (ws.getD 6 0#64).toNat < 2 ^ 16) :
    PartClean (50, ws) := by
  refine ⟨by dsimp only; omega, fun k hk => ?_⟩
  dsimp only at hk
  simp only [bitAt]
  by_cases h6 : k / 64 = 6
  · rw [h6, BitVec.getLsbD]
    have hbit : 16 ≤ k % 64 := by omega
    exact nat_testBit_of_lt (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) hbit))
  · have hge7 : 7 ≤ k / 64 := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ws.length ≤ k / 64)]

private def cleanCheck (p : Nat × List Word) : Bool :=
  decide (p.2.length ≤ (p.1 + 7) / 8) &&
  (List.range (64 * p.2.length - 8 * p.1)).all fun d => !(bitAt p.2 (8 * p.1 + d))

private theorem partClean_of_cleanCheck {p : Nat × List Word} (h : cleanCheck p = true) : PartClean p := by
  simp only [cleanCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  refine ⟨h.1, fun k hk => ?_⟩
  by_cases hlt : k < 64 * p.2.length
  · have := h.2 (k - 8 * p.1) (by omega)
    rwa [show 8 * p.1 + (k - 8 * p.1) = k by omega] at this
  · simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : p.2.length ≤ k / 64)]

private theorem list_eq_of_bitAt_eq {l1 l2 : List Word} {n : Nat}
    (hl1 : l1.length = n) (hl2 : l2.length = n)
    (h : ∀ k < 64 * n, bitAt l1 k = bitAt l2 k) : l1 = l2 := by
  refine List.ext_getElem (by omega) fun idx hi1 hi2 => ?_
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hk := h (64 * idx + b) (by omega)
  simp only [bitAt, show (64 * idx + b) / 64 = idx by omega, show (64 * idx + b) % 64 = b by omega,
    List.getD_eq_getElem?_getD, hi1, hi2, List.getElem?_eq_getElem, Option.getD_some] at hk
  exact hk

private theorem d50_list_eq_of_bitAt_400 {l1 l2 : List Word}
    (hl1 : l1.length = 7) (hl2 : l2.length = 7)
    (hg1 : (l1.getD 6 0#64).toNat < 2 ^ 16) (hg2 : (l2.getD 6 0#64).toNat < 2 ^ 16)
    (h : ∀ k < 400, bitAt l1 k = bitAt l2 k) : l1 = l2 := by
  refine list_eq_of_bitAt_eq hl1 hl2 fun k hk => ?_
  by_cases h400 : k < 400
  · exact h k h400
  · rw [(partClean_d50 l1 hl1 hg1).2 k (by omega), (partClean_d50 l2 hl2 hg2).2 k (by omega)]

private theorem packSpec_chainV1_progs_inj {id1 id2 pCnt1 pCnt2 pSpl1 pSpl2 : List Word} {pr1 pr2 : Word}
    (hid1 : id1.length = 7) (hid2 : id2.length = 7)
    (hid1g : (id1.getD 6 0#64).toNat < 2 ^ 16) (hid2g : (id2.getD 6 0#64).toNat < 2 ^ 16)
    (hc1 : pCnt1.length = 7) (hc2 : pCnt2.length = 7)
    (hs1 : pSpl1.length = 7) (hs2 : pSpl2.length = 7)
    (hc1g : (pCnt1.getD 6 0#64).toNat < 2 ^ 16) (hc2g : (pCnt2.getD 6 0#64).toNat < 2 ^ 16)
    (hs1g : (pSpl1.getD 6 0#64).toNat < 2 ^ 16) (hs2g : (pSpl2.getD 6 0#64).toNat < 2 ^ 16)
    (h : (packSpec (framePartsSpec (literalWords "solana-squared.chain/v1" ::
          [(50, id1), (0, []), (0, []), packSpec [(50, pCnt1), (50, pSpl1)],
           (32, tokenIdSpec.words), (1, [pr1]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]) ++ [(1, [31#64])])).2 =
         (packSpec (framePartsSpec (literalWords "solana-squared.chain/v1" ::
          [(50, id2), (0, []), (0, []), packSpec [(50, pCnt2), (50, pSpl2)],
           (32, tokenIdSpec.words), (1, [pr2]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]) ++ [(1, [31#64])])).2) :
    pCnt1 = pCnt2 ∧ pSpl1 = pSpl2 := by
  have hlit : PartClean (literalWords "solana-squared.chain/v1") := partClean_of_cleanCheck (by decide)
  have hclP1 : PartClean (packSpec [(50, pCnt1), (50, pSpl1)]) :=
    packSpec_clean _ fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact partClean_d50 pCnt1 hc1 hc1g
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact partClean_d50 pSpl1 hs1 hs1g
        · cases hq
  have hclP2 : PartClean (packSpec [(50, pCnt2), (50, pSpl2)]) :=
    packSpec_clean _ fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact partClean_d50 pCnt2 hc2 hc2g
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact partClean_d50 pSpl2 hs2 hs2g
        · cases hq
  let pre1 : List (Nat × List Word) :=
    [(8, [BitVec.ofNat 64 (literalWords "solana-squared.chain/v1").1]), literalWords "solana-squared.chain/v1",
     (8, [50#64]), (50, id1), (8, [0#64]), (0, []), (8, [0#64]), (0, []),
     (8, [BitVec.ofNat 64 (packSpec [(50, pCnt1), (50, pSpl1)]).1])]
  let pre2 : List (Nat × List Word) :=
    [(8, [BitVec.ofNat 64 (literalWords "solana-squared.chain/v1").1]), literalWords "solana-squared.chain/v1",
     (8, [50#64]), (50, id2), (8, [0#64]), (0, []), (8, [0#64]), (0, []),
     (8, [BitVec.ofNat 64 (packSpec [(50, pCnt2), (50, pSpl2)]).1])]
  have hclPre1 : ∀ q ∈ pre1, PartClean q := by
    intro q hq
    simp only [pre1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact partClean_word _
    · exact hlit
    · exact partClean_word _
    · exact partClean_d50 id1 hid1 hid1g
    · exact partClean_word _
    · exact partClean_empty
    · exact partClean_word _
    · exact partClean_empty
    · exact partClean_word _
  have hclPre2 : ∀ q ∈ pre2, PartClean q := by
    intro q hq
    simp only [pre2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact partClean_word _
    · exact hlit
    · exact partClean_word _
    · exact partClean_d50 id2 hid2 hid2g
    · exact partClean_word _
    · exact partClean_empty
    · exact partClean_word _
    · exact partClean_empty
    · exact partClean_word _
  have hoff : pre1.foldl (fun n q => n + q.1) 0 = pre2.foldl (fun n q => n + q.1) 0 := rfl
  have hpLen1 : (packSpec [(50, pCnt1), (50, pSpl1)]).1 = 100 := by rw [(packSpec_len _).1]; rfl
  have hpLen2 : (packSpec [(50, pCnt2), (50, pSpl2)]).1 = 100 := by rw [(packSpec_len _).1]; rfl
  have hbitInner : ∀ r < 800, bitAt (packSpec [(50, pCnt1), (50, pSpl1)]).2 r =
      bitAt (packSpec [(50, pCnt2), (50, pSpl2)]).2 r := by
    intro r hr
    have h1 := packSpec_read_part pre1 (packSpec [(50, pCnt1), (50, pSpl1)])
      ([(8, [32#64]), (32, tokenIdSpec.words), (8, [1#64]), (1, [pr1]),
        (8, [17#64]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64]), (1, [31#64])])
      hclPre1 hclP1 r (by omega)
    have h2 := packSpec_read_part pre2 (packSpec [(50, pCnt2), (50, pSpl2)])
      ([(8, [32#64]), (32, tokenIdSpec.words), (8, [1#64]), (1, [pr2]),
        (8, [17#64]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64]), (1, [31#64])])
      hclPre2 hclP2 r (by omega)
    have hbit := congrArg (fun l => bitAt l (8 * pre1.foldl (fun n q => n + q.1) 0 + r)) h
    simp only [framePartsSpec, List.cons_append, List.nil_append] at h1 h2 hbit
    have h2' : bitAt (packSpec (pre2 ++ packSpec [(50, pCnt2), (50, pSpl2)] ::
        [(8, [32#64]), (32, tokenIdSpec.words), (8, [1#64]), (1, [pr2]),
         (8, [17#64]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64]), (1, [31#64])])).2
        (8 * pre1.foldl (fun n q => n + q.1) 0 + r) = bitAt (packSpec [(50, pCnt2), (50, pSpl2)]).2 r := by
      rw [hoff]; exact h2
    simp only [pre1, pre2, List.cons_append, List.nil_append] at h1 h2'
    exact h1.symm.trans (hbit.trans h2')
  constructor
  · refine d50_list_eq_of_bitAt_400 hc1 hc2 hc1g hc2g fun r hr => ?_
    have h1 := packSpec_read_part [] (50, pCnt1) [(50, pSpl1)] (fun _ h => nomatch h) (partClean_d50 pCnt1 hc1 hc1g) r hr
    have h2 := packSpec_read_part [] (50, pCnt2) [(50, pSpl2)] (fun _ h => nomatch h) (partClean_d50 pCnt2 hc2 hc2g) r hr
    simp only [List.nil_append, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at h1 h2
    exact h1.symm.trans ((hbitInner r (by omega)).trans h2)
  · refine d50_list_eq_of_bitAt_400 hs1 hs2 hs1g hs2g fun r hr => ?_
    have h1 := packSpec_read_part [(50, pCnt1)] (50, pSpl1) []
      (fun q hq => by simp at hq; rw [hq]; exact partClean_d50 pCnt1 hc1 hc1g)
      (partClean_d50 pSpl1 hs1 hs1g) r hr
    have h2 := packSpec_read_part [(50, pCnt2)] (50, pSpl2) []
      (fun q hq => by simp at hq; rw [hq]; exact partClean_d50 pCnt2 hc2 hc2g)
      (partClean_d50 pSpl2 hs2 hs2g) r hr
    simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_add] at h1 h2
    exact h1.symm.trans ((hbitInner (400 + r) (by omega)).trans h2)

private theorem packSpec_programV2_inj {im1 im2 : List Word}
    (h1 : im1.length = 18) (h2 : im2.length = 18)
    (h : (packSpec (framePartsSpec (literalWords "solana-squared.program/v2" ::
          (((List.range 4).map fun i => (32, (im1.drop (4 * i)).take 4)) ++
            [(8, [im1.getD 16 0#64]), (8, [im1.getD 17 0#64])])) ++ [(1, [31#64])])).2 =
         (packSpec (framePartsSpec (literalWords "solana-squared.program/v2" ::
          (((List.range 4).map fun i => (32, (im2.drop (4 * i)).take 4)) ++
            [(8, [im2.getD 16 0#64]), (8, [im2.getD 17 0#64])])) ++ [(1, [31#64])])).2) :
    im1 = im2 := by
  have hlit : PartClean (literalWords "solana-squared.program/v2") := partClean_of_cleanCheck (by decide)
  have hchunk : ∀ (im : List Word) (hl : im.length = 18) (i : Nat), i < 4 →
      ((im.drop (4 * i)).take 4).length = 4 := fun im hl i hi => by simp [hl]; omega
  let c1 (i : Nat) := (im1.drop (4 * i)).take 4
  let c2 (i : Nat) := (im2.drop (4 * i)).take 4
  have hc1L : ∀ i < 4, (c1 i).length = 4 := hchunk im1 h1
  have hc2L : ∀ i < 4, (c2 i).length = 4 := hchunk im2 h2
  have hexp : ∀ (im : List Word),
      framePartsSpec (literalWords "solana-squared.program/v2" ::
        (((List.range 4).map fun i => (32, (im.drop (4 * i)).take 4)) ++
          [(8, [im.getD 16 0#64]), (8, [im.getD 17 0#64])])) ++ [(1, [31#64])] =
      [(8, [BitVec.ofNat 64 (literalWords "solana-squared.program/v2").1]), literalWords "solana-squared.program/v2",
       (8, [32#64]), (32, (im.drop 0).take 4),
       (8, [32#64]), (32, (im.drop 4).take 4),
       (8, [32#64]), (32, (im.drop 8).take 4),
       (8, [32#64]), (32, (im.drop 12).take 4),
       (8, [8#64]), (8, [im.getD 16 0#64]),
       (8, [8#64]), (8, [im.getD 17 0#64]), (1, [31#64])] := fun im => by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, framePartsSpec]
  rw [hexp im1, hexp im2] at h
  have heqC : ∀ (pre1 pre2 post1 post2 : List (Nat × List Word)) (p1 p2 : Nat × List Word),
      (∀ q ∈ pre1, PartClean q) → (∀ q ∈ pre2, PartClean q) → PartClean p1 → PartClean p2 →
      p1.1 = p2.1 → pre1.foldl (fun n q => n + q.1) 0 = pre2.foldl (fun n q => n + q.1) 0 →
      (packSpec (pre1 ++ p1 :: post1)).2 = (packSpec (pre2 ++ p2 :: post2)).2 →
      ∀ r < 8 * p1.1, bitAt p1.2 r = bitAt p2.2 r := by
    intro pre1 pre2 post1 post2 p1 p2 hpr1 hpr2 hp1 hp2 hlenP hoff heqP r hr
    have ha := packSpec_read_part pre1 p1 post1 hpr1 hp1 r hr
    have hb := packSpec_read_part pre2 p2 post2 hpr2 hp2 r (by omega)
    have hbit := congrArg (fun l => bitAt l (8 * pre1.foldl (fun n q => n + q.1) 0 + r)) heqP
    have hb' : bitAt (packSpec (pre2 ++ p2 :: post2)).2 (8 * pre1.foldl (fun n q => n + q.1) 0 + r) = bitAt p2.2 r := by
      rw [hoff]; exact hb
    exact ha.symm.trans (hbit.trans hb')
  have hcl : ∀ (im : List Word) (hl : im.length = 18),
      PartClean (32, (im.drop 0).take 4) ∧ PartClean (32, (im.drop 4).take 4) ∧
      PartClean (32, (im.drop 8).take 4) ∧ PartClean (32, (im.drop 12).take 4) ∧
      PartClean (8, [im.getD 16 0#64]) ∧ PartClean (8, [im.getD 17 0#64]) := fun im hl =>
    ⟨partClean_four _ (hchunk im hl 0 (by decide)), partClean_four _ (hchunk im hl 1 (by decide)),
     partClean_four _ (hchunk im hl 2 (by decide)), partClean_four _ (hchunk im hl 3 (by decide)),
     partClean_word _, partClean_word _⟩
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hcl im1 h1
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hcl im2 h2
  have e0 : (im1.drop 0).take 4 = (im2.drop 0).take 4 :=
    list_eq_of_bitAt_eq (hc1L 0 (by decide)) (hc2L 0 (by decide)) <|
      heqC [(8, _), literalWords "solana-squared.program/v2", (8, [32#64])]
           [(8, _), literalWords "solana-squared.program/v2", (8, [32#64])]
           _ _ (32, (im1.drop 0).take 4) (32, (im2.drop 0).take 4)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit)
           a0 b0 rfl rfl h
  have e1 : (im1.drop 4).take 4 = (im2.drop 4).take 4 :=
    list_eq_of_bitAt_eq (hc1L 1 (by decide)) (hc2L 1 (by decide)) <|
      heqC [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im1.drop 0).take 4), (8, [32#64])]
           [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im2.drop 0).take 4), (8, [32#64])]
           _ _ (32, (im1.drop 4).take 4) (32, (im2.drop 4).take 4)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact a0)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact b0)
           a1 b1 rfl rfl h
  have e2 : (im1.drop 8).take 4 = (im2.drop 8).take 4 :=
    list_eq_of_bitAt_eq (hc1L 2 (by decide)) (hc2L 2 (by decide)) <|
      heqC [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im1.drop 0).take 4), (8, [32#64]), (32, (im1.drop 4).take 4), (8, [32#64])]
           [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im2.drop 0).take 4), (8, [32#64]), (32, (im2.drop 4).take 4), (8, [32#64])]
           _ _ (32, (im1.drop 8).take 4) (32, (im2.drop 8).take 4)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact a0 | exact a1)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact b0 | exact b1)
           a2 b2 rfl rfl h
  have e3 : (im1.drop 12).take 4 = (im2.drop 12).take 4 :=
    list_eq_of_bitAt_eq (hc1L 3 (by decide)) (hc2L 3 (by decide)) <|
      heqC [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im1.drop 0).take 4), (8, [32#64]), (32, (im1.drop 4).take 4), (8, [32#64]), (32, (im1.drop 8).take 4), (8, [32#64])]
           [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im2.drop 0).take 4), (8, [32#64]), (32, (im2.drop 4).take 4), (8, [32#64]), (32, (im2.drop 8).take 4), (8, [32#64])]
           _ _ (32, (im1.drop 12).take 4) (32, (im2.drop 12).take 4)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact a0 | exact a1 | exact a2)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact b0 | exact b1 | exact b2)
           a3 b3 rfl rfl h
  have e4 : [im1.getD 16 0#64] = [im2.getD 16 0#64] :=
    list_eq_of_bitAt_eq rfl rfl <|
      heqC [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im1.drop 0).take 4), (8, [32#64]), (32, (im1.drop 4).take 4), (8, [32#64]), (32, (im1.drop 8).take 4), (8, [32#64]), (32, (im1.drop 12).take 4), (8, [8#64])]
           [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im2.drop 0).take 4), (8, [32#64]), (32, (im2.drop 4).take 4), (8, [32#64]), (32, (im2.drop 8).take 4), (8, [32#64]), (32, (im2.drop 12).take 4), (8, [8#64])]
           _ _ (8, [im1.getD 16 0#64]) (8, [im2.getD 16 0#64])
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact a0 | exact a1 | exact a2 | exact a3)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact b0 | exact b1 | exact b2 | exact b3)
           a4 b4 rfl rfl h
  have e5 : [im1.getD 17 0#64] = [im2.getD 17 0#64] :=
    list_eq_of_bitAt_eq rfl rfl <|
      heqC [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im1.drop 0).take 4), (8, [32#64]), (32, (im1.drop 4).take 4), (8, [32#64]), (32, (im1.drop 8).take 4), (8, [32#64]), (32, (im1.drop 12).take 4), (8, [8#64]), (8, [im1.getD 16 0#64]), (8, [8#64])]
           [(8, _), literalWords "solana-squared.program/v2", (8, [32#64]), (32, (im2.drop 0).take 4), (8, [32#64]), (32, (im2.drop 4).take 4), (8, [32#64]), (32, (im2.drop 8).take 4), (8, [32#64]), (32, (im2.drop 12).take 4), (8, [8#64]), (8, [im2.getD 16 0#64]), (8, [8#64])]
           _ _ (8, [im1.getD 17 0#64]) (8, [im2.getD 17 0#64])
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact a0 | exact a1 | exact a2 | exact a3 | exact a4)
           (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact partClean_word _ | exact hlit | exact b0 | exact b1 | exact b2 | exact b3 | exact b4)
           a5 b5 rfl rfl h
  refine List.ext_getElem (by omega) fun k hk1 hk2 => ?_
  have hk18 : k < 18 := by omega
  by_cases h0 : k < 4
  · have := congrArg (fun l => l.getD k 0#64) e0
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, h0, show k < im1.length by omega, show k < im2.length by omega] using this
  · by_cases h4 : k < 8
    · have := congrArg (fun l => l.getD (k - 4) 0#64) e1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show k - 4 < 4 by omega, show 4 + (k - 4) = k by omega, show k < im1.length by omega, show k < im2.length by omega] using this
    · by_cases h8 : k < 12
      · have := congrArg (fun l => l.getD (k - 8) 0#64) e2
        simpa [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show k - 8 < 4 by omega, show 8 + (k - 8) = k by omega, show k < im1.length by omega, show k < im2.length by omega] using this
      · by_cases h12 : k < 16
        · have := congrArg (fun l => l.getD (k - 12) 0#64) e3
          simpa [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show k - 12 < 4 by omega, show 12 + (k - 12) = k by omega, show k < im1.length by omega, show k < im2.length by omega] using this
        · by_cases h16 : k = 16
          · subst h16
            have := List.cons.inj e4 |>.1
            simpa [List.getD_eq_getElem?_getD, show 16 < im1.length by omega, show 16 < im2.length by omega] using this
          · have hk17 : k = 17 := by omega
            subst hk17
            have := List.cons.inj e5 |>.1
            simpa [List.getD_eq_getElem?_getD, show 17 < im1.length by omega, show 17 < im2.length by omega] using this

private theorem d50OfList_eq_list {l1 l2 : List Word} (h1 : l1.length = 7) (h2 : l2.length = 7)
    (heq : d50OfList l1 = d50OfList l2) : l1 = l2 := by
  match l1, h1, l2, h2 with
  | [a0, a1, a2, a3, a4, a5, a6], _, [b0, b1, b2, b3, b4, b5, b6], _ =>
    simp only [d50OfList, List.getD_cons_zero, List.getD_cons_succ, PanZk.Zkvm.SolanaSquared.Book.D50.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    rfl

private theorem framedSpec_len_and_g (label : String) (parts : List (Nat × List Word)) :
    (framedSpec label parts).length = 7 ∧ ((framedSpec label parts).getD 6 0#64).toNat < 2 ^ 16 := by
  unfold framedSpec spongeSpec
  generalize hpk : packSpec (framePartsSpec (literalWords label :: parts) ++ [(1, [31#64])]) = pk
  rcases pk with ⟨len, packed⟩
  dsimp only
  have hst := absorbSpec_length len packed ((len + 135) / 136) 0 (List.replicate 25 0#64) (by simp)
  generalize absorbSpec 31 len packed 0 ((len + 135) / 136) (List.replicate 25 0#64) = st at hst ⊢
  refine ⟨by simp [hst], ?_⟩
  have h6 : (st.take 6 ++ [st.getD 6 0#64 &&& 65535#64]).getD 6 0#64 = st.getD 6 0#64 &&& 65535#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hst]),
        show 6 - (st.take 6).length = 0 by simp [hst]]
    rfl
  rw [h6]
  exact and_ffff_lt _

/-- **Fixed-deployment manifest binding**: any accepted `EntryOk` run at `inst0` under a sponge
with `¬ ManifestClash d sponge` commits the exact same 18 image words (key, shape, code/ro roots,
`stack_len`, and `text_vaddr`) for both the counter and SPL programs as `d`. -/
theorem entry_matches_deployed {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {env : ExecEnv} {inst0 pre : Dg} {ret : Word}
    (d : Deployed H env inst0) (noClash : ¬ ManifestClash d sponge)
    (e : EntryOk H Q mem sponge SparseLifted (fun _ => pre) (fun _ => inst0) (fun _ => recAt mem ret) ret) :
    e.counterImg = d.counterImg ∧ e.splImg = d.splImg := by
  have hopLen : e.opening.length = 14 := by rw [e.opening_eq]; exact heapWords_length mem 1#64 7
  have hbkLen : e.bookWords.length = 6 := by rw [e.bookWords_eq]; exact heapWords_length mem 8#64 3
  have hcntLen : e.counterImg.length = 18 := by rw [e.counterImg_eq]; exact heapWords_length mem 11#64 9
  have hsplLen : e.splImg.length = 18 := by rw [e.splImg_eq]; exact heapWords_length mem 20#64 9
  have hidLen : (e.opening.take 7).length = 7 := by simp [hopLen]
  have hchLen : (e.opening.drop 7).length = 7 := by simp [hopLen]
  have hchD := framedSpec_len_and_g "solana-squared.chain/v1"
    [(50, d.idWords), (0, []), (0, []),
     packSpec [(50, programNameSpec d.counterImg), (50, programNameSpec d.splImg)],
     (32, tokenIdSpec.words), (1, [d.profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]
  have hsolBLen : ∀ a b, (solanaBlocks a b).length = 34 := fun a b => by
    rcases a with ⟨_, _, _, _, _, _, _⟩; rcases b with ⟨_, _, _, _, _, _, _⟩
    simp [solanaBlocks, spill, D50.words]
  have hinstBLen : ∀ a b, b.length = 6 → (instanceBlocks a b).length = 34 := fun a b hb => by
    rcases a with ⟨_, _, _, _, _, _, _⟩
    match b, hb with
    | [_, _, _, _, _, _], _ => simp [instanceBlocks, spill, D50.words]
  -- Layer 1: `instanceBlocks` equality from `inst0`
  let solD := solanaBlocks (d50OfList d.idWords) (d50OfList d.chWords)
  let solE := solanaBlocks (d50OfList (e.opening.take 7)) (d50OfList (e.opening.drop 7))
  let sD := headD50 (twoBlocks p12List solD)
  let sE := headD50 (twoBlocks p12List solE)
  have hinstBlocksEq : instanceBlocks sD d.bookWords = instanceBlocks sE e.bookWords :=
    twoBlocks_eq_of_noClash noClash (hinstBLen sD d.bookWords d.book_len) (hinstBLen sE e.bookWords hbkLen)
      (fun s hs => by
        unfold Deployed.keccakStates entryKeccakStates
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))
      (fun s hs => e.sponge_queried s (by
        unfold entryKeccakStates
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))))
      (d.inst_eq.symm.trans e.inst_eq)
  have hsD_g : sD.g.toNat < 2 ^ 16 := and_ffff_lt _
  have hsE_g : sE.g.toNat < 2 ^ 16 := and_ffff_lt _
  obtain ⟨hsEq, _⟩ := instanceBlocks_inj hsD_g hsE_g d.book_len hbkLen hinstBlocksEq
  -- Layer 2: `solanaBlocks` equality from `headD50 (twoBlocks solD) = headD50 (twoBlocks solE)`
  have hsolHeadDg : headDg (twoBlocks p12List solD) = headDg (twoBlocks p12List solE) := by
    have ha := congrArg PanZk.Zkvm.SolanaSquared.Book.D50.a hsEq
    have hb := congrArg PanZk.Zkvm.SolanaSquared.Book.D50.b hsEq
    have hc := congrArg PanZk.Zkvm.SolanaSquared.Book.D50.c hsEq
    have hd := congrArg PanZk.Zkvm.SolanaSquared.Book.D50.d hsEq
    exact Dg.ext ha hb hc hd
  have hsolBlocksEq : solD = solE :=
    twoBlocks_eq_of_noClash noClash (hsolBLen _ _) (hsolBLen _ _)
      (fun s hs => by
        unfold Deployed.keccakStates entryKeccakStates
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs))))
      (fun s hs => e.sponge_queried s (by
        unfold entryKeccakStates
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs)))))
      hsolHeadDg
  have hidEg : (d50OfList (e.opening.take 7)).g.toNat < 2 ^ 16 := by
    simpa [d50OfList, List.getD_eq_getElem?_getD, List.getElem?_take] using e.id_g_lt
  have hchEg : (d50OfList (e.opening.drop 7)).g.toNat < 2 ^ 16 := by
    simpa [d50OfList, List.getD_eq_getElem?_getD, List.getElem?_drop] using e.ch_g_lt
  obtain ⟨_, hchD50Eq⟩ := solanaBlocks_inj d.id_g_lt hidEg hchD.2 hchEg hsolBlocksEq
  have hchEq : d.chWords = e.opening.drop 7 := d50OfList_eq_list hchD.1 hchLen hchD50Eq
  -- Layer 3: `solana-squared.chain/v1` packed equality -> `programNameSpec` equality for both images
  have hchHead : headDg d.chWords = headDg (framedSpec "solana-squared.chain/v1"
      [(50, e.opening.take 7), (0, []), (0, []),
       packSpec [(50, programNameSpec e.counterImg), (50, programNameSpec e.splImg)],
       (32, tokenIdSpec.words), (1, [e.profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]) := by
    rw [hchEq, e.chain_match]
  have hchPackEq := framedSpec_packed_eq_of_noClash noClash "solana-squared.chain/v1"
    [(50, d.idWords), (0, []), (0, []),
     packSpec [(50, programNameSpec d.counterImg), (50, programNameSpec d.splImg)],
     (32, tokenIdSpec.words), (1, [d.profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]
    [(50, e.opening.take 7), (0, []), (0, []),
     packSpec [(50, programNameSpec e.counterImg), (50, programNameSpec e.splImg)],
     (32, tokenIdSpec.words), (1, [e.profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]
    (by
      have hp1 : (packSpec [(50, programNameSpec d.counterImg), (50, programNameSpec d.splImg)]).1 = 100 := by
        rw [(packSpec_len _).1]; rfl
      have hp2 : (packSpec [(50, programNameSpec e.counterImg), (50, programNameSpec e.splImg)]).1 = 100 := by
        rw [(packSpec_len _).1]; rfl
      rw [(packSpec_len _).1, (packSpec_len _).1]
      simp only [framePartsSpec, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, hp1, hp2])
    (fun s hs => by
      unfold Deployed.keccakStates entryKeccakStates
      exact List.mem_append_right _ hs)
    (fun s hs => e.sponge_queried s (by
      unfold entryKeccakStates
      exact List.mem_append_right _ hs))
    hchHead
  have hpCntD := framedSpec_len_and_g "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (d.counterImg.drop (4 * i)).take 4)) ++
      [(8, [d.counterImg.getD 16 0#64]), (8, [d.counterImg.getD 17 0#64])])
  have hpCntE := framedSpec_len_and_g "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (e.counterImg.drop (4 * i)).take 4)) ++
      [(8, [e.counterImg.getD 16 0#64]), (8, [e.counterImg.getD 17 0#64])])
  have hpSplD := framedSpec_len_and_g "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (d.splImg.drop (4 * i)).take 4)) ++
      [(8, [d.splImg.getD 16 0#64]), (8, [d.splImg.getD 17 0#64])])
  have hpSplE := framedSpec_len_and_g "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (e.splImg.drop (4 * i)).take 4)) ++
      [(8, [e.splImg.getD 16 0#64]), (8, [e.splImg.getD 17 0#64])])
  obtain ⟨hpnCnt, hpnSpl⟩ := packSpec_chainV1_progs_inj d.id_len hidLen d.id_g_lt hidEg
    hpCntD.1 hpCntE.1 hpSplD.1 hpSplE.1 hpCntD.2 hpCntE.2 hpSplD.2 hpSplE.2 hchPackEq
  -- Layer 4: `solana-squared.program/v2` packed equality -> all 18 image words match for both programs.
  have hcntPackEq := framedSpec_packed_eq_of_noClash noClash "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (d.counterImg.drop (4 * i)).take 4)) ++
      [(8, [d.counterImg.getD 16 0#64]), (8, [d.counterImg.getD 17 0#64])])
    (((List.range 4).map fun i => (32, (e.counterImg.drop (4 * i)).take 4)) ++
      [(8, [e.counterImg.getD 16 0#64]), (8, [e.counterImg.getD 17 0#64])])
    (by rw [(packSpec_len _).1, (packSpec_len _).1]; rfl)
    (fun s hs => by
      unfold Deployed.keccakStates entryKeccakStates
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
    (fun s hs => e.sponge_queried s (by
      unfold entryKeccakStates
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))
    (congrArg headDg hpnCnt)
  have hsplPackEq := framedSpec_packed_eq_of_noClash noClash "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (d.splImg.drop (4 * i)).take 4)) ++
      [(8, [d.splImg.getD 16 0#64]), (8, [d.splImg.getD 17 0#64])])
    (((List.range 4).map fun i => (32, (e.splImg.drop (4 * i)).take 4)) ++
      [(8, [e.splImg.getD 16 0#64]), (8, [e.splImg.getD 17 0#64])])
    (by rw [(packSpec_len _).1, (packSpec_len _).1]; rfl)
    (fun s hs => by
      unfold Deployed.keccakStates entryKeccakStates
      exact List.mem_append_left _ (List.mem_append_right _ hs))
    (fun s hs => e.sponge_queried s (by
      unfold entryKeccakStates
      exact List.mem_append_left _ (List.mem_append_right _ hs)))
    (congrArg headDg hpnSpl)
  exact ⟨(packSpec_programV2_inj d.counter_len hcntLen hcntPackEq).symm,
         (packSpec_programV2_inj d.spl_len hsplLen hsplPackEq).symm⟩

private def deployedSparse_congr {H : Comp} {env : ExecEnv} {spl : Bool}
    {img1 img2 : List Word} {stk1 stk2 text1 text2 : Word}
    (himg : img1 = img2) (hstk : stk1 = stk2) (htext : text1 = text2)
    (dep : DeployedSparse H env spl img1 stk1 text1) :
    DeployedSparse H env spl img2 stk2 text2 := by
  subst himg hstk htext
  exact dep

/-- Transport `d`'s certified `DeployedSparse` to any `run ∈ e.runs` of an accepted `EntryOk` at `inst0`. -/
def deployedSparse_of_entry_run {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {env : ExecEnv} {inst0 pre : Dg} {ret : Word}
    (d : Deployed H env inst0) (noClash : ¬ ManifestClash d sponge)
    (e : EntryOk H Q mem sponge SparseLifted (fun _ => pre) (fun _ => inst0) (fun _ => recAt mem ret) ret)
    (run : JoinedRun H Q mem sponge SparseLifted e.tabV0 e.tabV3) :
    DeployedSparse H env run.spl run.image run.stk (run.hdr.getD 36 0#64) := by
  have ⟨hcnt, hspl⟩ := entry_matches_deployed d noClash e
  have hdrop : ∀ (p : Word), (heapWords mem p 9).drop 4 = heapWords mem (p + 2#64) 7 := fun p => by
    simp only [heapWords, List.drop_succ_cons, List.drop_zero]
    have hadd : p + 1#64 + 1#64 = p + 2#64 := by bv_omega
    rw [hadd]
  cases hsp : run.spl with
  | false =>
    have himg : run.image = e.counterImg.drop 4 := by
      rw [run.image_eq, hsp, e.counterImg_eq, hdrop]
      simp only [Bool.false_eq_true, ↓reduceIte, show (11#64 : Word) + 2#64 = 13#64 by decide]
    have h14 : d.counterImg.drop 4 = run.image := by rw [himg, hcnt]
    have hstk : d.counterImg.getD 16 0#64 = run.stk := by
      rw [← run.image_stk, ← h14]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have htext : d.counterImg.getD 17 0#64 = run.hdr.getD 36 0#64 := by
      rw [← run.image_text, ← h14]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    exact deployedSparse_congr h14 hstk htext d.counter_cert
  | true =>
    have himg : run.image = e.splImg.drop 4 := by
      rw [run.image_eq, hsp, e.splImg_eq, hdrop]
      simp only [↓reduceIte, show (20#64 : Word) + 2#64 = 22#64 by decide]
    have h14 : d.splImg.drop 4 = run.image := by rw [himg, hspl]
    have hstk : d.splImg.getD 16 0#64 = run.stk := by
      rw [← run.image_stk, ← h14]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have htext : d.splImg.getD 17 0#64 = run.hdr.getD 36 0#64 := by
      rw [← run.image_text, ← h14]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    exact deployedSparse_congr h14 hstk htext d.spl_cert

/-- Exact translation of Rust `sbpf_evidence_book::has_internal_calls` over relocated 64-bit code words. -/
def hasInternalCallsRawGo (code : List Word) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    if i < code.length then
      let slot := code.getD i 0#64
      let opc := (slot &&& 0xff#64).toNat
      let src := ((slot >>> 12) &&& 0x0f#64).toNat
      if (opc == 0x85 && src == 1) || opc == 0x8d then true
      else hasInternalCallsRawGo code fuel (i + if opc == 0x18 then 2 else 1)
    else false

def hasInternalCallsRaw (code : List Word) : Bool :=
  hasInternalCallsRawGo code code.length 0

private def isCallInsn : Option Trjitt.Sbpf.Insn → Bool
  | some (.callImm _) | some (.callReg _) => true
  | _ => false

private theorem decodeAtWithMode_slots_and_call (ver : Trjitt.Sbpf.Version) (text : ByteArray)
    (pc : Nat) (perm : Bool) (w : Trjitt.Sbpf.RawWord) (insn : Trjitt.Sbpf.Insn)
    (hread : Trjitt.Sbpf.readRawWord text pc = some w)
    (hdec : Trjitt.Sbpf.decodeAtWithMode ver text pc perm = .ok insn)
    (hnoBadV3 : ver.staticSyscalls = true → w.opc = 0x85 → w.src ≤ 1) :
    (insn.slots = if w.opc == 0x18 then 2 else 1) ∧
    (isCallInsn (some insn) = ((w.opc == 0x85 && w.src == 1) || w.opc == 0x8d)) := by
  unfold Trjitt.Sbpf.decodeAtWithMode at hdec
  simp only [hread, bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw, throwThe, MonadExcept.throw] at hdec
  by_cases h18 : w.opc = 0x18
  · simp only [h18] at hdec ⊢
    split at hdec
    · cases hdec
    · split at hdec
      · split at hdec
        · cases hdec
        · cases hdec; simp [isCallInsn, Trjitt.Sbpf.Insn.slots]
      · cases hdec
  · by_cases h85 : w.opc = 0x85
    · simp only [h85] at hdec ⊢
      by_cases hss : ver.staticSyscalls = true
      · have hsle := hnoBadV3 hss h85
        by_cases hs1 : w.src = 1
        · simp only [hss, ↓reduceIte, hs1, beq_self_eq_true] at hdec ⊢
          repeat (first | (cases hdec; simp [isCallInsn, Trjitt.Sbpf.Insn.slots]) | (split at hdec))
        · have hs0 : w.src = 0 := by
            have hle1 : w.src.toNat ≤ 1 := hsle
            have hne1 : w.src.toNat ≠ 1 := fun h => hs1 (UInt8.toNat_inj.mp h)
            have h0 : (0 : UInt8).toNat = 0 := rfl
            exact UInt8.toNat_inj.mp (by omega)
          simp only [hss, ↓reduceIte, hs0, show ((0 : UInt8) == 1) = false by decide,
            beq_self_eq_true, Bool.false_eq_true] at hdec ⊢
          cases hdec; simp [isCallInsn, Trjitt.Sbpf.Insn.slots]
      · have hssF : ver.staticSyscalls = false := Bool.eq_false_iff.mpr hss
        by_cases hs1 : w.src = 1
        · simp only [hssF, Bool.false_eq_true, ↓reduceIte, hs1, beq_self_eq_true] at hdec ⊢
          repeat (first | (cases hdec; simp [isCallInsn, Trjitt.Sbpf.Insn.slots]) | (split at hdec))
        · have hne1 : (w.src == 1) = false := by simp [hs1]
          simp only [hssF, Bool.false_eq_true, ↓reduceIte, hne1] at hdec ⊢
          cases hdec; simp [isCallInsn, Trjitt.Sbpf.Insn.slots]
    · by_cases h8d : w.opc = 0x8d
      · simp only [h8d] at hdec ⊢
        cases hdec; simp [isCallInsn, Trjitt.Sbpf.Insn.slots]
      · have hne : ((w.opc == 0x85 && w.src == 1) || w.opc == 0x8d) = false := by
          simp [beq_iff_eq, h85, h8d]
        have hne18 : (w.opc == 0x18) = false := by simp [h18]
        rw [hne, hne18]
        split at hdec
        all_goals repeat (first | contradiction | (cases hdec; exact ⟨rfl, rfl⟩) | (split at hdec))

/-- **Parity between Rust `legacy_stack_len` (`has_internal_calls`) and Lean `DeployedSparse.stack_eq`
(`Trjitt.MainnetBench.scenarioVm`)**: for EVERY certified sBPF v0 image, and for every certified
sBPF v3 image without malformed `CALL_IMM (0x85, src > 1)` slots, Rust's raw instruction scan
`hasInternalCallsRaw dep.code` equals `dep.rc.prog.insns.any (callImm | callReg)`. -/
theorem hasInternalCallsRaw_eq_prog_hasCalls {H : Comp} {env : ExecEnv} {spl : Bool}
    {img : List Word} {stk textVaddr : Word}
    (dep : DeployedSparse H env spl img stk textVaddr)
    (hnoBadV3 : dep.rc.image.version.staticSyscalls = true →
      ∀ slot ∈ dep.code, (slot &&& 0xff#64).toNat = 0x85 → ((slot >>> 12) &&& 0x0f#64).toNat ≤ 1) :
    hasInternalCallsRaw dep.code =
      (dep.rc.prog.insns.any fun o => match o with
        | some (.callImm _) | some (.callReg _) => true
        | _ => false) := by
  have hva := dep.rc.verified
  unfold Trjitt.Sbpf.verifyProgramWithConfig at hva
  simp only [bind, Except.bind, pure, Except.pure] at hva
  split at hva; · cases hva
  split at hva; · cases hva
  split at hva; · cases hva
  cases hloop : Trjitt.Sbpf.verifyDecodeLoopWithMode dep.rc.image.version dep.rc.image.text
      (dep.rc.image.text.size / 8) 0 (Array.replicate (dep.rc.image.text.size / 8) none)
      dep.rc.image.version.staticSyscalls with
  | error e => rw [hloop] at hva; cases hva
  | ok insns =>
    rw [hloop] at hva
    dsimp only at hva
    split at hva
    · cases hva
    · rename_i isL hml
      have hprogEq := Except.ok.inj hva
      have hinsns : dep.rc.prog.insns = insns := by rw [← hprogEq]
      rw [hinsns]
      have hlen : dep.code.length = dep.rc.image.text.size / 8 := by rw [dep.code_eq]; simp
      have hmain : ∀ (fuel pc : Nat) (acc res : Array (Option Trjitt.Sbpf.Insn)),
          dep.rc.image.text.size / 8 - pc ≤ fuel →
          acc.size = dep.rc.image.text.size / 8 →
          (∀ j, pc ≤ j → j < acc.size → acc[j]! = none) →
          Trjitt.Sbpf.verifyDecodeLoopWithMode dep.rc.image.version dep.rc.image.text
            (dep.rc.image.text.size / 8) pc acc dep.rc.image.version.staticSyscalls = .ok res →
          (acc.any isCallInsn || hasInternalCallsRawGo dep.code fuel pc) = res.any isCallInsn := by
        intro fuel
        induction fuel with
        | zero =>
          intro pc acc res hle _ _ hvl
          have hge : ¬ pc < dep.rc.image.text.size / 8 := by omega
          unfold Trjitt.Sbpf.verifyDecodeLoopWithMode at hvl
          rw [dite_eq_right hge] at hvl
          cases hvl
          simp [hasInternalCallsRawGo]
        | succ fuel ih =>
          intro pc acc res hle hsz hnone hvl
          unfold Trjitt.Sbpf.verifyDecodeLoopWithMode at hvl
          by_cases hlt : pc < dep.rc.image.text.size / 8
          · rw [dite_eq_left hlt] at hvl
            cases hdec : Trjitt.Sbpf.decodeAtWithMode dep.rc.image.version dep.rc.image.text pc
                dep.rc.image.version.staticSyscalls with
            | error e => rw [hdec] at hvl; cases hvl
            | ok insn =>
              rw [hdec] at hvl; dsimp only at hvl
              cases hrw : Trjitt.Sbpf.readRawWord dep.rc.image.text pc with
              | none => rw [hrw] at hvl; cases hvl
              | some w =>
                rw [hrw] at hvl; dsimp only at hvl
                cases hreg : Trjitt.Sbpf.checkRegistersRaw dep.rc.image.version pc w insn with
                | error e => rw [hreg] at hvl; cases hvl
                | ok u =>
                  rw [hreg] at hvl; dsimp only at hvl
                  cases hst : Trjitt.Sbpf.checkInsnStaticWithMode dep.rc.image.version pc
                      (dep.rc.image.text.size / 8) insn dep.rc.image.version.staticSyscalls with
                  | error e => rw [hst] at hvl; cases hvl
                  | ok u' =>
                    rw [hst] at hvl; dsimp only at hvl
                    have hslot : dep.code.getD pc 0#64 = (Trjitt.Sbpf.readU64LE dep.rc.image.text (8 * pc)).toBitVec := by
                      rw [dep.code_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
                          List.getElem?_eq_getElem (by simp [hlt])]
                      simp
                    have hwOpcSrc : (dep.code.getD pc 0#64 &&& 0xff#64).toNat = w.opc.toNat ∧
                        ((dep.code.getD pc 0#64 >>> 12) &&& 0x0f#64).toNat = w.src.toNat := by
                      rw [hslot]
                      unfold Trjitt.Sbpf.readRawWord at hrw
                      dsimp only at hrw
                      split at hrw
                      · simp only [Option.some.injEq] at hrw
                        subst hrw
                        have h8pc : pc * 8 = 8 * pc := Nat.mul_comm pc 8
                        rw [h8pc]
                        have hleVal : (Trjitt.Sbpf.readU64LE dep.rc.image.text (8 * pc)).toNat =
                            Svm.loadLE dep.rc.image.text (8 * pc) 8 := readU64LE_eq_loadLE _ _
                        have hload : Svm.loadLE dep.rc.image.text (8 * pc) 8 =
                            (dep.rc.image.text.get! (8 * pc)).toNat +
                            256 * ((dep.rc.image.text.get! (8 * pc + 1)).toNat +
                            256 * Svm.loadLE dep.rc.image.text (8 * pc + 2) 6) := by
                          simp only [Svm.loadLE, Nat.add_assoc, Nat.reduceAdd]
                        have hb0lt : (dep.rc.image.text.get! (8 * pc)).toNat < 256 := UInt8.toNat_lt _
                        have hb1lt : (dep.rc.image.text.get! (8 * pc + 1)).toNat < 256 := UInt8.toNat_lt _
                        constructor
                        · rw [BitVec.toNat_and, BitVec.toNat_ofNat]
                          change (Trjitt.Sbpf.readU64LE dep.rc.image.text (8 * pc)).toNat &&& 255 =
                            (dep.rc.image.text.get! (8 * pc)).toNat
                          rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, hleVal, hload]
                          omega
                        · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
                          change ((Trjitt.Sbpf.readU64LE dep.rc.image.text (8 * pc)).toNat >>> 12) &&& 15 =
                            ((dep.rc.image.text.get! (8 * pc + 1) >>> 4) &&& 0x0F).toNat
                          rw [UInt8.toNat_and, UInt8.toNat_shiftRight,
                              show (0x0F : UInt8).toNat = 2 ^ 4 - 1 by decide,
                              show (15 : Nat) = 2 ^ 4 - 1 by decide,
                              show (4 : UInt8).toNat % 8 = 4 by decide,
                              Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
                              Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hleVal, hload]
                          omega
                      · cases hrw
                    have hbadV3 : dep.rc.image.version.staticSyscalls = true → w.opc = 0x85 → w.src ≤ 1 := fun hss hop => by
                      have hmem : dep.code.getD pc 0#64 ∈ dep.code := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                        exact List.getElem_mem _
                      have hle := hnoBadV3 hss _ hmem (by rw [hwOpcSrc.1, hop]; rfl)
                      rw [hwOpcSrc.2] at hle
                      exact hle
                    obtain ⟨hslots, hcall⟩ := decodeAtWithMode_slots_and_call dep.rc.image.version dep.rc.image.text
                      pc dep.rc.image.version.staticSyscalls w insn hrw hdec hbadV3
                    have hopcEq : (dep.code.getD pc 0#64 &&& 0xff#64).toNat = w.opc.toNat := hwOpcSrc.1
                    have hsrcEq : ((dep.code.getD pc 0#64 >>> 12) &&& 0x0f#64).toNat = w.src.toNat := hwOpcSrc.2
                    have hu8beq : ∀ (a b : UInt8), (a.toNat == b.toNat) = (a == b) := fun a b => by
                      rw [Bool.eq_iff_iff]; simp [UInt8.toNat_inj]
                    have hstepEq : (if (dep.code.getD pc 0#64 &&& 0xff#64).toNat == 0x18 then 2 else 1) = insn.slots := by
                      rw [hslots, hopcEq]
                      simpa using congrArg (fun b => if b = true then 2 else 1) (hu8beq w.opc 0x18)
                    have hcallEq : (((dep.code.getD pc 0#64 &&& 0xff#64).toNat == 0x85 &&
                        ((dep.code.getD pc 0#64 >>> 12) &&& 0x0f#64).toNat == 1) ||
                        (dep.code.getD pc 0#64 &&& 0xff#64).toNat == 0x8d) = isCallInsn (some insn) := by
                      rw [hcall, hopcEq, hsrcEq]
                      have h1 : (w.opc.toNat == 0x85) = (w.opc == 0x85) := hu8beq w.opc 0x85
                      have h2 : (w.src.toNat == 1) = (w.src == 1) := hu8beq w.src 1
                      have h3 : (w.opc.toNat == 0x8d) = (w.opc == 0x8d) := hu8beq w.opc 0x8d
                      rw [h1, h2, h3]
                    have hanySet : (acc.set! pc (some insn)).any isCallInsn = (acc.any isCallInsn || isCallInsn (some insn)) := by
                      rw [Bool.eq_iff_iff, Bool.or_eq_true, Array.any_eq_true, Array.any_eq_true]
                      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
                      constructor
                      · rintro ⟨j, hj, hcj⟩
                        by_cases hjp : j = pc
                        · subst j; simp only [Array.getElem_setIfInBounds_self] at hcj; exact .inr hcj
                        · rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hjp)] at hcj; exact .inl ⟨j, hj, hcj⟩
                      · rintro (⟨j, hj, hcj⟩ | hc)
                        · by_cases hjp : j = pc
                          · subst j
                            have hjn := hnone pc (Nat.le_refl _) (by omega)
                            rw [getElem!_pos acc pc (by omega)] at hjn
                            rw [hjn] at hcj; cases hcj
                          · exact ⟨j, hj, by rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hjp)]; exact hcj⟩
                        · exact ⟨pc, by omega, by simp [hc]⟩
                    have hih := ih (pc + insn.slots) (acc.set! pc (some insn)) res
                      (by have := insn.slots_pos; omega)
                      (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hsz)
                      (fun j hj1 hj2 => by
                        have hne : pc ≠ j := by have := insn.slots_pos; omega
                        have hjAcc : j < acc.size := by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj2; exact hj2
                        rw [Array.set!_eq_setIfInBounds, getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hjAcc),
                            Array.getElem_setIfInBounds_ne hjAcc hne, ← getElem!_pos acc j hjAcc]
                        exact hnone j (by have := insn.slots_pos; omega) hjAcc)
                      hvl
                    rw [hanySet] at hih
                    unfold hasInternalCallsRawGo
                    rw [ite_eq_left (by omega)]
                    dsimp only
                    rw [hcallEq, hstepEq]
                    cases hci : isCallInsn (some insn) with
                    | true =>
                      simp only [hci, Bool.or_true, Bool.true_or, ↓reduceIte] at hih ⊢
                      exact hih
                    | false =>
                      simp only [hci, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hih ⊢
                      exact hih
          · rw [dite_eq_right hlt] at hvl
            cases hvl
            unfold hasInternalCallsRawGo
            rw [ite_eq_right (by omega)]; simp
      have hres := hmain dep.code.length 0 (Array.replicate (dep.rc.image.text.size / 8) none) insns
        (by omega) (by simp)
        (fun j _ hj => by rw [getElem!_pos _ j hj]; simp)
        hloop
      have hrep : (Array.replicate (dep.rc.image.text.size / 8) none).any isCallInsn = false := by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨j, hj, hc⟩ := Array.any_eq_true.mp h
        simp [isCallInsn] at hc
      rw [hrep, Bool.false_or] at hres
      exact hres

end ManifestBinding

/-! ## 8e. Book-attested fallback for `i ≠ inst0`, `Closing.Joined`, and tree-level runtime settlement at `inst0` -/

/-- What `sbpfEvidenceBook` itself attests of an execution statement `st` at instance `i` under
`H, Q, sponge`: there is an accepted region-24 run (`EntryOk`) at `i`, one of whose projected
runs produces `st`. Used for instances `i ≠ inst0` so what a ledger inside says of its runs is
what a proof of the book says. -/
def BookAttests (H : Comp) (Q : Asked) (sponge : SpongeRel) (i : Dg) (st : SvmStatement) : Prop :=
  ∃ (mem : Heap) (pre : Dg) (ret : Word)
    (e : EntryOk H Q mem sponge SparseLifted (fun _ => pre) (fun _ => i) (fun _ => recAt mem ret) ret),
    ∃ run ∈ e.runs, st = stOf run.proj.tx run.proj.slot feeW run.proj.items

open Classical in
/-- Execution backend for `i ≠ inst0`: accepts ONLY statements actually attested by an accepted
`sbpfEvidenceBook` run at `i` (`BookAttests`). -/
noncomputable def bookAttestedExec {P : Type} (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (i : Dg) (be : Backend P) : Backend (P ⊕ List (BookRun (compToH H))) where
  builtin st p := p.elim (be.builtin st) fun _ => false
  bytecode st p := p.elim (fun _ => false) fun _ => decide (BookAttests H Q sponge i st)
  ordered st p := p.elim (fun _ => false) fun _ => decide (BookAttests H Q sponge i st)
  leg vk st p := p.elim (be.leg vk st) fun _ => false
  handover vk tx k n next p := p.elim (be.handover vk tx k n next) fun _ => false
  floor f vk p := p.elim (be.floor f vk) fun _ => false
  stuck r d p := p.elim (be.stuck r d) fun _ => false

open Classical in
/-- The two fixed layouts discharge only successful executions. Keep the
native L1 refusal handler out of this execution backend. -/
def successOnly {E : Type} (be : Backend E) : Backend E :=
  { be with stuck := fun _ _ _ => false }

private theorem successOnly_batch {E : Type} {H : Comp} {Q : Asked} {be : Backend E}
    {i pre post : Dg} {n : Word} {ds : List (Discharge E)} (b : EvidenceBatch H Q be i pre post n ds) :
    ExecutionBatch H Q (successOnly be) i pre post n ds := by
  refine .inl { b with valid := List.all_eq_true.mpr fun d hd => ?_ }
  obtain ⟨tx, slot, fee, items, e, rfl⟩ := b.evidence d hd
  cases e <;> exact List.all_eq_true.mp b.valid _ hd

/-- Instance-indexed execution backend for a fixed deployment at `inst0`:
- at `i = inst0`: `withMarkedRuns H env counterProg (l1Backend H Q N inst0)` (full runtime `Received`
  under `readingOf` with per-run marks and mint binding);
- at `i ≠ inst0`: `bookAttestedExec H Q sponge i (l1Backend H Q N i)` (accepts strictly what
  `sbpfEvidenceBook` attests at `i`, never arbitrary evidence). -/
noncomputable def deployedEv {M : Type} (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (env : ExecEnv) (N : PanZk.Zkvm.SolanaSquared.Book.Native M) (inst0 counterProg : Dg) (i : Dg) :
    Backend (Seen M ⊕ List (BookRun (compToH H))) :=
  successOnly <| if i = inst0 then withMarkedRuns H env counterProg (PanZk.Zkvm.SolanaSquared.Book.l1Backend H Q N inst0)
  else bookAttestedExec H Q sponge i (PanZk.Zkvm.SolanaSquared.Book.l1Backend H Q N i)

private theorem project_mintWritesNamed {H : Comp} {Q : Asked} {mem : Heap} {spl : Bool} {p dict n ret : Word}
    (pr : ProjectOk H Q mem spl p dict n ret) :
    MintWritesNamed (headDgOf (pr.a.drop 35)) (stOf pr.tx pr.slot feeW pr.items) := by
  have hbr := pr.branch
  by_cases hsp : spl = false
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hbr
    obtain ⟨_, _, _, _, _, _, _, hitems⟩ := hbr
    rw [hitems]
    constructor <;> intro x hx lam a sup dg heq <;>
      simp only [stOf, List.filterMap, EvItem.write?, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> simp [wallet] at heq
  · have hsp : spl = true := eq_true_of_ne_false hsp
    simp only [hsp, ↓reduceIte] at hbr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hitems⟩ := hbr
    rw [hitems]
    constructor <;> intro x hx lam a sup dg heq <;>
      simp only [stOf, List.filterMap, EvItem.write?, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl | rfl
    · simp [wallet] at heq
    · simp [tokens] at heq
    · simp [tokens] at heq
    · rfl
    · simp [wallet] at heq
    · simp [tokens] at heq
    · simp [tokens] at heq
    · rfl

/-- **Fixed-deployment discharge theorem at `inst0`**: any accepted region-24 (`entry`) run of
`sbpfEvidenceBook` at `inst0` under `d : Deployed H env inst0` and `¬ ManifestClash d sponge`
discharges `1..64` ordered `Claim::Evidence` claims directly into
`withMarkedRuns H env (headDgOf d.counterImg) be`. -/
theorem sbpfEvidenceBook_discharges_deployed {P : Type} {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {env : ExecEnv} {inst0 : Dg} {be : Backend P}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (henv : LegacyEnv env)
    (d : Deployed H env inst0) (noClash : ¬ ManifestClash d sponge)
    {a0 a1 fi ret fo : Word} {pre : Dg} (hfi : fi.toNat + 256 < 2 ^ 31)
    (hder : BookSem sbpfEvidenceBook mem sponge ⟨24#64, a0, a1, fi, ret, fo, 0#64, pre.words ++ inst0.words⟩) :
    let post := recAt mem (mem ret).1
    let count := (mem (mem ret).2).1
    ∃ bundle : List (Discharge (P ⊕ List (BookRun (compToH H)))),
      EvidenceBatch H Q (withMarkedRuns H env (headDgOf d.counterImg) be) inst0 pre post count bundle := by
  have hcs : (pre.words ++ inst0.words).length = 8 := by
    rcases pre with ⟨_, _, _, _⟩; rcases inst0 with ⟨_, _, _, _⟩; rfl
  have hdgPre : dgAt (pre.words ++ inst0.words) 0 = pre := by
    rcases pre with ⟨_, _, _, _⟩; rcases inst0 with ⟨_, _, _, _⟩; rfl
  have hdgInst : dgAt (pre.words ++ inst0.words) 4 = inst0 := by
    rcases pre with ⟨_, _, _, _⟩; rcases inst0 with ⟨_, _, _, _⟩; rfl
  obtain ⟨e⟩ := sbpfEvidenceBook_sound hs hp hcs hfi hder
  rw [hdgPre, hdgInst] at e
  have ⟨hcntEq, _⟩ := entry_matches_deployed d noClash e
  have hcpEq : headDgOf e.counterImg = headDgOf d.counterImg := by
    rw [hcntEq]
  have htok : ∀ run ∈ e.runs, run.spl = true → run.proj.program = tokenIdSpec := by
    intro run _ hsp
    have hp' := run.proj.program_eq
    have h1 : headDgAt mem (if run.spl = true then 20#64 else 11#64) = headDgAt mem 20#64 := by
      rw [hsp]; rfl
    have hspImg : headDgOf e.splImg = headDgAt mem 20#64 := by rw [e.splImg_eq]; rfl
    rw [hp', h1, ← hspImg, e.spl_id]
  have hcpRun : ∀ run ∈ e.runs, run.proj.counter_prog = headDgOf d.counterImg := by
    intro run _
    have hc1 : headDgOf e.counterImg = headDgAt mem 11#64 := by rw [e.counterImg_eq]; rfl
    rw [run.proj.counter_eq, ← hc1, hcpEq]
  have hex : ∀ l : List (JoinedRun H Q mem sponge SparseLifted e.tabV0 e.tabV3),
      (∀ run ∈ l, run ∈ e.runs) →
      ∃ ds : List (Discharge (P ⊕ List (BookRun (compToH H)))),
        ds.length = l.length ∧
        (∀ d' ∈ ds, ∃ tx slot fee items ev, d' = .evidence tx slot fee items ev) ∧
        ds.all (Discharge.ok (H := H) (withMarkedRuns H env (headDgOf d.counterImg) be)) = true ∧
        (∀ d' ∈ ds, d'.Hashed H Q inst0) ∧
        ds.map (Discharge.claim H inst0) = l.map (·.claim) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h), rfl⟩
    | cons run rest ih =>
      intro hmem
      have hrun := hmem run List.mem_cons_self
      let dep := deployedSparse_of_entry_run d noClash e run
      let mark := (mem (run.p + 2#64)).2
      let mint := headDgOf (run.proj.a.drop 35)
      let r := readingOf H (headDgOf d.counterImg) mark mint
      have hread : ReadsRun H r run.proj.counter_prog run.spl mark run.proj.payer mint ((run.proj.a.drop 45).take 11) := by
        rw [hcpRun run hrun]
        exact readingOf_readsRun H (headDgOf d.counterImg) d.counter_apart.1 d.counter_apart.2.1
          run.spl mark run.proj.payer mint ((run.proj.a.drop 45).take 11)
      have hrec := joinedRun_received hs henv run dep (htok run hrun) hread
      have hmn := project_mintWritesNamed run.proj
      let br := joinedRun_to_bookRun hs run dep
      let disc : Discharge (P ⊕ List (BookRun (compToH H))) :=
        .evidence run.proj.tx run.proj.slot feeW run.proj.items (.ordered (.inr [br]))
      have hord : orderedAs run.proj.items (.ordered (.inr [br]) : Evidence (P ⊕ List (BookRun (compToH H)))) = true := by
        simp only [orderedAs, List.any_eq_true]; exact ⟨.posted, run.proj.items_posted, rfl⟩
      have hevOk : PanZk.Zkvm.SolanaSquared.evidenceOk (withMarkedRuns H env (headDgOf d.counterImg) be)
          (stOf run.proj.tx run.proj.slot feeW run.proj.items) (.ordered (.inr [br])) = true := by
        classical
        simp only [PanZk.Zkvm.SolanaSquared.evidenceOk, withMarkedRuns, Sum.elim_inr, decide_eq_true_eq]
        obtain ⟨name, ws, t₀, o, hr⟩ := hrec
        exact ⟨mark, mint, name, ws, t₀, o, hmn, hr⟩
      have hok : Discharge.ok (H := H) (withMarkedRuns H env (headDgOf d.counterImg) be) disc = true := by
        simp only [disc, Discharge.ok, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨run.proj.items_nodup, project_items_good run.proj⟩, hord⟩, hevOk⟩
      have hhas : disc.Hashed H Q inst0 :=
        ⟨run.proj.claim_in, (fun _ _ _ _ _ h => by dsimp only [disc] at h; cases h),
          (fun _ _ _ _ _ h x hx => by dsimp only [disc] at h; cases h; exact evItem_hashed_of_in (run.proj.items_in x hx))⟩
      have hcl : disc.claim H inst0 = run.claim := by
        simp only [disc, Discharge.claim, Discharge.blocks, run.claim_eq, run.proj.claim_eq]
      obtain ⟨ds, hlen, hev, hall, hh, hmap⟩ := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
      refine ⟨disc :: ds, by simp [hlen], ?_, by simp [hok, hall], ?_, by simp [hcl, hmap]⟩
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, _, _, _, _, rfl⟩
        · exact hev x hx
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact hhas
        · exact hh x hx
  obtain ⟨bundle, hlen, hev, hall, hhas, hmap⟩ := hex e.runs fun _ h => h
  exact ⟨bundle, {
    positive := by rw [e.out_count]; exact e.count_pos
    bounded := by rw [e.out_count]; exact e.count_le
    size := by rw [e.out_count]; exact hlen.trans e.runs_len
    evidence := hev
    valid := hall
    asked := hhas
    hashed := by rw [hmap]; exact e.chain_in
    endAt := by rw [hmap, e.chain_eq] }⟩

/-- **Discharging `Closing.Joined` from `sbpfEvidenceBook` for a fixed deployment at `inst0`**:
at `inst0`, every slot-6/7 execution stretch discharges into `withMarkedRuns H env (headDgOf d.counterImg)`;
at any other instance `i ≠ inst0`, it discharges strictly into `bookAttestedExec H Q sponge i`. -/
theorem sbpfEvidenceBook_joined {M : Type} {H : Comp} {Q : Asked} {sponge : SpongeRel}
    {env : ExecEnv} {inst0 : Dg} {N : PanZk.Zkvm.SolanaSquared.Book.Native M}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (henv : LegacyEnv env)
    (d : Deployed H env inst0) (noClash : ¬ ManifestClash d sponge)
    (hslots : ∀ (j : Nat) (name : Dg) (S : Nat → Word), 5 < j → j < 8 →
      ns[j]? = some name → Says name S → BookSays sponge S) :
    PanZk.Zkvm.SolanaSquared.Closing.Joined H Q
      (deployedEv H Q sponge env N inst0 (headDgOf d.counterImg)) Says ns := by
  intro j name S hlo hhi hslot hsays
  obtain ⟨mem, a0, a1, fi, ret, fo, hfi, hder, hpost, hcount⟩ := hslots j name S hlo hhi hslot hsays
  let i := dgS S (nameWords + instAt)
  let pre := dgS S (nameWords + preAt)
  by_cases hi : i = inst0
  · have hi' : dgS S (nameWords + instAt) = inst0 := hi
    rw [hi'] at hder
    change ∃ ds, ExecutionBatch H Q (deployedEv H Q sponge env N inst0 (headDgOf d.counterImg) i) i pre _ _ ds
    rw [hi]
    have h := sbpfEvidenceBook_discharges_deployed
      (be := PanZk.Zkvm.SolanaSquared.Book.l1Backend H Q N inst0) hs hp henv d noClash hfi hder
    unfold deployedEv
    rw [ite_eq_left rfl, ← hpost, ← hcount]
    obtain ⟨ds, b⟩ := h
    exact ⟨ds, successOnly_batch b⟩
  · have hcs : (pre.words ++ i.words).length = 8 := by
      rcases pre with ⟨_, _, _, _⟩; rcases i with ⟨_, _, _, _⟩; rfl
    have hdgPre : dgAt (pre.words ++ i.words) 0 = pre := by
      rcases pre with ⟨_, _, _, _⟩; rcases i with ⟨_, _, _, _⟩; rfl
    have hdgInst : dgAt (pre.words ++ i.words) 4 = i := by
      rcases pre with ⟨_, _, _, _⟩; rcases i with ⟨_, _, _, _⟩; rfl
    obtain ⟨e⟩ := sbpfEvidenceBook_sound hs hp hcs hfi hder
    rw [hdgPre, hdgInst] at e
    let beI := bookAttestedExec H Q sponge i (PanZk.Zkvm.SolanaSquared.Book.l1Backend H Q N i)
    have hex : ∀ l : List (JoinedRun H Q mem sponge SparseLifted e.tabV0 e.tabV3),
        (∀ run ∈ l, run ∈ e.runs) →
        ∃ ds : List (Discharge (Seen M ⊕ List (BookRun (compToH H)))),
          ds.length = l.length ∧
          (∀ d' ∈ ds, ∃ tx slot fee items ev, d' = .evidence tx slot fee items ev) ∧
          ds.all (Discharge.ok (H := H) beI) = true ∧
          (∀ d' ∈ ds, d'.Hashed H Q i) ∧
          ds.map (Discharge.claim H i) = l.map (·.claim) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], rfl, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h), rfl⟩
      | cons run rest ih =>
        intro hmem
        have hrun := hmem run List.mem_cons_self
        let disc : Discharge (Seen M ⊕ List (BookRun (compToH H))) :=
          .evidence run.proj.tx run.proj.slot feeW run.proj.items (.ordered (.inr []))
        have hord : orderedAs run.proj.items (.ordered (.inr []) : Evidence (Seen M ⊕ List (BookRun (compToH H)))) = true := by
          simp only [orderedAs, List.any_eq_true]; exact ⟨.posted, run.proj.items_posted, rfl⟩
        have hevOk : PanZk.Zkvm.SolanaSquared.evidenceOk beI
            (stOf run.proj.tx run.proj.slot feeW run.proj.items) (.ordered (.inr [])) = true := by
          classical
          simp only [PanZk.Zkvm.SolanaSquared.evidenceOk, beI, bookAttestedExec, Sum.elim_inr, decide_eq_true_eq]
          exact ⟨mem, pre, ret, e, run, hrun, rfl⟩
        have hok : Discharge.ok (H := H) beI disc = true := by
          simp only [disc, Discharge.ok, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨run.proj.items_nodup, project_items_good run.proj⟩, hord⟩, hevOk⟩
        have hhas : disc.Hashed H Q i :=
          ⟨run.proj.claim_in, (fun _ _ _ _ _ h => by dsimp only [disc] at h; cases h),
            (fun _ _ _ _ _ h x hx => by dsimp only [disc] at h; cases h; exact evItem_hashed_of_in (run.proj.items_in x hx))⟩
        have hcl : disc.claim H i = run.claim := by
          simp only [disc, Discharge.claim, Discharge.blocks, run.claim_eq, run.proj.claim_eq]
        obtain ⟨ds, hlen, hev, hall, hh, hmap⟩ := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
        refine ⟨disc :: ds, by simp [hlen], ?_, by simp [hok, hall], ?_, by simp [hcl, hmap]⟩
        · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨_, _, _, _, _, rfl⟩
          · exact hev x hx
        · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · exact hhas
          · exact hh x hx
    obtain ⟨bundle, hlen, hev, hall, hhas, hmap⟩ := hex e.runs fun _ h => h
    have hbatch : EvidenceBatch H Q beI i pre (recAt mem (mem ret).1) (mem (mem ret).2).1 bundle := {
      positive := by rw [e.out_count]; exact e.count_pos
      bounded := by rw [e.out_count]; exact e.count_le
      size := by rw [e.out_count]; exact hlen.trans e.runs_len
      evidence := hev
      valid := hall
      asked := hhas
      hashed := by rw [hmap]; exact e.chain_in
      endAt := by rw [hmap, e.chain_eq] }
    have hbeEq : deployedEv H Q sponge env N inst0 (headDgOf d.counterImg) i = successOnly beI := by
      unfold deployedEv; rw [ite_eq_right hi]
    rw [hbeEq, ← hpost, ← hcount]
    exact ⟨bundle, successOnly_batch hbatch⟩

/-- **Tree-level `Closing.Runs` with `sbpfEvidenceBook` closing slots 6/7**:
composes `Closing.tree_runs` with `sbpfEvidenceBook_joined` across arbitrary closing/fold trees. -/
theorem sbpfEvidenceBook_tree_runs {M : Type} {H : Comp} {Q : Asked} {sponge : SpongeRel}
    {env : ExecEnv} {inst0 : Dg} {N : PanZk.Zkvm.SolanaSquared.Book.Native M}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg} {inst pre post : Dg} {outs : List Word}
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    (henv : LegacyEnv env) (d : Deployed H env inst0) (noClash : ¬ ManifestClash d sponge)
    (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[PanZk.Zkvm.SolanaSquared.Fold.ordersKey]? = some name →
      ∀ S, Says name S → PanZk.Zkvm.SolanaSquared.Closing.OrdersSay H Q S)
    (righted : ∀ name, ns[PanZk.Zkvm.SolanaSquared.Fold.rightsKey]? = some name →
      ∀ S, Says name S → PanZk.Zkvm.SolanaSquared.Closing.RightsSay H Q S)
    (hslots : ∀ (j : Nat) (name : Dg) (S : Nat → Word), 5 < j → j < 8 →
      ns[j]? = some name → Says name S → BookSays sponge S)
    (tree : PanZk.Zkvm.SolanaSquared.Closing.Proofs H Q Says sponge ns inst pre post outs) :
    PanZk.Zkvm.SolanaSquared.Closing.Runs H Q
      (deployedEv H Q sponge env N inst0 (headDgOf d.counterImg)) Says inst pre post outs :=
  PanZk.Zkvm.SolanaSquared.Closing.tree_runs hs nb hns signed righted
    (sbpfEvidenceBook_joined (N := N) hs hp henv d noClash hslots) tree

open Classical in
/-- Leg-and-inside backend paired with `withMarkedRuns` at `inst0`, matching `Closing.insideBackend`. -/
noncomputable def insideLegMarked {M : Type} (H : Comp) (Q : Asked)
    (ev : Dg → Backend (Seen M ⊕ List (BookRun (compToH H))))
    (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : Backend (Seen M) where
  builtin _ _ := false
  bytecode _ _ := false
  ordered _ _ := false
  leg vk st _ := (PanZk.Zkvm.SolanaSquared.Closing.provenBackend H Q Says inst).leg vk st () ||
    decide (∃ y g program b, PanZk.Zkvm.SolanaSquared.Closing.Inside H Q inst y g program b ∧
      vk = wide (ledgerVk H program g.code) ∧
      st = g.states H b ∧
      PanZk.Zkvm.SolanaSquared.Closing.Runs H Q ev Says b.inst b.pre b.post
        (PanZk.Zkvm.SolanaSquared.Closing.saidOuts H b))
  handover vk u key n next _ := (PanZk.Zkvm.SolanaSquared.Closing.provenBackend H Q Says inst).handover vk u key n next ()
  floor _ _ _ := false
  stuck _ _ _ := false

open Classical in
/-- **Tree-level runtime settlement at `inst0`**:
any tree of batches, folds, and closings (`Proofs`) at `inst0` under `d : Deployed H env inst0`
and `¬ ManifestClash d sponge` settles to kernel actions under `withMarkedRuns` where every
nonempty write comes from `Svm.bpfExecute` under `readingOf H (headDgOf d.counterImg) mark mint`
(`MarkedRan`, with `.mint` writes tied to `wide mint`) or a located `MarkedRequiredClash`. -/
theorem sbpfEvidenceBook_tree_settles {M : Type} {H : Comp} {Q : Asked} {sponge : SpongeRel}
    {cfg : Config} {env : ExecEnv} {inst0 : Dg} {N : PanZk.Zkvm.SolanaSquared.Book.Native M}
    {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (bc : PanZk.Zkvm.SolanaSquared.Book.BookCfg H Q cfg)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    (henv : LegacyEnv env) (d : Deployed H env inst0) (noClash : ¬ ManifestClash d sponge)
    (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[PanZk.Zkvm.SolanaSquared.Fold.ordersKey]? = some name →
      ∀ S, Says name S → PanZk.Zkvm.SolanaSquared.Closing.OrdersSay H Q S)
    (righted : ∀ name, ns[PanZk.Zkvm.SolanaSquared.Fold.rightsKey]? = some name →
      ∀ S, Says name S → PanZk.Zkvm.SolanaSquared.Closing.RightsSay H Q S)
    (hslots : ∀ (j : Nat) (name : Dg) (S : Nat → Word), 5 < j → j < 8 →
      ns[j]? = some name → Says name S → BookSays sponge S)
    {pre post : Dg} {n : Word} {ds es : List PanZk.Zkvm.SolanaSquared.Book.Crossing}
    (hd : ChainIn H Q Dg.zero (PanZk.Zkvm.SolanaSquared.Book.inBlocks ds))
    (he : ChainIn H Q Dg.zero (PanZk.Zkvm.SolanaSquared.Book.outBlocks es))
    (tree : PanZk.Zkvm.SolanaSquared.Closing.Proofs H Q Says sponge ns inst0 pre post
      (n :: (Dg.zero.words ++ ((chain H (PanZk.Zkvm.SolanaSquared.Book.inBlocks ds)).words ++
        (chain H (PanZk.Zkvm.SolanaSquared.Book.outBlocks es)).words))))
    {before : L2State} (g : PanZk.Zkvm.SolanaSquared.Book.Good before)
    (w : PanZk.Zkvm.SolanaSquared.Book.StateIn H Q before)
    (ri : PanZk.Zkvm.SolanaSquared.Book.RootIn H Q before)
    (root : PanZk.Zkvm.SolanaSquared.Book.rootOf H before = pre)
    (nd : PanZk.Zkvm.SolanaSquared.Book.NextDeposits H Q cfg before.inbox ds) :
    let ev := deployedEv H Q sponge env N inst0 (headDgOf d.counterImg)
    let be := withMarkedRuns H env (headDgOf d.counterImg) (insideLegMarked H Q ev Says inst0)
    ∃ (acts : List (Action (Seen M ⊕ List (BookRun (compToH H))))) (after : L2State),
      PanZk.Zkvm.SolanaSquared.applyAll cfg be before acts = some after ∧
      PanZk.Zkvm.SolanaSquared.Book.Good after ∧
      PanZk.Zkvm.SolanaSquared.Book.rootOf H after = post ∧
      acts.flatMap PanZk.Zkvm.SolanaSquared.Book.exitsOf = es.map (fun x => x.pays H) ∧
      ∀ a e b, acts = a ++ .exec e :: b → e.writes ≠ [] →
        (∃ m, PanZk.Zkvm.SolanaSquared.applyAll cfg be before a = some m) ∧
        (∃ runs, (e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs)) ∧ runs ≠ []) ∧
        ∀ m, PanZk.Zkvm.SolanaSquared.applyAll cfg be before a = some m →
          ∀ runs, e.evidence = .bytecode (.inr runs) ∨ e.evidence = .ordered (.inr runs) →
            MarkedRan H env (headDgOf d.counterImg) m e runs ∨
            MarkedRequiredClash H env (headDgOf d.counterImg) (statementOf m e) runs := by
  intro ev be
  haveI : Nonempty (Seen M) := ⟨.oneTime default []⟩
  haveI : Nonempty (Seen M ⊕ List (BookRun (compToH H))) := ⟨.inr []⟩
  have runs := sbpfEvidenceBook_tree_runs (N := N) hs hp nb henv d noClash hns signed righted hslots tree
  have sigs : PanZk.Zkvm.SolanaSquared.Book.TakesSigs H Q be inst0 := by
    refine withMarkedRuns_sigs ?_
    exact {
      leg := fun tx key com d0 a d1 before vk nonce slot u ps path small still ok =>
        let ⟨_, hok⟩ := (PanZk.Zkvm.SolanaSquared.Closing.provenBackend_sigs Says inst0).leg
          tx key com d0 a d1 before vk nonce slot u ps path small still ok
        ⟨.oneTime default [], by show (_ || _) = true; rw [hok]; rfl⟩
      change := fun vk key next n ps path small hu ok =>
        let ⟨_, hok⟩ := (PanZk.Zkvm.SolanaSquared.Closing.provenBackend_sigs Says inst0).change
          vk key next n ps path small hu ok
        ⟨.oneTime default [], hok⟩ }
  have held_be : ∀ y, PanZk.Zkvm.SolanaSquared.Closing.ShownBy H Q ev Says
      (PanZk.Zkvm.SolanaSquared.Closing.Runs H Q ev Says) inst0 y →
      PanZk.Zkvm.SolanaSquared.Book.Held H Q be inst0 y := by
    intro y h
    rcases h with h | h | ⟨g', program, b, i, r'⟩
    · refine h.held fun tx key com d0 a d1 before vk nonce slot pr => ?_
      obtain ⟨_, ok⟩ := PanZk.Zkvm.SolanaSquared.Closing.provenBackend_proofs Says inst0 tx key com d0 a d1 before vk nonce slot pr
      exact ⟨.inl (.oneTime default []), by show (_ || _) = true; rw [ok]; rfl⟩
    · have hev0 : ev inst0 = successOnly (withMarkedRuns H env (headDgOf d.counterImg) (PanZk.Zkvm.SolanaSquared.Book.l1Backend H Q N inst0)) := by
        unfold ev deployedEv; rw [ite_eq_left rfl]
      rw [hev0] at h
      rcases h with success | ⟨_, _, _, _, _, ok, _⟩
      · exact (success.of_same_exec
          (be := successOnly (withMarkedRuns H env (headDgOf d.counterImg)
            (PanZk.Zkvm.SolanaSquared.Book.l1Backend H Q N inst0)))
          (be' := be) (by funext st p; cases p <;> rfl) rfl rfl).held
      · exact Bool.noConfusion ok
    · refine ⟨_, .leg (g'.tx H b) g'.key b.post g'.gain 0#64 0#64 b.pre
        (ledgerVk H program g'.code) g'.nonce g'.slot (.inl (.oneTime default [])) ?_,
        i.asked, i.leg.symm⟩
      show (_ || decide _) = true
      rw [decide_eq_true ⟨y, g', program, b, i, rfl, rfl, r'⟩, Bool.or_true]
  obtain ⟨acts, after, run, g', _, _, endAt, _, _, _, ex⟩ :=
    (PanZk.Zkvm.SolanaSquared.Closing.closing_settles (cl := []) bc sigs held_be trivial
      (fun _ m => absurd m List.not_mem_nil) hd he runs.unfold g w ri root nd).resolve_left nb
  refine ⟨acts, after, run, g', endAt, ex, fun a e b pos nonempty => ?_⟩
  have kind : ∃ p, e.evidence = .bytecode p ∨ e.evidence = .ordered p := by
    subst pos
    have stepAt : ∀ {pre' : List (Action (Seen M ⊕ List (BookRun (compToH H))))} {s s' : L2State},
        PanZk.Zkvm.SolanaSquared.applyAll cfg be s (pre' ++ .exec e :: b) = some s' →
        ∃ m m', PanZk.Zkvm.SolanaSquared.apply cfg be m (.exec e) = some m' := by
      intro pre'
      induction pre' with
      | nil =>
        intro s s' h
        simp only [List.nil_append, PanZk.Zkvm.SolanaSquared.applyAll] at h
        split at h
        · cases h
        · rename_i m a'; exact ⟨s, m, a'⟩
      | cons x pre' ih =>
        intro s s' h
        simp only [List.cons_append, PanZk.Zkvm.SolanaSquared.applyAll] at h
        split at h
        · cases h
        · exact ih h
    obtain ⟨m, m', hm⟩ := stepAt run
    obtain ⟨_, evid, _⟩ := PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears hm).2
    have acc := evid.resolve_left nonempty
    cases hev : e.evidence with
    | bytecode p => exact ⟨p, .inl rfl⟩
    | ordered p => exact ⟨p, .inr rfl⟩
    | builtin p =>
      rw [hev] at acc
      cases p <;> simp [PanZk.Zkvm.SolanaSquared.evidenceOk, be, withMarkedRuns, insideLegMarked] at acc
  obtain ⟨p, hev⟩ := kind
  obtain ⟨hpre, ⟨runs', rfl, someRun⟩, hran⟩ := applyAll_markedRan run a e b p pos hev nonempty
  refine ⟨hpre, ⟨runs', hev, someRun⟩, fun m at_ rs signed => ?_⟩
  have hsame : rs = runs' := Classical.byContradiction fun different =>
    cannot_substitute_runs hev different signed
  exact hran m at_ rs (congrArg Sum.inr hsame.symm)

/-! ## 9. What is refused -/

/-- A stretch of 0 runs is refused directly by `sbpfEvidenceBook` (region 24). -/
#tooth tooth_no_empty_stretch :
    ∀ {H Q mem sponge a0 a1 fi ret fo} {pre inst : Dg},
      IsComp H Q sponge → MlDsaBook.IsPerm sponge → fi.toNat + 256 < 2 ^ 31 →
      (mem (mem ret).2).1 = 0#64 →
      ¬ BookSem sbpfEvidenceBook mem sponge ⟨24#64, a0, a1, fi, ret, fo, 0#64, pre.words ++ inst.words⟩ := by
  intro H Q mem sponge a0 a1 fi ret fo pre inst hs hp hfi h0 hder
  have hcs : (pre.words ++ inst.words).length = 8 := by
    rcases pre with ⟨_, _, _, _⟩; rcases inst with ⟨_, _, _, _⟩; rfl
  obtain ⟨e⟩ := sbpfEvidenceBook_sound hs hp hcs hfi hder
  have hpos := e.count_pos
  rw [← e.out_count, h0] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- A stretch of 65 runs exceeds the 64-run cap and is refused directly by `sbpfEvidenceBook` (region 24). -/
#tooth tooth_bounded_stretch :
    ∀ {H Q mem sponge a0 a1 fi ret fo} {pre inst : Dg},
      IsComp H Q sponge → MlDsaBook.IsPerm sponge → fi.toNat + 256 < 2 ^ 31 →
      (mem (mem ret).2).1 = 65#64 →
      ¬ BookSem sbpfEvidenceBook mem sponge ⟨24#64, a0, a1, fi, ret, fo, 0#64, pre.words ++ inst.words⟩ := by
  intro H Q mem sponge a0 a1 fi ret fo pre inst hs hp hfi h65 hder
  have hcs : (pre.words ++ inst.words).length = 8 := by
    rcases pre with ⟨_, _, _, _⟩; rcases inst with ⟨_, _, _, _⟩; rfl
  obtain ⟨e⟩ := sbpfEvidenceBook_sound hs hp hcs hfi hder
  have hle := e.count_le
  rw [← e.out_count, h65] at hle
  exact absurd hle (by decide)

/-- Nonzero EXECWIT1 feature bits (`features ≠ 0`) are refused directly by `sbpfEvidenceBook` (region 24). -/
#tooth tooth_nonzero_features_refused :
    ∀ {H Q mem sponge a0 a1 fi ret fo} {pre inst : Dg},
      IsComp H Q sponge → MlDsaBook.IsPerm sponge → fi.toNat + 256 < 2 ^ 31 →
      (mem 29#64).2 ≠ 0#64 →
      ¬ BookSem sbpfEvidenceBook mem sponge ⟨24#64, a0, a1, fi, ret, fo, 0#64, pre.words ++ inst.words⟩ := by
  intro H Q mem sponge a0 a1 fi ret fo pre inst hs hp hfi hne hder
  have hcs : (pre.words ++ inst.words).length = 8 := by
    rcases pre with ⟨_, _, _, _⟩; rcases inst with ⟨_, _, _, _⟩; rfl
  obtain ⟨e⟩ := sbpfEvidenceBook_sound hs hp hcs hfi hder
  exact hne e.features_zero

/-- Any counter run whose header `stackLen` disagrees with the manifest's `program/v2` stack size
(e.g. `8192` when `4096` is committed, or `8192`/`131072` when `65536` is committed) is refused by `runOne`. -/
#tooth tooth_wrong_stackLen_refused :
    ∀ {H Q mem sponge tabV0 tabV3} (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3),
      run.spl = false →
      ((mem 19#64).1 = 4096#64 → run.stk ≠ 8192#64) ∧
      ((mem 19#64).1 = 65536#64 → run.stk ≠ 8192#64 ∧ run.stk ≠ 131072#64) := by
  intro H Q mem sponge tabV0 tabV3 run hspl
  have hstk : run.stk = (mem 19#64).1 := by
    have h1 := run.image_stk.symm
    rw [run.image_eq, hspl] at h1
    have h2 : (heapWords mem 13#64 7).getD 12 0#64 = (mem (13#64 + BitVec.ofNat 64 6)).1 :=
      (PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts.heapWords_getD mem 13#64 7 6 (by decide)).1
    exact h1.trans h2
  refine ⟨fun h4 h8 => by rw [hstk, h4] at h8; exact absurd h8 (by decide),
    fun h64 => ⟨fun h8 => by rw [hstk, h64] at h8; exact absurd h8 (by decide),
                fun h128 => by rw [hstk, h64] at h128; exact absurd h128 (by decide)⟩⟩

/-- Any SPL run whose header `textVaddr` (`hdr[36]`) disagrees with the manifest's `program/v2`
word 17 (`(mem 28#64).2`, e.g. `0x100000000` when `0x100000120` is committed) is refused by `runOne`. -/
#tooth tooth_wrong_textVaddr_refused :
    ∀ {H Q mem sponge tabV0 tabV3} (run : JoinedRun H Q mem sponge SparseLifted tabV0 tabV3),
      run.spl = true →
      (mem 28#64).2 = 0x100000120#64 → run.hdr.getD 36 0#64 ≠ 0x100000000#64 := by
  intro H Q mem sponge tabV0 tabV3 run hspl htv heq
  have h1 := run.image_text.symm
  rw [run.image_eq, hspl] at h1
  have h2 : (heapWords mem 22#64 7).getD 13 0#64 = (mem (22#64 + BitVec.ofNat 64 6)).2 :=
    (PanZk.Zkvm.SolanaSquared.SbpfTwoLayouts.heapWords_getD mem 22#64 7 6 (by decide)).2
  have htext : run.hdr.getD 36 0#64 = (mem 28#64).2 := h1.trans h2
  rw [htext, htv] at heq
  exact absurd heq (by decide)

/-- Under legacy `vasAdjust = false`, an sBPF v0 program (`stackFrameGaps = true`) cannot satisfy
`Between` with `cfg.gaps = false` (confirming why `gaps = spl` in `sbpfEvidenceBook` is mandatory). -/
#tooth tooth_v0_requires_stack_gaps :
    ∀ {cfg : SbpfWordSem.Cfg} {tcfg : Sbpf.AgaveConfig} {c : Svm.MemCfg},
      Between cfg tcfg c → c.stackGaps = true → cfg.gaps = true := by
  intro cfg tcfg c hb hg
  rw [← hb.gaps, hb.gaps', hg]

/-! ## 10. Non-vacuity witness (`namespace Witness`): unified finite sponge, certified ELFs, `3 → 10`, and two marks -/

namespace Witness

open Dsig.Compiler.SlabKeccak (keccakRoundBV keccakRounds keccakP12 colParity thetaLimb rhoPiLimb rhoOff rc12)

/-! ### 10a. Materialized Keccak-p12 (`p12Fast`) equivalent to `p12List` -/

private def roundFast (rc : Word) (a : List Word) : List Word :=
  let s (i : Nat) : Word := a.getD i 0#64
  let c : List Word := (List.range 5).map fun x =>
    s x ^^^ s (x + 5) ^^^ s (x + 10) ^^^ s (x + 15) ^^^ s (x + 20)
  let d : List Word := (List.range 5).map fun x =>
    c.getD ((x + 4) % 5) 0#64 ^^^ (c.getD ((x + 1) % 5) 0#64).rotateLeft 1
  let b : List Word := (List.range 25).map fun i =>
    let src := Dsig.Emit.MlDsa.piSrc i
    (s src ^^^ d.getD (src % 5) 0#64).rotateLeft (rhoOff src)
  (List.range 25).map fun i =>
    (b.getD i 0#64 ^^^
      (~~~ b.getD ((i + 1) % 5 + 5 * (i / 5)) 0#64 &&& b.getD ((i + 2) % 5 + 5 * (i / 5)) 0#64)) ^^^
    (if i = 0 then rc else 0#64)

private def roundsFast (n : Nat) (a : List Word) : List Word :=
  (List.range n).foldl (fun st k => roundFast (rc12 k) st) a

def p12Fast (a : List Word) : List Word := roundsFast 12 a

private theorem piSrc_lt (i : Nat) : Dsig.Emit.MlDsa.piSrc i < 25 := by
  unfold Dsig.Emit.MlDsa.piSrc; omega

private theorem keccakRoundBV_congr {rc : Word} {s1 s2 : Nat → Word} (h : ∀ j < 25, s1 j = s2 j)
    (i : Nat) : keccakRoundBV rc s1 i = keccakRoundBV rc s2 i := by
  have hc : ∀ x < 5, colParity s1 x = colParity s2 x := fun x hx => by
    unfold colParity; rw [h x (by omega), h (x + 5) (by omega), h (x + 10) (by omega),
      h (x + 15) (by omega), h (x + 20) (by omega)]
  have hrp : ∀ j, rhoPiLimb s1 j = rhoPiLimb s2 j := fun j => by
    unfold rhoPiLimb thetaLimb
    rw [h _ (piSrc_lt j), hc _ (Nat.mod_lt _ (by decide)), hc _ (Nat.mod_lt _ (by decide))]
  unfold keccakRoundBV
  rw [hrp i, hrp _, hrp _]

private theorem roundFast_getD (rc : Word) (a : List Word) (i : Nat) (hi : i < 25) :
    (roundFast rc a).getD i 0#64 = keccakRoundBV rc (fun j => a.getD j 0#64) i := by
  let s (j : Nat) : Word := a.getD j 0#64
  let c : List Word := (List.range 5).map fun x =>
    s x ^^^ s (x + 5) ^^^ s (x + 10) ^^^ s (x + 15) ^^^ s (x + 20)
  let d : List Word := (List.range 5).map fun x =>
    c.getD ((x + 4) % 5) 0#64 ^^^ (c.getD ((x + 1) % 5) 0#64).rotateLeft 1
  let b : List Word := (List.range 25).map fun j =>
    let src := Dsig.Emit.MlDsa.piSrc j
    (s src ^^^ d.getD (src % 5) 0#64).rotateLeft (rhoOff src)
  have hc : ∀ x < 5, c[x]?.getD 0#64 = colParity s x := fun x hx => by
    simp only [c, List.getElem?_map, List.getElem?_range hx, Option.map_some, Option.getD_some, colParity]
  have hd : ∀ x < 5, d[x]?.getD 0#64 = colParity s ((x + 4) % 5) ^^^ (colParity s ((x + 1) % 5)).rotateLeft 1 := fun x hx => by
    simp only [d, List.getElem?_map, List.getElem?_range hx, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD]
    rw [hc _ (Nat.mod_lt _ (by decide)), hc _ (Nat.mod_lt _ (by decide))]
  have hb : ∀ j < 25, b[j]?.getD 0#64 = rhoPiLimb s j := fun j hj => by
    simp only [b, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, rhoPiLimb, thetaLimb]
    rw [hd _ (Nat.mod_lt _ (by decide))]
  have h1 : (i + 1) % 5 + 5 * (i / 5) < 25 := by omega
  have h2 : (i + 2) % 5 + 5 * (i / 5) < 25 := by omega
  show ((List.range 25).map fun j =>
    (b.getD j 0#64 ^^^
      (~~~ b.getD ((j + 1) % 5 + 5 * (j / 5)) 0#64 &&& b.getD ((j + 2) % 5 + 5 * (j / 5)) 0#64)) ^^^
    (if j = 0 then rc else 0#64)).getD i 0#64 = keccakRoundBV rc s i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, keccakRoundBV]
  rw [hb i hi, hb _ h1, hb _ h2]

private theorem roundsFast_succ (n : Nat) (a : List Word) :
    roundsFast (n + 1) a = roundFast (rc12 n) (roundsFast n a) := by
  unfold roundsFast
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem roundsFast_getD (n : Nat) (a : List Word) :
    ∀ i < 25, (roundsFast n a).getD i 0#64 = keccakRounds n (fun j => a.getD j 0#64) i := by
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    rw [roundsFast_succ, Dsig.Compiler.SlabKeccak.keccakRounds_succ, roundFast_getD _ _ i hi]
    exact keccakRoundBV_congr ih i

/-- Materialized `p12Fast` computes the exact same 25-word permutation as `p12List`. -/
theorem p12Fast_eq_p12List (a : List Word) : p12Fast a = p12List a := by
  have hlen : (p12Fast a).length = 25 := by
    show (roundFast (rc12 11) (roundsFast 11 a)).length = 25
    simp [roundFast]
  refine List.ext_getElem (by rw [hlen, p12List_length]) fun i hi _ => ?_
  have hi25 : i < 25 := by omega
  calc (p12Fast a)[i]
    _ = (p12Fast a).getD i 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    _ = keccakRounds 12 (fun j => a.getD j 0#64) i := roundsFast_getD 12 a i hi25
    _ = (p12List a)[i] := by simp [p12List, keccakP12]

private theorem p12List_eq_fast : p12List = p12Fast := funext fun a => (p12Fast_eq_p12List a).symm

/-- Real 12-round TurboSHAKE256 2-to-1 compression (`domain = 0x1F`, rate 136 bytes). -/
def H0 (a b : Dg) : Dg :=
  headDg (p12List (a.words ++ b.words ++
    [0x1f#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x8000000000000000#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]))

def H0Fast (a b : Dg) : Dg :=
  headDg (p12Fast (a.words ++ b.words ++
    [0x1f#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x8000000000000000#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]))

private theorem H0_eq_fast : H0 = H0Fast := by
  funext a b; unfold H0 H0Fast; rw [p12List_eq_fast]

private def absorbSpecFast (len : Nat) (words : List Word) : Nat → Nat → List Word → List Word
  | _, 0, st => st
  | i, n + 1, st =>
    let block := mkBlockSpec words (17 * i) ((i + 1) * 136 ≥ len) 0 17
    absorbSpecFast len words (i + 1) n (p12Fast (xorListSpec block st))

private theorem absorbSpec31_eq_fast (len : Nat) (words : List Word) :
    ∀ (i n : Nat) (st : List Word), absorbSpec 31 len words i n st = absorbSpecFast len words i n st
  | _, 0, _ => rfl
  | i, n + 1, st => by
    rw [absorbSpec_succ, absorbSpecFast, p12List_eq_fast]
    exact absorbSpec31_eq_fast len words (i + 1) n _

private def framedSpecFast (label : String) (parts : List (Nat × List Word)) : List Word :=
  let (len, packed) := packSpec (framePartsSpec (literalWords label :: parts) ++ [(1, [BitVec.ofNat 64 31])])
  let st := absorbSpecFast len packed 0 ((len + 135) / 136) (List.replicate 25 0#64)
  st.take 6 ++ [st.getD 6 0#64 &&& BitVec.ofNat 64 65535]

private theorem framedSpec_eq_fast (label : String) (parts : List (Nat × List Word)) :
    framedSpec label parts = framedSpecFast label parts := by
  unfold framedSpec spongeSpec framedSpecFast
  dsimp only
  rw [absorbSpec31_eq_fast]

private def programNameSpecFast (image : List Word) : List Word :=
  framedSpecFast "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (image.drop (4 * i)).take 4)) ++
      [(8, [image.getD 16 0#64]), (8, [image.getD 17 0#64])])

private theorem programNameSpec_eq_fast (image : List Word) :
    programNameSpec image = programNameSpecFast image := by
  unfold programNameSpec programNameSpecFast; exact framedSpec_eq_fast ..

private def absorbStatesFast (len : Nat) (words : List Word) : Nat → Nat → List Word → List (List Word)
  | _, 0, _ => []
  | i, n + 1, st =>
    let block := mkBlockSpec words (17 * i) ((i + 1) * 136 ≥ len) 0 17
    let mixed := xorListSpec block st
    mixed :: absorbStatesFast len words (i + 1) n (p12Fast mixed)

private theorem absorbStates31_eq_fast (len : Nat) (words : List Word) :
    ∀ (i n : Nat) (st : List Word), absorbStates 31 len words i n st = absorbStatesFast len words i n st
  | _, 0, _ => rfl
  | i, n + 1, st => by
    rw [absorbStates_succ, absorbStatesFast, p12List_eq_fast]
    exact congrArg (_ :: ·) (absorbStates31_eq_fast len words (i + 1) n _)

private def framedStatesFast (label : String) (parts : List (Nat × List Word)) : List (List Word) :=
  let (len, packed) := packSpec (framePartsSpec (literalWords label :: parts) ++ [(1, [BitVec.ofNat 64 31])])
  absorbStatesFast len packed 0 ((len + 135) / 136) (List.replicate 25 0#64)

private theorem framedStates_eq_fast (label : String) (parts : List (Nat × List Word)) :
    framedStates label parts = framedStatesFast label parts := by
  unfold framedStates spongeStates framedStatesFast
  dsimp only
  rw [absorbStates31_eq_fast]

private def twoBlocksStatesFast (l : List Word) : List (List Word) :=
  let b0 := l.take 17 ++ List.replicate 8 0#64
  [b0, absorbed (p12Fast b0) (l.drop 17)]

private theorem twoBlocksStates_eq_fast (l : List Word) :
    twoBlocksStates l = twoBlocksStatesFast l := by
  unfold twoBlocksStates twoBlocksStatesFast; rw [p12List_eq_fast]

private def entryKeccakStatesFast (idWords chWords bookWords counterImg splImg : List Word) (profile : Word) :
    List (List Word) :=
  let solB := solanaBlocks (d50OfList idWords) (d50OfList chWords)
  let instB := instanceBlocks (headD50 (twoBlocks p12Fast solB)) bookWords
  let cntParts := ((List.range 4).map fun i => (32, (counterImg.drop (4 * i)).take 4)) ++
    [(8, [counterImg.getD 16 0#64]), (8, [counterImg.getD 17 0#64])]
  let splParts := ((List.range 4).map fun i => (32, (splImg.drop (4 * i)).take 4)) ++
    [(8, [splImg.getD 16 0#64]), (8, [splImg.getD 17 0#64])]
  let chParts := [(50, idWords), (0, []), (0, []),
    packSpec [(50, programNameSpecFast counterImg), (50, programNameSpecFast splImg)],
    (32, tokenIdSpec.words), (1, [profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]
  twoBlocksStatesFast solB ++ twoBlocksStatesFast instB ++
    framedStatesFast "solana-squared.program/v2" cntParts ++
    framedStatesFast "solana-squared.program/v2" splParts ++
    framedStatesFast "solana-squared.chain/v1" chParts

private theorem entryKeccakStates_eq_fast (idWords chWords bookWords counterImg splImg : List Word) (profile : Word) :
    entryKeccakStates idWords chWords bookWords counterImg splImg profile =
      entryKeccakStatesFast idWords chWords bookWords counterImg splImg profile := by
  unfold entryKeccakStates entryKeccakStatesFast
  dsimp only
  rw [p12List_eq_fast, twoBlocksStates_eq_fast, twoBlocksStates_eq_fast,
    framedStates_eq_fast, framedStates_eq_fast, framedStates_eq_fast,
    programNameSpec_eq_fast, programNameSpec_eq_fast]

/-! ### 10b. Concrete `legacyFeatures` environment and certified v3 (`counterElf`) + v0 (`splElf`) ELFs -/

def legacyFeatures : Svm.FeatureSet :=
  { active := fun g =>
      g != .virtual_address_space_adjustments &&
      g != .account_data_direct_mapping &&
      g != .direct_account_pointers_in_program_input &&
      g != .provide_instruction_data_offset_in_vm_r2 }

def env0 : ExecEnv :=
  { features := legacyFeatures
    sysvars := {}
    epochStakes := .unavailable
    slot := 0
    heapSize := 32768 }

theorem witness_legacyEnv : LegacyEnv env0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private def pushU16LE (b : ByteArray) (v : Nat) : ByteArray :=
  b.push (UInt8.ofNat (v % 256)) |>.push (UInt8.ofNat ((v / 256) % 256))

private def pushU32LE (b : ByteArray) (v : Nat) : ByteArray :=
  pushU16LE (pushU16LE b (v % 65536)) (v / 65536)

private def pushU64LE (b : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE b (v % 2 ^ 32)) (v / 2 ^ 32)

/-- Strict SIMD-0189 sBPF v3 ELF with empty rodata and `text` at `0x100000000`, entry `0`. -/
def writeStrictV3Elf (text : ByteArray) : ByteArray :=
  let textOff := 64 + 56
  let b := ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let b := pushU16LE b 3          -- ET_DYN
  let b := pushU16LE b 247        -- EM_BPF
  let b := pushU32LE b 1          -- EV_CURRENT
  let b := pushU64LE b 0x100000000 -- e_entry
  let b := pushU64LE b 64         -- e_phoff
  let b := pushU64LE b 0          -- e_shoff
  let b := pushU32LE b 3          -- e_flags = sBPF v3
  let b := pushU16LE b 64         -- e_ehsize
  let b := pushU16LE b 56         -- e_phentsize
  let b := pushU16LE b 1          -- e_phnum
  let b := pushU16LE b 0          -- e_shentsize
  let b := pushU16LE b 0          -- e_shnum
  let b := pushU16LE b 0          -- e_shstrndx
  -- PT_LOAD (PF_X) at 0x100000000
  let b := pushU32LE b 1          -- PT_LOAD
  let b := pushU32LE b 1          -- PF_X
  let b := pushU64LE b textOff
  let b := pushU64LE b 0x100000000
  let b := pushU64LE b 0x100000000
  let b := pushU64LE b text.size
  let b := pushU64LE b text.size
  let b := pushU64LE b 8
  b ++ text

/-- Lenient section-based sBPF v0 ELF with `.text` at `addr = offset = 64` (exercising `fullRoVm`!). -/
def writeLenientV0Elf (text : ByteArray) : ByteArray :=
  let shstr : ByteArray := ByteArray.mk #[
    0, 0x2e, 0x74, 0x65, 0x78, 0x74, 0,                               -- "\0.text\0" (off 1)
    0x2e, 0x73, 0x68, 0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0,          -- ".shstrtab\0" (off 7)
    0, 0, 0, 0, 0, 0, 0]                                              -- 7 B alignment pad (total 24 B)
  let shstrOff := 64 + text.size
  let shoff := shstrOff + shstr.size
  let b := ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let b := pushU16LE b 3          -- ET_DYN
  let b := pushU16LE b 247        -- EM_BPF
  let b := pushU32LE b 1          -- EV_CURRENT
  let b := pushU64LE b 64         -- e_entry = .text addr
  let b := pushU64LE b 0          -- e_phoff
  let b := pushU64LE b shoff      -- e_shoff
  let b := pushU32LE b 0          -- e_flags = sBPF v0
  let b := pushU16LE b 64         -- e_ehsize
  let b := pushU16LE b 56         -- e_phentsize
  let b := pushU16LE b 0          -- e_phnum
  let b := pushU16LE b 64         -- e_shentsize
  let b := pushU16LE b 3          -- e_shnum
  let b := pushU16LE b 2          -- e_shstrndx
  let b := b ++ text ++ shstr
  -- Shdr 0: SHT_NULL
  let b := b ++ Bytes.zeros 64
  -- Shdr 1: .text (SHT_PROGBITS, SHF_ALLOC|SHF_EXECINSTR, addr = offset = 64)
  let b := pushU32LE b 1          -- sh_name = ".text"
  let b := pushU32LE b 1          -- SHT_PROGBITS
  let b := pushU64LE b 6          -- SHF_ALLOC | SHF_EXECINSTR
  let b := pushU64LE b 64         -- sh_addr
  let b := pushU64LE b 64         -- sh_offset
  let b := pushU64LE b text.size  -- sh_size
  let b := pushU32LE b 0          -- sh_link
  let b := pushU32LE b 0          -- sh_info
  let b := pushU64LE b 8          -- sh_addralign
  let b := pushU64LE b 0          -- sh_entsize
  -- Shdr 2: .shstrtab (SHT_STRTAB)
  let b := pushU32LE b 7          -- sh_name = ".shstrtab"
  let b := pushU32LE b 3          -- SHT_STRTAB
  let b := pushU64LE b 0          -- sh_flags
  let b := pushU64LE b 0          -- sh_addr
  let b := pushU64LE b shstrOff   -- sh_offset
  let b := pushU64LE b 17         -- sh_size
  let b := pushU32LE b 0          -- sh_link
  let b := pushU32LE b 0          -- sh_info
  let b := pushU64LE b 1          -- sh_addralign
  pushU64LE b 0                   -- sh_entsize

/-- Concrete 9-slot sBPF v3 counter program (`counter += delta`) with an internal `call +3`
(`stack_len = 65536`, `cuUsed = 9`):
- `0`: `ldxdw r2, [r1 + 128]` (reads 8-byte counter value at `0x400000080`)
- `1`: `ldxb  r3, [r1 + 20728]` (reads 1-byte delta at `0x4000050f8`)
- `2`: `call +3` (internal call to helper at slot 6 → `hasCalls = true`, `stack_len = 65536`)
- `3`: `stxdw [r1 + 128], r0` (writes updated counter back to `0x400000080`)
- `4`: `mov64 r0, 0`; `5`: `exit`
- `6`: `mov64 r0, r2`; `7`: `add64 r0, r3`; `8`: `exit`. -/
def counterWords : List Word :=
  [ 0x0000000000801279#64
  , 0x0000000050f81371#64
  , 0x0000000300001085#64
  , 0x000000000080017b#64
  , 0x00000000000000b7#64
  , 0x0000000000000095#64
  , 0x00000000000020bf#64
  , 0x000000000000300f#64
  , 0x0000000000000095#64 ]

def counterElf : ByteArray :=
  writeStrictV3Elf (wordsToBytes counterWords (8 * counterWords.length))

/-- Concrete 4-slot sBPF v0 program with an internal `call +1` (`stack_len = 131072`,
`.text` at `addr = offset = 64` → `rodataSz = 96` under `fullRoVm`). -/
def splWordsRaw : List Word :=
  [ 0x0000000100000085#64
  , 0x0000000000000095#64
  , 0x00000000000000b7#64
  , 0x0000000000000095#64 ]

def splElf : ByteArray :=
  writeLenientV0Elf (wordsToBytes splWordsRaw (8 * splWordsRaw.length))

private theorem counterCert_ok : (certifyRuntime env0.features counterElf).isOk = true := by
  decide +kernel

def counterRc : RuntimeCertificate env0.features counterElf :=
  match h : certifyRuntime env0.features counterElf with
  | .ok rc => rc
  | .error _ => by exfalso; have hok := counterCert_ok; rw [h] at hok; cases hok

private theorem splCert_ok : (certifyRuntime env0.features splElf).isOk = true := by
  decide +kernel

/-- The `RuntimeCertificate` of `splElf` (sBPF v0), checked by the kernel. -/
def splRc : RuntimeCertificate env0.features splElf :=
  match h : certifyRuntime env0.features splElf with
  | .ok rc => rc
  | .error _ => by exfalso; have hok := splCert_ok; rw [h] at hok; cases hok

/-- Relocated sBPF v0 bytecode of `splElf` (`call +1` tagged with `src = 1`). -/
def splCode0 : List Word :=
  [ 0x0000000100001085#64
  , 0x0000000000000095#64
  , 0x00000000000000b7#64
  , 0x0000000000000095#64 ]

def splRo0 : SbpfWordSem.ByteList :=
  (List.range splRc.loaded.rodataSz).map fun k =>
    ((splRc.loaded.image.extract 0 splRc.loaded.rodataSz).get! k).toBitVec

/-! ### 10c. Concrete `Deployed H0 env0 inst0` carrying both certified ELFs -/

def counterProg0 : Dg := ⟨0#64, 0#64, 0#64, 1#64⟩
def payer0 : Dg := ⟨1#64, 0#64, 0#64, 0#64⟩
def counterAddr0 : Dg := ⟨2#64, 0#64, 0#64, 0#64⟩

private def mkRootsFast (spl : Bool) (code : List Word) (entry : Word) (ro : SbpfWordSem.ByteList) (stk textVaddr : Word) :
    Dg × Dg :=
  let st : Stmt := {
    ver := if spl then .v0 else .v3, code, entry, ro
    textVaddr := textVaddr, roVaddr := if spl then 0x100000000#64 else 0#64
    gaps := spl, regs := fun _ => 0#64, stackLen := stk, heapLen := 32768#64
    inputLen := BitVec.ofNat 64 (legacyLen spl), height := 1#64
    dict := [], tape := [], exitCode := 0#64, cuUsed := 0#64, bus := default }
  let rt := treeTop st (compToH H0Fast)
  (digToDg rt.1, digToDg rt.2)

def counterImg0 : List Word :=
  let rt := mkRootsFast false counterWords 0#64 [] 65536#64 0x100000000#64
  counterProg0.words ++ [3#64, BitVec.ofNat 64 counterWords.length, 0#64, 0#64] ++
    rt.1.words ++ rt.2.words ++ [65536#64, 0x100000000#64]

def splImg0 : List Word :=
  let rt := mkRootsFast true splCode0 0#64 splRo0 131072#64 0x100000040#64
  tokenIdSpec.words ++ [0#64, BitVec.ofNat 64 splCode0.length, 0#64, BitVec.ofNat 64 splRo0.length] ++
    rt.1.words ++ rt.2.words ++ [131072#64, 0x100000040#64]

def idWords0 : List Word := [1#64, 2#64, 3#64, 4#64, 5#64, 6#64, 7#64]
def bookWords0 : List Word := [11#64, 12#64, 13#64, 14#64, 15#64, 16#64]
def profile0 : Word := 0#64

def chWords0 : List Word :=
  framedSpec "solana-squared.chain/v1"
    [(50, idWords0), (0, []), (0, []),
     packSpec [(50, programNameSpec counterImg0), (50, programNameSpec splImg0)],
     (32, tokenIdSpec.words), (1, [profile0]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]

def inst0 : Dg := instanceOfOpening idWords0 chWords0 bookWords0

private theorem counter_code_eq :
    counterWords = (List.range (counterRc.image.text.size / 8)).map fun i =>
      (Trjitt.Sbpf.readU64LE counterRc.image.text (8 * i)).toBitVec := by decide +kernel

private theorem counter_rc_facts :
    counterRc.image.text.size / 8 = 9 ∧
    counterRc.prog.entryPc = 0 ∧
    counterRc.image.version = .v3 ∧
    counterRc.loaded.rodataSz = 0 ∧
    counterRc.prog.version = .v3 ∧
    counterRc.prog.numSlots = 9 ∧
    counterRc.prog.insns.size = 9 ∧
    counterRc.prog.cfg.textVaddr.toBitVec = 0x100000000#64 ∧
    counterRc.prog.cfg.maxCallDepth = SbpfWordSem.maxCallDepth ∧
    counterRc.prog.cfg.stackFrameSize = SbpfWordSem.frameSize ∧
    counterRc.prog.cfg.enableStackFrameGaps = false ∧
    (counterRc.loaded.toProgram env0.features).memCfg.stackGaps = false ∧
    (counterRc.prog.insns.any fun o => match o with
      | some (.callImm _) | some (.callReg _) => true | _ => false) = true := by decide +kernel

private theorem spl_code_eq :
    splCode0 = (List.range (splRc.image.text.size / 8)).map fun i =>
      (Trjitt.Sbpf.readU64LE splRc.image.text (8 * i)).toBitVec := by decide +kernel

private theorem spl_rc_facts :
    splRc.image.text.size / 8 = 4 ∧
    splRc.prog.entryPc = 0 ∧
    splRc.image.version = .v0 ∧
    splRc.loaded.rodataSz = 96 ∧
    splRc.prog.version = .v0 ∧
    splRc.prog.numSlots = 4 ∧
    splRc.prog.insns.size = 4 ∧
    splRc.prog.cfg.textVaddr.toBitVec = 0x100000040#64 ∧
    splRc.prog.cfg.maxCallDepth = SbpfWordSem.maxCallDepth ∧
    splRc.prog.cfg.stackFrameSize = SbpfWordSem.frameSize ∧
    splRc.prog.cfg.enableStackFrameGaps = true ∧
    (splRc.loaded.toProgram env0.features).memCfg.stackGaps = true ∧
    (splRc.prog.insns.any fun o => match o with
      | some (.callImm _) | some (.callReg _) => true | _ => false) = true := by decide +kernel

theorem progOk_of_rc {spl : Bool} {elf : ByteArray}
    (rc : RuntimeCertificate env0.features elf) {code : List Word} {ro : SbpfWordSem.ByteList} {stk textVaddr : Word}
    (hcode : code = (List.range (rc.image.text.size / 8)).map fun i =>
      (Trjitt.Sbpf.readU64LE rc.image.text (8 * i)).toBitVec)
    (hver : rc.image.version = if spl then .v0 else .v3)
    (hnum : rc.prog.numSlots = rc.image.text.size / 8)
    (hsz : rc.image.text.size / 8 < 2 ^ 32) :
    ProgOk
      { ver := if spl then .v0 else .v3, numSlots := BitVec.ofNat 64 code.length
        textVaddr := textVaddr, gaps := spl
        roVaddr := if spl then 0x100000000#64 else 0#64, roLen := BitVec.ofNat 64 ro.length
        stackLen := stk, heapLen := 32768#64, inputLen := BitVec.ofNat 64 (legacyLen spl), budget := 200000#64 }
      (fun i => code.getD i.toNat 0#64) rc.prog := by
  have hclen : code.length = rc.image.text.size / 8 := by rw [hcode]; simp
  have hvEq : SbpfZkExec.ver (if spl then .v0 else .v3) = rc.image.version := by
    rw [hver]; cases spl <;> rfl
  have hv := rc.verified
  rw [← hvEq] at hv
  have hpo := SolanaLift.SbpfZkExec.progOk_of_verify
    (cfg := { ver := if spl then .v0 else .v3, numSlots := BitVec.ofNat 64 code.length
              textVaddr := textVaddr, gaps := spl
              roVaddr := if spl then 0x100000000#64 else 0#64, roLen := BitVec.ofNat 64 ro.length
              stackLen := stk, heapLen := 32768#64, inputLen := BitVec.ofNat 64 (legacyLen spl), budget := 200000#64 })
    hv (by simp [hclen]; omega) (by simp [hclen]; omega)
  have hslotEq : ∀ i : Word, i.toNat < rc.image.text.size / 8 →
      code.getD i.toNat 0#64 = SbpfZkExec.slotWord rc.image.text i := fun i hi => by
    rw [hcode, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp [SbpfZkExec.slotWord, Nat.mul_comm]
  have hdecEq : ∀ pc : Word, pc.toNat < rc.prog.numSlots →
      SbpfWordSem.decode (if spl then .v0 else .v3) (BitVec.ofNat 64 code.length) pc
        (code.getD pc.toNat 0#64) (code.getD (pc + 1#64).toNat 0#64) =
      SbpfWordSem.decode (if spl then .v0 else .v3) (BitVec.ofNat 64 code.length) pc
        (SbpfZkExec.slotWord rc.image.text pc) (SbpfZkExec.slotWord rc.image.text (pc + 1#64)) := by
    intro pc hpc
    have hpc' : pc.toNat < rc.image.text.size / 8 := by omega
    rw [hslotEq pc hpc']
    by_cases hnext : (pc + 1#64).toNat < rc.image.text.size / 8
    · rw [hslotEq (pc + 1#64) hnext]
    · have hnotlt : ¬ pc + 1#64 < BitVec.ofNat 64 code.length := by
        intro hlt
        have hlt' : (pc + 1#64).toNat < (BitVec.ofNat 64 code.length).toNat := hlt
        rw [BitVec.toNat_ofNat, hclen, Nat.mod_eq_of_lt (by omega)] at hlt'
        exact hnext hlt'
      have hne18 : ∀ raw2, SbpfWordSem.decode (if spl then .v0 else .v3) (BitVec.ofNat 64 code.length) pc
          (SbpfZkExec.slotWord rc.image.text pc) raw2 =
          SbpfWordSem.decode (if spl then .v0 else .v3) (BitVec.ofNat 64 code.length) pc
          (SbpfZkExec.slotWord rc.image.text pc) 0#64 := fun raw2 => by
        unfold SbpfWordSem.decode
        dsimp only
        split <;> try rfl
        cases hdis : (if spl then SbpfWordSem.Version.v0 else .v3).disableLddw <;> simp [hnotlt]
      exact (hne18 _).trans (hne18 _).symm
  exact {
    decode := fun pc i hpc hd => hpo.decode pc i hpc (by rwa [← hdecEq pc hpc])
    regs := fun pc i hpc hd => hpo.regs pc i hpc (by rwa [← hdecEq pc hpc])
    jump := fun pc i o hpc hd => hpo.jump pc i o hpc (by rwa [← hdecEq pc hpc]) }

def counterDep0 : DeployedSparse H0 env0 false (counterImg0.drop 4) 65536#64 0x100000000#64 where
  elf := counterElf
  rc := counterRc
  code := counterWords
  ro := []
  code_pos := by decide
  code_lt := by decide
  code_eq := counter_code_eq
  ro_lt := by decide
  entry := 0#64
  entry_lt := by decide
  entry_eq := counter_rc_facts.2.1
  ver_eq := by rw [counter_rc_facts.2.2.1]; rfl
  ro_size_eq := counter_rc_facts.2.2.2.1
  ro_bytes := fun k hk => by cases hk
  stack_eq := by
    dsimp only
    rw [counter_rc_facts.2.2.2.2.2.2.2.2.2.2.2.2, counter_rc_facts.2.2.1]
    decide
  shape_eq := rfl
  roots_eq := by
    rw [H0_eq_fast]
    exact ⟨rfl, rfl⟩
  between := {
    ok := {
      numSlots := by decide
      budget := by decide
      stack := by decide
      stack_frames := fun h => by cases h
      heap := by decide
      input := by decide
      ro := by decide }
    gaps := counter_rc_facts.2.2.2.2.2.2.2.2.2.2.1
    frame := counter_rc_facts.2.2.2.2.2.2.2.2.2.1
    gaps' := counter_rc_facts.2.2.2.2.2.2.2.2.2.2.1.trans counter_rc_facts.2.2.2.2.2.2.2.2.2.2.2.1.symm }
  cfgRel := {
    version := counter_rc_facts.2.2.2.2.1
    numSlots := counter_rc_facts.2.2.2.2.2.1
    insns_size := counter_rc_facts.2.2.2.2.2.2.1.trans counter_rc_facts.2.2.2.2.2.1.symm
    textVaddr := counter_rc_facts.2.2.2.2.2.2.2.1
    maxCallDepth := counter_rc_facts.2.2.2.2.2.2.2.2.1
    stackFrameSize := counter_rc_facts.2.2.2.2.2.2.2.2.2.1
    gaps := counter_rc_facts.2.2.2.2.2.2.2.2.2.2.1 }
  progOk := progOk_of_rc counterRc counter_code_eq counter_rc_facts.2.2.1
    (counter_rc_facts.2.2.2.2.2.1.trans counter_rc_facts.1.symm) (by rw [counter_rc_facts.1]; decide)

def splDep0 : DeployedSparse H0 env0 true (splImg0.drop 4) 131072#64 0x100000040#64 where
  elf := splElf
  rc := splRc
  code := splCode0
  ro := splRo0
  code_pos := by decide
  code_lt := by decide
  code_eq := spl_code_eq
  ro_lt := by simp [splRo0, spl_rc_facts.2.2.2.1]
  entry := 0#64
  entry_lt := by decide
  entry_eq := spl_rc_facts.2.1
  ver_eq := by rw [spl_rc_facts.2.2.1]; rfl
  ro_size_eq := by simp [splRo0]
  ro_bytes := fun k hk => by simp [splRo0] at hk ⊢
  stack_eq := by
    dsimp only
    rw [spl_rc_facts.2.2.2.2.2.2.2.2.2.2.2.2, spl_rc_facts.2.2.1]
    decide
  shape_eq := rfl
  roots_eq := by
    rw [H0_eq_fast]
    exact ⟨rfl, rfl⟩
  between := {
    ok := {
      numSlots := by decide
      budget := by decide
      stack := by decide
      stack_frames := fun _ => by decide
      heap := by decide
      input := by decide
      ro := by
        have hlen : splRo0.length = 96 := by
          unfold splRo0; rw [List.length_map, List.length_range, spl_rc_facts.2.2.2.1]
        rw [hlen]; decide }
    gaps := spl_rc_facts.2.2.2.2.2.2.2.2.2.2.1
    frame := spl_rc_facts.2.2.2.2.2.2.2.2.2.1
    gaps' := spl_rc_facts.2.2.2.2.2.2.2.2.2.2.1.trans spl_rc_facts.2.2.2.2.2.2.2.2.2.2.2.1.symm }
  cfgRel := {
    version := spl_rc_facts.2.2.2.2.1
    numSlots := spl_rc_facts.2.2.2.2.2.1
    insns_size := spl_rc_facts.2.2.2.2.2.2.1.trans spl_rc_facts.2.2.2.2.2.1.symm
    textVaddr := spl_rc_facts.2.2.2.2.2.2.2.1
    maxCallDepth := spl_rc_facts.2.2.2.2.2.2.2.2.1
    stackFrameSize := spl_rc_facts.2.2.2.2.2.2.2.2.2.1
    gaps := spl_rc_facts.2.2.2.2.2.2.2.2.2.2.1 }
  progOk := progOk_of_rc splRc spl_code_eq spl_rc_facts.2.2.1
    (spl_rc_facts.2.2.2.2.2.1.trans spl_rc_facts.1.symm) (by rw [spl_rc_facts.1]; decide)

/-- A deployment of the two ELFs `counterElf` (v3) and `splElf` (v0). -/
def witness_deployed : Deployed H0 env0 inst0 where
  idWords := idWords0
  id_len := rfl
  id_g_lt := by decide
  bookWords := bookWords0
  book_len := rfl
  profile := profile0
  profile_lt := by decide
  counterImg := counterImg0
  counter_len := by simp [counterImg0, counterProg0, Dg.words]
  counter_v3 := rfl
  counter_apart := by decide
  splImg := splImg0
  spl_len := by simp [splImg0, tokenIdSpec, Dg.words]
  spl_v0 := rfl
  spl_id := rfl
  inst_eq := rfl
  counter_cert := counterDep0
  spl_cert := splDep0

/-! ### 10d. Concrete `3 → 10` statement `st0`, `st0.Proves`, `StatesRun`, and `Svm.bpfExecute` -/

def st0 : Stmt where
  ver := .v3
  code := counterWords
  entry := 0#64
  ro := []
  textVaddr := 0x100000000#64
  roVaddr := 0#64
  gaps := false
  regs := legacyInitRegs
  stackLen := 65536#64
  heapLen := 32768#64
  inputLen := 20761#64
  height := 1#64
  dict :=
    [ { addr := 0x400000080#64, before := 3#64, after := 10#64 }
    , { addr := 0x4000050f8#64, before := 7#64, after := 7#64 } ]
  tape := []
  exitCode := 0#64
  cuUsed := 9#64
  bus := default

private theorem readLE_getLsbD (m : SbpfWordSem.Bytes) (a : Word) :
    ∀ (n i : Nat), n ≤ 8 → i < 64 →
      (SbpfWordSem.readLE m a n).getLsbD i =
        if i < 8 * n then (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) else false
  | 0, i, _, _ => by simp [SbpfWordSem.readLE]
  | n + 1, i, hn, hi => by
    simp only [SbpfWordSem.readLE, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8, show i < 8 * (n + 1) by omega, show i / 8 = 0 by omega, show i % 8 = i by omega]
    · have hm0 : (m a).getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact nat_testBit_of_lt (Nat.lt_of_lt_of_le (m a).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hm0, readLE_getLsbD m (a + 1#64) n (i - 8) (by omega) (by omega)]
      simp only [decide_eq_false h8, Bool.false_or, Bool.true_and, Bool.not_false]
      by_cases hlt : i - 8 < 8 * n
      · simp only [hlt, show i < 8 * (n + 1) by omega, ↓reduceIte,
          show (i - 8) % 8 = i % 8 by omega,
          show a + 1#64 + BitVec.ofNat 64 ((i - 8) / 8) = a + BitVec.ofNat 64 (i / 8) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + (i - 8) / 8 = i / 8 by omega]]
      · simp [hlt, show ¬ i < 8 * (n + 1) by omega]

private theorem readLE_hasWord8 {m : SbpfWordSem.Bytes} {a v : Word}
    (h : ∀ k < 8, m (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) :
    SbpfWordSem.readLE m a 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readLE_getLsbD m a 8 i (by decide) hi, ite_eq_left (by omega), h (i / 8) (by omega)]
  simp [show i % 8 < 8 by omega, show 8 * (i / 8) + i % 8 = i by omega]

/-- Direct word-machine proof of `st0.Proves` (`3 → 10` in 9 compute units via internal `call +3`). -/
theorem witness_st0_proves : st0.Proves := by
  refine ⟨{ code := by decide, entry := by decide, ro := by decide, stack := by decide,
            gapped := (fun h => by cases h), heap := by decide, input := by decide, cu := by decide }, ?_⟩
  intro budget sc ro m s hbud _ _ _ hdict hstart
  have hbud9 : 9 ≤ budget.toNat := hbud
  have hltBud : ∀ k : Nat, k < 9 → BitVec.ofNat 64 k < budget := fun k hk => by
    show (BitVec.ofNat 64 k).toNat < budget.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hw0 : HasWord 20761#64 m 0x400000080#64 3#64 := hdict _ List.mem_cons_self
  have hw1 : HasWord 20761#64 m 0x4000050f8#64 7#64 := hdict _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hwl0 : wordLen 20761#64 0x400000080#64 = 8 := by decide
  have hwl1 : wordLen 20761#64 0x4000050f8#64 = 8 := by decide
  have hread0 : SbpfWordSem.readLE m 0x400000080#64 8 = 3#64 :=
    readLE_hasWord8 fun k hk => hw0 k (by rw [hwl0]; exact hk)
  have hread1 : SbpfWordSem.readLE m 0x4000050f8#64 1 = 7#64 := by
    have h0 := hw1 0 (by rw [hwl1]; decide)
    simp only [BitVec.add_zero, Nat.mul_zero] at h0
    simp [SbpfWordSem.readLE, h0]
  have hram0 : SbpfWordSem.ramOk (st0.cfg budget) 0x400000080#64 8 = true := by
    unfold SbpfWordSem.ramOk SbpfWordSem.inRegion SbpfWordSem.inStack
    simp [st0, Stmt.cfg, SbpfWordSem.inputBase, SbpfWordSem.stackBase, SbpfWordSem.heapBase]
  have hram1 : SbpfWordSem.ramOk (st0.cfg budget) 0x4000050f8#64 1 = true := by
    unfold SbpfWordSem.ramOk SbpfWordSem.inRegion SbpfWordSem.inStack
    simp [st0, Stmt.cfg, SbpfWordSem.inputBase, SbpfWordSem.stackBase, SbpfWordSem.heapBase]
  have hr1 : s.regs 1 = 0x400000000#64 := hstart.regs 1 (by decide) (by decide)
  have hr10 : s.regs 10 = 0x200001000#64 := hstart.regs 10 (by decide) (by decide)
  have hpc0 : s.pc = 0#64 := hstart.pc
  have hcu0 : s.cu = 0#64 := hstart.cu
  have hfr0 : s.frames = [] := hstart.frames
  have hmem0 : s.mem = m := hstart.mem
  -- Exact 9-step execution: 0 → 1 → 2 → 6 → 7 → 8 → 3 → 4 → 5 (exit).
  have hd0 : SbpfWordSem.decode .v3 9#64 0#64 (st0.codeWord 0#64) (st0.codeWord 1#64) =
      some (.ldx .b8 2 1 128#16) := by decide
  have hd1 : SbpfWordSem.decode .v3 9#64 1#64 (st0.codeWord 1#64) (st0.codeWord 2#64) =
      some (.ldx .b1 3 1 20728#16) := by decide
  have hd2 : SbpfWordSem.decode .v3 9#64 2#64 (st0.codeWord 2#64) (st0.codeWord 3#64) =
      some (.callImm 6#64) := by decide
  have hd6 : SbpfWordSem.decode .v3 9#64 6#64 (st0.codeWord 6#64) (st0.codeWord 7#64) =
      some (.alu64Reg .mov 0 2) := by decide
  have hd7 : SbpfWordSem.decode .v3 9#64 7#64 (st0.codeWord 7#64) (st0.codeWord 8#64) =
      some (.alu64Reg .add 0 3) := by decide
  have hd8 : SbpfWordSem.decode .v3 9#64 8#64 (st0.codeWord 8#64) (st0.codeWord 9#64) =
      some .exit := by decide
  have hd3 : SbpfWordSem.decode .v3 9#64 3#64 (st0.codeWord 3#64) (st0.codeWord 4#64) =
      some (.stx .b8 1 0 128#16) := by decide
  have hd4 : SbpfWordSem.decode .v3 9#64 4#64 (st0.codeWord 4#64) (st0.codeWord 5#64) =
      some (.alu64Imm .mov 0 0#32) := by decide
  have hd5 : SbpfWordSem.decode .v3 9#64 5#64 (st0.codeWord 5#64) (st0.codeWord 6#64) =
      some .exit := by decide
  have hstep : ∀ (st : SbpfWordSem.St) (k : Nat) (pc : Word) (insn : SbpfWordSem.Insn),
      k < 9 → st.cu = BitVec.ofNat 64 k → st.pc = pc → pc < 9#64 →
      SbpfWordSem.decode .v3 9#64 pc (st0.codeWord pc) (st0.codeWord (pc + 1#64)) = some insn →
      SbpfWordSem.step (st0.cfg budget) st0.codeWord ro
        (SbpfWordSem.tapeSys (st0.cfg budget) ro PanZk.Zkvm.SbpfChipletSound.isRecorded
          (PanZk.Zkvm.SbpfChipletSound.servedSys (st0.cfg budget) sc ro) none) st =
      SbpfWordSem.exec (st0.cfg budget) ro
        (SbpfWordSem.tapeSys (st0.cfg budget) ro PanZk.Zkvm.SbpfChipletSound.isRecorded
          (PanZk.Zkvm.SbpfChipletSound.servedSys (st0.cfg budget) sc ro) none) insn st := fun st k pc insn hk hcu hpc hpclt hdec => by
    unfold SbpfWordSem.step
    have hcond : st.cu < (st0.cfg budget).budget ∧ st.pc < (st0.cfg budget).numSlots :=
      ⟨by rw [hcu]; exact hltBud k hk, by rw [hpc]; exact hpclt⟩
    rw [ite_eq_left hcond]
    change (SbpfWordSem.decode .v3 9#64 st.pc (st0.codeWord st.pc) (st0.codeWord (st.pc + 1#64))).bind _ = _
    rw [hpc, hdec]; rfl
  let s1 : SbpfWordSem.St := { ({ s with cu := 1#64 }).setReg 2 3#64 with pc := 1#64 }
  let s2 : SbpfWordSem.St := { ({ s1 with cu := 2#64 }).setReg 3 7#64 with pc := 2#64 }
  let s3 : SbpfWordSem.St := SbpfWordSem.pushFrame (st0.cfg budget) { s2 with cu := 3#64 } 3#64 6#64
  let s4 : SbpfWordSem.St := { ({ s3 with cu := 4#64 }).setReg 0 3#64 with pc := 7#64 }
  let s5 : SbpfWordSem.St := { ({ s4 with cu := 5#64 }).setReg 0 10#64 with pc := 8#64 }
  let f0 : SbpfWordSem.Frame := ⟨s2.regs 6, s2.regs 7, s2.regs 8, s2.regs 9, s2.regs 10, 3#64⟩
  let s6 : SbpfWordSem.St := SbpfWordSem.popFrame { s5 with cu := 6#64 } f0 []
  let s7 : SbpfWordSem.St := { s6 with cu := 7#64, mem := SbpfWordSem.writeLE m 0x400000080#64 8 10#64, pc := 4#64 }
  let s8 : SbpfWordSem.St := { ({ s7 with cu := 8#64 }).setReg 0 0#64 with pc := 5#64 }
  let s9 : SbpfWordSem.St := { s8 with cu := 9#64 }
  let sys0 := SbpfWordSem.tapeSys (st0.cfg budget) ro PanZk.Zkvm.SbpfChipletSound.isRecorded
    (PanZk.Zkvm.SbpfChipletSound.servedSys (st0.cfg budget) sc ro) none
  have h0_1 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s = some (.cont s1) := by
    rw [hstep s 0 0#64 _ (by decide) hcu0 hpc0 (by decide) hd0]
    simp only [SbpfWordSem.exec, SbpfWordSem.load, SbpfWordSem.MemWidth.bytes, hcu0, hpc0, hr1, hmem0,
      show 0x400000000#64 + SbpfWordSem.sext16 128#16 = 0x400000080#64 by decide,
      hram0, ↓reduceIte, hread0, Option.map_some, s1]
    rfl
  have h1_2 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s1 = some (.cont s2) := by
    rw [hstep s1 1 1#64 _ (by decide) rfl rfl (by decide) hd1]
    have hr1_s1 : s1.regs 1 = 0x400000000#64 := by simp [s1, SbpfWordSem.St.setReg, hr1]
    simp only [SbpfWordSem.exec, SbpfWordSem.load, SbpfWordSem.MemWidth.bytes, hr1_s1,
      show s1.mem = m from hmem0,
      show 0x400000000#64 + SbpfWordSem.sext16 20728#16 = 0x4000050f8#64 by decide,
      hram1, ↓reduceIte, hread1, Option.map_some, s2]
    rfl
  have h2_3 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s2 = some (.cont s3) := by
    rw [hstep s2 2 2#64 _ (by decide) rfl rfl (by decide) hd2]
    have hfr2 : s2.frames = [] := hfr0
    have hlt6 : 6#64 < (st0.cfg budget).numSlots ∧ 0 + 1 < 64 := by
      change 6#64 < 9#64 ∧ 0 + 1 < 64; decide
    simp only [SbpfWordSem.exec, hfr2, List.length_nil, SbpfWordSem.maxCallDepth, hlt6, s3]
    rfl
  have h3_4 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s3 = some (.cont s4) := by
    rw [hstep s3 3 6#64 _ (by decide) rfl rfl (by decide) hd6]
    have hr2_s3 : s3.regs 2 = 3#64 := by simp [s3, s2, s1, SbpfWordSem.pushFrame, SbpfWordSem.St.setReg]
    simp only [SbpfWordSem.exec, SbpfWordSem.evalAlu64, hr2_s3, Option.map_some, s4]
    rfl
  have h4_5 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s4 = some (.cont s5) := by
    rw [hstep s4 4 7#64 _ (by decide) rfl rfl (by decide) hd7]
    have hr0_s4 : s4.regs 0 = 3#64 := by simp [s4, SbpfWordSem.St.setReg]
    have hr3_s4 : s4.regs 3 = 7#64 := by simp [s4, s3, s2, SbpfWordSem.pushFrame, SbpfWordSem.St.setReg]
    simp only [SbpfWordSem.exec, SbpfWordSem.evalAlu64, hr0_s4, hr3_s4, Option.map_some, s5]
    rfl
  have h5_6 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s5 = some (.cont s6) := by
    rw [hstep s5 5 8#64 _ (by decide) rfl rfl (by decide) hd8]
    have hfr5 : s5.frames = [f0] := by change f0 :: s.frames = [f0]; rw [hfr0]
    simp only [SbpfWordSem.exec, hfr5, s6]
    rfl
  have h6_7 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s6 = some (.cont s7) := by
    rw [hstep s6 6 3#64 _ (by decide) rfl rfl (by decide) hd3]
    have hr1_s6 : s6.regs 1 = 0x400000000#64 := by
      simp [s6, s5, s4, s3, s2, s1, SbpfWordSem.popFrame, SbpfWordSem.pushFrame, SbpfWordSem.St.setReg, hr1]
    have hr0_s6 : s6.regs 0 = 10#64 := by
      simp [s6, s5, SbpfWordSem.popFrame, SbpfWordSem.St.setReg]
    simp only [SbpfWordSem.exec, SbpfWordSem.store, SbpfWordSem.MemWidth.bytes, hr1_s6, hr0_s6,
      show s6.mem = m from hmem0,
      show 0x400000000#64 + SbpfWordSem.sext16 128#16 = 0x400000080#64 by decide,
      hram0, ↓reduceIte, Option.map_some, s7]
    rfl
  have h7_8 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s7 = some (.cont s8) := by
    rw [hstep s7 7 4#64 _ (by decide) rfl rfl (by decide) hd4]
    simp only [SbpfWordSem.exec, SbpfWordSem.evalAlu64, Option.map_some, s8]
    rfl
  have h8_9 : SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s8 = some (.exit s9) := by
    rw [hstep s8 8 5#64 _ (by decide) rfl rfl (by decide) hd5]
    simp only [SbpfWordSem.exec, s8, s7, s6, SbpfWordSem.popFrame, s9]
    rfl
  have hrun : SbpfWordSem.runRec (st0.cfg budget) st0.codeWord ro PanZk.Zkvm.SbpfChipletSound.isRecorded
      (PanZk.Zkvm.SbpfChipletSound.servedSys (st0.cfg budget) sc ro) 9 s [] = some s9 := by
    have htail : ∀ c : Bool, (if c then ([] : List SbpfWordSem.CallRecord).tail else []) = [] := fun c => by
      cases c <;> rfl
    simp only [SbpfWordSem.runRec, List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s with | _ => _) = some s9
    rw [h0_1, htail]; simp only [List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s1 with | _ => _) = some s9
    rw [h1_2, htail]; simp only [List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s2 with | _ => _) = some s9
    rw [h2_3, htail]; simp only [List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s3 with | _ => _) = some s9
    rw [h3_4, htail]; simp only [List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s4 with | _ => _) = some s9
    rw [h4_5, htail]; simp only [List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s5 with | _ => _) = some s9
    rw [h5_6, htail]; simp only [List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s6 with | _ => _) = some s9
    rw [h6_7, htail]; simp only [List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s7 with | _ => _) = some s9
    rw [h7_8, htail]; simp only [List.head?_nil]
    change (match SbpfWordSem.step (st0.cfg budget) st0.codeWord ro sys0 s8 with | _ => _) = some s9
    rw [h8_9]; rfl
  refine ⟨9, s9, hrun, ?_, rfl, ?_, ?_⟩
  · simp [s9, s8, SbpfWordSem.St.setReg, st0]
  · intro t ht
    simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · intro k hk
      dsimp only [st0] at hk
      rw [hwl0] at hk
      change SbpfWordSem.writeLE m 0x400000080#64 8 10#64 (0x400000080#64 + BitVec.ofNat 64 k) = _
      unfold SbpfWordSem.writeLE
      have hsub : (0x400000080#64 + BitVec.ofNat 64 k) - 0x400000080#64 = BitVec.ofNat 64 k := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [hk]
    · intro k hk
      dsimp only [st0] at hk
      rw [hwl1] at hk
      change SbpfWordSem.writeLE m 0x400000080#64 8 10#64 (0x4000050f8#64 + BitVec.ofNat 64 k) = _
      unfold SbpfWordSem.writeLE
      have hne : ¬ ((0x4000050f8#64 + BitVec.ofNat 64 k) - 0x400000080#64).toNat < 8 := by
        have hk8 : k < 8 := hk
        bv_omega
      rw [ite_eq_right hne]
      exact hw1 k (by rw [hwl1]; exact hk)
  · intro a ha
    have hne0 : 0x400000080#64 ≠ SbpfWordSem.alignW a := ha _ List.mem_cons_self
    change SbpfWordSem.writeLE m 0x400000080#64 8 10#64 a = m a
    unfold SbpfWordSem.writeLE
    have hnotlt : ¬ (a - 0x400000080#64).toNat < 8 := by
      intro hlt
      apply hne0
      have haEq : a = 0x400000080#64 + BitVec.ofNat 64 (a - 0x400000080#64).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      rw [haEq]
      have hk8 : (a - 0x400000080#64).toNat = 0 ∨ (a - 0x400000080#64).toNat = 1 ∨
          (a - 0x400000080#64).toNat = 2 ∨ (a - 0x400000080#64).toNat = 3 ∨
          (a - 0x400000080#64).toNat = 4 ∨ (a - 0x400000080#64).toNat = 5 ∨
          (a - 0x400000080#64).toNat = 6 ∨ (a - 0x400000080#64).toNat = 7 := by omega
      rcases hk8 with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    rw [ite_eq_right hnotlt]

def counterAcc0 (val : Word) : Svm.Account :=
  ⟨5000000, wordsToBytes (payer0.words ++ [val]) 40, pubkeyOfDg counterProg0, false⟩

def payerAcc0 (lam : Nat) : Svm.Account :=
  ⟨lam, ByteArray.empty, Pubkey.zero, false⟩

def progAcc0 : Svm.Account :=
  ⟨0, ByteArray.empty, Pubkey.bpfLoader, true⟩

def instr0 : InstrInfo :=
  { programIdx := 2
    accounts := #[⟨1, 0, true, false⟩, ⟨0, 1, true, true⟩]
    data := ByteArray.mk #[7] }

def t0 : TxnCtx :=
  { keys := #[pubkeyOfDg payer0, pubkeyOfDg counterAddr0, pubkeyOfDg counterProg0]
    accounts := #[payerAcc0 5000000, counterAcc0 3#64, progAcc0]
    stack := [⟨instr0, 0⟩] }

def tCharged : TxnCtx :=
  { t0 with accounts := #[payerAcc0 4995000, counterAcc0 3#64, progAcc0] }

def name0 : Nat → PanZk.Zkvm.SolanaSquared.Key :=
  fun i => if i = 0 then wide payer0 else wide counterAddr0

theorem witness_resolves : Resolves tCharged instr0 := by
  intro i hi _
  have : i = 0 ∨ i = 1 := by simp [instr0] at hi; omega
  rcases this with rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem witness_ser_exists :
    ∃ sr : Serialized,
      serializeParameters (SerializeCfg.ofFeatures env0.features) tCharged instr0 false = .ok sr ∧
      sr.inputRegions tCharged instr0 = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      sr.buffer.size = 20761 ∧
      sr.preLens.size = 2 ∧
      (∀ i < 2, sr.preLens.getD i 0 = legacyPreLen tCharged instr0 i) ∧
      (∀ k < 8, sr.buffer.get! (128 + k) = byteOfWord 3#64 k) ∧
      (∀ k < 8, sr.buffer.get! (20728 + k) = byteOfWord 7#64 k) ∧
      (∀ j < 88, sr.buffer.get! (8 + j) =
        (AlignedRecord.header false true false (pubkeyOfDg counterAddr0) (pubkeyOfDg counterProg0) 5000000 40).get! j) ∧
      (∀ j < 32, sr.buffer.get! (96 + j) = (wordsToBytes (payer0.words ++ [3#64]) 40).get! j) ∧
      (∀ j < 88, sr.buffer.get! (10384 + j) =
        (AlignedRecord.header true true false (pubkeyOfDg payer0) Pubkey.zero 4995000 0).get! j) := by
  have hvas : (SerializeCfg.ofFeatures env0.features).vasAdjust = false := rfl
  have hptr : (SerializeCfg.ofFeatures env0.features).directAccountPointers = false := rfl
  obtain ⟨sr, hser, hinp, hreg, hbufRaw, _, hpreSz, hpreAt⟩ :=
    serialize_legacy (SerializeCfg.ofFeatures env0.features) hvas tCharged instr0 (pubkeyOfDg counterProg0)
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
  have hsz0 : (legacyRecord tCharged instr0 0).size = 10376 := by
    rw [hrec0]; simp [AlignedRecord.header_size, counterAcc0, wordsToBytes_size, zeros_size, u64le_size]
  have hsz1 : (legacyRecord tCharged instr0 1).size = 10336 := by
    rw [hrec1]; simp [AlignedRecord.header_size, zeros_size, u64le_size]
  have htail0 : legacyTail (SerializeCfg.ofFeatures env0.features).directAccountPointers tCharged instr0 = .empty := by
    simp [legacyTail, hptr]
  have hbufEq : sr.buffer = Bytes.u64le 2 ++ legacyRecord tCharged instr0 0 ++ legacyRecord tCharged instr0 1 ++
      Bytes.u64le 1 ++ instr0.data ++ (pubkeyOfDg counterProg0).bytes := by
    rw [hbufRaw, htail0, ByteArray.append_empty,
      show instr0.accounts.size = 2 from rfl, show instr0.data.size = 1 from rfl, hrecs]
    simp only [ByteArray.append_assoc]
  have hszBuf : sr.buffer.size = 20761 := by
    rw [hbufEq]
    simp only [ByteArray.size_append, hsz0, hsz1, u64le_size, Pubkey.size_eq,
      show instr0.data.size = 1 from rfl]
  have hsh0 : (AlignedRecord.header false true false (pubkeyOfDg counterAddr0) (pubkeyOfDg counterProg0) 5000000 40).size = 88 :=
    AlignedRecord.header_size ..
  have hsh1 : (AlignedRecord.header true true false (pubkeyOfDg payer0) Pubkey.zero 4995000 0).size = 88 :=
    AlignedRecord.header_size ..
  have hsd0 : (counterAcc0 3#64).data.size = 40 := wordsToBytes_size _ 40
  refine ⟨sr, hser, hinp, hreg, hszBuf, hpreSz, hpreAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hbufEq]; simp only [ByteArray.append_assoc]
    rw [get!_append_ba, u64le_size, ite_eq_right (by omega),
        get!_append_ba, hsz0, ite_eq_left (by omega),
        hrec0, record_get!, hsh0, hsd0, zeros_size,
        ite_eq_right (by omega), ite_eq_left (by omega),
        show 128 + k - 8 - 88 = 32 + k by omega]
    show (wordsToBytes (payer0.words ++ [3#64]) 40).get! (32 + k) = byteOfWord 3#64 k
    rw [wordsToBytes_get! _ 40 (32 + k) (by omega)]
    simp [payer0, Dg.words, show (32 + k) / 8 = 4 by omega, show (32 + k) % 8 = k by omega]
  · intro k hk
    rw [hbufEq]; simp only [ByteArray.append_assoc]
    rw [get!_append_ba, u64le_size, ite_eq_right (by omega),
        get!_append_ba, hsz0, ite_eq_right (by omega),
        get!_append_ba, hsz1, ite_eq_right (by omega),
        get!_append_ba, u64le_size, ite_eq_right (by omega),
        get!_append_ba, show instr0.data.size = 1 from rfl]
    by_cases hk0 : k = 0
    · subst hk0; simp [instr0]; decide
    · rw [ite_eq_right (by omega)]
      have hidx : 20728 + k - 8 - 10376 - 10336 - 8 - 1 = k - 1 := by omega
      rw [hidx]
      have hzero : (pubkeyOfDg counterProg0).bytes.get! (k - 1) = 0 := by
        simp only [pubkeyOfDg, wordsToBytes_get! _ 32 (k - 1) (by omega), counterProg0, Dg.words]
        have : (k - 1) / 8 = 0 := by omega
        rw [this]; simp [byteOfWord]
      rw [hzero]
      have hkpos : 1 ≤ k := by omega
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro j hj
    rw [hbufEq]; simp only [ByteArray.append_assoc]
    rw [get!_append_ba, u64le_size, ite_eq_right (by omega),
        get!_append_ba, hsz0, ite_eq_left (by omega),
        hrec0, record_get!, hsh0, ite_eq_left (by omega)]
    simp
  · intro j hj
    rw [hbufEq]; simp only [ByteArray.append_assoc]
    rw [get!_append_ba, u64le_size, ite_eq_right (by omega),
        get!_append_ba, hsz0, ite_eq_left (by omega),
        hrec0, record_get!, hsh0, hsd0, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [show 96 + j - 8 - 88 = j by omega]; rfl
  · intro j hj
    rw [hbufEq]; simp only [ByteArray.append_assoc]
    rw [get!_append_ba, u64le_size, ite_eq_right (by omega),
        get!_append_ba, hsz0, ite_eq_right (by omega),
        get!_append_ba, hsz1, ite_eq_left (by omega),
        hrec1, record_get!, hsh1, ite_eq_left (by omega),
        show 10384 + j - 8 - 10376 = j by omega]

/-- Concrete `StatesRun` and real `Svm.bpfExecute` witness for `counterElf`: `3 → 10` on delta `[7]`. -/
theorem witness_statesRun_and_exec :
    ∃ sr : Serialized,
      StatesRun env0 0 counterRc tCharged instr0 200000 sr st0 200000#64 [] (entryCtx env0 tCharged instr0 sr) ∧
      (∀ s', Ends st0 (entryBytes env0 counterRc sr st0 200000#64) s' →
        let o := returned env0.features sr.preLens instr0 (st0.cfg 200000#64) tCharged s'
        o.result = .ok () ∧
        o.txn.accounts[0]? = some (payerAcc0 4995000) ∧
        o.txn.accounts[1]? = some (counterAcc0 10#64)) ∧
      let o := bpfExecute (executeInstrN 1 env0) env0 tCharged instr0 200000
        ⟨counterRc.loaded, counterRc.loaded.toProgram env0.features⟩ false
      o.result = .ok () ∧
      o.txn.accounts[0]? = some (payerAcc0 4995000) ∧
      o.txn.accounts[1]? = some (counterAcc0 10#64) := by
  obtain ⟨sr, hser, hinp, hreg, hszBuf, hpreSz, hpreAt, hcntB, hdelB, hhd0B, hdat0B, hhd1B⟩ := witness_ser_exists
  let c : SvmSyscalls.SyscallCfg := SvmSyscalls.SyscallCfg.ofProgram counterRc.prog
  let sc : SbpfWordSem.SysCfg := sysCfgOf c
  let j : Sbpf.VmState := Refine.fullRoVm counterRc sr.buffer (Int64.ofInt 200000) 0
  have hroLe : counterRc.loaded.rodataSz ≤ counterRc.loaded.image.size := by
    have hro := counterRc.rodata
    simp only [Refine.rodataB, Bool.and_eq_true, decide_eq_true_eq] at hro
    exact hro.1.1.2
  have hcfg0 : st0.cfg 200000#64 =
      { ver := .v3, numSlots := BitVec.ofNat 64 counterWords.length
        textVaddr := 0x100000000#64, gaps := false
        roVaddr := 0#64, roLen := BitVec.ofNat 64 ([] : SbpfWordSem.ByteList).length
        stackLen := 65536#64, heapLen := 32768#64, inputLen := BitVec.ofNat 64 (legacyLen false), budget := 200000#64 } := rfl
  have hsr_states : StatesRun env0 0 counterRc tCharged instr0 200000 sr st0 200000#64 [] (entryCtx env0 tCharged instr0 sr) := {
    serialized := hser
    input := hinp
    regions := hreg
    small := by rw [hszBuf]; decide
    noVas := rfl
    cu_lt := by decide
    heap := by decide
    heapMax := by decide
    units := by decide
    covers := by decide
    between := by
      rw [hcfg0]
      exact {
        ok := {
          numSlots := by decide
          budget := by decide
          stack := by decide
          stack_frames := fun h => by cases h
          heap := by decide
          input := by decide
          ro := by decide }
        gaps := counter_rc_facts.2.2.2.2.2.2.2.2.2.2.1
        frame := counter_rc_facts.2.2.2.2.2.2.2.2.2.1
        gaps' := counter_rc_facts.2.2.2.2.2.2.2.2.2.2.1.trans counter_rc_facts.2.2.2.2.2.2.2.2.2.2.2.1.symm }
    cfgRel := by rw [hcfg0]; exact counterDep0.cfgRel
    prog := by rw [hcfg0]; exact counterDep0.progOk
    height := rfl
    entry := ⟨sc, c, j, entryMemory counterRc.loaded env0.heapSize sr.buffer tCharged.resizeDelta,
      sysCfgOf_rel (fun _ => rfl),
      by dsimp only [c, SvmSyscalls.SyscallCfg.ofProgram],
      by dsimp only [c, SvmSyscalls.SyscallCfg.ofProgram],
      by dsimp only [c, SvmSyscalls.SyscallCfg.ofProgram, tCharged, t0, TxnCtx.stackHeight]; rfl,
      by dsimp only [c, SvmSyscalls.SyscallCfg.ofProgram],
      Or.inr (by change j = Refine.fullRoVm counterRc sr.buffer (Int64.ofInt 200000) 0; rfl),
      { stack_vaddr := rfl
        stack_size := by
          dsimp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, st0, Stmt.cfg]
          rw [Trjitt.Sbpf.zeroByteArray_size]
          have hmain : ∀ f : Option Trjitt.Sbpf.Insn → Bool,
              (∀ o, f o = match o with | some (.callImm _) | some (.callReg _) => true | _ => false) →
              (if (!counterRc.prog.insns.any f) = true then 4096
               else if counterRc.image.version.stackFrameGaps = true then 131072 else 65536) =
              (65536#64 : Word).toNat := fun f hf => by
            have hany : counterRc.prog.insns.any f = true := by
              rw [show f = _ from funext hf]; exact counter_rc_facts.2.2.2.2.2.2.2.2.2.2.2.2
            simp only [hany, counter_rc_facts.2.2.1]; decide
          exact hmain _ fun o => by rcases o with _ | ins; rfl; cases ins <;> rfl
        stack_writable := rfl
        heap_vaddr := rfl
        heap_size := by simp [j, Refine.fullRoVm, MainnetBench.scenarioVm, st0, Stmt.cfg]
        heap_writable := rfl
        input_vaddr := rfl
        input_size := by show sr.buffer.data.size = 20761; rw [ByteArray.size_data]; exact hszBuf
        input_writable := rfl
        ro_vaddr := by
          show (UInt64.ofNat (Refine.roBase counterRc.image)).toBitVec = 0#64
          unfold Refine.roBase; rw [counter_rc_facts.2.2.1]; decide
        ro_size := by
          show (counterRc.loaded.image.extract 0 counterRc.loaded.rodataSz).size = 0
          rw [ByteArray.size_extract, Nat.min_eq_left hroLe, Nat.sub_zero, counter_rc_facts.2.2.2.1]
        ext := rfl },
      by dsimp only [j, Refine.fullRoVm, MainnetBench.scenarioVm]; rw [counter_rc_facts.2.1]; decide,
      (fun k hk => by cases hk),
      { r0 := by
          have hbump := counterRc.version
          dsimp only [initSt, st0, legacyInitRegs]
          simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, hbump, Bool.false_eq_true, ↓reduceIte]
          decide
        regs := fun i hi1 hi2 => by
          have hbump := counterRc.version
          dsimp only [initSt, st0, legacyInitRegs]
          simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, hbump, Bool.false_eq_true, ↓reduceIte]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega
        pc := by
          unfold initSt; simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, counter_rc_facts.2.1, st0]
        cu := rfl
        frames := rfl
        mem := rfl },
      by intro w hw
         simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hw
         rcases hw with rfl | rfl
         · intro k hk
           have hk8 : k < 8 := by
             dsimp only [st0] at hk
             rw [show wordLen 20761#64 0x400000080#64 = 8 by decide] at hk; exact hk
           have haddr : (0x400000080#64 + BitVec.ofNat 64 k).toNat = 0x400000000 + (128 + k) := by
             rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
           dsimp only [guestBytes, j, Refine.fullRoVm, MainnetBench.scenarioVm]
           change (if (0x400000080#64 + BitVec.ofNat 64 k).toNat < SbpfWordSem.heapBase.toNat then _
                   else if (0x400000080#64 + BitVec.ofNat 64 k).toNat < SbpfWordSem.inputBase.toNat then _
                   else _) = _
           rw [haddr]
           simp only [show ¬ (0x400000000 + (128 + k)) < SbpfWordSem.heapBase.toNat by show ¬ _ < 0x300000000; omega,
             show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl,
             show ¬ (0x400000000 + (128 + k)) < 0x400000000 by omega,
             ↓reduceIte, Nat.add_sub_cancel_left]
           rw [hcntB k hk8]; simp [byteOfWord]
         · intro k hk
           have hk8 : k < 8 := by
             dsimp only [st0] at hk
             rw [show wordLen 20761#64 0x4000050f8#64 = 8 by decide] at hk; exact hk
           have haddr : (0x4000050f8#64 + BitVec.ofNat 64 k).toNat = 0x400000000 + (20728 + k) := by
             rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
           dsimp only [guestBytes, j, Refine.fullRoVm, MainnetBench.scenarioVm]
           change (if (0x4000050f8#64 + BitVec.ofNat 64 k).toNat < SbpfWordSem.heapBase.toNat then _
                   else if (0x4000050f8#64 + BitVec.ofNat 64 k).toNat < SbpfWordSem.inputBase.toNat then _
                   else _) = _
           rw [haddr]
           simp only [show ¬ (0x400000000 + (20728 + k)) < SbpfWordSem.heapBase.toNat by show ¬ _ < 0x300000000; omega,
             show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl,
             show ¬ (0x400000000 + (20728 + k)) < 0x400000000 by omega,
             ↓reduceIte, Nat.add_sub_cancel_left]
           rw [hdelB k hk8]; simp [byteOfWord],
      Shape.refl _,
      rfl⟩
    records := rfl
    invokes := fun _ h => nomatch h
    callees := fun _ h => nomatch h }
  have hafter : ∀ s', Ends st0 (entryBytes env0 counterRc sr st0 200000#64) s' →
      let o := returned env0.features sr.preLens instr0 (st0.cfg 200000#64) tCharged s'
      o.result = .ok () ∧
      o.txn.accounts[0]? = some (payerAcc0 4995000) ∧
      o.txn.accounts[1]? = some (counterAcc0 10#64) := by
    intro s' ends
    let buf := inputOf (st0.cfg 200000#64) s'
    have hbufSz : buf.size = 20761 := by
      show ((SbpfWordSem.readBytes _ _ _).map UInt8.ofBitVec).toArray.size = 20761
      simp [SbpfWordSem.readBytes, st0, Stmt.cfg]
    have hbufAt : ∀ idx < 20761, buf.get! idx = UInt8.ofBitVec (s'.mem (SbpfWordSem.inputBase + BitVec.ofNat 64 idx)) :=
      fun idx hidx => by
        have hlen : (st0.cfg 200000#64).inputLen.toNat = 20761 := rfl
        dsimp only [buf, inputOf, ofByteList]
        rw [hlen, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
            List.getElem?_toArray, List.getElem?_map, readBytes_getElem?]
        simp [hidx]
    have hmaskEq : ∀ w : Word, w &&& ~~~7#64 = (w >>> 3) <<< 3 := fun w => by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      by_cases h3 : i < 3
      · have h7 : (7#64 : Word).getLsbD i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        simp [h3, h7]
      · have h7 : (7#64 : Word).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit]
          have hdiv : 7 >>> i = 0 := by
            rw [Nat.shiftRight_eq_div_pow]
            apply Nat.div_eq_of_lt
            have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ i)
            omega
          rw [hdiv]; rfl
        simp only [h3, h7, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
        have hsub : 3 + (i - 3) = i := by omega
        have hsub' : (i - 3) + 3 = i := by omega
        first | rw [hsub] | rw [hsub']
    have hmask : ∀ w : Word, (w &&& ~~~7#64).toNat = w.toNat - w.toNat % 8 := fun w => by
      rw [hmaskEq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
      have hlt := w.isLt
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega
    have hbufUnch : ∀ idx < 20761, ¬ (128 ≤ idx ∧ idx < 136) → ¬ (20728 ≤ idx ∧ idx < 20736) →
        buf.get! idx = sr.buffer.get! idx := by
      intro idx hidx hne1 hne2
      rw [hbufAt idx hidx]
      have hrest := ends.rest (SbpfWordSem.inputBase + BitVec.ofNat 64 idx) fun w hw => by
        simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · intro heq; apply hne1
          have hto := congrArg BitVec.toNat heq
          unfold SbpfWordSem.alignW at hto
          rw [hmask] at hto
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl,
              Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 0x400000000 + idx < 2 ^ 64)] at hto
          omega
        · intro heq; apply hne2
          have hto := congrArg BitVec.toNat heq
          unfold SbpfWordSem.alignW at hto
          rw [hmask] at hto
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl,
              Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 0x400000000 + idx < 2 ^ 64)] at hto
          omega
      rw [hrest]
      have hent : entryBytes env0 counterRc sr st0 200000#64 (SbpfWordSem.inputBase + BitVec.ofNat 64 idx) =
          (sr.buffer.get! idx).toBitVec := by
        unfold entryBytes guestBytes MainnetBench.scenarioVm
        have ha : (SbpfWordSem.inputBase + BitVec.ofNat 64 idx).toNat = 0x400000000 + idx := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have : SbpfWordSem.inputBase.toNat = 0x400000000 := rfl; rw [this]; omega
        rw [ha]
        simp only [show ¬ (0x400000000 + idx) < SbpfWordSem.heapBase.toNat by show ¬ _ < 0x300000000; omega,
          show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl,
          show ¬ (0x400000000 + idx) < 0x400000000 by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hent, UInt8.ofBitVec_toBitVec]
    have hbufCnt : ∀ k < 8, buf.get! (128 + k) = byteOfWord 10#64 k := fun k hk => by
      rw [hbufAt (128 + k) (by omega)]
      have hw := ends.after _ List.mem_cons_self k
        (by dsimp only [st0]; rw [show wordLen 20761#64 0x400000080#64 = 8 by decide]; exact hk)
      have haddr : SbpfWordSem.inputBase + BitVec.ofNat 64 (128 + k) = 0x400000080#64 + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp [SbpfWordSem.inputBase]; omega
      rw [haddr, hw]; rfl
    have hcntLam : loadLE buf (8 + AlignedRecord.lamportsOff) 8 = 5000000 := by
      exact loadLE_eight_word buf 80 5000000#64 fun k hk => by
        rw [hbufUnch (80 + k) (by omega) (by omega) (by omega),
            show 80 + k = 8 + (72 + k) by omega, hhd0B (72 + k) (by omega)]
        change (AlignedRecord.header false true false (pubkeyOfDg counterAddr0) (pubkeyOfDg counterProg0)
          (5000000#64 : Word).toNat (40#64 : Word).toNat).get! (72 + k) = _
        rw [header_get! false true counterAddr0 counterProg0 5000000#64 40#64 (72 + k) (by omega)]
        simp [show (72 + k) / 8 = 9 by omega, show (72 + k) % 8 = k by omega, counterAddr0, counterProg0, Dg.words]
    have hcntLen : loadLE buf (8 + AlignedRecord.dataLenOff) 8 = 40 := by
      exact loadLE_eight_word buf 88 40#64 fun k hk => by
        rw [hbufUnch (88 + k) (by omega) (by omega) (by omega),
            show 88 + k = 8 + (80 + k) by omega, hhd0B (80 + k) (by omega)]
        change (AlignedRecord.header false true false (pubkeyOfDg counterAddr0) (pubkeyOfDg counterProg0)
          (5000000#64 : Word).toNat (40#64 : Word).toNat).get! (80 + k) = _
        rw [header_get! false true counterAddr0 counterProg0 5000000#64 40#64 (80 + k) (by omega)]
        simp [show (80 + k) / 8 = 10 by omega, show (80 + k) % 8 = k by omega, counterAddr0, counterProg0, Dg.words]
    have hcntOwn : buf.extract (8 + AlignedRecord.ownerOff) (8 + AlignedRecord.ownerOff + 32) = (pubkeyOfDg counterProg0).bytes := by
      change buf.extract 48 80 = (pubkeyOfDg counterProg0).bytes
      apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, Pubkey.size_eq])
      intro k hk
      have hk32 : k < 32 := by rw [ByteArray.size_extract] at hk; simp [hbufSz] at hk; omega
      rw [get!_extract_ba buf 48 80 k (by rw [hbufSz]; decide) hk32,
          hbufUnch (48 + k) (by omega) (by omega) (by omega),
          show 48 + k = 8 + (40 + k) by omega, hhd0B (40 + k) (by omega)]
      change (AlignedRecord.header false true false (pubkeyOfDg counterAddr0) (pubkeyOfDg counterProg0)
        (5000000#64 : Word).toNat (40#64 : Word).toNat).get! (40 + k) = _
      rw [header_get! false true counterAddr0 counterProg0 5000000#64 40#64 (40 + k) (by omega)]
      simp only [pubkeyOfDg, wordsToBytes_get! _ 32 k hk32]
      have hq : k / 8 < 4 := by omega
      have hdiv : (40 + k) / 8 = 5 + k / 8 := by omega
      have hmod : (40 + k) % 8 = k % 8 := by omega
      rw [hdiv, hmod]
      generalize k / 8 = q at hq
      rcases q with _ | _ | _ | _ | q <;> first | rfl | omega
    have hcntData : buf.extract (8 + AlignedRecord.dataOff) (8 + AlignedRecord.dataOff + 40) = (counterAcc0 10#64).data := by
      change buf.extract 96 136 = (counterAcc0 10#64).data
      apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, counterAcc0, wordsToBytes_size])
      intro k hk
      have hk40 : k < 40 := by rw [ByteArray.size_extract] at hk; simp [hbufSz] at hk; omega
      rw [get!_extract_ba buf 96 136 k (by rw [hbufSz]; decide) hk40]
      by_cases hk32 : k < 32
      · rw [hbufUnch (96 + k) (by omega) (by omega) (by omega), hdat0B k hk32]
        simp only [counterAcc0, wordsToBytes_get! _ 40 k hk40]
        have hq : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 := by omega
        rcases hq with h | h | h | h <;> simp [h, payer0, Dg.words]
      · rw [show 96 + k = 128 + (k - 32) by omega, hbufCnt (k - 32) (by omega)]
        simp only [counterAcc0, wordsToBytes_get! _ 40 k hk40, payer0, Dg.words,
          show k / 8 = 4 by omega, show k % 8 = k - 32 by omega]; rfl
    have hpayLam : loadLE buf (10384 + AlignedRecord.lamportsOff) 8 = 4995000 := by
      exact loadLE_eight_word buf 10456 4995000#64 fun k hk => by
        rw [hbufUnch (10456 + k) (by omega) (by omega) (by omega),
            show 10456 + k = 10384 + (72 + k) by omega, hhd1B (72 + k) (by omega)]
        change (AlignedRecord.header true true false (pubkeyOfDg payer0) Pubkey.zero
          (4995000#64 : Word).toNat (0#64 : Word).toNat).get! (72 + k) = _
        have hhd := header_get! true true payer0 Dg.zero 4995000#64 0#64 (72 + k) (by omega)
        rw [pubkeyOfDg_zero] at hhd; rw [hhd]
        simp [show (72 + k) / 8 = 9 by omega, show (72 + k) % 8 = k by omega, payer0, Dg.zero, Dg.words]
    have hpayLen : loadLE buf (10384 + AlignedRecord.dataLenOff) 8 = 0 := by
      exact loadLE_eight_word buf 10464 0#64 fun k hk => by
        rw [hbufUnch (10464 + k) (by omega) (by omega) (by omega),
            show 10464 + k = 10384 + (80 + k) by omega, hhd1B (80 + k) (by omega)]
        change (AlignedRecord.header true true false (pubkeyOfDg payer0) Pubkey.zero
          (4995000#64 : Word).toNat (0#64 : Word).toNat).get! (80 + k) = _
        have hhd := header_get! true true payer0 Dg.zero 4995000#64 0#64 (80 + k) (by omega)
        rw [pubkeyOfDg_zero] at hhd; rw [hhd]
        simp [show (80 + k) / 8 = 10 by omega, show (80 + k) % 8 = k by omega, payer0, Dg.zero, Dg.words]
    have hpayOwn : buf.extract (10384 + AlignedRecord.ownerOff) (10384 + AlignedRecord.ownerOff + 32) = Pubkey.zero.bytes := by
      change buf.extract 10424 10456 = Pubkey.zero.bytes
      apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz, Pubkey.size_eq])
      intro k hk
      have hk32 : k < 32 := by rw [ByteArray.size_extract] at hk; simp [hbufSz] at hk; omega
      rw [get!_extract_ba buf 10424 10456 k (by rw [hbufSz]; decide) hk32,
          hbufUnch (10424 + k) (by omega) (by omega) (by omega),
          show 10424 + k = 10384 + (40 + k) by omega, hhd1B (40 + k) (by omega)]
      change (AlignedRecord.header true true false (pubkeyOfDg payer0) Pubkey.zero
        (4995000#64 : Word).toNat (0#64 : Word).toNat).get! (40 + k) = _
      have hhd := header_get! true true payer0 Dg.zero 4995000#64 0#64 (40 + k) (by omega)
      rw [pubkeyOfDg_zero] at hhd; rw [hhd, ← pubkeyOfDg_zero]
      simp only [pubkeyOfDg, wordsToBytes_get! _ 32 k hk32]
      have hq : k / 8 < 4 := by omega
      have hdiv : (40 + k) / 8 = 5 + k / 8 := by omega
      have hmod : (40 + k) % 8 = k % 8 := by omega
      rw [hdiv, hmod]
      generalize k / 8 = q at hq
      rcases q with _ | _ | _ | _ | q <;> first | rfl | omega
    have hs0 := abiV1Step_legacy_data (SerializeCfg.ofFeatures env0.features) rfl instr0 sr.preLens buf 0 8 #[] tCharged
      ⟨1, 0, true, false⟩ (counterAcc0 3#64) (counterAcc0 10#64).data rfl rfl (array_not_contains (by decide))
      (by rw [hpreAt 0 (by decide)]; simp [legacyPreLen, instr0, tCharged, t0, Serialize.duplicateOf, counterAcc0, wordsToBytes_size])
      (by simp [counterAcc0, wordsToBytes_size]) rfl rfl rfl hcntLam
      (by simpa [counterAcc0, wordsToBytes_size] using hcntLen) (by simp [counterAcc0, wordsToBytes_size, maxPermittedDataLength])
      (by simp only [AlignedRecord.dataOff, hbufSz, counterAcc0, wordsToBytes_size]; decide) hcntData hcntOwn
    let t1 := tCharged.setAccount 1 (counterAcc0 10#64)
    have hs1 := abiV1Step_legacy_unchanged (SerializeCfg.ofFeatures env0.features) rfl instr0 sr.preLens buf 1 10384 #[1] t1
      ⟨0, 1, true, true⟩ (payerAcc0 4995000) rfl rfl (array_not_contains (by decide))
      (by rw [hpreAt 1 (by decide)]; simp [legacyPreLen, instr0, tCharged, t0, Serialize.duplicateOf, Serialize.indexByte, payerAcc0])
      hpayLam (by simpa [payerAcc0] using hpayLen) (by simp [payerAcc0, maxPermittedDataLength])
      (by simp only [AlignedRecord.dataOff, hbufSz, payerAcc0, ByteArray.size_empty]; decide)
      (by change buf.extract 10472 10472 = .empty
          apply byteArray_ext_get! (by rw [ByteArray.size_extract]; simp [hbufSz])
          intro k hk; rw [ByteArray.size_extract] at hk; simp [hbufSz] at hk)
      hpayOwn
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
    have hret : returned env0.features sr.preLens instr0 (st0.cfg 200000#64) tCharged s' =
        { txn := t1, cu := 200000 - st0.cuUsed.toNat, result := .ok () } := by
      unfold returned
      rw [ends.exitCode, show st0.exitCode = 0#64 from rfl]
      simp only [↓reduceIte]
      rw [hdes, ends.cu]; rfl
    rw [hret]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨s₁, hrun, hends⟩ := proved_invoking_refines hsr_states witness_st0_proves
  have hret := hafter s₁ hends
  refine ⟨sr, hsr_states, hafter, ?_⟩
  simpa [hrun, show (entryCtx env0 tCharged instr0 sr).txn = tCharged from rfl] using hret

/-! ### 10e. One finite `sponge0` with `d0.keccakStates` and `st0`'s `sparseBlocks` -/

def d0States : List (List Word) :=
  entryKeccakStates idWords0 chWords0 bookWords0 counterImg0 splImg0 profile0

def st0Pairs : List (Dg × Dg) :=
  (SbpfSparseSound.sparseBlocks st0 (compToH H0) SbpfChipletSound.zeroD).map fun p => (digToDg p.1, digToDg p.2)

def Q0 : Asked := fun a b => (a, b) ∈ st0Pairs

def sponge0 : SpongeRel := fun io =>
  (∃ s ∈ d0States, io = s ++ p12List s) ∨
  (∃ p ∈ st0Pairs, io = p.1.words ++ p.2.words ++ (H0 p.1 p.2).words)

private def chWords0Fast : List Word :=
  framedSpecFast "solana-squared.chain/v1"
    [(50, idWords0), (0, []), (0, []),
     packSpec [(50, programNameSpecFast counterImg0), (50, programNameSpecFast splImg0)],
     (32, tokenIdSpec.words), (1, [profile0]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]

private theorem chWords0_eq_fast : chWords0 = chWords0Fast := by
  unfold chWords0 chWords0Fast
  rw [framedSpec_eq_fast, programNameSpec_eq_fast, programNameSpec_eq_fast]

private def d0StatesFast : List (List Word) :=
  entryKeccakStatesFast idWords0 chWords0Fast bookWords0 counterImg0 splImg0 profile0

private theorem d0States_eq_fast : d0States = d0StatesFast := by
  unfold d0States d0StatesFast
  rw [chWords0_eq_fast, entryKeccakStates_eq_fast]

private def st0PairsFast : List (Dg × Dg) :=
  (SbpfSparseSound.sparseBlocks st0 (compToH H0Fast) SbpfChipletSound.zeroD).map fun p => (digToDg p.1, digToDg p.2)

private theorem st0Pairs_eq_fast : st0Pairs = st0PairsFast := by
  unfold st0Pairs st0PairsFast; rw [H0_eq_fast]

private theorem d0States_len : ∀ s ∈ d0States, s.length = 25 := by
  rw [d0States_eq_fast]
  have h : d0StatesFast.all (fun s => s.length == 25) = true := by decide +kernel
  intro s hs
  exact beq_iff_eq.1 (List.all_eq_true.1 h s hs)

private theorem dg_words_len (d : Dg) : d.words.length = 4 := by
  rcases d with ⟨_, _, _, _⟩; rfl

private theorem dg_words_inj {a b : Dg} (h : a.words = b.words) : a = b := by
  rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
  simp only [Dg.words, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

theorem witness_isComp : IsComp H0 Q0 sponge0 := by
  intro a b r hsp
  rcases hsp with ⟨s, hs, heq⟩ | ⟨p, hp, heq⟩
  · exfalso
    have h1 := congrArg List.length heq
    simp only [List.length_append, dg_words_len, d0States_len s hs, p12List_length] at h1
    omega
  · have h1 : a.words = p.1.words := by
      have ht := congrArg (List.take 4) heq
      simpa only [List.append_assoc, take_append_eq (dg_words_len _)] using ht
    have h2 : b.words ++ r.words = p.2.words ++ (H0 p.1 p.2).words := by
      have hd := congrArg (List.drop 4) heq
      simpa only [List.append_assoc, drop_append_eq (dg_words_len _)] using hd
    have h2a : b.words = p.2.words := by
      have ht := congrArg (List.take 4) h2
      simpa only [take_append_eq (dg_words_len _)] using ht
    have h3 : r.words = (H0 p.1 p.2).words := by
      have hd := congrArg (List.drop 4) h2
      simpa only [drop_append_eq (dg_words_len _)] using hd
    obtain rfl : a = p.1 := dg_words_inj h1
    obtain rfl : b = p.2 := dg_words_inj h2a
    exact ⟨dg_words_inj h3, hp⟩

theorem witness_isPerm : MlDsaBook.IsPerm sponge0 := by
  intro ins outs hins houts hsp i hi
  rcases hsp with ⟨s, hs, heq⟩ | ⟨p, _, heq⟩
  · have hs25 : s.length = 25 := d0States_len s hs
    have h1 : ins = s := by
      have ht := congrArg (List.take 25) heq
      rwa [take_append_eq hins, take_append_eq hs25] at ht
    have h2 : outs = p12List s := by
      have hd := congrArg (List.drop 25) heq
      rwa [drop_append_eq hins, drop_append_eq hs25] at hd
    subst h1; rw [h2]; simp [p12List, hi]
  · exfalso
    have h1 := congrArg List.length heq
    simp only [List.length_append, hins, houts, dg_words_len] at h1
    omega

theorem witness_noBroken : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H0 Q0 := by
  have hchk : st0PairsFast.all (fun p =>
      H0Fast p.1 p.2 != Dg.zero &&
      st0PairsFast.all fun q => (p == q) || (H0Fast p.1 p.2 != H0Fast q.1 q.2)) = true := by
    decide +kernel
  rintro (⟨a, b, c, d, hab, hcd, hne, heq⟩ | ⟨a, b, hab, hz⟩)
  · rw [Q0, st0Pairs_eq_fast] at hab hcd
    rw [H0_eq_fast] at heq
    have h1 := List.all_eq_true.1 hchk (a, b) hab
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.1 h1.2 (c, d) hcd
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
    rcases h2 with he | hneH
    · exact hne he
    · exact hneH heq
  · rw [Q0, st0Pairs_eq_fast] at hab
    rw [H0_eq_fast] at hz
    have h1 := List.all_eq_true.1 hchk (a, b) hab
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    exact h1.1 hz

theorem witness_noManifestClash :
    ¬ ManifestClash witness_deployed sponge0 := by
  have hchk : d0StatesFast.all (fun a => d0StatesFast.all fun b =>
      (a == b) || (headDg (p12Fast a) != headDg (p12Fast b) && (p12Fast a).drop 17 != (p12Fast b).drop 17)) = true := by
    decide +kernel
  rintro ⟨a, b, ha, hb25, hsp, hne, hcol⟩
  have hbMem : b ∈ d0States := by
    rcases hsp with ⟨s, hs, heq⟩ | ⟨p, _, heq⟩
    · have ht := congrArg (List.take 25) heq
      rw [take_append_eq hb25, take_append_eq (d0States_len s hs)] at ht
      rwa [ht]
    · exfalso
      have h1 := congrArg List.length heq
      simp only [List.length_append, hb25, p12List_length, dg_words_len] at h1
      omega
  change a ∈ d0States at ha
  rw [d0States_eq_fast] at ha hbMem
  rw [p12List_eq_fast] at hcol
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hchk a ha) b hbMem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
  rcases h1 with he | ⟨hhd, hcap⟩
  · exact hne he
  · rcases hcol with h | h
    · exact hhd h
    · exact hcap h

theorem witness_st0_blocks_queried :
    ∀ x ∈ SbpfSparseSound.sparseBlocks st0 (compToH H0) SbpfChipletSound.zeroD,
      SbpfChipletSound.Queried (compToH H0) sponge0 x := by
  intro x hx
  refine Or.inr ⟨(digToDg x.1, digToDg x.2), List.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
  rfl

theorem witness_noSparseClash :
    ¬ SbpfChipletSound.Clash (compToH H0) sponge0
      (SbpfSparseSound.sparseBlocks st0 (compToH H0) SbpfChipletSound.zeroD) := by
  rintro ⟨x, hx, y, hyq, hne, heq⟩
  have hxQ : Q0 (digToDg x.1) (digToDg x.2) := List.mem_map.2 ⟨x, hx, rfl⟩
  have hyQ : Q0 (digToDg y.1) (digToDg y.2) := by
    have hsp : sponge0 ((digToDg y.1).words ++ (digToDg y.2).words ++ (H0 (digToDg y.1) (digToDg y.2)).words) := hyq
    exact (witness_isComp (digToDg y.1) (digToDg y.2) _ hsp).2
  have hdgEq : H0 (digToDg y.1) (digToDg y.2) = H0 (digToDg x.1) (digToDg x.2) := by
    have := congrArg digToDg heq
    simpa [compToH, digToDg_dgToDig] using this
  have hpair := PanZk.Zkvm.SolanaSquared.Book.block_inj witness_noBroken hyQ hxQ hdgEq
  apply hne
  exact Prod.ext (by simpa [dgToDig_digToDg] using congrArg dgToDig hpair.1)
    (by simpa [dgToDig_digToDg] using congrArg dgToDig hpair.2)

/-! ### 10f. Two distinct marks (`1#64` vs `2#64`) on the exact same `3 → 10` execution -/

def svMark (m : Word) : SvmStatement where
  tx := wide Dg.zero
  slot := 0
  fee := 5000
  before :=
    [ (wide payer0, some (wallet 5000000#64))
    , (wide counterAddr0, some (.svm 5000000 none (wide (guestHashSpec m counterProg0 payer0 3#64)))) ]
  after :=
    [ (wide payer0, wallet 4995000#64)
    , (wide counterAddr0, .svm 5000000 none (wide (guestHashSpec m counterProg0 payer0 10#64))) ]
  calls := []
  exits := []

/-- **One run, two marks**: on identical `3 → 10` counter bytes (`counterElf` via `Svm.bpfExecute`),
marks `1#64` and `2#64` produce distinct digests before and after, both satisfy `ReadsRun` and
`MintWritesNamed`, and any `BookRun` whose statement is `st0` satisfies `Received` and is accepted by
one `withMarkedRuns H0 env0 counterProg0` backend for both marks -/
theorem witness_two_marks {P : Type} (be : Backend P)
    (b : BookRun (compToH H0)) (hb : b.st = st0) :
    guestHashSpec 1#64 counterProg0 payer0 3#64 ≠ guestHashSpec 2#64 counterProg0 payer0 3#64 ∧
    guestHashSpec 1#64 counterProg0 payer0 10#64 ≠ guestHashSpec 2#64 counterProg0 payer0 10#64 ∧
    ∀ m ∈ ([1#64, 2#64] : List Word),
      ReadsRun H0 (readingOf H0 counterProg0 m Dg.zero) counterProg0 false m payer0 Dg.zero [] ∧
      MintWritesNamed Dg.zero (svMark m) ∧
      Received (compToH H0) env0 (readingOf H0 counterProg0 m Dg.zero) (svMark m) [b] name0 [0, 1] t0
        (bpfExecute (executeInstrN 1 env0) env0 tCharged instr0 200000
          ⟨counterRc.loaded, counterRc.loaded.toProgram env0.features⟩ false) ∧
      PanZk.Zkvm.SolanaSquared.evidenceOk (withMarkedRuns H0 env0 counterProg0 be)
        (svMark m) (.ordered (.inr [b])) = true := by
  have hne3 : guestHashSpec 1#64 counterProg0 payer0 3#64 ≠ guestHashSpec 2#64 counterProg0 payer0 3#64 := by
    unfold guestHashSpec; rw [framedSpec_eq_fast, framedSpec_eq_fast]; decide +kernel
  have hne10 : guestHashSpec 1#64 counterProg0 payer0 10#64 ≠ guestHashSpec 2#64 counterProg0 payer0 10#64 := by
    unfold guestHashSpec; rw [framedSpec_eq_fast, framedSpec_eq_fast]; decide +kernel
  refine ⟨hne3, hne10, fun m _ => ?_⟩
  have hread := readingOf_readsRun H0 counterProg0 (by decide) (by decide) false m payer0 Dg.zero []
  have hmn : MintWritesNamed Dg.zero (svMark m) := by
    constructor <;> intro x hx lam a sup dg heq <;>
      simp only [svMark, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> simp [wallet] at heq
  obtain ⟨sr, hst, hafter, _⟩ := witness_statesRun_and_exec
  have hrec : Received (compToH H0) env0 (readingOf H0 counterProg0 m Dg.zero) (svMark m) [b] name0 [0, 1] t0
      (bpfExecute (executeInstrN 1 env0) env0 tCharged instr0 200000
        ⟨counterRc.loaded, counterRc.loaded.toProgram env0.features⟩ false) := by
    refine Received.mk (tape := []) (payer := 0) List.mem_cons_self (fun _ h => nomatch h)
      (fun _ => by rw [hb]; exact hst)
      ⟨⟨payerAcc0 5000000, rfl, by show 5000 ≤ 5000000; decide,
        by show some (payerAcc0 4995000) = some (payerAcc0 (5000000 - 5000)); rw [show 5000000 - 5000 = 4995000 by decide]⟩,
       fun j hj => by cases j with | zero => exact absurd rfl hj | succ k => simp [tCharged, t0]⟩
      ?_ ?_
    · have hr0 := hread.wallet 5000000
      have hr1 := hread.counter rfl 5000000 3#64
      have ht0_0 : t0.accounts[0]?.getD default = payerAcc0 5000000 := rfl
      have ht0_1 : t0.accounts[1]?.getD default = counterAcc0 3#64 := rfl
      simp only [svMark, List.map, acct, name0,
        show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ht0_0, ht0_1, payerAcc0, counterAcc0, hr0, hr1, wallet]
      rfl
    · intro s' ends
      rw [hb] at ends ⊢
      obtain ⟨hok, hp0, hc1⟩ := hafter s' ends
      refine ⟨hok, ?_⟩
      have hr0 := hread.wallet 4995000
      have hr1 := hread.counter rfl 5000000 10#64
      dsimp only [entryCtx]
      simp only [svMark, writesOf, changes, List.map, acct, name0,
        show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hp0, hc1, Option.getD_some,
        payerAcc0, counterAcc0, hr0, hr1, wallet]
      rfl
  refine ⟨hread, hmn, hrec, ?_⟩
  classical
  simp only [PanZk.Zkvm.SolanaSquared.evidenceOk, withMarkedRuns, Sum.elim_inr, decide_eq_true_eq]
  exact ⟨m, Dg.zero, name0, [0, 1], t0, _, hmn, hrec⟩

end Witness

#assert_std_axioms
  leavesSpec_codeTag leavesSpec_roTag programRootSpec_eq_sparseProgDigest executionRootSpec_eq_sparseRoot
  storeLE_get! u64le_get! loadLE_eight_word readU64LE_eq_loadLE readU64LE_eight_word mintSupply_wordsToBytes
  inputIndexSpec_counter inputIndexSpec_spl header_get!
  joinedRun_to_bookRun joinedRun_received joinedRun_discharge_ok
  sbpfEvidenceBook_discharges bookSays_of_run
  readingOf_readsRun applied_bytecode_is_markedRun applyAll_markedRan
  entry_matches_deployed hasInternalCallsRaw_eq_prog_hasCalls
  sbpfEvidenceBook_discharges_deployed sbpfEvidenceBook_joined
  sbpfEvidenceBook_tree_runs sbpfEvidenceBook_tree_settles
  tooth_no_empty_stretch tooth_bounded_stretch tooth_nonzero_features_refused
  tooth_wrong_stackLen_refused tooth_wrong_textVaddr_refused tooth_v0_requires_stack_gaps
  Witness.p12Fast_eq_p12List Witness.witness_legacyEnv Witness.witness_deployed
  Witness.witness_st0_proves Witness.witness_statesRun_and_exec
  Witness.witness_isComp Witness.witness_isPerm Witness.witness_noBroken
  Witness.witness_noManifestClash Witness.witness_st0_blocks_queried
  Witness.witness_noSparseClash Witness.witness_two_marks

end SolanaLift.SolanaSquared.SbpfEvidence
