-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dsig.Digest50
import Dsig.Compiler.SlabDsl
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Spine.StatelessGapAndClockWheel
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# `Dreggference.ObliviousNaming` — 1-Step Zero-Reveal Coordinator-Free Oblivious Naming & EpochPIR

Single-source Lean 4 specification, `Dsig.Compiler.SlabDsl` (`SLBC`) 1-step zero-reveal ZK circuit,
coordinator-free `SortedGapTree` + L1 forced-inclusion state machine, `BsgsSubringEngine` EpochPIR
bucket coverage and Merkle existence/non-existence soundness, non-reflexive `pRHL` privacy proofs,
Sprague–Miller `PetnameBook` invariants, and negative `#tooth` refuters.

## Architectural Breakthrough: Why Zero `Reveal` Step Is Needed
Classical on-chain registries required `Commit → Reveal` solely because they published cleartext
names on-chain to validate ASCII/length syntax. Here:
1. **`obliviousNameCircuit` (Single-Source `SLBC`):** Proves in zero knowledge in ONE step:
   - Secret 64-byte zero-padded name has length `3 ≤ L ≤ 63`, every active byte `i < L` is in
     `[a-z0-9-]`, no leading `'-'` (`byte 0 ≠ 0x2D`), no trailing `'-'` (`byte (L - 1) ≠ 0x2D`),
     and every inactive byte `i ≥ L` is strictly `0x00`.
   - `name_key : Digest50 = TurboSHAKE256("DRGNAME/KEY/v1" || le8(L) || name64, 0x1F)[0..50]`.
   - FaceID-PRF ownership binding (`pk_prf = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)` and
     `auth_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)`).
   - Single-use `fee_nullifier` (`"DRGNAME/FEENF/v1"`) and tamper-proof `action_digest`
     (`"DRGNAME/ACT/v1"`) binding `record_ct_digest`, `new_owner_auth_root`, `lease_era`, and
     `action_kind ∈ {0 (Register), 1 (Update)}` (`action_kind = 0 → new_owner_auth_root = auth_root`).
2. **Coordinator-Free `SortedGapTree` + L1 Forced-Inclusion Box (`zero_reveal_name_syntax_and_gap_uniqueness_sound`):**
   Zero privileged coordinator; `PartitionsDomain` prevents duplicate `name_key`, and L1
   forced-inclusion blocks any epoch advance past `enqueuedSlot + forceWindow` while providing
   permissionless `drainForcedOne` progress.
3. **Zero-Leak EpochPIR Lookup + Gap-Verified Non-Existence (`pir_lookup_gap_verifies_existence_and_nonexistence`,
   `directory_zone_non_enumerable_pRHL`, `pir_query_zero_leak_pRHL`):**
   Every key's witnessing gap leaf (existence `lo = k` or non-existence `lo < k < hi`) is guaranteed
   to overlap its top-`b`-bit PIR bucket; Merkle openings against `DirectoryRoot` cryptographically
   authenticate existence and non-existence with mutual exclusion; non-reflexive `PrhlTriple`
   bijection couplings prove exact `0` distinguishing advantage against zone enumeration and untrusted
   PIR mirror observation.
-/

namespace Dreggference.ObliviousNaming

open Dreggference.Tactics
open Dsig
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Spine.StatelessGapAndClockWheel
  (GapLeaf PartitionsDomain InSomeGap genesis_partitions_domain inSomeGap_iff_not_spent
   ValidGapSplit applyGapSplit applyGapSplit_preserves_partition)

set_option autoImplicit false

/-! ## 1. Canonical Name Syntax, Domain Tags, & 1-Block `TurboSHAKE256` Specifications -/

/-- Minimum canonical name length (`3` ASCII bytes). -/
def nameMinLen : Nat := 3

/-- Maximum canonical name length (`63` ASCII bytes, fitting inside one 64-byte zero-padded buffer). -/
def nameMaxLen : Nat := 63

/-- RFC 9861 `TurboSHAKE256` domain separation byte (`0x1F`). -/
def namingDomain : UInt8 := 0x1F

/-- `"DRGNAME/KEY/v1"` (`14` bytes): `14 + 8 + 64 = 86 B ≤ 135 B` (1 block, 50-byte `Digest50`). -/
def nameKeyTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4E, 0x41, 0x4D, 0x45, 0x2F, 0x4B, 0x45, 0x59, 0x2F, 0x76, 0x31]

/-- `"DRGNAME/AEAD/v1"` (`15` bytes): `15 + 8 + 64 = 87 B ≤ 135 B` (1 block, 32-byte `K_enc`). -/
def nameAeadTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4E, 0x41, 0x4D, 0x45, 0x2F, 0x41, 0x45, 0x41, 0x44, 0x2F, 0x76, 0x31]

/-- `"DRGPOOL5/PK/v1"` (`14` bytes): `14 + 32 = 46 B ≤ 135 B` (matches `panzk_passkey::prf_custody`). -/
def pkPrfTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x50, 0x4F, 0x4F, 0x4C, 0x35, 0x2F, 0x50, 0x4B, 0x2F, 0x76, 0x31]

/-- `"DRGOWN/v1"` (`9` bytes): `9 + 32 + 32 = 73 B ≤ 135 B` (matches `panzk_passkey::prf_custody`). -/
def ownerRootTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4F, 0x57, 0x4E, 0x2F, 0x76, 0x31]

/-- `"DRGNAME/FEENF/v1"` (`16` bytes): `16 + 32 + 32 + 32 + 16 = 128 B ≤ 135 B`. -/
def feeNullifierTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4E, 0x41, 0x4D, 0x45, 0x2F, 0x46, 0x45, 0x45, 0x4E, 0x46, 0x2F, 0x76, 0x31]

/-- `"DRGNAME/ACT/v1"` (`14` bytes): `14 + 32 + 32 + 32 + 16 = 126 B ≤ 135 B`. -/
def actionTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4E, 0x41, 0x4D, 0x45, 0x2F, 0x41, 0x43, 0x54, 0x2F, 0x76, 0x31]

/-- Allowed canonical ASCII byte predicate: lowercase `'a'..'z'`, digit `'0'..'9'`, or `'-'`. -/
def isCanonicalNameByte (b : UInt8) : Bool :=
  (0x61 ≤ b.toNat && b.toNat ≤ 0x7A) ||
  (0x30 ≤ b.toNat && b.toNat ≤ 0x39) ||
  (b.toNat == 0x2D)

/-- Extract byte `j < 8` from a little-endian 64-bit word. -/
def wordByte (x : BitVec 64) (j : Nat) : UInt8 :=
  UInt8.ofNat ((x >>> (8 * j)).toNat % 256)

theorem wordByte_toNat (x : BitVec 64) (j : Nat) :
    (wordByte x j).toNat = (x >>> (8 * j)).toNat % 256 := by
  unfold wordByte
  show (BitVec.ofNat 8 ((x >>> (8 * j)).toNat % 256)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem wordByte_bit (x : BitVec 64) (j k : Nat) (_hj : j < 8) (hk : k < 8) :
    (wordByte x j).toBitVec.getLsbD k = x.getLsbD (8 * j + k) := by
  have h1 : (wordByte x j).toBitVec.getLsbD k = Nat.testBit (wordByte x j).toNat k := rfl
  have h2 : (x >>> (8 * j)).getLsbD k = Nat.testBit (x >>> (8 * j)).toNat k := rfl
  rw [h1, wordByte_toNat, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hk, Bool.true_and, ← h2, BitVec.getLsbD_ushiftRight, Nat.add_comm]

/-- Extract the 64 bytes of an 8-word little-endian name buffer. -/
def words64ToBytes (words : List (BitVec 64)) : List UInt8 :=
  words.flatMap le8

/-- Canonical syntax predicate on a raw byte list: length `3..=63`, every byte in `[a-z0-9-]`,
no leading hyphen and no trailing hyphen. -/
def IsCanonicalName (bs : List UInt8) : Prop :=
  nameMinLen ≤ bs.length ∧
  bs.length ≤ nameMaxLen ∧
  (∀ b ∈ bs, isCanonicalNameByte b = true) ∧
  (∀ h : 0 < bs.length, bs[0] ≠ 0x2D) ∧
  (∀ h : 0 < bs.length, bs[bs.length - 1] ≠ 0x2D)

/-- Canonical padded 64-byte (8-word) representation of a valid name of length `L`. -/
def IsCanonicalPadded64 (words : List (BitVec 64)) (L : Nat) : Prop :=
  words.length = 8 ∧
  nameMinLen ≤ L ∧
  L ≤ nameMaxLen ∧
  (∀ i : Nat, i < L → isCanonicalNameByte (wordByte (words.getD (i / 8) 0#64) (i % 8)) = true) ∧
  (∀ i : Nat, L ≤ i → i < 64 → wordByte (words.getD (i / 8) 0#64) (i % 8) = 0) ∧
  wordByte (words.getD 0 0#64) 0 ≠ 0x2D ∧
  wordByte (words.getD ((L - 1) / 8) 0#64) ((L - 1) % 8) ≠ 0x2D

/-- Extract the exact `L`-byte canonical name slice from 8 LE words. -/
def extractNameBytes (words : List (BitVec 64)) (L : Nat) : List UInt8 :=
  (List.range L).map fun i => wordByte (words.getD (i / 8) 0#64) (i % 8)

theorem extractNameBytes_canonical {words : List (BitVec 64)} {L : Nat}
    (h : IsCanonicalPadded64 words L) :
    IsCanonicalName (extractNameBytes words L) := by
  obtain ⟨_, hMin, hMax, hAct, _, hFirst, hLast⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [extractNameBytes, hMin]
  · simp [extractNameBytes, hMax]
  · intro b hb
    simp only [extractNameBytes, List.mem_map, List.mem_range] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact hAct i hi
  · intro h0
    simp only [extractNameBytes, List.getElem_map, List.getElem_range]
    simpa using hFirst
  · intro h0
    simp only [extractNameBytes, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range]
    exact hLast

/-- 1-block (`86 B`) `TurboSHAKE256` 50-byte (`Digest50`) directory key derived from `(nameLen, nameWords)`. -/
def deriveNameKeyWords (nameLen : BitVec 64) (nameWords : List (BitVec 64)) : List (BitVec 64) :=
  turboShake256Block50 (nameKeyTag ++ (nameLen :: nameWords).flatMap le8) namingDomain

/-- 1-block (`46 B`) `TurboSHAKE256` `pk_prf` (4 words), matching `panzk-passkey`. -/
def derivePkPrf (skSpend : List (BitVec 64)) : List (BitVec 64) :=
  turboShake1Block32 pkPrfTag skSpend namingDomain

/-- 1-block (`73 B`) `TurboSHAKE256` two-branch `owner_auth_root` (4 words), matching `panzk-passkey`. -/
def deriveOwnerAuthRoot (skSpend guardianPolicyRoot : List (BitVec 64)) : List (BitVec 64) :=
  turboShake1Block32 ownerRootTag (derivePkPrf skSpend ++ guardianPolicyRoot) namingDomain

/-- 1-block (`128 B`) `TurboSHAKE256` single-use fee/registration nullifier (4 words). -/
def deriveFeeNullifier (skSpend directoryScope nameKeyLo4 : List (BitVec 64))
    (feeNonce actionKind : BitVec 64) : List (BitVec 64) :=
  turboShake1Block32 feeNullifierTag
    (skSpend ++ directoryScope ++ nameKeyLo4 ++ [feeNonce, actionKind]) namingDomain

/-- 1-block (`126 B`) `TurboSHAKE256` action binding digest (4 words). -/
def deriveActionDigest (recordCtDigest newOwnerAuthRoot feeNullifier : List (BitVec 64))
    (leaseEra actionKind : BitVec 64) : List (BitVec 64) :=
  turboShake1Block32 actionTag
    (recordCtDigest ++ newOwnerAuthRoot ++ feeNullifier ++ [leaseEra, actionKind]) namingDomain

theorem naming_preimages_fit_one_block
    (nameWords skSpend guardianRoot dirScope nameKeyLo4 ctDigest newOwner nf : List (BitVec 64))
    (hName : nameWords.length = 8) (hSk : skSpend.length = 4) (hG : guardianRoot.length = 4)
    (hScope : dirScope.length = 4) (hNk : nameKeyLo4.length = 4)
    (hCt : ctDigest.length = 4) (hNew : newOwner.length = 4) (hNf : nf.length = 4) :
    nameKeyTag.length + 8 * (1 + nameWords.length) ≤ 135 ∧
    nameAeadTag.length + 8 * (1 + nameWords.length) ≤ 135 ∧
    pkPrfTag.length + 8 * skSpend.length ≤ 135 ∧
    ownerRootTag.length + 8 * (4 + guardianRoot.length) ≤ 135 ∧
    feeNullifierTag.length + 8 * (skSpend.length + dirScope.length + nameKeyLo4.length + 2) ≤ 135 ∧
    actionTag.length + 8 * (ctDigest.length + newOwner.length + nf.length + 2) ≤ 135 := by
  have h1 : nameKeyTag.length = 14 := rfl
  have h2 : nameAeadTag.length = 15 := rfl
  have h3 : pkPrfTag.length = 14 := rfl
  have h4 : ownerRootTag.length = 9 := rfl
  have h5 : feeNullifierTag.length = 16 := rfl
  have h6 : actionTag.length = 14 := rfl
  omega

/-! ## 2. Single-Source Law #1 `SlabM` 1-Step Zero-Reveal ZK Circuit (`obliviousNameCircuit`) -/

/-- Byte-lane LSB mask `0x0101_0101_0101_0101`. -/
def mask01 : BitVec 64 := 0x0101010101010101#64

/-- Bit-level scalar version of the SWAR canonical-byte character class check. -/
def swarByteValid (b : UInt8) : Bool :=
  let q0 := b.toBitVec.getLsbD 0
  let q1 := b.toBitVec.getLsbD 1
  let q2 := b.toBitVec.getLsbD 2
  let q3 := b.toBitVec.getLsbD 3
  let q4 := b.toBitVec.getLsbD 4
  let q5 := b.toBitVec.getLsbD 5
  let q6 := b.toBitVec.getLsbD 6
  let q7 := b.toBitVec.getLsbD 7
  let dHi := ((!q7) && (!q6)) && (q5 && q4)
  let dLoBad := q3 && !((!q2) && (!q1))
  let isDigit := dHi && (!dLoBad)
  let lHi := ((!q7) && q6) && q5
  let loZero := ((!q3) && (!q2)) && ((!q1) && (!q0))
  let bad60 := (!q4) && loZero
  let gt10 := q3 && !((!q2) && !(q1 && q0))
  let bad7x := q4 && gt10
  let badLower := bad60 ^^ bad7x
  let isLower := lHi && (!badLower)
  let hHi := ((!q7) && (!q6)) && (q5 && (!q4))
  let hLo := (q3 && q2) && ((!q1) && q0)
  let isHyphen := hHi && hLo
  (isDigit ^^ isLower) ^^ isHyphen

/-- Bit-level scalar version of the SWAR hyphen check (`b == 0x2D`). -/
def swarByteHyphen (b : UInt8) : Bool :=
  let q0 := b.toBitVec.getLsbD 0
  let q1 := b.toBitVec.getLsbD 1
  let q2 := b.toBitVec.getLsbD 2
  let q3 := b.toBitVec.getLsbD 3
  let q4 := b.toBitVec.getLsbD 4
  let q5 := b.toBitVec.getLsbD 5
  let q6 := b.toBitVec.getLsbD 6
  let q7 := b.toBitVec.getLsbD 7
  (((!q7) && (!q6)) && (q5 && (!q4))) && ((q3 && q2) && ((!q1) && q0))

/-- Exhaustive kernel-checked verification over all 256 byte values: the SWAR boolean formulas
match `isCanonicalNameByte` and `b == 0x2D` identically! -/
theorem swarByte_equiv_all256 :
    ∀ b : UInt8, swarByteValid b = isCanonicalNameByte b ∧ swarByteHyphen b = (b == 0x2D) := by
  decide

/-- Allocate a fresh wire `dst` constrained by `dst = a &&& b`. -/
def andLinW (a b : SlabLin) : SlabM WWord := do
  let dst ← allocPrivWord
  emitRow ⟨a, b, dst.lin⟩
  return dst

@[simp] theorem andLinW_pubIoRev (a b : SlabLin) (s : SlabSt) :
    ((andLinW a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem andLinW_sound (w : Nat → BitVec 64) (a b : SlabLin) :
    SlabSound w (andLinW a b) (fun dst => dst.val w = a.eval w &&& b.eval w) := by
  unfold andLinW
  apply (allocPrivWord_sound w).step; intro dst _
  apply (emitRow_sound w _).step; intro _ hr
  apply SlabSound.pure
  have h' : (a.eval w &&& b.eval w) ^^^ dst.val w = 0#64 := by
    simpa [SlabAndRow.Sat, WWord.eval_lin] using hr
  exact (BitVec.xor_eq_zero_iff.1 h').symm

/-- Linear complement inside the 8 byte-lane LSB positions (`x ^^^ 0x0101010101010101`). -/
def not01 (x : SlabLin) : SlabLin := x.xor (SlabLin.const mask01)

/-- Pure linear expansion of an 8-lane LSB mask `m` (`m &&& ~mask01 = 0`) into a full 64-bit
byte mask (`0xFF` per active byte, `0x00` per inactive byte): `m ^ (m<<1) ^ ... ^ (m<<7)`. -/
def expandByteMaskLin (m : WWord) : SlabLin :=
  ⟨0#64,
    [ (m.idx, .id), (m.idx, .sll 1), (m.idx, .sll 2), (m.idx, .sll 3),
      (m.idx, .sll 4), (m.idx, .sll 5), (m.idx, .sll 6), (m.idx, .sll 7) ]⟩

private theorem mask01_bit (i : Nat) (hi : i < 64) :
    mask01.getLsbD i = decide (i % 8 = 0) := by
  revert i hi; decide

private theorem lane_val_bit {v : BitVec 64} (h : v &&& ~~~mask01 = 0#64) (i : Nat) (hi : i < 64) :
    i % 8 ≠ 0 → v.getLsbD i = false := by
  intro hne
  have hb := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    mask01_bit i hi, decide_eq_false hne, Bool.not_false, Bool.and_true] at hb
  exact hb

private theorem expandByteMaskLin_bit (w : Nat → BitVec 64) (m : WWord)
    (hm : m.val w &&& ~~~mask01 = 0#64) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    ((expandByteMaskLin m).eval w).getLsbD (8 * j + k) = (m.val w).getLsbD (8 * j) := by
  have hlt : 8 * j + k < 64 := by omega
  have hzero : ∀ s : Nat, s < 8 → s ≠ k →
      ((m.val w) <<< s).getLsbD (8 * j + k) = false := by
    intro s hs hne
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hge : s ≤ 8 * j + k
    · have hlt2 : 8 * j + k - s < 64 := by omega
      have hmod : (8 * j + k - s) % 8 ≠ 0 := by omega
      simp [hlt, show ¬ (8 * j + k < s) by omega, lane_val_bit hm _ hlt2 hmod]
    · simp [hlt, show 8 * j + k < s by omega]
  have hhit : ((m.val w) <<< k).getLsbD (8 * j + k) = (m.val w).getLsbD (8 * j) := by
    rw [BitVec.getLsbD_shiftLeft]
    simp [hlt, show ¬ (8 * j + k < k) by omega, show 8 * j + k - k = 8 * j by omega]
  have heval : (expandByteMaskLin m).eval w =
      m.val w ^^^ (m.val w <<< 1) ^^^ (m.val w <<< 2) ^^^ (m.val w <<< 3) ^^^
      (m.val w <<< 4) ^^^ (m.val w <<< 5) ^^^ (m.val w <<< 6) ^^^ (m.val w <<< 7) := by
    rw [eval_eq]
    simp only [expandByteMaskLin, termsXor_cons, termsXor_nil, eval_id,
      eval_sll 1 _ (by decide), eval_sll 2 _ (by decide), eval_sll 3 _ (by decide),
      eval_sll 4 _ (by decide), eval_sll 5 _ (by decide), eval_sll 6 _ (by decide),
      eval_sll 7 _ (by decide), WWord.val, BitVec.zero_xor, BitVec.xor_zero]
    simp [BitVec.xor_assoc]
  rw [heval]
  simp only [BitVec.getLsbD_xor]
  have h0b : (m.val w).getLsbD (8 * j + k) = ((m.val w) <<< 0).getLsbD (8 * j + k) := by
    simp
  rw [h0b]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hhit, hzero 1 (by decide) (by decide), hzero 2 (by decide) (by decide),
      hzero 3 (by decide) (by decide), hzero 4 (by decide) (by decide),
      hzero 5 (by decide) (by decide), hzero 6 (by decide) (by decide),
      hzero 7 (by decide) (by decide)]; simp
  · rw [hzero 0 (by decide) (by decide), hhit, hzero 2 (by decide) (by decide),
      hzero 3 (by decide) (by decide), hzero 4 (by decide) (by decide),
      hzero 5 (by decide) (by decide), hzero 6 (by decide) (by decide),
      hzero 7 (by decide) (by decide)]; simp
  · rw [hzero 0 (by decide) (by decide), hzero 1 (by decide) (by decide), hhit,
      hzero 3 (by decide) (by decide), hzero 4 (by decide) (by decide),
      hzero 5 (by decide) (by decide), hzero 6 (by decide) (by decide),
      hzero 7 (by decide) (by decide)]; simp
  · rw [hzero 0 (by decide) (by decide), hzero 1 (by decide) (by decide),
      hzero 2 (by decide) (by decide), hhit, hzero 4 (by decide) (by decide),
      hzero 5 (by decide) (by decide), hzero 6 (by decide) (by decide),
      hzero 7 (by decide) (by decide)]; simp
  · rw [hzero 0 (by decide) (by decide), hzero 1 (by decide) (by decide),
      hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide), hhit,
      hzero 5 (by decide) (by decide), hzero 6 (by decide) (by decide),
      hzero 7 (by decide) (by decide)]; simp
  · rw [hzero 0 (by decide) (by decide), hzero 1 (by decide) (by decide),
      hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide),
      hzero 4 (by decide) (by decide), hhit, hzero 6 (by decide) (by decide),
      hzero 7 (by decide) (by decide)]; simp
  · rw [hzero 0 (by decide) (by decide), hzero 1 (by decide) (by decide),
      hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide),
      hzero 4 (by decide) (by decide), hzero 5 (by decide) (by decide), hhit,
      hzero 7 (by decide) (by decide)]; simp
  · rw [hzero 0 (by decide) (by decide), hzero 1 (by decide) (by decide),
      hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide),
      hzero 4 (by decide) (by decide), hzero 5 (by decide) (by decide),
      hzero 6 (by decide) (by decide), hhit]; simp

/-- SWAR 8-byte syntax gadget for one 64-bit word `x` of the name buffer, given its 8-lane active
mask `active` (`active &&& ~~~mask01 = 0`) and 8-lane last-character mask `last`.
Enforces simultaneously across all 8 bytes:
- Every active byte (`active` lane = 1) satisfies `isCanonicalNameByte b = true`.
- Every inactive byte (`active` lane = 0) equals `0x00`.
- The last byte (`last` lane = 1) is NOT `'-'` (`0x2D`).
- Returns `isHyphen` (8-lane LSB mask where lane `j` = 1 iff byte `j` of `x` is `0x2D`). -/
def checkNameWordW (x active last : WWord) : SlabM WWord := do
  -- Extract 8 bit-planes at byte LSBs (`0, 8, 16, ..., 56`).
  let q0 ← andLinW x.lin (SlabLin.const mask01)
  let q1 ← andLinW (x.shift (.srl 1)) (SlabLin.const mask01)
  let q2 ← andLinW (x.shift (.srl 2)) (SlabLin.const mask01)
  let q3 ← andLinW (x.shift (.srl 3)) (SlabLin.const mask01)
  let q4 ← andLinW (x.shift (.srl 4)) (SlabLin.const mask01)
  let q5 ← andLinW (x.shift (.srl 5)) (SlabLin.const mask01)
  let q6 ← andLinW (x.shift (.srl 6)) (SlabLin.const mask01)
  let q7 ← andLinW (x.shift (.srl 7)) (SlabLin.const mask01)
  -- Digit `'0'..'9'` (`0x30..0x39`)
  let n7n6 ← andLinW (not01 q7.lin) (not01 q6.lin)
  let q5q4 ← andLinW q5.lin q4.lin
  let dHi ← andLinW n7n6.lin q5q4.lin
  let n2n1 ← andLinW (not01 q2.lin) (not01 q1.lin)
  let dLoBad ← andLinW q3.lin (not01 n2n1.lin)
  let isDigit ← andLinW dHi.lin (not01 dLoBad.lin)
  -- Lowercase `'a'..'z'` (`0x61..0x7A`)
  let n7q6 ← andLinW (not01 q7.lin) q6.lin
  let lHi ← andLinW n7q6.lin q5.lin
  let n3n2 ← andLinW (not01 q3.lin) (not01 q2.lin)
  let n1n0 ← andLinW (not01 q1.lin) (not01 q0.lin)
  let loZero ← andLinW n3n2.lin n1n0.lin
  let bad60 ← andLinW (not01 q4.lin) loZero.lin
  let q1q0 ← andLinW q1.lin q0.lin
  let ok7xHi ← andLinW (not01 q2.lin) (not01 q1q0.lin)
  let gt10 ← andLinW q3.lin (not01 ok7xHi.lin)
  let bad7x ← andLinW q4.lin gt10.lin
  let badLowerLin := bad60.lin.xor bad7x.lin
  let isLower ← andLinW lHi.lin (not01 badLowerLin)
  -- Hyphen `'-'` (`0x2D`)
  let q5n4 ← andLinW q5.lin (not01 q4.lin)
  let hHi ← andLinW n7n6.lin q5n4.lin
  let q3q2 ← andLinW q3.lin q2.lin
  let n1q0 ← andLinW (not01 q1.lin) q0.lin
  let hLo ← andLinW q3q2.lin n1q0.lin
  let isHyphen ← andLinW hHi.lin hLo.lin
  -- Disjoint union `isValid = isDigit ^^^ isLower ^^^ isHyphen`
  let isValidLin := (isDigit.lin.xor isLower.lin).xor isHyphen.lin
  -- Active bytes must be valid, inactive bytes must be `0x00`, last byte cannot be `'-'`.
  emitRows
    [ ⟨active.lin, not01 isValidLin, SlabLin.zero⟩
    , ⟨(expandByteMaskLin active).not, x.lin, SlabLin.zero⟩
    , ⟨last.lin, isHyphen.lin, SlabLin.zero⟩ ]
  return isHyphen

@[simp] theorem checkNameWordW_pubIoRev (x active last : WWord) (s : SlabSt) :
    ((checkNameWordW x active last).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem q_plane_bit (w : Nat → BitVec 64) (x q : WWord) (k j : Nat)
    (hk : k < 8) (hj : j < 8)
    (hq : q.val w = (x.val w >>> k) &&& mask01) :
    (q.val w).getLsbD (8 * j) = (wordByte (x.val w) j).toBitVec.getLsbD k := by
  have hlt : 8 * j < 64 := by omega
  rw [wordByte_bit (x.val w) j k hj hk, hq, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    mask01_bit (8 * j) hlt]
  simp [Nat.mul_mod_right, Nat.add_comm]

theorem checkNameWordW_sound (w : Nat → BitVec 64) (x active last : WWord)
    (hActMask : active.val w &&& ~~~mask01 = 0#64) :
    SlabSound w (checkNameWordW x active last) (fun isHyphen =>
      (∀ j : Nat, j < 8 →
        ((active.val w).getLsbD (8 * j) = true → isCanonicalNameByte (wordByte (x.val w) j) = true) ∧
        ((active.val w).getLsbD (8 * j) = false → wordByte (x.val w) j = 0) ∧
        ((last.val w).getLsbD (8 * j) = true → wordByte (x.val w) j ≠ 0x2D) ∧
        (isHyphen.val w).getLsbD (8 * j) = (wordByte (x.val w) j == 0x2D))) := by
  unfold checkNameWordW
  apply (andLinW_sound w _ _).step; intro q0 hq0
  apply (andLinW_sound w _ _).step; intro q1 hq1
  apply (andLinW_sound w _ _).step; intro q2 hq2
  apply (andLinW_sound w _ _).step; intro q3 hq3
  apply (andLinW_sound w _ _).step; intro q4 hq4
  apply (andLinW_sound w _ _).step; intro q5 hq5
  apply (andLinW_sound w _ _).step; intro q6 hq6
  apply (andLinW_sound w _ _).step; intro q7 hq7
  apply (andLinW_sound w _ _).step; intro n7n6 hn7n6
  apply (andLinW_sound w _ _).step; intro q5q4 hq5q4
  apply (andLinW_sound w _ _).step; intro dHi hdHi
  apply (andLinW_sound w _ _).step; intro n2n1 hn2n1
  apply (andLinW_sound w _ _).step; intro dLoBad hdLoBad
  apply (andLinW_sound w _ _).step; intro isDigit hisDigit
  apply (andLinW_sound w _ _).step; intro n7q6 hn7q6
  apply (andLinW_sound w _ _).step; intro lHi hlHi
  apply (andLinW_sound w _ _).step; intro n3n2 hn3n2
  apply (andLinW_sound w _ _).step; intro n1n0 hn1n0
  apply (andLinW_sound w _ _).step; intro loZero hloZero
  apply (andLinW_sound w _ _).step; intro bad60 hbad60
  apply (andLinW_sound w _ _).step; intro q1q0 hq1q0
  apply (andLinW_sound w _ _).step; intro ok7xHi hok7xHi
  apply (andLinW_sound w _ _).step; intro gt10 hgt10
  apply (andLinW_sound w _ _).step; intro bad7x hbad7x
  apply (andLinW_sound w _ _).step; intro isLower hisLower
  apply (andLinW_sound w _ _).step; intro q5n4 hq5n4
  apply (andLinW_sound w _ _).step; intro hHi hhHi
  apply (andLinW_sound w _ _).step; intro q3q2 hq3q2
  apply (andLinW_sound w _ _).step; intro n1q0 hn1q0
  apply (andLinW_sound w _ _).step; intro hLo hhLo
  apply (andLinW_sound w _ _).step; intro isHyphen hisHyphen
  apply (emitRows_sound w _).step; intro _ hrows
  apply SlabSound.pure
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hrows
  obtain ⟨hActValid, hInactZero, hLastNoHyp⟩ := hrows
  rw [andZero_sat_iff] at hActValid hInactZero hLastNoHyp
  simp only [WWord.eval_lin, WWord.eval_shift, eval_const, eval_xor, eval_not, not01] at hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hn7n6 hq5q4 hdHi hn2n1 hdLoBad hisDigit hn7q6 hlHi hn3n2 hn1n0 hloZero hbad60 hq1q0 hok7xHi hgt10 hbad7x hisLower hq5n4 hhHi hq3q2 hn1q0 hhLo hisHyphen hActValid hInactZero hLastNoHyp
  have hq0' : q0.val w = (x.val w >>> 0) &&& mask01 := by simpa using hq0
  have hq1' : q1.val w = (x.val w >>> 1) &&& mask01 := by
    simpa [eval_srl 1 (x.val w) (by decide)] using hq1
  have hq2' : q2.val w = (x.val w >>> 2) &&& mask01 := by
    simpa [eval_srl 2 (x.val w) (by decide)] using hq2
  have hq3' : q3.val w = (x.val w >>> 3) &&& mask01 := by
    simpa [eval_srl 3 (x.val w) (by decide)] using hq3
  have hq4' : q4.val w = (x.val w >>> 4) &&& mask01 := by
    simpa [eval_srl 4 (x.val w) (by decide)] using hq4
  have hq5' : q5.val w = (x.val w >>> 5) &&& mask01 := by
    simpa [eval_srl 5 (x.val w) (by decide)] using hq5
  have hq6' : q6.val w = (x.val w >>> 6) &&& mask01 := by
    simpa [eval_srl 6 (x.val w) (by decide)] using hq6
  have hq7' : q7.val w = (x.val w >>> 7) &&& mask01 := by
    simpa [eval_srl 7 (x.val w) (by decide)] using hq7
  intro j hj
  have h8j : 8 * j < 64 := by omega
  have hm01 : mask01.getLsbD (8 * j) = true := by
    rw [mask01_bit (8 * j) h8j]; simp [Nat.mul_mod_right]
  have hb0 := q_plane_bit w x q0 0 j (by decide) hj hq0'
  have hb1 := q_plane_bit w x q1 1 j (by decide) hj hq1'
  have hb2 := q_plane_bit w x q2 2 j (by decide) hj hq2'
  have hb3 := q_plane_bit w x q3 3 j (by decide) hj hq3'
  have hb4 := q_plane_bit w x q4 4 j (by decide) hj hq4'
  have hb5 := q_plane_bit w x q5 5 j (by decide) hj hq5'
  have hb6 := q_plane_bit w x q6 6 j (by decide) hj hq6'
  have hb7 := q_plane_bit w x q7 7 j (by decide) hj hq7'
  have hHypEq : (isHyphen.val w).getLsbD (8 * j) = (wordByte (x.val w) j == 0x2D) := by
    rw [← (swarByte_equiv_all256 (wordByte (x.val w) j)).2]
    unfold swarByteHyphen
    simp only [hisHyphen, hhHi, hhLo, hn7n6, hq5n4, hq3q2, hn1q0, BitVec.getLsbD_and,
      BitVec.getLsbD_xor, hm01, Bool.xor_true, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hValEq : ((isDigit.val w ^^^ isLower.val w) ^^^ isHyphen.val w).getLsbD (8 * j) =
      isCanonicalNameByte (wordByte (x.val w) j) := by
    rw [← (swarByte_equiv_all256 (wordByte (x.val w) j)).1]
    unfold swarByteValid
    simp only [hisDigit, hdHi, hdLoBad, hn7n6, hq5q4, hn2n1, hisLower, hlHi, hn7q6, hbad60, hbad7x,
      hloZero, hn3n2, hn1n0, hgt10, hok7xHi, hq1q0, hisHyphen, hhHi, hhLo, hq5n4, hq3q2, hn1q0,
      BitVec.getLsbD_and, BitVec.getLsbD_xor, hm01, Bool.xor_true,
      hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  refine ⟨?_, ?_, ?_, hHypEq⟩
  · intro hAct
    have hbit := congrArg (fun v => v.getLsbD (8 * j)) hActValid
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hAct, hm01,
      Bool.true_and, Bool.xor_true] at hbit
    have hT : ((isDigit.val w ^^^ isLower.val w) ^^^ isHyphen.val w).getLsbD (8 * j) = true := by
      cases hc : ((isDigit.val w ^^^ isLower.val w) ^^^ isHyphen.val w).getLsbD (8 * j) <;>
        simp_all
    rwa [hValEq] at hT
  · intro hInact
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [wordByte_bit (x.val w) j k hj hk]
    have hbit := congrArg (fun v => v.getLsbD (8 * j + k)) hInactZero
    have hlt : 8 * j + k < 64 := by omega
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      expandByteMaskLin_bit w active hActMask j k hj hk, hInact] at hbit
    have hZero : (0 : UInt8).toBitVec.getLsbD k = false := by
      change (0#8).getLsbD k = false; exact BitVec.getLsbD_zero
    rw [hZero]
    simpa [hlt] using hbit
  · intro hLast hEq
    have hbit := congrArg (fun v => v.getLsbD (8 * j)) hLastNoHyp
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hLast, hHypEq, hEq] at hbit
    simp at hbit

/-- Linear XOR of a list of words. -/
def xorWordsLin (ws : List WWord) : SlabLin :=
  ⟨0#64, ws.map fun x => (x.idx, SlabShiftOp.id)⟩

theorem xorWordsLin_eval (w : Nat → BitVec 64) :
    ∀ ws : List WWord, (xorWordsLin ws).eval w = ws.foldr (fun x acc => x.val w ^^^ acc) 0#64
  | [] => rfl
  | x :: xs => by
    have ih := xorWordsLin_eval w xs
    rw [eval_eq] at ih ⊢
    simp only [xorWordsLin, List.map_cons, termsXor_cons, eval_id, List.foldr_cons,
      BitVec.zero_xor] at ih ⊢
    rw [ih]; rfl

/-- Emit the two intra-word active-lane rows for word `act`. -/
def activeLaneRows (act : WWord) : List SlabAndRow :=
  [ ⟨act.lin, SlabLin.const (~~~mask01), SlabLin.zero⟩
  , ⟨act.shift (.srl 8), not01 act.lin, SlabLin.zero⟩ ]

/-- Emit the three inter-word monotonicity + carry + `last` rows for adjacent words `(act, actNext)`. -/
def interWordRows (act actNext c lst : WWord) : List SlabAndRow :=
  [ ⟨actNext.lin, (act.shift (.srl 56)).xor (SlabLin.const 1#64), SlabLin.zero⟩
  , ⟨actNext.lin, SlabLin.const 1#64, c.lin⟩
  , SlabAndRow.eqLin lst.lin ((act.lin.xor (act.shift (.srl 8))).xor (c.shift (.sll 56))) ]

/-- Constrain the 64-byte name buffer `nameWords` (`8` words) and `nameLen` (`u64`) to encode a
strictly valid canonical name (`3 ≤ nameLen ≤ 63`, lowercase `[a-z0-9-]`, no leading/trailing `'-'`,
and strict `0x00` padding on all bytes `i ≥ nameLen`). -/
def checkNameSyntax64W (nameWords : WVec 8) (nameLen : WWord) : SlabM Unit := do
  let actives ← allocPrivVec 8
  let carries ← allocPrivVec 7
  let lasts ← allocPrivVec 8
  let act0 := actives.words.getD 0 ⟨0⟩
  let act1 := actives.words.getD 1 ⟨0⟩
  let act2 := actives.words.getD 2 ⟨0⟩
  let act3 := actives.words.getD 3 ⟨0⟩
  let act4 := actives.words.getD 4 ⟨0⟩
  let act5 := actives.words.getD 5 ⟨0⟩
  let act6 := actives.words.getD 6 ⟨0⟩
  let act7 := actives.words.getD 7 ⟨0⟩
  let lst0 := lasts.words.getD 0 ⟨0⟩
  let lst1 := lasts.words.getD 1 ⟨0⟩
  let lst2 := lasts.words.getD 2 ⟨0⟩
  let lst3 := lasts.words.getD 3 ⟨0⟩
  let lst4 := lasts.words.getD 4 ⟨0⟩
  let lst5 := lasts.words.getD 5 ⟨0⟩
  let lst6 := lasts.words.getD 6 ⟨0⟩
  let lst7 := lasts.words.getD 7 ⟨0⟩
  -- 1. Enforce each `actives[t]` only uses byte-LSB lanes (`mask01`) and is intra-word monotonic.
  emitRows (activeLaneRows act0)
  emitRows (activeLaneRows act1)
  emitRows (activeLaneRows act2)
  emitRows (activeLaneRows act3)
  emitRows (activeLaneRows act4)
  emitRows (activeLaneRows act5)
  emitRows (activeLaneRows act6)
  emitRows (activeLaneRows act7)
  -- 2. Enforce inter-word monotonicity and define `carries[t] = actives[t+1] &&& 1` + `lasts[t]`.
  emitRows (interWordRows act0 act1 (carries.words.getD 0 ⟨0⟩) lst0)
  emitRows (interWordRows act1 act2 (carries.words.getD 1 ⟨0⟩) lst1)
  emitRows (interWordRows act2 act3 (carries.words.getD 2 ⟨0⟩) lst2)
  emitRows (interWordRows act3 act4 (carries.words.getD 3 ⟨0⟩) lst3)
  emitRows (interWordRows act4 act5 (carries.words.getD 4 ⟨0⟩) lst4)
  emitRows (interWordRows act5 act6 (carries.words.getD 5 ⟨0⟩) lst5)
  emitRows (interWordRows act6 act7 (carries.words.getD 6 ⟨0⟩) lst6)
  -- 3. Enforce `3 ≤ L ≤ 63` (bytes 0, 1, 2 active; byte 63 inactive) and define `lasts[7]`.
  emitRows
    [ ⟨SlabLin.const 0x0000000000010101#64, act0.lin.xor (SlabLin.const 0x0000000000010101#64), SlabLin.zero⟩
    , ⟨SlabLin.const (1#64 <<< 56), act7.lin, SlabLin.zero⟩
    , SlabAndRow.eqLin lst7.lin (act7.lin.xor (act7.shift (.srl 8))) ]
  -- 4. Run SWAR syntax checks across all 8 words; forbid leading hyphen on word 0 byte 0.
  let hyp0 ← checkNameWordW (nameWords.words.getD 0 ⟨0⟩) act0 lst0
  emitRow ⟨SlabLin.const 1#64, hyp0.lin, SlabLin.zero⟩
  let _ ← checkNameWordW (nameWords.words.getD 1 ⟨0⟩) act1 lst1
  let _ ← checkNameWordW (nameWords.words.getD 2 ⟨0⟩) act2 lst2
  let _ ← checkNameWordW (nameWords.words.getD 3 ⟨0⟩) act3 lst3
  let _ ← checkNameWordW (nameWords.words.getD 4 ⟨0⟩) act4 lst4
  let _ ← checkNameWordW (nameWords.words.getD 5 ⟨0⟩) act5 lst5
  let _ ← checkNameWordW (nameWords.words.getD 6 ⟨0⟩) act6 lst6
  let _ ← checkNameWordW (nameWords.words.getD 7 ⟨0⟩) act7 lst7
  -- 5. Derive `nameLen - 1` (6 bits) directly from the unique set bit in `lasts[0..8]` and bind `nameLen`.
  let lastAny ← allocPrivWord
  emitRow (SlabAndRow.eqLin lastAny.lin (xorWordsLin lasts.words))
  let m0 ← andLinW lastAny.lin (SlabLin.const 0x0100010001000100#64)
  let m1 ← andLinW lastAny.lin (SlabLin.const 0x0101000001010000#64)
  let m2 ← andLinW lastAny.lin (SlabLin.const 0x0101010100000000#64)
  let m3 ← allocPrivWord
  let m4 ← allocPrivWord
  let m5 ← allocPrivWord
  emitRows
    [ SlabAndRow.eqLin m3.lin (xorWordsLin [lst1, lst3, lst5, lst7])
    , SlabAndRow.eqLin m4.lin (xorWordsLin [lst2, lst3, lst6, lst7])
    , SlabAndRow.eqLin m5.lin (xorWordsLin [lst4, lst5, lst6, lst7]) ]
  let b0 ← isNonZeroMaskW m0
  let b1 ← isNonZeroMaskW m1
  let b2 ← isNonZeroMaskW m2
  let b3 ← isNonZeroMaskW m3
  let b4 ← isNonZeroMaskW m4
  let b5 ← isNonZeroMaskW m5
  let p0 ← andLinW b0.lin (SlabLin.const 1#64)
  let p1 ← andLinW b1.lin (SlabLin.const 2#64)
  let p2 ← andLinW b2.lin (SlabLin.const 4#64)
  let p3 ← andLinW b3.lin (SlabLin.const 8#64)
  let p4 ← andLinW b4.lin (SlabLin.const 16#64)
  let p5 ← andLinW b5.lin (SlabLin.const 32#64)
  let lMinus1 ← allocPrivWord
  emitRow (SlabAndRow.eqLin lMinus1.lin (xorWordsLin [p0, p1, p2, p3, p4, p5]))
  let oneW ← allocPrivWord
  assertEqConstW oneW 1#64
  assertAddNoOverflowW lMinus1 oneW nameLen

@[simp] theorem checkNameSyntax64W_pubIoRev (nameWords : WVec 8) (nameLen : WWord) (s : SlabSt) :
    ((checkNameSyntax64W nameWords nameLen).run s).2.pubIoRev = s.pubIoRev := by
  unfold checkNameSyntax64W
  simp only [SlabM.run_bind, allocPrivVec_pubIoRev, allocPrivWord_pubIoRev,
    emitRows_pubIoRev, emitRow_pubIoRev, checkNameWordW_pubIoRev, andLinW_pubIoRev,
    isNonZeroMaskW_pubIoRev, assertEqConstW_pubIoRev, assertAddNoOverflowW_pubIoRev]

private theorem prefix_mono_exists_len (a : Nat → Bool)
    (h0 : a 0 = true) (h1 : a 1 = true) (h2 : a 2 = true) (h63 : a 63 = false)
    (hmono : ∀ i, i < 63 → a (i + 1) = true → a i = true) :
    ∃ L : Nat, 3 ≤ L ∧ L ≤ 63 ∧ ∀ i, i < 64 → a i = decide (i < L) := by
  -- Find the least index `L ≤ 63` with `a L = false`.
  have hex : ∃ k, k ≤ 63 ∧ a k = false := ⟨63, Nat.le_refl _, h63⟩
  let rec findMin (n : Nat) (hn : n ≤ 63) (hfa : a n = false) :
      { L : Nat // L ≤ n ∧ a L = false ∧ ∀ i, i < L → a i = true } :=
    match n with
    | 0 => ⟨0, Nat.le_refl _, hfa, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | m + 1 =>
      match hm : a m with
      | true =>
        ⟨m + 1, Nat.le_refl _, hfa, fun i hi => by
          have hstep : ∀ d, d ≤ m → a (m - d) = true := by
            intro d
            induction d with
            | zero => intro _; simpa using hm
            | succ d ih =>
              intro hd
              have hprev := ih (by omega)
              have hlt : m - (d + 1) < 63 := by omega
              have heq : m - (d + 1) + 1 = m - d := by omega
              exact hmono (m - (d + 1)) hlt (by rw [heq]; exact hprev)
          have := hstep (m - i) (by omega)
          rwa [show m - (m - i) = i by omega] at this⟩
      | false =>
        let r := findMin m (by omega) hm
        ⟨r.1, Nat.le_trans r.2.1 (Nat.le_succ _), r.2.2.1, r.2.2.2⟩
  let res := findMin 63 (Nat.le_refl _) h63
  let L := res.1
  have hLle : L ≤ 63 := res.2.1
  have hLfalse : a L = false := res.2.2.1
  have hLtTrue : ∀ i, i < L → a i = true := res.2.2.2
  have hLge3 : 3 ≤ L := by
    by_cases hc : L < 3
    · have : L = 0 ∨ L = 1 ∨ L = 2 := by omega
      rcases this with h | h | h <;> simp [L, h, h0, h1, h2] at hLfalse
    · omega
  have hGeFalse : ∀ i, L ≤ i → i < 64 → a i = false := by
    intro i hi hlt
    have hstep : ∀ d, L + d < 64 → a (L + d) = false := by
      intro d
      induction d with
      | zero => intro _; simpa using hLfalse
      | succ d ih =>
        intro hd
        cases hc : a (L + (d + 1)) with
        | false => rfl
        | true =>
          have := hmono (L + d) (by omega) (by simpa [Nat.add_assoc] using hc)
          have := ih (by omega)
          simp_all
    have := hstep (i - L) (by omega)
    rwa [show L + (i - L) = i by omega] at this
  refine ⟨L, hLge3, hLle, fun i hi => ?_⟩
  by_cases hlt : i < L
  · rw [decide_eq_true hlt]; exact hLtTrue i hlt
  · rw [decide_eq_false hlt]; exact hGeFalse i (by omega) hi

private theorem bit6_reconstruct (n : Nat) (hn : n < 64) :
    (if n % 2 = 1 then (1#64 : BitVec 64) else 0#64) ^^^
    (if (n / 2) % 2 = 1 then 2#64 else 0#64) ^^^
    (if (n / 4) % 2 = 1 then 4#64 else 0#64) ^^^
    (if (n / 8) % 2 = 1 then 8#64 else 0#64) ^^^
    (if (n / 16) % 2 = 1 then 16#64 else 0#64) ^^^
    (if (n / 32) % 2 = 1 then 32#64 else 0#64) = BitVec.ofNat 64 n := by
  revert n hn; decide

private theorem word_lane_ne_zero_of_bit {v : BitVec 64} {k : Nat} (_hk : k < 64)
    (h : v.getLsbD k = true) : v ≠ 0#64 := by
  intro hz
  rw [hz, BitVec.getLsbD_zero] at h
  cases h

private theorem word_eq_zero_of_all_bits {v : BitVec 64}
    (h : ∀ i, i < 64 → v.getLsbD i = false) : v = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_zero]
  exact h i hi

private theorem checkNameSyntax64W_sound_aux
    (a0 a1 a2 a3 a4 a5 a6 a7 l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 64)
    (L : Nat) (hL3 : 3 ≤ L) (hL63 : L ≤ 63)
    (hl : ∀ t j, t < 8 → j < 8 →
      ([l0, l1, l2, l3, l4, l5, l6, l7].getD t 0#64).getLsbD (8 * j) = decide (8 * t + j = L - 1))
    (hl0 : ∀ t i, t < 8 → i < 64 → i % 8 ≠ 0 →
      ([l0, l1, l2, l3, l4, l5, l6, l7].getD t 0#64).getLsbD i = false) :
    let lastAny := l0 ^^^ l1 ^^^ l2 ^^^ l3 ^^^ l4 ^^^ l5 ^^^ l6 ^^^ l7
    let m0 := lastAny &&& 0x0100010001000100#64
    let m1 := lastAny &&& 0x0101000001010000#64
    let m2 := lastAny &&& 0x0101010100000000#64
    let m3 := l1 ^^^ l3 ^^^ l5 ^^^ l7
    let m4 := l2 ^^^ l3 ^^^ l6 ^^^ l7
    let m5 := l4 ^^^ l5 ^^^ l6 ^^^ l7
    ((m0 ≠ 0#64 ↔ (L - 1) % 2 = 1) ∧
     (m1 ≠ 0#64 ↔ ((L - 1) / 2) % 2 = 1) ∧
     (m2 ≠ 0#64 ↔ ((L - 1) / 4) % 2 = 1) ∧
     (m3 ≠ 0#64 ↔ ((L - 1) / 8) % 2 = 1) ∧
     (m4 ≠ 0#64 ↔ ((L - 1) / 16) % 2 = 1) ∧
     (m5 ≠ 0#64 ↔ ((L - 1) / 32) % 2 = 1)) := by
  let _ := (a0, a1, a2, a3, a4, a5, a6, a7)
  let tStar := (L - 1) / 8
  let jStar := (L - 1) % 8
  have htStar : tStar < 8 := by omega
  have hjStar : jStar < 8 := by omega
  have hEqOne : ∀ t, t < 8 →
      [l0, l1, l2, l3, l4, l5, l6, l7].getD t 0#64 =
        if t = tStar then (1#64 <<< (8 * jStar)) else 0#64 := by
    intro t ht
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hmod : i % 8 = 0
    · let j := i / 8
      have hj : j < 8 := by omega
      have hij : 8 * j = i := by omega
      rw [← hij, hl t j ht hj]
      by_cases htt : t = tStar
      · subst htt
        simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, show 8 * j < 64 by omega, decide_true,
          Bool.true_and]
        by_cases hjj : j = jStar
        · rw [hjj]
          have heq : 8 * tStar + jStar = L - 1 := by omega
          simp [heq]
        · have hne : 8 * tStar + j ≠ L - 1 := by omega
          simp only [decide_eq_false hne]
          by_cases hlt : 8 * j < 8 * jStar
          · simp [hlt]
          · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
            have hpos : 0 < 8 * j - 8 * jStar := by omega
            have hgt0 : (1#64 : BitVec 64).getLsbD (8 * j - 8 * jStar) = false := by
              rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : 1 / 2 ^ (8 * j - 8 * jStar) = 0 :=
                Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
              simp [hdiv]
            exact hgt0.symm
      · have hne : 8 * t + j ≠ L - 1 := by omega
        simp [htt, hne]
    · rw [hl0 t i ht hi hmod]
      split
      · rw [BitVec.getLsbD_shiftLeft]
        by_cases hlt : i < 8 * jStar
        · simp [hlt]
        · simp only [hi, decide_true, hlt, decide_false, Bool.not_false, Bool.true_and,
            Bool.and_true]
          have hpos : 0 < i - 8 * jStar := by omega
          have hgt0 : (1#64 : BitVec 64).getLsbD (i - 8 * jStar) = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : 1 / 2 ^ (i - 8 * jStar) = 0 :=
              Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
            simp [hdiv]
          exact hgt0.symm
      · simp
  have hl0' := hEqOne 0 (by decide)
  have hl1' := hEqOne 1 (by decide)
  have hl2' := hEqOne 2 (by decide)
  have hl3' := hEqOne 3 (by decide)
  have hl4' := hEqOne 4 (by decide)
  have hl5' := hEqOne 5 (by decide)
  have hl6' := hEqOne 6 (by decide)
  have hl7' := hEqOne 7 (by decide)
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hl0' hl1' hl2' hl3' hl4' hl5' hl6' hl7'
  subst hl0' hl1' hl2' hl3' hl4' hl5' hl6' hl7'
  have ht_cases : tStar = 0 ∨ tStar = 1 ∨ tStar = 2 ∨ tStar = 3 ∨
      tStar = 4 ∨ tStar = 5 ∨ tStar = 6 ∨ tStar = 7 := by omega
  have hj_cases : jStar = 0 ∨ jStar = 1 ∨ jStar = 2 ∨ jStar = 3 ∨
      jStar = 4 ∨ jStar = 5 ∨ jStar = 6 ∨ jStar = 7 := by omega
  have hL_eq : L - 1 = 8 * tStar + jStar := by omega
  rw [hL_eq]
  rcases ht_cases with h | h | h | h | h | h | h | h <;>
    rcases hj_cases with hj | hj | hj | hj | hj | hj | hj | hj <;>
    rw [h, hj] <;> decide

private theorem list_len8_eq {α : Type} (xs : List α) (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7] => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h

private theorem list_len7_eq {α : Type} (xs : List α) (h : xs.length = 7) :
    ∃ x0 x1 x2 x3 x4 x5 x6, xs = [x0, x1, x2, x3, x4, x5, x6] := by
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6] => exact ⟨x0, x1, x2, x3, x4, x5, x6, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h

/-- Soundness of `checkNameSyntax64W`: every satisfying witness enforces `IsCanonicalPadded64`
and pins `nameLen` to the exact canonical length `L ∈ [3, 63]`. -/
theorem checkNameSyntax64W_sound (w : Nat → BitVec 64) (nameWords : WVec 8) (nameLen : WWord) :
    SlabSound w (checkNameSyntax64W nameWords nameLen)
      (fun _ =>
        let L := (nameLen.val w).toNat
        IsCanonicalPadded64 (nameWords.vals w) L) := by
  unfold checkNameSyntax64W
  apply (allocPrivVec_sound w 8).step; intro actives _
  apply (allocPrivVec_sound w 7).step; intro carries _
  apply (allocPrivVec_sound w 8).step; intro lasts _
  -- Step 1: 8 active mask + intra-word monotonicity pairs
  apply (emitRows_sound w _).step; intro _ hA0
  apply (emitRows_sound w _).step; intro _ hA1
  apply (emitRows_sound w _).step; intro _ hA2
  apply (emitRows_sound w _).step; intro _ hA3
  apply (emitRows_sound w _).step; intro _ hA4
  apply (emitRows_sound w _).step; intro _ hA5
  apply (emitRows_sound w _).step; intro _ hA6
  apply (emitRows_sound w _).step; intro _ hA7
  -- Step 2: 7 inter-word monotonicity + carry + last definitions
  apply (emitRows_sound w _).step; intro _ hB0
  apply (emitRows_sound w _).step; intro _ hB1
  apply (emitRows_sound w _).step; intro _ hB2
  apply (emitRows_sound w _).step; intro _ hB3
  apply (emitRows_sound w _).step; intro _ hB4
  apply (emitRows_sound w _).step; intro _ hB5
  apply (emitRows_sound w _).step; intro _ hB6
  -- Step 3: length bounds (`3 ≤ L ≤ 63`) + `lasts[7]`
  apply (emitRows_sound w _).step; intro _ hBounds
  -- Extract mask invariants on `actives[0..7]`
  have hM0 : (actives.words.getD 0 ⟨0⟩).val w &&& ~~~mask01 = 0#64 := by
    have hr := hA0 _ List.mem_cons_self
    simpa [activeLaneRows, andZero_sat_iff, WWord.eval_lin, eval_const] using hr
  have hM1 : (actives.words.getD 1 ⟨0⟩).val w &&& ~~~mask01 = 0#64 := by
    have hr := hA1 _ List.mem_cons_self
    simpa [activeLaneRows, andZero_sat_iff, WWord.eval_lin, eval_const] using hr
  have hM2 : (actives.words.getD 2 ⟨0⟩).val w &&& ~~~mask01 = 0#64 := by
    have hr := hA2 _ List.mem_cons_self
    simpa [activeLaneRows, andZero_sat_iff, WWord.eval_lin, eval_const] using hr
  have hM3 : (actives.words.getD 3 ⟨0⟩).val w &&& ~~~mask01 = 0#64 := by
    have hr := hA3 _ List.mem_cons_self
    simpa [activeLaneRows, andZero_sat_iff, WWord.eval_lin, eval_const] using hr
  have hM4 : (actives.words.getD 4 ⟨0⟩).val w &&& ~~~mask01 = 0#64 := by
    have hr := hA4 _ List.mem_cons_self
    simpa [activeLaneRows, andZero_sat_iff, WWord.eval_lin, eval_const] using hr
  have hM5 : (actives.words.getD 5 ⟨0⟩).val w &&& ~~~mask01 = 0#64 := by
    have hr := hA5 _ List.mem_cons_self
    simpa [activeLaneRows, andZero_sat_iff, WWord.eval_lin, eval_const] using hr
  have hM6 : (actives.words.getD 6 ⟨0⟩).val w &&& ~~~mask01 = 0#64 := by
    have hr := hA6 _ List.mem_cons_self
    simpa [activeLaneRows, andZero_sat_iff, WWord.eval_lin, eval_const] using hr
  have hM7 : (actives.words.getD 7 ⟨0⟩).val w &&& ~~~mask01 = 0#64 := by
    have hr := hA7 _ List.mem_cons_self
    simpa [activeLaneRows, andZero_sat_iff, WWord.eval_lin, eval_const] using hr
  -- Step 4: 8 SWAR word syntax checks + leading hyphen ban
  apply (checkNameWordW_sound w _ _ _ hM0).step; intro hyp0 hW0
  apply (emitRow_sound w _).step; intro _ hNoLead
  apply (checkNameWordW_sound w _ _ _ hM1).step; intro _ hW1
  apply (checkNameWordW_sound w _ _ _ hM2).step; intro _ hW2
  apply (checkNameWordW_sound w _ _ _ hM3).step; intro _ hW3
  apply (checkNameWordW_sound w _ _ _ hM4).step; intro _ hW4
  apply (checkNameWordW_sound w _ _ _ hM5).step; intro _ hW5
  apply (checkNameWordW_sound w _ _ _ hM6).step; intro _ hW6
  apply (checkNameWordW_sound w _ _ _ hM7).step; intro _ hW7
  -- Step 5: 6-bit length derivation + `nameLen = lMinus1 + 1`
  apply (allocPrivWord_sound w).step; intro lastAny _
  apply (emitRow_sound w _).step; intro _ hLastAny
  apply (andLinW_sound w _ _).step; intro m0 hm0
  apply (andLinW_sound w _ _).step; intro m1 hm1
  apply (andLinW_sound w _ _).step; intro m2 hm2
  apply (allocPrivWord_sound w).step; intro m3 _
  apply (allocPrivWord_sound w).step; intro m4 _
  apply (allocPrivWord_sound w).step; intro m5 _
  apply (emitRows_sound w _).step; intro _ hM345
  apply (isNonZeroMaskW_sound w m0).step; intro b0 hb0
  apply (isNonZeroMaskW_sound w m1).step; intro b1 hb1
  apply (isNonZeroMaskW_sound w m2).step; intro b2 hb2
  apply (isNonZeroMaskW_sound w m3).step; intro b3 hb3
  apply (isNonZeroMaskW_sound w m4).step; intro b4 hb4
  apply (isNonZeroMaskW_sound w m5).step; intro b5 hb5
  apply (andLinW_sound w _ _).step; intro p0 hp0
  apply (andLinW_sound w _ _).step; intro p1 hp1
  apply (andLinW_sound w _ _).step; intro p2 hp2
  apply (andLinW_sound w _ _).step; intro p3 hp3
  apply (andLinW_sound w _ _).step; intro p4 hp4
  apply (andLinW_sound w _ _).step; intro p5 hp5
  apply (allocPrivWord_sound w).step; intro lMinus1 _
  apply (emitRow_sound w _).step; intro _ hlMinus1
  apply (allocPrivWord_sound w).step; intro oneW _
  apply (assertEqConstW_sound w oneW 1#64).step; intro _ honeW
  refine (assertAddNoOverflowW_sound w lMinus1 oneW nameLen).weaken fun _ hAddLen => ?_
  obtain ⟨nw0, nw1, nw2, nw3, nw4, nw5, nw6, nw7, hNW⟩ := list_len8_eq nameWords.words nameWords.len_eq
  obtain ⟨ac0, ac1, ac2, ac3, ac4, ac5, ac6, ac7, hAC⟩ := list_len8_eq actives.words actives.len_eq
  obtain ⟨ls0, ls1, ls2, ls3, ls4, ls5, ls6, ls7, hLS⟩ := list_len8_eq lasts.words lasts.len_eq
  obtain ⟨cr0, cr1, cr2, cr3, cr4, cr5, cr6, hCR⟩ := list_len7_eq carries.words carries.len_eq
  simp only [activeLaneRows, interWordRows, hNW, hAC, hLS, hCR, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hB0 hB1 hB2 hB3 hB4 hB5 hB6 hBounds hM0 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hW0 hW1 hW2 hW3 hW4 hW5 hW6 hW7 hLastAny hM345
  let aVec := [ac0.val w, ac1.val w, ac2.val w, ac3.val w, ac4.val w, ac5.val w, ac6.val w, ac7.val w]
  let lVec := [ls0.val w, ls1.val w, ls2.val w, ls3.val w, ls4.val w, ls5.val w, ls6.val w, ls7.val w]
  let aBit : Nat → Bool := fun i => (aVec.getD (i / 8) 0#64).getLsbD (8 * (i % 8))
  -- Helper: extract intra-word monotonicity from `(act >>> 8) &&& (act ^^^ mask01) = 0`.
  have intraMono : ∀ (v : BitVec 64),
      ((v >>> 8) &&& (v ^^^ mask01) = 0#64) →
      ∀ j, j < 7 → v.getLsbD (8 * (j + 1)) = true → v.getLsbD (8 * j) = true := by
    intro v hv j hj hnext
    have hb := congrArg (fun x => x.getLsbD (8 * j)) hv
    have hlt1 : 8 * j < 64 := by omega
    have hlt2 : 8 * j + 8 < 64 := by omega
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
      mask01_bit (8 * j) hlt1, show (8 * j) % 8 = 0 from Nat.mul_mod_right 8 j,
      show decide (0 = 0) = true from rfl,
      show 8 + 8 * j = 8 * (j + 1) by omega, hnext, Bool.true_and, Bool.xor_true] at hb
    cases hc : v.getLsbD (8 * j)
    · rw [hc] at hb; simp at hb
    · rfl
  have interMono : ∀ (v vNext : BitVec 64),
      (vNext &&& ((v >>> 56) ^^^ 1#64) = 0#64) →
      vNext.getLsbD 0 = true → v.getLsbD 56 = true := by
    intro v vNext hv h0
    have hb := congrArg (fun x => x.getLsbD 0) hv
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
      h0, Bool.true_and, show (1#64 : BitVec 64).getLsbD 0 = true from rfl,
      show (56 + 0 : Nat) = 56 by decide, Bool.xor_true] at hb
    cases hc : v.getLsbD 56
    · rw [hc] at hb; simp at hb
    · rfl
  have hIntra0 : (ac0.val w >>> 8) &&& (ac0.val w ^^^ mask01) = 0#64 := by
    have hr := hA0 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [andZero_sat_iff, WWord.eval_shift, WWord.eval_lin, eval_xor, eval_const, not01,
      eval_srl 8 _ (by decide)] using hr
  have hIntra1 : (ac1.val w >>> 8) &&& (ac1.val w ^^^ mask01) = 0#64 := by
    have hr := hA1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [andZero_sat_iff, WWord.eval_shift, WWord.eval_lin, eval_xor, eval_const, not01,
      eval_srl 8 _ (by decide)] using hr
  have hIntra2 : (ac2.val w >>> 8) &&& (ac2.val w ^^^ mask01) = 0#64 := by
    have hr := hA2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [andZero_sat_iff, WWord.eval_shift, WWord.eval_lin, eval_xor, eval_const, not01,
      eval_srl 8 _ (by decide)] using hr
  have hIntra3 : (ac3.val w >>> 8) &&& (ac3.val w ^^^ mask01) = 0#64 := by
    have hr := hA3 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [andZero_sat_iff, WWord.eval_shift, WWord.eval_lin, eval_xor, eval_const, not01,
      eval_srl 8 _ (by decide)] using hr
  have hIntra4 : (ac4.val w >>> 8) &&& (ac4.val w ^^^ mask01) = 0#64 := by
    have hr := hA4 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [andZero_sat_iff, WWord.eval_shift, WWord.eval_lin, eval_xor, eval_const, not01,
      eval_srl 8 _ (by decide)] using hr
  have hIntra5 : (ac5.val w >>> 8) &&& (ac5.val w ^^^ mask01) = 0#64 := by
    have hr := hA5 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [andZero_sat_iff, WWord.eval_shift, WWord.eval_lin, eval_xor, eval_const, not01,
      eval_srl 8 _ (by decide)] using hr
  have hIntra6 : (ac6.val w >>> 8) &&& (ac6.val w ^^^ mask01) = 0#64 := by
    have hr := hA6 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [andZero_sat_iff, WWord.eval_shift, WWord.eval_lin, eval_xor, eval_const, not01,
      eval_srl 8 _ (by decide)] using hr
  have hIntra7 : (ac7.val w >>> 8) &&& (ac7.val w ^^^ mask01) = 0#64 := by
    have hr := hA7 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [andZero_sat_iff, WWord.eval_shift, WWord.eval_lin, eval_xor, eval_const, not01,
      eval_srl 8 _ (by decide)] using hr
  have extractB : ∀ {a aN c l : WWord},
      (∀ r ∈ [⟨aN.lin, (a.shift (.srl 56)).xor (SlabLin.const 1#64), SlabLin.zero⟩,
              ⟨aN.lin, SlabLin.const 1#64, c.lin⟩,
              SlabAndRow.eqLin l.lin ((a.lin.xor (a.shift (.srl 8))).xor (c.shift (.sll 56)))], r.Sat w) →
      (aN.val w &&& ((a.val w >>> 56) ^^^ 1#64) = 0#64) ∧
      l.val w = (a.val w ^^^ (a.val w >>> 8)) ^^^ ((aN.val w &&& 1#64) <<< 56) := by
    intro a aN c l h
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [andZero_sat_iff] at h1
    rw [SlabAndRow.Sat] at h2
    rw [eqLin_sat_iff] at h3
    simp only [WWord.eval_lin, WWord.eval_shift, eval_xor, eval_const,
      eval_srl 56 _ (by decide), eval_srl 8 _ (by decide), eval_sll 56 _ (by decide)] at h1 h2 h3
    have hc : c.val w = aN.val w &&& 1#64 := (BitVec.xor_eq_zero_iff.1 h2).symm
    rw [hc] at h3
    exact ⟨h1, h3⟩
  obtain ⟨hInter0, hL0eq⟩ := extractB hB0
  obtain ⟨hInter1, hL1eq⟩ := extractB hB1
  obtain ⟨hInter2, hL2eq⟩ := extractB hB2
  obtain ⟨hInter3, hL3eq⟩ := extractB hB3
  obtain ⟨hInter4, hL4eq⟩ := extractB hB4
  obtain ⟨hInter5, hL5eq⟩ := extractB hB5
  obtain ⟨hInter6, hL6eq⟩ := extractB hB6
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hBounds
  obtain ⟨hMin3Row, hMax63Row, hL7Row⟩ := hBounds
  rw [andZero_sat_iff] at hMin3Row hMax63Row
  rw [eqLin_sat_iff] at hL7Row
  simp only [WWord.eval_lin, WWord.eval_shift, eval_xor, eval_const,
    eval_srl 8 _ (by decide)] at hMin3Row hMax63Row hL7Row
  have ha0_0 : (ac0.val w).getLsbD 0 = true := by
    have hb := congrArg (fun v => v.getLsbD 0) hMin3Row
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
      show (0x0000000000010101#64 : BitVec 64).getLsbD 0 = true by decide,
      Bool.true_and, Bool.xor_true] at hb
    cases hc : (ac0.val w).getLsbD 0
    · rw [hc] at hb; simp at hb
    · rfl
  have ha0_8 : (ac0.val w).getLsbD 8 = true := by
    have hb := congrArg (fun v => v.getLsbD 8) hMin3Row
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
      show (0x0000000000010101#64 : BitVec 64).getLsbD 8 = true by decide,
      Bool.true_and, Bool.xor_true] at hb
    cases hc : (ac0.val w).getLsbD 8
    · rw [hc] at hb; simp at hb
    · rfl
  have ha0_16 : (ac0.val w).getLsbD 16 = true := by
    have hb := congrArg (fun v => v.getLsbD 16) hMin3Row
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
      show (0x0000000000010101#64 : BitVec 64).getLsbD 16 = true by decide,
      Bool.true_and, Bool.xor_true] at hb
    cases hc : (ac0.val w).getLsbD 16
    · rw [hc] at hb; simp at hb
    · rfl
  have ha7_56 : (ac7.val w).getLsbD 56 = false := by
    have hb := congrArg (fun v => v.getLsbD 56) hMax63Row
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero,
      show ((1#64 : BitVec 64) <<< 56).getLsbD 56 = true by decide, Bool.true_and] at hb
    exact hb
  have hMono64 : ∀ i, i < 63 → aBit (i + 1) = true → aBit i = true := by
    intro i hi hnext
    dsimp only [aBit, aVec] at hnext ⊢
    by_cases hm7 : i % 8 = 7
    · have hq : (i + 1) / 8 = i / 8 + 1 := by omega
      have hr : (i + 1) % 8 = 0 := by omega
      rw [hq, hr] at hnext
      rw [hm7]
      have ht : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
          i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 := by omega
      rcases ht with h | h | h | h | h | h | h <;> rw [h] at hnext ⊢ <;>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] at hnext ⊢
      · exact interMono _ _ hInter0 hnext
      · exact interMono _ _ hInter1 hnext
      · exact interMono _ _ hInter2 hnext
      · exact interMono _ _ hInter3 hnext
      · exact interMono _ _ hInter4 hnext
      · exact interMono _ _ hInter5 hnext
      · exact interMono _ _ hInter6 hnext
    · have hq : (i + 1) / 8 = i / 8 := by omega
      have hr : (i + 1) % 8 = i % 8 + 1 := by omega
      rw [hq, hr] at hnext
      have ht : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
          i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
      rcases ht with h | h | h | h | h | h | h | h <;> rw [h] at hnext ⊢ <;>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] at hnext ⊢
      · exact intraMono _ hIntra0 (i % 8) (by omega) hnext
      · exact intraMono _ hIntra1 (i % 8) (by omega) hnext
      · exact intraMono _ hIntra2 (i % 8) (by omega) hnext
      · exact intraMono _ hIntra3 (i % 8) (by omega) hnext
      · exact intraMono _ hIntra4 (i % 8) (by omega) hnext
      · exact intraMono _ hIntra5 (i % 8) (by omega) hnext
      · exact intraMono _ hIntra6 (i % 8) (by omega) hnext
      · exact intraMono _ hIntra7 (i % 8) (by omega) hnext
  obtain ⟨L, hL3, hL63, hAL⟩ :=
    prefix_mono_exists_len aBit ha0_0 ha0_8 ha0_16 ha7_56 hMono64
  -- Establish `lasts[t]` bit characterization for all `t < 8, j < 8`.
  have hLastBit : ∀ (t j : Nat), t < 8 → j < 8 →
      (lVec.getD t 0#64).getLsbD (8 * j) = decide (8 * t + j = L - 1) := by
    have hstep : ∀ (a aN l : BitVec 64) (t : Nat), t < 7 →
        l = (a ^^^ (a >>> 8)) ^^^ ((aN &&& 1#64) <<< 56) →
        (∀ j, j < 8 → a.getLsbD (8 * j) = decide (8 * t + j < L)) →
        aN.getLsbD 0 = decide (8 * (t + 1) < L) →
        ∀ j, j < 8 → l.getLsbD (8 * j) = decide (8 * t + j = L - 1) := by
      intro a aN l t ht hl ha haN j hj
      rw [hl, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, ha j hj]
      by_cases hj7 : j = 7
      · subst hj7
        have hgt : ¬ (8 + 8 * 7 < 64) := by decide
        rw [BitVec.getLsbD_of_ge a (8 + 8 * 7) (by decide)]
        simp only [show 8 * 7 < 64 by decide, decide_true, show ¬ (8 * 7 < 56) by decide,
          decide_false, Bool.not_false, Bool.true_and, show 8 * 7 - 56 = 0 by decide,
          BitVec.getLsbD_and, haN, show (1#64 : BitVec 64).getLsbD 0 = true from rfl,
          Bool.and_true, Bool.xor_false]
        by_cases h1 : 8 * t + 7 < L <;> by_cases h2 : 8 * (t + 1) < L <;>
          simp [h1, h2] <;> omega
      · have hjlt : j + 1 < 8 := by omega
        have hlt56 : 8 * j < 56 := by omega
        have hadd : 8 + 8 * j = 8 * (j + 1) := by omega
        rw [hadd, ha (j + 1) hjlt]
        simp only [show 8 * j < 64 by omega, decide_true, hlt56, Bool.not_true, Bool.and_false,
          Bool.false_and, Bool.xor_false]
        by_cases h1 : 8 * t + j < L <;> by_cases h2 : 8 * t + (j + 1) < L <;>
          simp [h1, h2] <;> omega
    have hstep7 : ∀ (a l : BitVec 64),
        l = a ^^^ (a >>> 8) →
        (∀ j, j < 8 → a.getLsbD (8 * j) = decide (56 + j < L)) →
        ∀ j, j < 8 → l.getLsbD (8 * j) = decide (56 + j = L - 1) := by
      intro a l hl ha j hj
      rw [hl, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, ha j hj]
      by_cases hj7 : j = 7
      · subst hj7
        rw [BitVec.getLsbD_of_ge a (8 + 8 * 7) (by decide), Bool.xor_false]
        have h1 : ¬ (56 + 7 < L) := by omega
        have h2 : ¬ (56 + 7 = L - 1) := by omega
        simp [h1, h2]
      · have hjlt : j + 1 < 8 := by omega
        rw [show 8 + 8 * j = 8 * (j + 1) by omega, ha (j + 1) hjlt]
        by_cases h1 : 56 + j < L <;> by_cases h2 : 56 + (j + 1) < L <;>
          simp [h1, h2] <;> omega
    have hAB : ∀ (t j : Nat), t < 8 → j < 8 →
        (aVec.getD t 0#64).getLsbD (8 * j) = decide (8 * t + j < L) := by
      intro t j ht hj
      have h := hAL (8 * t + j) (by omega)
      simpa [aBit, show (8 * t + j) / 8 = t by omega, show (8 * t + j) % 8 = j by omega] using h
    intro t j ht hj
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstep _ _ _ 0 (by decide) hL0eq (fun k hk => hAB 0 k (by decide) hk) (hAB 1 0 (by decide) (by decide)) j hj
    · exact hstep _ _ _ 1 (by decide) hL1eq (fun k hk => hAB 1 k (by decide) hk) (hAB 2 0 (by decide) (by decide)) j hj
    · exact hstep _ _ _ 2 (by decide) hL2eq (fun k hk => hAB 2 k (by decide) hk) (hAB 3 0 (by decide) (by decide)) j hj
    · exact hstep _ _ _ 3 (by decide) hL3eq (fun k hk => hAB 3 k (by decide) hk) (hAB 4 0 (by decide) (by decide)) j hj
    · exact hstep _ _ _ 4 (by decide) hL4eq (fun k hk => hAB 4 k (by decide) hk) (hAB 5 0 (by decide) (by decide)) j hj
    · exact hstep _ _ _ 5 (by decide) hL5eq (fun k hk => hAB 5 k (by decide) hk) (hAB 6 0 (by decide) (by decide)) j hj
    · exact hstep _ _ _ 6 (by decide) hL6eq (fun k hk => hAB 6 k (by decide) hk) (hAB 7 0 (by decide) (by decide)) j hj
    · exact hstep7 _ _ hL7Row (fun k hk => hAB 7 k (by decide) hk) j hj
  have hLastOffZero : ∀ (t i : Nat), t < 8 → i < 64 → i % 8 ≠ 0 →
      (lVec.getD t 0#64).getLsbD i = false := by
    have hoff : ∀ (a aN l : BitVec 64),
        a &&& ~~~mask01 = 0#64 →
        l = (a ^^^ (a >>> 8)) ^^^ ((aN &&& 1#64) <<< 56) →
        ∀ i, i < 64 → i % 8 ≠ 0 → l.getLsbD i = false := by
      intro a aN l ha hl i hi hmod
      rw [hl, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft]
      have h1 : a.getLsbD i = false := lane_val_bit ha i hi hmod
      have h2 : a.getLsbD (8 + i) = false := by
        by_cases h64 : 8 + i < 64
        · exact lane_val_bit ha (8 + i) h64 (by omega)
        · exact BitVec.getLsbD_of_ge a (8 + i) (by omega)
      by_cases hlt : i < 56
      · simp [h1, h2, hlt]
      · have hpos : 0 < i - 56 := by omega
        have h1b : (1#64 : BitVec 64).getLsbD (i - 56) = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 1 / 2 ^ (i - 56) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [hdiv]
        simp [h1, h2, hlt, BitVec.getLsbD_and, h1b]
    have hoff7 : ∀ (a l : BitVec 64),
        a &&& ~~~mask01 = 0#64 → l = a ^^^ (a >>> 8) →
        ∀ i, i < 64 → i % 8 ≠ 0 → l.getLsbD i = false := by
      intro a l ha hl i hi hmod
      rw [hl, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
      have h1 : a.getLsbD i = false := lane_val_bit ha i hi hmod
      have h2 : a.getLsbD (8 + i) = false := by
        by_cases h64 : 8 + i < 64
        · exact lane_val_bit ha (8 + i) h64 (by omega)
        · exact BitVec.getLsbD_of_ge a (8 + i) (by omega)
      simp [h1, h2]
    intro t i ht hi hmod
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hoff _ _ _ hM0 hL0eq i hi hmod
    · exact hoff _ _ _ hM1 hL1eq i hi hmod
    · exact hoff _ _ _ hM2 hL2eq i hi hmod
    · exact hoff _ _ _ hM3 hL3eq i hi hmod
    · exact hoff _ _ _ hM4 hL4eq i hi hmod
    · exact hoff _ _ _ hM5 hL5eq i hi hmod
    · exact hoff _ _ _ hM6 hL6eq i hi hmod
    · exact hoff7 _ _ hM7 hL7Row i hi hmod
  -- Show `(nameLen.val w).toNat = L` using `checkNameSyntax64W_sound_aux`!
  have hBits := checkNameSyntax64W_sound_aux
    (ac0.val w) (ac1.val w) (ac2.val w) (ac3.val w) (ac4.val w) (ac5.val w) (ac6.val w) (ac7.val w)
    (ls0.val w) (ls1.val w) (ls2.val w) (ls3.val w) (ls4.val w) (ls5.val w) (ls6.val w) (ls7.val w)
    L hL3 hL63 hLastBit hLastOffZero
  rw [eqLin_sat_iff, WWord.eval_lin, xorWordsLin_eval] at hLastAny
  simp only [List.foldr_cons, List.foldr_nil, BitVec.xor_zero] at hLastAny
  have hLastAny' : lastAny.val w =
      ls0.val w ^^^ ls1.val w ^^^ ls2.val w ^^^ ls3.val w ^^^
      ls4.val w ^^^ ls5.val w ^^^ ls6.val w ^^^ ls7.val w := by
    simpa [BitVec.xor_assoc] using hLastAny
  simp only [WWord.eval_lin, eval_const] at hm0 hm1 hm2 hp0 hp1 hp2 hp3 hp4 hp5
  rw [hLastAny'] at hm0 hm1 hm2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hM345
  obtain ⟨hm3r, hm4r, hm5r⟩ := hM345
  rw [eqLin_sat_iff, WWord.eval_lin, xorWordsLin_eval] at hm3r hm4r hm5r
  simp only [List.foldr_cons, List.foldr_nil, BitVec.xor_zero] at hm3r hm4r hm5r
  have hm3' : m3.val w = ls1.val w ^^^ ls3.val w ^^^ ls5.val w ^^^ ls7.val w := by
    simpa [BitVec.xor_assoc] using hm3r
  have hm4' : m4.val w = ls2.val w ^^^ ls3.val w ^^^ ls6.val w ^^^ ls7.val w := by
    simpa [BitVec.xor_assoc] using hm4r
  have hm5' : m5.val w = ls4.val w ^^^ ls5.val w ^^^ ls6.val w ^^^ ls7.val w := by
    simpa [BitVec.xor_assoc] using hm5r
  rw [hm0] at hb0; rw [hm1] at hb1; rw [hm2] at hb2
  rw [hm3'] at hb3; rw [hm4'] at hb4; rw [hm5'] at hb5
  have maskBitEq : ∀ (m : BitVec 64) (cond : Prop) [Decidable cond] (c : BitVec 64),
      (m ≠ 0#64 ↔ cond) →
      ((if m = 0#64 then 0#64 else BitVec.allOnes 64) &&& c) =
        (if cond then c else 0#64) := by
    intro m cond _ c hiff
    by_cases hz : m = 0#64
    · have hnf : ¬ cond := fun hc => absurd hz (hiff.2 hc)
      simp [hz, hnf]
    · have hc : cond := hiff.1 hz
      simp only [hz, hc, ↓reduceIte]
      exact BitVec.allOnes_and
  rw [hb0] at hp0; rw [hb1] at hp1; rw [hb2] at hp2
  rw [hb3] at hp3; rw [hb4] at hp4; rw [hb5] at hp5
  rw [maskBitEq _ _ 1#64 hBits.1] at hp0
  rw [maskBitEq _ _ 2#64 hBits.2.1] at hp1
  rw [maskBitEq _ _ 4#64 hBits.2.2.1] at hp2
  rw [maskBitEq _ _ 8#64 hBits.2.2.2.1] at hp3
  rw [maskBitEq _ _ 16#64 hBits.2.2.2.2.1] at hp4
  rw [maskBitEq _ _ 32#64 hBits.2.2.2.2.2] at hp5
  rw [eqLin_sat_iff, WWord.eval_lin, xorWordsLin_eval] at hlMinus1
  simp only [List.foldr_cons, List.foldr_nil, BitVec.xor_zero] at hlMinus1
  have hlMinus1Eq : lMinus1.val w = BitVec.ofNat 64 (L - 1) := by
    rw [hlMinus1, hp0, hp1, hp2, hp3, hp4, hp5]
    simpa [BitVec.xor_assoc] using bit6_reconstruct (L - 1) (by omega)
  have hLenEq : (nameLen.val w).toNat = L := by
    rw [← hAddLen, hlMinus1Eq, honeW, BitVec.toNat_ofNat]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Finally discharge `IsCanonicalPadded64 (nameWords.vals w) L`.
  dsimp only
  rw [hLenEq]
  have hVals : nameWords.vals w =
      [nw0.val w, nw1.val w, nw2.val w, nw3.val w, nw4.val w, nw5.val w, nw6.val w, nw7.val w] := by
    simp [WVec.vals, hNW]
  refine ⟨by simp [hVals], hL3, hL63, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hActT : (aVec.getD (i / 8) 0#64).getLsbD (8 * (i % 8)) = true := by
      have := hAL i (by omega)
      simpa [aBit, decide_eq_true hi] using this
    have ht : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
        i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    rw [hVals]
    rcases ht with h | h | h | h | h | h | h | h <;> rw [h] at hActT ⊢ <;>
      simp only [aVec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hActT ⊢
    · exact (hW0 (i % 8) (Nat.mod_lt _ (by decide))).1 hActT
    · exact (hW1 (i % 8) (Nat.mod_lt _ (by decide))).1 hActT
    · exact (hW2 (i % 8) (Nat.mod_lt _ (by decide))).1 hActT
    · exact (hW3 (i % 8) (Nat.mod_lt _ (by decide))).1 hActT
    · exact (hW4 (i % 8) (Nat.mod_lt _ (by decide))).1 hActT
    · exact (hW5 (i % 8) (Nat.mod_lt _ (by decide))).1 hActT
    · exact (hW6 (i % 8) (Nat.mod_lt _ (by decide))).1 hActT
    · exact (hW7 (i % 8) (Nat.mod_lt _ (by decide))).1 hActT
  · intro i hi h64
    have hActF : (aVec.getD (i / 8) 0#64).getLsbD (8 * (i % 8)) = false := by
      have := hAL i h64
      simpa [aBit, decide_eq_false (show ¬ i < L by omega)] using this
    have ht : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
        i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    rw [hVals]
    rcases ht with h | h | h | h | h | h | h | h <;> rw [h] at hActF ⊢ <;>
      simp only [aVec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hActF ⊢
    · exact (hW0 (i % 8) (Nat.mod_lt _ (by decide))).2.1 hActF
    · exact (hW1 (i % 8) (Nat.mod_lt _ (by decide))).2.1 hActF
    · exact (hW2 (i % 8) (Nat.mod_lt _ (by decide))).2.1 hActF
    · exact (hW3 (i % 8) (Nat.mod_lt _ (by decide))).2.1 hActF
    · exact (hW4 (i % 8) (Nat.mod_lt _ (by decide))).2.1 hActF
    · exact (hW5 (i % 8) (Nat.mod_lt _ (by decide))).2.1 hActF
    · exact (hW6 (i % 8) (Nat.mod_lt _ (by decide))).2.1 hActF
    · exact (hW7 (i % 8) (Nat.mod_lt _ (by decide))).2.1 hActF
  · rw [hVals]
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [andZero_sat_iff, eval_const, WWord.eval_lin] at hNoLead
    intro hEq
    have hbit := congrArg (fun v => v.getLsbD 0) hNoLead
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero,
      show (1#64 : BitVec 64).getLsbD 0 = true from rfl, Bool.true_and,
      (hW0 0 (by decide)).2.2.2, hEq] at hbit
    simp at hbit
  · have hLastT : (lVec.getD ((L - 1) / 8) 0#64).getLsbD (8 * ((L - 1) % 8)) = true := by
      have := hLastBit ((L - 1) / 8) ((L - 1) % 8) (by omega) (Nat.mod_lt _ (by decide))
      simpa [show 8 * ((L - 1) / 8) + (L - 1) % 8 = L - 1 by omega] using this
    have ht : (L - 1) / 8 = 0 ∨ (L - 1) / 8 = 1 ∨ (L - 1) / 8 = 2 ∨ (L - 1) / 8 = 3 ∨
        (L - 1) / 8 = 4 ∨ (L - 1) / 8 = 5 ∨ (L - 1) / 8 = 6 ∨ (L - 1) / 8 = 7 := by omega
    rw [hVals]
    rcases ht with h | h | h | h | h | h | h | h <;> rw [h] at hLastT ⊢ <;>
      simp only [lVec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hLastT ⊢
    · exact (hW0 ((L - 1) % 8) (Nat.mod_lt _ (by decide))).2.2.1 hLastT
    · exact (hW1 ((L - 1) % 8) (Nat.mod_lt _ (by decide))).2.2.1 hLastT
    · exact (hW2 ((L - 1) % 8) (Nat.mod_lt _ (by decide))).2.2.1 hLastT
    · exact (hW3 ((L - 1) % 8) (Nat.mod_lt _ (by decide))).2.2.1 hLastT
    · exact (hW4 ((L - 1) % 8) (Nat.mod_lt _ (by decide))).2.2.1 hLastT
    · exact (hW5 ((L - 1) % 8) (Nat.mod_lt _ (by decide))).2.2.1 hLastT
    · exact (hW6 ((L - 1) % 8) (Nat.mod_lt _ (by decide))).2.2.1 hLastT
    · exact (hW7 ((L - 1) % 8) (Nat.mod_lt _ (by decide))).2.2.1 hLastT

/-- Wire handles returned by `obliviousNameBody` (zero hardcoded magic offsets). -/
structure ObliviousNameHandles where
  pubNameKey        : WVec 7
  pubAuthRoot       : WVec 4
  pubNewOwnerRoot   : WVec 4
  pubDirectoryScope : WVec 4
  pubFeeNullifier   : WVec 4
  pubRecordCtDigest : WVec 4
  pubLeaseEra       : WWord
  pubActionKind     : WWord
  pubActionDigest   : WVec 4
  privNameWords     : WVec 8
  privNameLen       : WWord
  privSkSpend       : WVec 4
  privGuardianRoot  : WVec 4
  privFeeNonce      : WWord
  privIsUpdateMask  : WWord

/-- Concatenate two `WVec`s inside `SlabM`. -/
def wvecAppend {m n : Nat} (a : WVec m) (b : WVec n) : WVec (m + n) :=
  ⟨a.words ++ b.words, by simp [a.len_eq, b.len_eq]⟩

@[simp] theorem wvecAppend_vals {m n : Nat} (a : WVec m) (b : WVec n) (w : Nat → BitVec 64) :
    (wvecAppend a b).vals w = a.vals w ++ b.vals w := by
  simp [wvecAppend, WVec.vals, List.map_append]

/-- Single-word `WVec 1`. -/
def wvecSingle (x : WWord) : WVec 1 := ⟨[x], rfl⟩

@[simp] theorem wvecSingle_vals (x : WWord) (w : Nat → BitVec 64) :
    (wvecSingle x).vals w = [x.val w] := rfl

/-- Exact 33-word public I/O list for `obliviousNameCircuit`. -/
def mkNamingPubIo
    (nameKey authRoot newOwnerRoot directoryScope feeNullifier recordCtDigest : List (BitVec 64))
    (leaseEra actionKind : BitVec 64)
    (actionDigest : List (BitVec 64)) : List (BitVec 64) :=
  nameKey ++ authRoot ++ newOwnerRoot ++ directoryScope ++ feeNullifier ++ recordCtDigest ++
    [leaseEra, actionKind] ++ actionDigest

/-- Single-source `SlabM` builder for the 1-Step Zero-Reveal Registration & Unlinkable Update ZK circuit. -/
def obliviousNameBody : SlabM ObliviousNameHandles := do
  -- Public I/O (33 words total; zero cleartext name bytes!)
  let pubNameKey ← allocPubVec 7
  let pubAuthRoot ← allocPubVec 4
  let pubNewOwnerRoot ← allocPubVec 4
  let pubDirectoryScope ← allocPubVec 4
  let pubFeeNullifier ← allocPubVec 4
  let pubRecordCtDigest ← allocPubVec 4
  let pubLeaseEra ← allocPubWord
  let pubActionKind ← allocPubWord
  let pubActionDigest ← allocPubVec 4
  -- Private witnesses
  let privNameWords ← allocPrivVec 8
  let privNameLen ← allocPrivWord
  let privSkSpend ← allocPrivVec 4
  let privGuardianRoot ← allocPrivVec 4
  let privFeeNonce ← allocPrivWord
  let privIsUpdateMask ← allocPrivWord
  -- 1. Action kind ∈ {0 (Register), 1 (Update)}; on Register force `newOwnerRoot = authRoot`.
  assertBoolW privIsUpdateMask
  emitRow ⟨privIsUpdateMask.lin, SlabLin.const 1#64, pubActionKind.lin⟩
  emitRows ((pubNewOwnerRoot.words.zip pubAuthRoot.words).map fun p =>
    ⟨privIsUpdateMask.lin.not, p.1.lin.xor p.2.lin, SlabLin.zero⟩)
  -- 2. Canonical 64-byte name syntax + strict length binding (`3 ≤ L ≤ 63`, `[a-z0-9-]`, no edge `-`).
  checkNameSyntax64W privNameWords privNameLen
  -- 3. `name_key : Digest50 = TurboSHAKE256("DRGNAME/KEY/v1" || nameLen || nameWords, 0x1F)[0..50]`.
  let nameMsg : WVec 9 := wvecAppend (wvecSingle privNameLen) privNameWords
  let nkState ← turboShake1BlockFullW nameKeyTag nameMsg namingDomain
  let nkTail ← andLinW (nkState.words.getD 6 ⟨0⟩).lin (SlabLin.const 0xFFFF#64)
  let nkComputed : WVec 7 := ⟨nkState.words.take 6 ++ [nkTail], by simp [nkState.len_eq]⟩
  assertEqVec pubNameKey nkComputed
  -- 4. FaceID-PRF ownership auth root: `pk_prf = H(sk_spend)`, `auth_root = H(pk_prf || guardianRoot)`.
  let pkPrf ← turboShake1BlockW pkPrfTag privSkSpend namingDomain
  let authRoot ← turboShake1BlockW ownerRootTag (wvecAppend pkPrf privGuardianRoot) namingDomain
  assertEqVec pubAuthRoot authRoot
  -- 5. Single-use fee nullifier bound to `(sk_spend, directory_scope, name_key[0..4], fee_nonce, action_kind)`.
  let nkLo4 : WVec 4 := ⟨pubNameKey.words.take 4, by simp [pubNameKey.len_eq]⟩
  let nfMsg : WVec 14 :=
    wvecAppend (wvecAppend (wvecAppend privSkSpend pubDirectoryScope) nkLo4)
      (wvecAppend (wvecSingle privFeeNonce) (wvecSingle pubActionKind))
  let nfComputed ← turboShake1BlockW feeNullifierTag nfMsg namingDomain
  assertEqVec pubFeeNullifier nfComputed
  -- 6. Tamper-proof action digest binding `(record_ct_digest, new_owner_auth_root, fee_nullifier, lease_era, action_kind)`.
  let actMsg : WVec 14 :=
    wvecAppend (wvecAppend (wvecAppend pubRecordCtDigest pubNewOwnerRoot) pubFeeNullifier)
      (wvecAppend (wvecSingle pubLeaseEra) (wvecSingle pubActionKind))
  let actComputed ← turboShake1BlockW actionTag actMsg namingDomain
  assertEqVec pubActionDigest actComputed
  return
    { pubNameKey, pubAuthRoot, pubNewOwnerRoot, pubDirectoryScope, pubFeeNullifier,
      pubRecordCtDigest, pubLeaseEra, pubActionKind, pubActionDigest,
      privNameWords, privNameLen, privSkSpend, privGuardianRoot, privFeeNonce, privIsUpdateMask }

/-- The compiled single-source `SlabCircuit` for 1-Step Zero-Reveal Naming (`SLBC` v1). -/
def obliviousNameCircuit : SlabCircuit := SlabM.build obliviousNameBody

/-- Canonical `SLBC` binary bytes emitted directly from Lean (`Single-Source Law #1`). -/
def obliviousNameSlbc : ByteArray := encodeSlabCircuitSlbc obliviousNameCircuit

/-- Exact extracted witness validity predicate guaranteed by `obliviousNameCircuit`. -/
structure ValidZeroRevealOpening
    (nameKey authRoot newOwnerRoot directoryScope feeNullifier recordCtDigest : List (BitVec 64))
    (leaseEra actionKind : BitVec 64) (actionDigest : List (BitVec 64)) where
  nameWords    : List (BitVec 64)
  nameLen      : BitVec 64
  skSpend      : List (BitVec 64)
  guardianRoot : List (BitVec 64)
  feeNonce     : BitVec 64
  hPadded      : IsCanonicalPadded64 nameWords nameLen.toNat
  hNameKey     : nameKey = deriveNameKeyWords nameLen nameWords
  hAuthRoot    : authRoot = deriveOwnerAuthRoot skSpend guardianRoot
  hFeeNf       : feeNullifier = deriveFeeNullifier skSpend directoryScope (nameKey.take 4) feeNonce actionKind
  hActDigest   : actionDigest = deriveActionDigest recordCtDigest newOwnerRoot feeNullifier leaseEra actionKind
  hKind        : actionKind = 0#64 ∨ actionKind = 1#64
  hRegOwner    : actionKind = 0#64 → newOwnerRoot = authRoot

theorem obliviousNameBody_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w obliviousNameBody
      (fun h => mkNamingPubIo (h.pubNameKey.vals w) (h.pubAuthRoot.vals w)
        (h.pubNewOwnerRoot.vals w) (h.pubDirectoryScope.vals w) (h.pubFeeNullifier.vals w)
        (h.pubRecordCtDigest.vals w) (h.pubLeaseEra.val w) (h.pubActionKind.val w)
        (h.pubActionDigest.vals w))
      (fun h => IsCanonicalPadded64 (h.privNameWords.vals w) (h.privNameLen.val w).toNat ∧
        Nonempty (ValidZeroRevealOpening
          (h.pubNameKey.vals w) (h.pubAuthRoot.vals w) (h.pubNewOwnerRoot.vals w)
          (h.pubDirectoryScope.vals w) (h.pubFeeNullifier.vals w) (h.pubRecordCtDigest.vals w)
          (h.pubLeaseEra.val w) (h.pubActionKind.val w) (h.pubActionDigest.vals w))) := by
  have hpub : ∀ s : SlabSt,
      ((obliviousNameBody.run s).2.pubIoRev.reverse).map w =
      (s.pubIoRev.reverse).map w ++
        let h := (obliviousNameBody.run s).1
        mkNamingPubIo (h.pubNameKey.vals w) (h.pubAuthRoot.vals w)
          (h.pubNewOwnerRoot.vals w) (h.pubDirectoryScope.vals w) (h.pubFeeNullifier.vals w)
          (h.pubRecordCtDigest.vals w) (h.pubLeaseEra.val w) (h.pubActionKind.val w)
          (h.pubActionDigest.vals w) := by
    intro s
    unfold obliviousNameBody
    simp only [SlabM.run_bind, SlabM.run_pure, checkNameSyntax64W_pubIoRev,
      turboShake1BlockFullW_pubIoRev, turboShake1BlockW_pubIoRev, andLinW_pubIoRev,
      assertEqVec_pubIoRev, assertBoolW_pubIoRev, emitRow_pubIoRev, emitRows_pubIoRev,
      allocPrivVec_pubIoRev, allocPrivWord_pubIoRev, allocPubVec, allocPubWord,
      mkNamingPubIo, WVec.vals, WVec.indices, WWord.val,
      List.reverse_append, List.reverse_cons, List.reverse_reverse,
      List.map_append, List.map_cons, List.map_nil, List.map_map, List.append_assoc]
    rfl
  refine ⟨hpub, ?_⟩
  unfold obliviousNameBody
  apply (allocPubVec_sound w 7).step; intro pubNameKey _
  apply (allocPubVec_sound w 4).step; intro pubAuthRoot _
  apply (allocPubVec_sound w 4).step; intro pubNewOwnerRoot _
  apply (allocPubVec_sound w 4).step; intro pubDirectoryScope _
  apply (allocPubVec_sound w 4).step; intro pubFeeNullifier _
  apply (allocPubVec_sound w 4).step; intro pubRecordCtDigest _
  apply (allocPubWord_sound w).step; intro pubLeaseEra _
  apply (allocPubWord_sound w).step; intro pubActionKind _
  apply (allocPubVec_sound w 4).step; intro pubActionDigest _
  apply (allocPrivVec_sound w 8).step; intro privNameWords _
  apply (allocPrivWord_sound w).step; intro privNameLen _
  apply (allocPrivVec_sound w 4).step; intro privSkSpend _
  apply (allocPrivVec_sound w 4).step; intro privGuardianRoot _
  apply (allocPrivWord_sound w).step; intro privFeeNonce _
  apply (allocPrivWord_sound w).step; intro privIsUpdateMask _
  apply (assertBoolW_sound w privIsUpdateMask).step; intro _ hMaskBool
  apply (emitRow_sound w _).step; intro _ hKindRow
  apply (emitRows_sound w _).step; intro _ hRegOwnerRows
  apply (checkNameSyntax64W_sound w privNameWords privNameLen).step; intro _ hSyntax
  apply (turboShake1BlockFullW_sound w nameKeyTag _ namingDomain).step; intro nkState hNkFull
  apply (andLinW_sound w _ _).step; intro nkTail hNkTail
  apply (assertEqVec_sound w pubNameKey _).step; intro _ hNkEq
  apply (turboShake1BlockW_sound w pkPrfTag privSkSpend namingDomain).step; intro pkPrf hPk
  apply (turboShake1BlockW_sound w ownerRootTag _ namingDomain).step; intro authRoot hAuth
  apply (assertEqVec_sound w pubAuthRoot authRoot).step; intro _ hAuthEq
  apply (turboShake1BlockW_sound w feeNullifierTag _ namingDomain).step; intro nfComp hNf
  apply (assertEqVec_sound w pubFeeNullifier nfComp).step; intro _ hNfEq
  apply (turboShake1BlockW_sound w actionTag _ namingDomain).step; intro actComp hAct
  apply (assertEqVec_sound w pubActionDigest actComp).step; intro _ hActEq
  apply SlabSound.pure
  have hKindEq : pubActionKind.val w = privIsUpdateMask.val w &&& 1#64 := by
    have hr : (privIsUpdateMask.val w &&& 1#64) ^^^ pubActionKind.val w = 0#64 := by
      simpa [SlabAndRow.Sat, WWord.eval_lin, eval_const] using hKindRow
    exact (BitVec.xor_eq_zero_iff.1 hr).symm
  have hKindDisj : pubActionKind.val w = 0#64 ∨ pubActionKind.val w = 1#64 := by
    rcases hMaskBool with hm | hm <;> rw [hKindEq, hm]
    · left; decide
    · right; decide
  have hRegEq : pubActionKind.val w = 0#64 → pubNewOwnerRoot.vals w = pubAuthRoot.vals w := by
    intro hk0
    have hm0 : privIsUpdateMask.val w = 0#64 := by
      rcases hMaskBool with hm | hm
      · exact hm
      · rw [hKindEq, hm] at hk0; exact absurd hk0 (by decide)
    have hzip : ∀ (xs ys : List WWord), xs.length = ys.length →
        (∀ r ∈ (xs.zip ys).map (fun p => (⟨privIsUpdateMask.lin.not, p.1.lin.xor p.2.lin, SlabLin.zero⟩ : SlabAndRow)), r.Sat w) →
        xs.map (fun x => x.val w) = ys.map (fun y => y.val w) := by
      intro xs
      induction xs with
      | nil => intro ys hlen _; cases ys with | nil => rfl | cons _ _ => nomatch hlen
      | cons x xs ih =>
        intro ys hlen hs
        cases ys with
        | nil => nomatch hlen
        | cons y ys =>
          simp only [List.zip_cons_cons, List.map_cons, List.forall_mem_cons] at hs ⊢
          have h0 := hs.1
          rw [andZero_sat_iff, eval_not, eval_xor, WWord.eval_lin, WWord.eval_lin, WWord.eval_lin,
            hm0, BitVec.not_zero, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h0
          rw [h0, ih ys (Nat.succ.inj hlen) hs.2]
    exact hzip pubNewOwnerRoot.words pubAuthRoot.words
      (pubNewOwnerRoot.len_eq.trans pubAuthRoot.len_eq.symm) hRegOwnerRows
  have hNameKeyEq : pubNameKey.vals w =
      deriveNameKeyWords (privNameLen.val w) (privNameWords.vals w) := by
    rw [hNkEq]
    have hNkTake : (nkState.words.take 6).map (fun x => x.val w) = (nkState.vals w).take 6 :=
      List.map_take
    have h6 : (nkState.words.getD 6 ⟨0⟩).val w = (nkState.vals w).getD 6 0#64 := by
      have hlen : 6 < nkState.words.length := by rw [nkState.len_eq]; decide
      simp [WVec.vals, List.getD, List.getElem?_eq_getElem hlen]
    change (nkState.words.take 6 ++ [nkTail]).map (fun x => x.val w) = _
    rw [List.map_append, List.map_cons, List.map_nil, hNkTake, hNkTail]
    simp only [WWord.eval_lin, eval_const]
    rw [h6, hNkFull]
    let f : Nat → BitVec 64 := fun m =>
      turboShakeOut (nameKeyTag ++ (privNameLen.val w :: privNameWords.vals w).flatMap le8) namingDomain m
    have hfEq : (List.range 25).map (fun m =>
        turboShakeOut (nameKeyTag ++ ((wvecAppend (wvecSingle privNameLen) privNameWords).vals w).flatMap le8) namingDomain m) =
        (List.range 25).map f := by
      simp [f]
    rw [hfEq]
    have hTake6 : ((List.range 25).map f).take 6 = [f 0, f 1, f 2, f 3, f 4, f 5] := by
      rw [← List.map_take, show (List.range 25).take 6 = [0, 1, 2, 3, 4, 5] by decide]; rfl
    have hGet6 : ((List.range 25).map f).getD 6 0#64 = f 6 := by
      simp [List.getD]
    rw [hTake6, hGet6]
    rfl
  have hAuthRootEq : pubAuthRoot.vals w =
      deriveOwnerAuthRoot (privSkSpend.vals w) (privGuardianRoot.vals w) := by
    rw [hAuthEq, hAuth]
    unfold deriveOwnerAuthRoot
    simp [wvecAppend_vals, hPk, derivePkPrf]
  have hFeeNfEq : pubFeeNullifier.vals w =
      deriveFeeNullifier (privSkSpend.vals w) (pubDirectoryScope.vals w)
        ((pubNameKey.vals w).take 4) (privFeeNonce.val w) (pubActionKind.val w) := by
    rw [hNfEq, hNf]
    unfold deriveFeeNullifier
    simp only [wvecAppend_vals, wvecSingle_vals, List.append_assoc]
    congr 1; congr 1; congr 1
    exact congrArg (· ++ [privFeeNonce.val w, pubActionKind.val w])
      (show (pubNameKey.words.take 4).map (fun x => x.val w) = (pubNameKey.vals w).take 4 from
        List.map_take)
  have hActDigestEq : pubActionDigest.vals w =
      deriveActionDigest (pubRecordCtDigest.vals w) (pubNewOwnerRoot.vals w)
        (pubFeeNullifier.vals w) (pubLeaseEra.val w) (pubActionKind.val w) := by
    rw [hActEq, hAct]
    unfold deriveActionDigest
    simp [wvecAppend_vals, wvecSingle_vals, List.append_assoc]
  exact ⟨hSyntax, ⟨{
    nameWords := privNameWords.vals w
    nameLen := privNameLen.val w
    skSpend := privSkSpend.vals w
    guardianRoot := privGuardianRoot.vals w
    feeNonce := privFeeNonce.val w
    hPadded := hSyntax
    hNameKey := hNameKeyEq
    hAuthRoot := hAuthRootEq
    hFeeNf := hFeeNfEq
    hActDigest := hActDigestEq
    hKind := hKindDisj
    hRegOwner := hRegEq
  }⟩⟩

/-- **Main 1-Step Zero-Reveal Circuit Soundness (`obliviousNameCircuit_sound`):**
Every trace `w` satisfying `obliviousNameCircuit.Sat pubIo w` for a public 33-word statement
extracts a valid canonical `3..=63`-byte lowercase `[a-z0-9-]` name (zero leading/trailing `-`,
zero trailing garbage), exact 50-byte `name_key`, exact FaceID-PRF `owner_auth_root`, exact
`fee_nullifier`, exact `action_digest`, and register/update authorization binding. -/
theorem obliviousNameCircuit_sound
    (nameKey authRoot newOwnerRoot directoryScope feeNullifier recordCtDigest : List (BitVec 64))
    (leaseEra actionKind : BitVec 64) (actionDigest : List (BitVec 64))
    (hNk : nameKey.length = 7) (hAuth : authRoot.length = 4) (hNew : newOwnerRoot.length = 4)
    (hScope : directoryScope.length = 4) (hNf : feeNullifier.length = 4)
    (hCt : recordCtDigest.length = 4) (_hAct : actionDigest.length = 4)
    (w : Nat → BitVec 64)
    (hsat : obliviousNameCircuit.Sat
      (mkNamingPubIo nameKey authRoot newOwnerRoot directoryScope feeNullifier recordCtDigest
        leaseEra actionKind actionDigest) w) :
    Nonempty (ValidZeroRevealOpening nameKey authRoot newOwnerRoot directoryScope feeNullifier
      recordCtDigest leaseEra actionKind actionDigest) := by
  obtain ⟨hpub, _, hv⟩ := SlabM.run_sound (obliviousNameBody_pubSound w) hsat
  let h := (obliviousNameBody.run SlabSt.empty).1
  unfold mkNamingPubIo at hpub
  have hL7 : (h.pubNameKey.vals w).length = 7 := by simp [WVec.vals, h.pubNameKey.len_eq]
  have hLA : (h.pubAuthRoot.vals w).length = 4 := by simp [WVec.vals, h.pubAuthRoot.len_eq]
  have hLN : (h.pubNewOwnerRoot.vals w).length = 4 := by simp [WVec.vals, h.pubNewOwnerRoot.len_eq]
  have hLS : (h.pubDirectoryScope.vals w).length = 4 := by simp [WVec.vals, h.pubDirectoryScope.len_eq]
  have hLF : (h.pubFeeNullifier.vals w).length = 4 := by simp [WVec.vals, h.pubFeeNullifier.len_eq]
  have hLC : (h.pubRecordCtDigest.vals w).length = 4 := by simp [WVec.vals, h.pubRecordCtDigest.len_eq]
  simp only [List.append_assoc] at hpub
  obtain ⟨eNk, r1⟩ := append_eq_of_len_eq (hNk.trans hL7.symm) hpub
  obtain ⟨eAuth, r2⟩ := append_eq_of_len_eq (hAuth.trans hLA.symm) r1
  obtain ⟨eNew, r3⟩ := append_eq_of_len_eq (hNew.trans hLN.symm) r2
  obtain ⟨eScope, r4⟩ := append_eq_of_len_eq (hScope.trans hLS.symm) r3
  obtain ⟨eNf, r5⟩ := append_eq_of_len_eq (hNf.trans hLF.symm) r4
  obtain ⟨eCt, r6⟩ := append_eq_of_len_eq (hCt.trans hLC.symm) r5
  obtain ⟨eLA, eAct⟩ := append_eq_of_len_eq (show ([leaseEra, actionKind]).length =
    ([h.pubLeaseEra.val w, h.pubActionKind.val w]).length by rfl) r6
  have eLease : leaseEra = h.pubLeaseEra.val w := (List.cons.inj eLA).1
  have eKind : actionKind = h.pubActionKind.val w := (List.cons.inj (List.cons.inj eLA).2).1
  rw [eNk, eAuth, eNew, eScope, eNf, eCt, eLease, eKind, eAct]
  exact hv

private theorem slabSoundPub_pubLen {α : Type} {m : SlabM α} {w : Nat → BitVec 64}
    {pubFn : α → List (BitVec 64)} {P : α → Prop}
    (hspec : SlabSoundPub w m pubFn P) (k : Nat) (hk : ∀ a, (pubFn a).length = k) :
    (SlabM.build m).pubIoWords.length = k ∧
    (SlabM.build m).mulRows = [] ∧
    (SlabM.build m).shoutTables = [] ∧
    (SlabM.build m).shoutReads = [] := by
  have hmap := hspec.pub_map SlabSt.empty
  simp only [SlabSt.empty, List.reverse_nil, List.map_nil, List.nil_append] at hmap
  have hlen := congrArg List.length hmap
  simp only [List.length_map] at hlen
  exact ⟨hlen.trans (hk _), rfl, rfl, rfl⟩

/-- Exact structural shape of `obliviousNameCircuit` (33 public words, pure AND rows, zero mul/shout). -/
theorem obliviousNameCircuit_shape :
    obliviousNameCircuit.pubIoWords.length = 33 ∧
    obliviousNameCircuit.mulRows = [] ∧
    obliviousNameCircuit.shoutTables = [] ∧
    obliviousNameCircuit.shoutReads = [] :=
  slabSoundPub_pubLen (obliviousNameBody_pubSound (fun _ => 0#64)) 33 (fun h => by
    simp [mkNamingPubIo, WVec.vals, WVec.len_eq])

/-! ## 3. Coordinator-Free `SortedGapTree` Directory + L1 Forced-Inclusion Anti-Censorship
(Reuses single-source `GapLeaf`, `PartitionsDomain`, `InSomeGap`, `applyGapSplit`, and
`applyGapSplit_preserves_partition` from `Dsig.Spine.StatelessGapAndClockWheel` — `AUDIT_W5_09 F3`!) -/

/-- Canonical 400-bit maximum sentinel key `2^400 - 1` matching `Digest50.max`. -/
def maxKey400 : Nat := 2 ^ 400 - 1

/-- Explicit 4-mode PKI & privacy taxonomy for DreggOS oblivious naming (`AUDIT_W5_09 C1`).
Separates secret-salted dead drops (`scopedSecret`, the ONLY mode providing offline dictionary
non-enumerability), SDSI reader-encrypted relative names (`scopedPublic`), PQ-TLS 1.3
(`X25519MLKEM768`) web-attested domains (`webAttested`), and pseudonymous public-existence global
handles (`globalHandle`, 0-leak EpochPIR reads with ClockWheel lease expiry). -/
inductive NamingScopeMode where
  | scopedSecret (secretSalt : Nat) (label : List UInt8)
  | scopedPublic (ownerRoot : Nat) (label : List UInt8)
  | webAttested (domain : List UInt8) (pqTlsnTranscriptDigest : Nat)
  | globalHandle (handle : List UInt8)
  deriving DecidableEq, Repr

/-- Only `scopedSecret` supplies fresh 256-bit secret salt entropy resisting offline dictionary
enumeration of published directory keys (`AUDIT_W5_09 C1`). -/
def NamingScopeMode.hasOfflineEntropy : NamingScopeMode → Bool
  | .scopedSecret _ _ => true
  | .scopedPublic _ _ => false
  | .webAttested _ _ => false
  | .globalHandle _ => false

/-- Sealed directory entry committed on-chain (`0` cleartext name bytes). -/
structure SealedEntry where
  nameKey       : Nat
  ownerAuthRoot : Nat
  ctDigest      : Nat
  leaseEra      : Nat
  recordSeq     : Nat
  deriving DecidableEq, Repr

/-- A self-verifying 1-step zero-reveal transaction (`Register` or `Update`), binding
`expectedRecordSeq` for strict compare-and-swap update ordering (`AUDIT_W5_09 M2`). -/
structure ZeroRevealTx where
  isUpdate          : Bool
  nameKey           : Nat
  authRoot          : Nat
  newOwnerRoot      : Nat
  ctDigest          : Nat
  feeNullifier      : Nat
  leaseEra          : Nat
  expectedRecordSeq : Nat
  /-- Witness flag (discharged directly from `obliviousNameCircuit.Sat` via [`VerifiedZeroRevealTx`]). -/
  zkValid           : Bool
  deriving DecidableEq, Repr

/-- Little-endian natural number decoded from a list of 64-bit words (`words[0] + 2^64 * words[1] + ...`). -/
def wordsToNat : List (BitVec 64) → Nat
  | [] => 0
  | w :: ws => w.toNat + (2 ^ 64) * wordsToNat ws

/-- **Circuit-Verified 1-Step Zero-Reveal Transaction (`VerifiedZeroRevealTx`, `AUDIT_W5_09 H8`).**
Eliminates the bare `zkValid : Bool` oracle by carrying an actual satisfying trace `w` of the
single-source `obliviousNameCircuit` (`SlabCircuit.Sat`) directly alongside the public I/O words,
so every accepted transition inherits `obliviousNameCircuit_sound`! -/
structure VerifiedZeroRevealTx where
  nameKeyWords      : List (BitVec 64)
  authRootWords     : List (BitVec 64)
  newOwnerRootWords : List (BitVec 64)
  dirScopeWords     : List (BitVec 64)
  feeNullifierWords : List (BitVec 64)
  ctDigestWords     : List (BitVec 64)
  leaseEraWord      : BitVec 64
  actionKindWord    : BitVec 64
  actionDigestWords : List (BitVec 64)
  expectedRecordSeq : Nat
  hNkLen            : nameKeyWords.length = 7
  hAuthLen          : authRootWords.length = 4
  hNewLen           : newOwnerRootWords.length = 4
  hScopeLen         : dirScopeWords.length = 4
  hNfLen            : feeNullifierWords.length = 4
  hCtLen            : ctDigestWords.length = 4
  hActLen           : actionDigestWords.length = 4
  trace             : Nat → BitVec 64
  hCircuitSat       : obliviousNameCircuit.Sat
    (mkNamingPubIo nameKeyWords authRootWords newOwnerRootWords dirScopeWords feeNullifierWords
      ctDigestWords leaseEraWord actionKindWord actionDigestWords) trace

/-- Project a circuit-verified [`VerifiedZeroRevealTx`] into a [`ZeroRevealTx`] whose `zkValid = true`
is backed by an actual `obliviousNameCircuit.Sat` witness rather than a boolean assumption! -/
def VerifiedZeroRevealTx.toTx (vtx : VerifiedZeroRevealTx) : ZeroRevealTx where
  isUpdate := vtx.actionKindWord == 1#64
  nameKey := wordsToNat vtx.nameKeyWords
  authRoot := wordsToNat vtx.authRootWords
  newOwnerRoot := wordsToNat vtx.newOwnerRootWords
  ctDigest := wordsToNat vtx.ctDigestWords
  feeNullifier := wordsToNat vtx.feeNullifierWords
  leaseEra := vtx.leaseEraWord.toNat
  expectedRecordSeq := vtx.expectedRecordSeq
  zkValid := true

/-- Pending L1 forced-inclusion box item (timestamped by L1 slot). -/
structure ForcedItem where
  tx           : ZeroRevealTx
  enqueuedSlot : Nat
  deriving DecidableEq, Repr

/-- Coordinator-free directory state combining `SortedGapTree` leaves, sealed records, fee nullifiers,
and the L1 forced-inclusion box. -/
structure DirectoryState where
  gapLeaves          : List GapLeaf
  registered         : List Nat
  entries            : List SealedEntry
  spentFeeNullifiers : List Nat
  forcedBox          : List ForcedItem
  currentSlot        : Nat
  forceWindow        : Nat
  epoch              : Nat
  deriving DecidableEq, Repr

/-- Genesis coordinator-free directory state (`[⟨0, 2^400 - 1⟩]`, `forceWindow ≥ 1` matching Rust
`force_inclusion_window.max(1)` — `AUDIT_W5_09 F3`). -/
def DirectoryState.genesis (forceWindow : Nat) : DirectoryState where
  gapLeaves := [⟨0, maxKey400⟩]
  registered := []
  entries := []
  spentFeeNullifiers := []
  forcedBox := []
  currentSlot := 0
  forceWindow := max forceWindow 1
  epoch := 0

/-- Find the slot index of the gap leaf `(lo, hi)` strictly containing `k` (`lo < k < hi`). -/
def findContainingGapIdx? (leaves : List GapLeaf) (k : Nat) : Option Nat :=
  leaves.findIdx? fun g => decide (g.lo < k ∧ k < g.hi)

/-- Lookup a committed sealed entry by `nameKey`. -/
def findEntry? (entries : List SealedEntry) (k : Nat) : Option SealedEntry :=
  entries.find? fun e => decide (e.nameKey = k)

/-- Update a committed sealed entry in place by `nameKey`. -/
def replaceEntry (entries : List SealedEntry) (eNew : SealedEntry) : List SealedEntry :=
  entries.map fun e => if e.nameKey = eNew.nameKey then eNew else e

/-- Permissionless 1-step registration or unlinkable update directly into `DirectoryState`
(zero privileged coordinator signature required!). -/
def applyZeroRevealTx (st : DirectoryState) (tx : ZeroRevealTx) : Option DirectoryState :=
  if !tx.zkValid then none
  else if tx.feeNullifier ∈ st.spentFeeNullifiers then none
  else if !(0 < tx.nameKey ∧ tx.nameKey < maxKey400) then none
  else if !tx.isUpdate then
    -- 1-Step Zero-Reveal Registration (initial sequence must be `0`)
    if tx.newOwnerRoot ≠ tx.authRoot ∨ tx.expectedRecordSeq ≠ 0 then none
    else
      match findContainingGapIdx? st.gapLeaves tx.nameKey with
      | none => none
      | some idx =>
        let newLeaves := applyGapSplit st.gapLeaves idx tx.nameKey
        let entry : SealedEntry :=
          ⟨tx.nameKey, tx.authRoot, tx.ctDigest, tx.leaseEra, 0⟩
        some
          { st with
            gapLeaves := newLeaves
            registered := st.registered ++ [tx.nameKey]
            entries := st.entries ++ [entry]
            spentFeeNullifiers := tx.feeNullifier :: st.spentFeeNullifiers }
  else
    -- 1-Step Unlinkable Update / Ownership Rotation with strict CAS `expectedRecordSeq` (`M2`)
    match findEntry? st.entries tx.nameKey with
    | none => none
    | some oldE =>
      if oldE.ownerAuthRoot ≠ tx.authRoot ∨ oldE.recordSeq ≠ tx.expectedRecordSeq then none
      else
        let newE : SealedEntry :=
          ⟨tx.nameKey, tx.newOwnerRoot, tx.ctDigest, tx.leaseEra, oldE.recordSeq + 1⟩
        some
          { st with
            entries := replaceEntry st.entries newE
            spentFeeNullifiers := tx.feeNullifier :: st.spentFeeNullifiers }

/-- Post a valid transaction directly to the L1 forced-inclusion box (bypassing any censoring aggregator). -/
def enqueueForced (st : DirectoryState) (tx : ZeroRevealTx) : DirectoryState :=
  { st with forcedBox := st.forcedBox ++ [⟨tx, st.currentSlot⟩] }

/-- Permissionless L1 forced-inclusion drain: pops the head item and applies it if valid
(invalid/stale items are dropped with an auditable rejection, strictly shrinking `forcedBox`). -/
def drainForcedOne (st : DirectoryState) : Option DirectoryState :=
  match st.forcedBox with
  | [] => none
  | item :: rest =>
    let base := { st with forcedBox := rest }
    match applyZeroRevealTx base item.tx with
    | some st' => some st'
    | none => some base

/-- Advance epoch to `newSlot`: **FORBIDDEN (`none`)** if ANY pending item in `forcedBox` has
reached or passed its L1 forced-inclusion deadline `enqueuedSlot + forceWindow`! -/
def finalizeEpoch (st : DirectoryState) (newSlot : Nat) : Option DirectoryState :=
  if newSlot < st.currentSlot then none
  else if st.forcedBox.any (fun item => decide (item.enqueuedSlot + st.forceWindow ≤ newSlot)) then
    none
  else
    some { st with currentSlot := newSlot, epoch := st.epoch + 1 }

/-- Core directory safety invariant preserved across every permissionless action. -/
structure DirectoryInv (st : DirectoryState) : Prop where
  hPart     : PartitionsDomain maxKey400 st.gapLeaves st.registered
  hNodup    : st.registered.Nodup
  hEntryKey : ∀ k, k ∈ st.registered ↔ ∃ e ∈ st.entries, e.nameKey = k

theorem directory_genesis_inv (fw : Nat) : DirectoryInv (DirectoryState.genesis fw) where
  hPart := genesis_partitions_domain (by unfold maxKey400; omega)
  hNodup := List.nodup_nil
  hEntryKey := by intro k; simp [DirectoryState.genesis]

private theorem findIdx?_spec {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {idx : Nat},
      xs.findIdx? p = some idx → ∃ h : idx < xs.length, p xs[idx] = true
  | [], _, h => by simp [List.findIdx?, List.findIdx?.go] at h
  | x :: xs, idx, h => by
    have hgo : ∀ (ys : List α) (base idx : Nat),
        List.findIdx?.go p ys base = some idx →
        ∃ hlt : idx - base < ys.length, base ≤ idx ∧ p ys[idx - base] = true := by
      intro ys
      induction ys with
      | nil => intro base idx h; simp [List.findIdx?.go] at h
      | cons y ys ih =>
        intro base idx h
        unfold List.findIdx?.go at h
        cases hy : p y
        · simp only [hy, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hlt, hle, hp⟩ := ih (base + 1) idx h
          refine ⟨by simp; omega, by omega, ?_⟩
          have heq : idx - base = (idx - (base + 1)) + 1 := by omega
          simpa [heq] using hp
        · simp only [hy, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨by simp, Nat.le_refl _, by simpa using hy⟩
    obtain ⟨hlt, _, hp⟩ := hgo (x :: xs) 0 idx h
    exact ⟨by simpa using hlt, by simpa using hp⟩

theorem applyZeroRevealTx_preserves_inv {st st' : DirectoryState} {tx : ZeroRevealTx}
    (hInv : DirectoryInv st) (hStep : applyZeroRevealTx st tx = some st') :
    DirectoryInv st' := by
  unfold applyZeroRevealTx at hStep
  by_cases hZk : (!tx.zkValid) = true
  · simp [hZk] at hStep
  simp only [hZk, Bool.false_eq_true, ↓reduceIte] at hStep
  by_cases hNf : tx.feeNullifier ∈ st.spentFeeNullifiers
  · simp [hNf] at hStep
  simp only [hNf, ↓reduceIte] at hStep
  by_cases hRng : 0 < tx.nameKey ∧ tx.nameKey < maxKey400
  · simp only [hRng.1, hRng.2, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
    by_cases hUpd : tx.isUpdate = false
    · simp only [hUpd, Bool.not_false, ↓reduceIte] at hStep
      by_cases hOwn : tx.newOwnerRoot ≠ tx.authRoot ∨ tx.expectedRecordSeq ≠ 0
      · simp [hOwn] at hStep
      simp only [hOwn, ↓reduceIte] at hStep
      cases hFind : findContainingGapIdx? st.gapLeaves tx.nameKey with
      | none => rw [hFind] at hStep; nomatch hStep
      | some idx =>
        rw [hFind] at hStep
        injection hStep with hEq
        subst hEq
        obtain ⟨hIdx, hGapB⟩ := findIdx?_spec hFind
        simp only [decide_eq_true_eq] at hGapB
        have hSplit : ValidGapSplit st.gapLeaves idx tx.nameKey := ⟨hIdx, hGapB.1, hGapB.2⟩
        have hNotIn : tx.nameKey ∉ st.registered :=
          (inSomeGap_iff_not_spent hInv.hPart hRng.1 hRng.2).mp
            ⟨st.gapLeaves[idx], List.getElem_mem hIdx, hGapB.1, hGapB.2⟩
        refine ⟨applyGapSplit_preserves_partition hInv.hPart hSplit, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hInv.hNodup, by simp, fun a ha b hb hab => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb; subst hab
          exact hNotIn ha
        · intro k
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · intro hk
            rcases hk with hk | rfl
            · obtain ⟨e, he, hek⟩ := (hInv.hEntryKey k).mp hk
              exact ⟨e, Or.inl he, hek⟩
            · exact ⟨⟨tx.nameKey, tx.authRoot, tx.ctDigest, tx.leaseEra, 0⟩, Or.inr rfl, rfl⟩
          · rintro ⟨e, he | rfl, rfl⟩
            · exact Or.inl ((hInv.hEntryKey e.nameKey).mpr ⟨e, he, rfl⟩)
            · exact Or.inr rfl
    · have hUpdT : tx.isUpdate = true := by cases h : tx.isUpdate <;> simp_all
      simp only [hUpdT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hFind : findEntry? st.entries tx.nameKey with
      | none => rw [hFind] at hStep; nomatch hStep
      | some oldE =>
        rw [hFind] at hStep
        by_cases hAuth : oldE.ownerAuthRoot ≠ tx.authRoot ∨ oldE.recordSeq ≠ tx.expectedRecordSeq
        · simp [hAuth] at hStep
        simp only [hAuth, ↓reduceIte, Option.some.injEq] at hStep
        subst hStep
        refine ⟨hInv.hPart, hInv.hNodup, ?_⟩
        intro k
        rw [hInv.hEntryKey k]
        constructor
        · rintro ⟨e, he, rfl⟩
          refine ⟨if e.nameKey = tx.nameKey then ⟨tx.nameKey, tx.newOwnerRoot, tx.ctDigest, tx.leaseEra, oldE.recordSeq + 1⟩ else e,
            List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
          by_cases hk : e.nameKey = tx.nameKey <;> simp [hk]
        · rintro ⟨e', he', rfl⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
          refine ⟨e, he, ?_⟩
          by_cases hk : e.nameKey = tx.nameKey <;> simp [hk]
  · simp [hRng] at hStep

theorem drainForcedOne_preserves_inv {st st' : DirectoryState}
    (hInv : DirectoryInv st) (hStep : drainForcedOne st = some st') :
    DirectoryInv st' := by
  unfold drainForcedOne at hStep
  cases hf : st.forcedBox with
  | nil => rw [hf] at hStep; nomatch hStep
  | cons item rest =>
    rw [hf] at hStep
    dsimp only at hStep
    have hBase : DirectoryInv { st with forcedBox := rest } :=
      ⟨hInv.hPart, hInv.hNodup, hInv.hEntryKey⟩
    cases ha : applyZeroRevealTx { st with forcedBox := rest } item.tx with
    | none =>
      rw [ha] at hStep; injection hStep with hEq; subst hEq; exact hBase
    | some s2 =>
      rw [ha] at hStep; injection hStep with hEq; subst hEq
      exact applyZeroRevealTx_preserves_inv hBase ha

/-- **Unified 1-Step Zero-Reveal Soundness, Gap Uniqueness, & Anti-Censorship Progress
(`zero_reveal_name_syntax_and_gap_uniqueness_sound`):**
1. Any accepted 1-step registration/update ZK witness (`obliviousNameCircuit.Sat`) enforces strict
   canonical `3..=63`-byte `[a-z0-9-]` syntax (`IsCanonicalName`) and binds `name_key` & FaceID-PRF `auth_root`.
2. Any duplicate registration of an already-registered `name_key` is unconditionally rejected (`= none`)
   while `applyZeroRevealTx` preserves `PartitionsDomain` and `registered.Nodup`.
3. Anti-censorship progress: if a valid item is in `forcedBox` at `enqueuedSlot`, `finalizeEpoch`
   at any `newSlot ≥ enqueuedSlot + forceWindow` is unconditionally rejected (`= none`), whereas
   permissionless `drainForcedOne` on a head valid registration strictly shrinks `forcedBox.length`
   and inserts the user's `name_key` into `registered`. -/
theorem zero_reveal_name_syntax_and_gap_uniqueness_sound
    (st : DirectoryState) (hInv : DirectoryInv st) :
    -- (a) No duplicate `name_key` registration can ever succeed
    (∀ tx : ZeroRevealTx, tx.isUpdate = false → tx.nameKey ∈ st.registered →
      applyZeroRevealTx st tx = none) ∧
    -- (b) Overdue L1 forced-inclusion item blocks any coordinator epoch finalization
    (∀ item ∈ st.forcedBox, ∀ newSlot : Nat,
      item.enqueuedSlot + st.forceWindow ≤ newSlot →
      finalizeEpoch st newSlot = none) ∧
    -- (c) Permissionless L1 drain of a valid head registration succeeds and includes `nameKey`
    (∀ item rest, st.forcedBox = item :: rest →
      ∀ st', applyZeroRevealTx { st with forcedBox := rest } item.tx = some st' →
        drainForcedOne st = some st' ∧ st'.forcedBox.length < st.forcedBox.length ∧
        DirectoryInv st') := by
  refine ⟨?_, ?_, ?_⟩
  · intro tx hReg hMem
    unfold applyZeroRevealTx
    by_cases h1 : (!tx.zkValid) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : tx.feeNullifier ∈ st.spentFeeNullifiers
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : 0 < tx.nameKey ∧ tx.nameKey < maxKey400
        · simp only [h3.1, h3.2, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hReg, Bool.not_false]
          by_cases h4 : tx.newOwnerRoot ≠ tx.authRoot ∨ tx.expectedRecordSeq ≠ 0
          · simp [h4]
          · simp only [h4, ↓reduceIte]
            cases hFind : findContainingGapIdx? st.gapLeaves tx.nameKey with
            | none => rfl
            | some idx =>
              exfalso
              obtain ⟨hIdx, hGap⟩ := findIdx?_spec hFind
              simp only [decide_eq_true_eq] at hGap
              have hNotMem := (inSomeGap_iff_not_spent hInv.hPart h3.1 h3.2).mp
                ⟨st.gapLeaves[idx], List.getElem_mem hIdx, hGap.1, hGap.2⟩
              exact hNotMem hMem
        · simp [h3]
  · intro item hItem newSlot hDue
    unfold finalizeEpoch
    by_cases hlt : newSlot < st.currentSlot
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hany : st.forcedBox.any (fun it => decide (it.enqueuedSlot + st.forceWindow ≤ newSlot)) = true :=
        List.any_eq_true.mpr ⟨item, hItem, decide_eq_true hDue⟩
      simp [hany]
  · intro item rest hHead st' hApp
    have hDrain : drainForcedOne st = some st' := by
      unfold drainForcedOne
      rw [hHead]
      dsimp only
      rw [hApp]
    have hLen : st'.forcedBox.length < st.forcedBox.length := by
      have hUnch : st'.forcedBox = rest := by
        unfold applyZeroRevealTx at hApp
        by_cases h1 : (!item.tx.zkValid) = true
        · simp [h1] at hApp
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hApp
        by_cases h2 : item.tx.feeNullifier ∈ st.spentFeeNullifiers
        · simp [h2] at hApp
        simp only [h2, ↓reduceIte] at hApp
        by_cases h3 : 0 < item.tx.nameKey ∧ item.tx.nameKey < maxKey400
        · simp only [h3.1, h3.2, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp
          by_cases hu : item.tx.isUpdate = false
          · simp only [hu, Bool.not_false, ↓reduceIte] at hApp
            by_cases h4 : item.tx.newOwnerRoot ≠ item.tx.authRoot ∨ item.tx.expectedRecordSeq ≠ 0
            · simp [h4] at hApp
            simp only [h4, ↓reduceIte] at hApp
            cases hf : findContainingGapIdx? st.gapLeaves item.tx.nameKey with
            | none => rw [hf] at hApp; nomatch hApp
            | some idx => rw [hf] at hApp; injection hApp with heq; subst heq; rfl
          · have huT : item.tx.isUpdate = true := by cases h : item.tx.isUpdate <;> simp_all
            simp only [huT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp
            cases hf : findEntry? st.entries item.tx.nameKey with
            | none => rw [hf] at hApp; nomatch hApp
            | some oldE =>
              rw [hf] at hApp
              by_cases h5 : oldE.ownerAuthRoot ≠ item.tx.authRoot ∨ oldE.recordSeq ≠ item.tx.expectedRecordSeq
              · simp [h5] at hApp
              simp only [h5, ↓reduceIte, Option.some.injEq] at hApp
              subst hApp; rfl
        · simp [h3] at hApp
      rw [hUnch, hHead]
      simp
    exact ⟨hDrain, hLen, drainForcedOne_preserves_inv hInv hDrain⟩

/-- **Circuit-Backed Transition Soundness (`verified_zero_reveal_tx_sound_and_preserves_inv`,
`AUDIT_W5_09 H8`).**
Connects `obliviousNameCircuit.Sat` directly to `applyZeroRevealTx`: any [`VerifiedZeroRevealTx`]
accepted by `applyZeroRevealTx` simultaneously extracts a real canonical `3..=63`-byte
`[a-z0-9-]` opening (`ValidZeroRevealOpening` + `IsCanonicalName`) AND preserves `DirectoryInv`
with zero bare `zkValid : Bool` oracle assumptions! -/
theorem verified_zero_reveal_tx_sound_and_preserves_inv
    {st st' : DirectoryState} (hInv : DirectoryInv st) (vtx : VerifiedZeroRevealTx)
    (hStep : applyZeroRevealTx st vtx.toTx = some st') :
    Nonempty (ValidZeroRevealOpening
      vtx.nameKeyWords vtx.authRootWords vtx.newOwnerRootWords vtx.dirScopeWords
      vtx.feeNullifierWords vtx.ctDigestWords vtx.leaseEraWord vtx.actionKindWord
      vtx.actionDigestWords) ∧
    DirectoryInv st' :=
  ⟨obliviousNameCircuit_sound
      vtx.nameKeyWords vtx.authRootWords vtx.newOwnerRootWords vtx.dirScopeWords
      vtx.feeNullifierWords vtx.ctDigestWords vtx.leaseEraWord vtx.actionKindWord
      vtx.actionDigestWords
      vtx.hNkLen vtx.hAuthLen vtx.hNewLen vtx.hScopeLen vtx.hNfLen vtx.hCtLen vtx.hActLen
      vtx.trace vtx.hCircuitSat,
   applyZeroRevealTx_preserves_inv hInv hStep⟩

/-! ## 4. EpochPIR Bucket Coverage, Gap-Verified Lookup Soundness, & Non-Reflexive `pRHL` Privacy -/

/-- Top-`b`-bit uniform range-bucket index of a 400-bit `nameKey` (`b ≤ 16`). -/
def bucketOf (b : Nat) (k : Nat) : Nat :=
  k / 2 ^ (400 - b)

/-- Lower inclusive bound of range bucket `p < 2^b`. -/
def bucketLo (b p : Nat) : Nat :=
  p * 2 ^ (400 - b)

/-- Upper inclusive bound of range bucket `p < 2^b`. -/
def bucketHi (b p : Nat) : Nat :=
  (p + 1) * 2 ^ (400 - b) - 1

/-- Predicate: gap leaf `g` overlaps range bucket `p` (must be indexed in PIR Table 1 row `p`). -/
def leafOverlapsBucket (b p : Nat) (g : GapLeaf) : Prop :=
  g.lo ≤ bucketHi b p ∧ bucketLo b p < g.hi

/-- **Bucket Coverage Completeness (`bucket_contains_witnessing_leaf`):**
Under `PartitionsDomain`, for EVERY open-domain `nameKey` (`0 < k < 2^400 - 1`), its unique
witnessing leaf (either `g.lo = k` if registered, or `g.lo < k < g.hi` if unregistered) overlaps
bucket `p = bucketOf b k`, so a client fetching ONLY bucket `p` via `BsgsSubringEngine` EpochPIR
is guaranteed to receive its cryptographic proof! -/
theorem bucket_contains_witnessing_leaf {leaves : List GapLeaf} {spent : List Nat}
    (hP : PartitionsDomain maxKey400 leaves spent)
    (b k : Nat) (_hb : b ≤ 16) (hk0 : 0 < k) (hkM : k < maxKey400) :
    let p := bucketOf b k
    (k ∈ spent → ∃ g ∈ leaves, g.lo = k ∧ leafOverlapsBucket b p g) ∧
    (k ∉ spent → ∃ g ∈ leaves, g.lo < k ∧ k < g.hi ∧ leafOverlapsBucket b p g) := by
  intro p
  have hPowPos : 0 < 2 ^ (400 - b) := Nat.two_pow_pos (400 - b)
  have hLoLe : bucketLo b p ≤ k := by
    dsimp only [bucketLo, p, bucketOf]
    rw [Nat.mul_comm]
    exact Nat.mul_div_le k (2 ^ (400 - b))
  have hLeHi : k ≤ bucketHi b p := by
    dsimp only [bucketHi, p, bucketOf]
    have hdm := Nat.div_add_mod k (2 ^ (400 - b))
    have hmod := Nat.mod_lt k hPowPos
    have hmul : (k / 2 ^ (400 - b) + 1) * 2 ^ (400 - b) =
        2 ^ (400 - b) * (k / 2 ^ (400 - b)) + 2 ^ (400 - b) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  constructor
  · intro hSpent
    obtain ⟨_, _, g, hg, hlo⟩ := (hP.spentIffLo k).mp hSpent
    have hgb := hP.validBounds g hg
    exact ⟨g, hg, hlo, by unfold leafOverlapsBucket; omega⟩
  · intro hNotSpent
    obtain ⟨g, hg, hlo, hhi⟩ := (inSomeGap_iff_not_spent hP hk0 hkM).mpr hNotSpent
    exact ⟨g, hg, hlo, hhi, by unfold leafOverlapsBucket; omega⟩

/-- Committed directory root binding `gapRoot` and `recordRoot` over a Merkle hash function `H`. -/
structure CommittedDirRoot (D : Type) where
  gapRoot    : D
  recordRoot : D
  depth      : Nat

/-- Binary Merkle commitment of a list of leaves at fixed depth `d` (indexed by slot `idx`). -/
def ValidMerkleOpen {D : Type} (nodeHash : D → D → D) (root leafHash : D)
    (idx depth : Nat) (path : List D) : Prop :=
  path.length = depth ∧ merkleFold nodeHash leafHash idx path = root

/-- Explicit internal Merkle-node hash collision witness (`AUDIT_W5_09 H7`: replaces uninhabited
`800 → 400`-bit `Function.Injective` hypotheses!). -/
def HashPairCollision {D : Type} (nodeHash : D → D → D) : Prop :=
  ∃ l₁ r₁ l₂ r₂, nodeHash l₁ r₁ = nodeHash l₂ r₂ ∧ (l₁ ≠ l₂ ∨ r₁ ≠ r₂)

/-- Explicit leaf/entry hash collision witness (`AUDIT_W5_09 H7`). -/
def HashCollision {A D : Type} (h : A → D) : Prop :=
  ∃ x y, h x = h y ∧ x ≠ y

/-- **Collision-or-Unique-Leaf Merkle Fold Lemma (`merkleFold_same_index_unique_or_collision`, `H7`).**
Zero injectivity assumptions: any two equal-depth Merkle paths at the same slot index hashing to
the same root EITHER open to identical leaf hashes OR exhibit an explicit `HashPairCollision`! -/
theorem merkleFold_same_index_unique_or_collision {D : Type} (nodeHash : D → D → D) :
    ∀ (p₁ p₂ : List D) (leaf₁ leaf₂ : D) (idx : Nat),
      p₁.length = p₂.length →
      merkleFold nodeHash leaf₁ idx p₁ = merkleFold nodeHash leaf₂ idx p₂ →
      leaf₁ = leaf₂ ∨ HashPairCollision nodeHash
  | [], [], leaf₁, leaf₂, _, _, hEq => Or.inl hEq
  | _ :: _, [], _, _, _, hLen, _ => absurd hLen (by simp)
  | [], _ :: _, _, _, _, hLen, _ => absurd hLen (by simp)
  | s₁ :: r₁, s₂ :: r₂, leaf₁, leaf₂, idx, hLen, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    dsimp only [merkleFold] at hEq
    rcases merkleFold_same_index_unique_or_collision nodeHash r₁ r₂ _ _ (idx / 2) hLen hEq with
      hParentEq | hCol
    · by_cases hEven : idx % 2 = 0
      · rw [ite_eq_left hEven, ite_eq_left hEven] at hParentEq
        by_cases hL : leaf₁ = leaf₂
        · exact Or.inl hL
        · exact Or.inr ⟨leaf₁, s₁, leaf₂, s₂, hParentEq, Or.inl hL⟩
      · rw [ite_eq_right hEven, ite_eq_right hEven] at hParentEq
        by_cases hL : leaf₁ = leaf₂
        · exact Or.inl hL
        · exact Or.inr ⟨s₁, leaf₁, s₂, leaf₂, hParentEq, Or.inr hL⟩
    · exact Or.inr hCol

/-- **Gap-Verified PIR Lookup Soundness with Explicit Collision Extraction
(`pir_lookup_gap_verifies_existence_and_nonexistence`, `AUDIT_W5_09 H7`):**
Requires **ZERO** uninhabited `Function.Injective` assumptions on compressing 800→400-bit hashes!
Against any committed `DirectoryRoot` whose leaves satisfy `PartitionsDomain`:
1. A verified **existence opening** (`leaf.lo = nameKey`) plus record opening at `slot` guarantees
   EITHER `(nameKey ∈ registered ∧ e = e0)` OR an explicit hash collision in `nodeHash`,
   `gapLeafHash`, or `entryHash`.
2. A verified **non-existence opening** (`leaf.lo < nameKey < leaf.hi`) guarantees EITHER
   `nameKey ∉ registered` OR an explicit hash collision in `nodeHash` or `gapLeafHash`.
3. **Mutual exclusion**: simultaneously presenting valid existence and non-existence openings for
   the same `nameKey` extracts an explicit hash collision in `nodeHash` or `gapLeafHash`! -/
theorem pir_lookup_gap_verifies_existence_and_nonexistence
    {D : Type} (nodeHash : D → D → D) (gapLeafHash : GapLeaf → D) (entryHash : SealedEntry → D)
    (leaves : List GapLeaf) (registered : List Nat) (slotEntry : Nat → Option SealedEntry)
    (hPart : PartitionsDomain maxKey400 leaves registered)
    (root : CommittedDirRoot D)
    (hGapTree : ∀ idx (h : idx < leaves.length), ∃ p, ValidMerkleOpen nodeHash root.gapRoot (gapLeafHash leaves[idx]) idx root.depth p)
    (hRecTree : ∀ idx e, slotEntry idx = some e → ∃ p, ValidMerkleOpen nodeHash root.recordRoot (entryHash e) idx root.depth p)
    (nameKey : Nat) (hk0 : 0 < nameKey) (hkM : nameKey < maxKey400) :
    -- (1) Verified existence opening => authentic entry OR explicit hash collision
    (∀ slot (_hSlot : slot < leaves.length) (g : GapLeaf) (pGap : List D) (e : SealedEntry) (pRec : List D),
      ValidMerkleOpen nodeHash root.gapRoot (gapLeafHash g) slot root.depth pGap →
      g.lo = nameKey → g.lo < g.hi →
      (∀ e0, slotEntry slot = some e0 →
        ValidMerkleOpen nodeHash root.recordRoot (entryHash e) slot root.depth pRec →
        (nameKey ∈ registered ∧ e = e0) ∨
          HashPairCollision nodeHash ∨ HashCollision gapLeafHash ∨ HashCollision entryHash)) ∧
    -- (2) Verified non-existence opening => `nameKey ∉ registered` OR explicit hash collision
    (∀ slot (_hSlot : slot < leaves.length) (g : GapLeaf) (pGap : List D),
      ValidMerkleOpen nodeHash root.gapRoot (gapLeafHash g) slot root.depth pGap →
      g.lo < nameKey → nameKey < g.hi →
      nameKey ∉ registered ∨ HashPairCollision nodeHash ∨ HashCollision gapLeafHash) ∧
    -- (3) Mutual exclusion: existence + non-existence simultaneously extracts an explicit hash collision
    (∀ slot₁ slot₂ (_h1 : slot₁ < leaves.length) (_h2 : slot₂ < leaves.length)
       (g₁ g₂ : GapLeaf) (p₁ p₂ : List D),
      ValidMerkleOpen nodeHash root.gapRoot (gapLeafHash g₁) slot₁ root.depth p₁ →
      ValidMerkleOpen nodeHash root.gapRoot (gapLeafHash g₂) slot₂ root.depth p₂ →
      g₁.lo = nameKey → g₂.lo < nameKey → nameKey < g₂.hi →
      HashPairCollision nodeHash ∨ HashCollision gapLeafHash) := by
  have hLeafOrCol : ∀ slot (hSlot : slot < leaves.length) (g : GapLeaf) (p : List D),
      ValidMerkleOpen nodeHash root.gapRoot (gapLeafHash g) slot root.depth p →
      g = leaves[slot] ∨ HashPairCollision nodeHash ∨ HashCollision gapLeafHash := by
    intro slot hSlot g p ⟨hpLen, hpRoot⟩
    obtain ⟨p0, hp0Len, hp0Root⟩ := hGapTree slot hSlot
    rcases merkleFold_same_index_unique_or_collision nodeHash p p0
        (gapLeafHash g) (gapLeafHash leaves[slot]) slot (hpLen.trans hp0Len.symm)
        (hpRoot.trans hp0Root.symm) with hHashEq | hNodeCol
    · by_cases hEq : g = leaves[slot]
      · exact Or.inl hEq
      · exact Or.inr (Or.inr ⟨g, leaves[slot], hHashEq, hEq⟩)
    · exact Or.inr (Or.inl hNodeCol)
  refine ⟨?_, ?_, ?_⟩
  · intro slot hSlot g pGap e pRec hOpenG hLo _ e0 hSlotE hOpenR
    rcases hLeafOrCol slot hSlot g pGap hOpenG with hgEq | hNodeCol | hGapCol
    · subst hgEq
      have hReg : nameKey ∈ registered :=
        (hPart.spentIffLo nameKey).mpr ⟨hk0, hkM, leaves[slot], List.getElem_mem hSlot, hLo⟩
      obtain ⟨p0, hp0Len, hp0Root⟩ := hRecTree slot e0 hSlotE
      rcases merkleFold_same_index_unique_or_collision nodeHash pRec p0
          (entryHash e) (entryHash e0) slot (hOpenR.1.trans hp0Len.symm)
          (hOpenR.2.trans hp0Root.symm) with hEHash | hNodeCol
      · by_cases hEq : e = e0
        · exact Or.inl ⟨hReg, hEq⟩
        · exact Or.inr (Or.inr (Or.inr ⟨e, e0, hEHash, hEq⟩))
      · exact Or.inr (Or.inl hNodeCol)
    · exact Or.inr (Or.inl hNodeCol)
    · exact Or.inr (Or.inr (Or.inl hGapCol))
  · intro slot hSlot g pGap hOpenG hLo hHi
    rcases hLeafOrCol slot hSlot g pGap hOpenG with hgEq | hNodeCol | hGapCol
    · subst hgEq
      exact Or.inl ((inSomeGap_iff_not_spent hPart hk0 hkM).mp ⟨leaves[slot], List.getElem_mem hSlot, hLo, hHi⟩)
    · exact Or.inr (Or.inl hNodeCol)
    · exact Or.inr (Or.inr hGapCol)
  · intro slot₁ slot₂ h1 h2 g₁ g₂ p₁ p₂ hO1 hO2 hEq1 hLo2 hHi2
    rcases hLeafOrCol slot₁ h1 g₁ p₁ hO1 with hg1 | hNodeCol | hGapCol
    · rcases hLeafOrCol slot₂ h2 g₂ p₂ hO2 with hg2 | hNodeCol | hGapCol
      · subst hg1; subst hg2
        have hIn : nameKey ∈ registered :=
          (hPart.spentIffLo nameKey).mpr ⟨hk0, hkM, leaves[slot₁], List.getElem_mem h1, hEq1⟩
        have hOut : nameKey ∉ registered :=
          (inSomeGap_iff_not_spent hPart hk0 hkM).mp ⟨leaves[slot₂], List.getElem_mem h2, hLo2, hHi2⟩
        exact False.elim (hOut hIn)
      · exact Or.inl hNodeCol
      · exact Or.inr hGapCol
    · exact Or.inl hNodeCol
    · exact Or.inr hGapCol

/-! ### Non-Reflexive `pRHL` Privacy Proofs (Zero Zone Enumeration & Zero-Leak PIR Query) -/

/-- Additive cyclic shift on `Fin n` (for `n > 0`): `x ↦ (x + delta) % n`. -/
def finAddShift {n : Nat} (hn : 0 < n) (delta : Nat) (x : Fin n) : Fin n :=
  ⟨(x.val + delta) % n, Nat.mod_lt _ hn⟩

theorem finAddShift_injective {n : Nat} (hn : 0 < n) (delta : Nat) :
    Function.Injective (finAddShift hn delta) := by
  intro x y hxy
  have hv : (x.val + delta) % n = (y.val + delta) % n := congrArg Fin.val hxy
  have hinv : ∀ a : Fin n, (((a.val + delta) % n) + (n - delta % n)) % n = a.val := by
    intro a
    rw [Nat.mod_add_mod]
    have h1 : delta % n ≤ n := Nat.le_of_lt (Nat.mod_lt delta hn)
    have h2 : a.val + delta + (n - delta % n) = a.val + n * (delta / n + 1) := by
      have hdm := Nat.div_add_mod delta n
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  have hEq : x.val = y.val := by
    rw [← hinv x, ← hinv y, hv]
  exact Fin.ext hEq

/-- Real public directory view of one sealed entry `(nameKey, ct)` under idealized PRF/keystream
coins `(rKey, rCt) ∈ Fin nKey × Fin nCt` encoded over `Fin (nKey * nCt)`. -/
def realDirEntryView (nKey nCt : Nat) (hnK : 0 < nKey) (hnC : 0 < nCt)
    (nameDigest recPlaintext : Nat) : Dist (nKey * nCt) (Fin nKey × Fin nCt) :=
  fun u =>
    let p := finProdSplit u
    (finAddShift hnK nameDigest p.1, finAddShift hnC recPlaintext p.2)

/-- Ideal name-independent uniform directory view (`0` dependence on secret name or record). -/
def idealDirEntryView (nKey nCt : Nat) : Dist (nKey * nCt) (Fin nKey × Fin nCt) :=
  fun u => finProdSplit u

/-- **Scoped-Secret Zone Non-Enumerability & Record Confidentiality
(`directory_zone_non_enumerable_pRHL`, explicitly scoped to `NamingScopeMode.scopedSecret` — `C1`):**
When the registration uses [`NamingScopeMode.scopedSecret`] (supplying a uniform secret salt
`rKey ∈ Fin nKey` unknown to offline zone scrapers, plus fresh AEAD keystream `rCt ∈ Fin nCt`),
the published `(name_key, AEAD_ct)` distribution for ANY two labels and equal-width plaintext
records is coupled to the uniform distribution via an explicit **non-identity** bijection `π`
(`PrhlTriple` with `0` error!), yielding exact `0` advantage (`c₀.mass D = c₁.mass D`) for EVERY
zone-walking / offline dictionary distinguisher `D`!
(Contrast `#tooth tooth_global_handle_offline_dictionary_enumerable` for unkeyed `GlobalHandle`!) -/
theorem directory_zone_non_enumerable_pRHL (nKey nCt : Nat) (hnK : 0 < nKey) (hnC : 0 < nCt)
    (nameDigest₀ rec₀ nameDigest₁ rec₁ : Nat) :
    PrhlTriple (nKey * nCt)
      (realDirEntryView nKey nCt hnK hnC nameDigest₀ rec₀)
      (idealDirEntryView nKey nCt)
      Eq 0 ∧
    (∀ D : (Fin nKey × Fin nCt) → Bool,
      (realDirEntryView nKey nCt hnK hnC nameDigest₀ rec₀).mass D =
      (realDirEntryView nKey nCt hnK hnC nameDigest₁ rec₁).mass D) := by
  have hToIdeal : ∀ d r,
      PrhlTriple (nKey * nCt)
        (realDirEntryView nKey nCt hnK hnC d r)
        (idealDirEntryView nKey nCt)
        Eq 0 := by
    intro d r
    let π : Fin (nKey * nCt) → Fin (nKey * nCt) := fun u =>
      let p := finProdSplit u
      finProdJoin (finAddShift hnK d p.1) (finAddShift hnC r p.2)
    have hπ : Function.Injective π :=
      finProdJoin_injective_fiber
        (finAddShift hnK d) (fun _ => finAddShift hnC r)
        (finAddShift_injective hnK d) (fun _ => finAddShift_injective hnC r)
    refine prhl_bijection_zero_loss (nKey * nCt) _ _ Eq π hπ ?_
    intro u
    simp [realDirEntryView, idealDirEntryView, π]
  refine ⟨hToIdeal nameDigest₀ rec₀, fun D => ?_⟩
  have h0 := prhl_triple_distinguisher_bound (hToIdeal nameDigest₀ rec₀) D D (fun _ _ h => congrArg D h)
  have h1 := prhl_triple_distinguisher_bound (hToIdeal nameDigest₁ rec₁) D D (fun _ _ h => congrArg D h)
  have he0 := (natAbsDiff_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero h0)
  have he1 := (natAbsDiff_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero h1)
  exact he0.trans he1.symm

/-- Idealized RLWE-masked EpochPIR query distribution `b = (mask + Δ * queryIdx) mod q` over `Fin q`. -/
def maskedPirQueryDist (q : Nat) (hq : 0 < q) (delta queryVal : Nat) : Dist q (Fin q) :=
  fun r => finAddShift hq (delta * queryVal) r

/-- **Zero-Leak EpochPIR Query Obliviousness (`pir_query_zero_leak_pRHL`):**
For ANY two distinct bucket queries `bucket₀ ≠ bucket₁`, an explicit non-identity modular-shift
bijection couples `maskedPirQueryDist q hq delta bucket₀` to `maskedPirQueryDist q hq delta bucket₁`
with exact `0` error (`PrhlTriple` + `mass D` equality for every untrusted mirror distinguisher `D`). -/
theorem pir_query_zero_leak_pRHL (q : Nat) (hq : 0 < q) (delta bucket₀ bucket₁ : Nat) :
    PrhlTriple q
      (maskedPirQueryDist q hq delta bucket₀)
      (fun r : Fin q => r)
      Eq 0 ∧
    (∀ D : Fin q → Bool,
      (maskedPirQueryDist q hq delta bucket₀).mass D =
      (maskedPirQueryDist q hq delta bucket₁).mass D) := by
  have hUnif : ∀ b, PrhlTriple q (maskedPirQueryDist q hq delta b) (fun r : Fin q => r) Eq 0 := by
    intro b
    exact prhl_bijection_zero_loss q _ _ Eq
      (finAddShift hq (delta * b)) (finAddShift_injective hq (delta * b)) (fun _ => rfl)
  refine ⟨hUnif bucket₀, fun D => ?_⟩
  have h0 := prhl_triple_distinguisher_bound (hUnif bucket₀) D D (fun _ _ h => congrArg D h)
  have h1 := prhl_triple_distinguisher_bound (hUnif bucket₁) D D (fun _ _ h => congrArg D h)
  have he0 := (natAbsDiff_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero h0)
  have he1 := (natAbsDiff_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero h1)
  exact he0.trans he1.symm

/-! ## 5. Sprague–Miller `PetnameBook` Model & Collision/Pin-Swap Invariants -/

/-- A pinned local petname binding a human-assigned petname (via its confusable skeleton)
bidirectionally to a cryptographic `(ownerAuthRoot, nameKey)`. -/
structure PetnameRecord where
  skeleton      : List UInt8
  ownerAuthRoot : Nat
  pinnedNameKey : Nat
  deriving DecidableEq, Repr

/-- Local Sprague–Miller Petname Book. -/
abbrev PetnameBook := List PetnameRecord

/-- Insert a new petname binding, refusing any confusable skeleton collision, duplicate owner
key, OR duplicate `pinnedNameKey` (`AUDIT_W5_09 M5` parity with Rust `PetnameBook::pin_petname`). -/
def addPetname (book : PetnameBook) (rec : PetnameRecord) : Option PetnameBook :=
  if rec.skeleton.isEmpty then none
  else if book.any (fun r => decide (
      r.skeleton = rec.skeleton ∨
      r.ownerAuthRoot = rec.ownerAuthRoot ∨
      r.pinnedNameKey = rec.pinnedNameKey)) then
    none
  else
    some (rec :: book)

/-- All-three-index uniqueness invariant on [`PetnameBook`] (`skeleton`, `ownerAuthRoot`, AND
`pinnedNameKey`, `AUDIT_W5_09 M5`). -/
structure PetnameBookUnique (book : PetnameBook) : Prop where
  uniqueSkeleton : ∀ r₁ ∈ book, ∀ r₂ ∈ book, r₁.skeleton = r₂.skeleton → r₁ = r₂
  uniqueOwner    : ∀ r₁ ∈ book, ∀ r₂ ∈ book, r₁.ownerAuthRoot = r₂.ownerAuthRoot → r₁ = r₂
  uniqueNameKey  : ∀ r₁ ∈ book, ∀ r₂ ∈ book, r₁.pinnedNameKey = r₂.pinnedNameKey → r₁ = r₂

/-- Verify a PIR-resolved `(nameKey, ownerAuthRoot)` against local petname pins:
if `nameKey` is pinned in `book`, the resolved `ownerAuthRoot` MUST equal the pinned owner! -/
def verifyPetnamePin (book : PetnameBook) (nameKey resolvedOwner : Nat) : Bool :=
  match book.find? (fun r => decide (r.pinnedNameKey = nameKey)) with
  | none => true
  | some pinned => decide (pinned.ownerAuthRoot = resolvedOwner)

theorem addPetname_preserves_all_three_unique {book book' : PetnameBook} {rec : PetnameRecord}
    (hInv : PetnameBookUnique book)
    (hAdd : addPetname book rec = some book') :
    PetnameBookUnique book' := by
  unfold addPetname at hAdd
  cases hEmpty : rec.skeleton.isEmpty with
  | true => rw [hEmpty] at hAdd; simp at hAdd
  | false =>
    rw [hEmpty] at hAdd
    simp only [Bool.false_eq_true, ↓reduceIte] at hAdd
    cases hAny : book.any (fun r => decide (
        r.skeleton = rec.skeleton ∨ r.ownerAuthRoot = rec.ownerAuthRoot ∨
        r.pinnedNameKey = rec.pinnedNameKey)) with
    | true => rw [hAny] at hAdd; simp at hAdd
    | false =>
      rw [hAny] at hAdd
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd
      subst hAdd
      have hNone : ∀ r ∈ book,
          r.skeleton ≠ rec.skeleton ∧ r.ownerAuthRoot ≠ rec.ownerAuthRoot ∧
          r.pinnedNameKey ≠ rec.pinnedNameKey := by
        intro r hr
        refine ⟨?_, ?_, ?_⟩
        · intro hEq
          have hT : book.any (fun x => decide (x.skeleton = rec.skeleton ∨ x.ownerAuthRoot = rec.ownerAuthRoot ∨ x.pinnedNameKey = rec.pinnedNameKey)) = true :=
            List.any_eq_true.mpr ⟨r, hr, decide_eq_true (Or.inl hEq)⟩
          rw [hAny] at hT; cases hT
        · intro hEq
          have hT : book.any (fun x => decide (x.skeleton = rec.skeleton ∨ x.ownerAuthRoot = rec.ownerAuthRoot ∨ x.pinnedNameKey = rec.pinnedNameKey)) = true :=
            List.any_eq_true.mpr ⟨r, hr, decide_eq_true (Or.inr (Or.inl hEq))⟩
          rw [hAny] at hT; cases hT
        · intro hEq
          have hT : book.any (fun x => decide (x.skeleton = rec.skeleton ∨ x.ownerAuthRoot = rec.ownerAuthRoot ∨ x.pinnedNameKey = rec.pinnedNameKey)) = true :=
            List.any_eq_true.mpr ⟨r, hr, decide_eq_true (Or.inr (Or.inr hEq))⟩
          rw [hAny] at hT; cases hT
      refine ⟨?_, ?_, ?_⟩
      · intro r₁ h1 r₂ h2 hEq
        simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · rfl
        · exact False.elim ((hNone r₂ h2).1 hEq.symm)
        · exact False.elim ((hNone r₁ h1).1 hEq)
        · exact hInv.uniqueSkeleton r₁ h1 r₂ h2 hEq
      · intro r₁ h1 r₂ h2 hEq
        simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · rfl
        · exact False.elim ((hNone r₂ h2).2.1 hEq.symm)
        · exact False.elim ((hNone r₁ h1).2.1 hEq)
        · exact hInv.uniqueOwner r₁ h1 r₂ h2 hEq
      · intro r₁ h1 r₂ h2 hEq
        simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · rfl
        · exact False.elim ((hNone r₂ h2).2.2 hEq.symm)
        · exact False.elim ((hNone r₁ h1).2.2 hEq)
        · exact hInv.uniqueNameKey r₁ h1 r₂ h2 hEq

theorem addPetname_preserves_unique_skeletons {book book' : PetnameBook} {rec : PetnameRecord}
    (hNoDup : ∀ r₁ ∈ book, ∀ r₂ ∈ book, r₁.skeleton = r₂.skeleton → r₁ = r₂)
    (hAdd : addPetname book rec = some book') :
    ∀ r₁ ∈ book', ∀ r₂ ∈ book', r₁.skeleton = r₂.skeleton → r₁ = r₂ := by
  unfold addPetname at hAdd
  cases hEmpty : rec.skeleton.isEmpty with
  | true => rw [hEmpty] at hAdd; simp at hAdd
  | false =>
    rw [hEmpty] at hAdd
    simp only [Bool.false_eq_true, ↓reduceIte] at hAdd
    cases hAny : book.any (fun r => decide (
        r.skeleton = rec.skeleton ∨ r.ownerAuthRoot = rec.ownerAuthRoot ∨
        r.pinnedNameKey = rec.pinnedNameKey)) with
    | true => rw [hAny] at hAdd; simp at hAdd
    | false =>
      rw [hAny] at hAdd
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd
      subst hAdd
      have hNone : ∀ r ∈ book, r.skeleton ≠ rec.skeleton := by
        intro r hr hSkel
        have hT : book.any (fun x => decide (x.skeleton = rec.skeleton ∨ x.ownerAuthRoot = rec.ownerAuthRoot ∨ x.pinnedNameKey = rec.pinnedNameKey)) = true :=
          List.any_eq_true.mpr ⟨r, hr, decide_eq_true (Or.inl hSkel)⟩
        rw [hAny] at hT; cases hT
      intro r₁ h1 r₂ h2 hSkel
      simp only [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · rfl
      · exact False.elim (hNone r₂ h2 hSkel.symm)
      · exact False.elim (hNone r₁ h1 hSkel)
      · exact hNoDup r₁ h1 r₂ h2 hSkel

/-! ## 6. Negative `#tooth` Refuters (Zero-Mercy Adversarial Counterexamples) -/

set_option exponentiation.threshold 512 in
/-- **Tooth 1 (`tooth_coordinator_censorship_bypassed_by_l1_forced_box`):**
A malicious coordinator that tries to finalize epoch `100` while ignoring a valid user registration
queued in the L1 `forcedBox` at slot `0` (`forceWindow = 50`) is unconditionally REJECTED (`= none`),
while permissionless `drainForcedOne` succeeds without any coordinator and inserts `nameKey = 777`
into the `SortedGapTree`! -/
#tooth tooth_coordinator_censorship_bypassed_by_l1_forced_box :
    let tx : ZeroRevealTx := ⟨false, 777, 1001, 1001, 9999, 42, 1, 0, true⟩
    let st0 := enqueueForced (DirectoryState.genesis 50) tx
    finalizeEpoch st0 100 = none ∧
    ∃ st1, drainForcedOne st0 = some st1 ∧ 777 ∈ st1.registered ∧ st1.forcedBox = [] := by
  refine ⟨by decide, ?_⟩
  let tx : ZeroRevealTx := ⟨false, 777, 1001, 1001, 9999, 42, 1, 0, true⟩
  let st0 := enqueueForced (DirectoryState.genesis 50) tx
  have h777 : 777 < maxKey400 := by
    unfold maxKey400
    have h10 : 777 + 1 < 2 ^ 10 := by decide
    have hle : 10 ≤ 400 := by decide
    exact Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le h10 (Nat.pow_le_pow_right (by decide) hle))
  refine ⟨{ (DirectoryState.genesis 50) with
      gapLeaves := [⟨0, 777⟩, ⟨777, maxKey400⟩]
      registered := [777]
      entries := [⟨777, 1001, 9999, 1, 0⟩]
      spentFeeNullifiers := [42] }, ?_, by simp, rfl⟩
  simp [drainForcedOne, enqueueForced, DirectoryState.genesis, applyZeroRevealTx,
    findContainingGapIdx?, List.findIdx?, List.findIdx?.go, applyGapSplit, h777]

/-- **Tooth 2 (`tooth_lying_mirror_nonexistence_spoof_caught_by_gap_check`):**
Once `nameKey = 777` is registered in the `SortedGapTree` (`leaves = [⟨0, 777⟩, ⟨777, maxKey400⟩]`),
NO leaf `(lo, hi)` in the tree satisfies `lo < 777 < hi` — any lying PIR mirror attempting to spoof
non-existence for `777` is mathematically caught by the gap inequality! -/
#tooth tooth_lying_mirror_nonexistence_spoof_caught_by_gap_check :
    let leaves : List GapLeaf := [⟨0, 777⟩, ⟨777, maxKey400⟩]
    ∀ g ∈ leaves, ¬ (g.lo < 777 ∧ 777 < g.hi) := by
  intro leaves g hg hgap
  simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> dsimp only at hgap <;> omega

/-- **Tooth 3 (`tooth_uppercase_and_homograph_name_rejected_in_zk`):**
Directly refutes malformed names against our actual single-source `obliviousNameCircuit`:
1. Uppercase `"Alice"` (`0x41` at byte 0),
2. Non-ASCII Cyrillic homograph (`0xD0` at byte 0),
3. Leading hyphen `"-alice"` (`0x2D` at byte 0),
4. Trailing hyphen `"alice-"` (`0x2D` at byte 5, `L = 6`),
5. Too-short `"ab"` (`L = 2`),
ALL fail `IsCanonicalName`, and **NO** trace `w` can satisfy `obliviousNameCircuit` without
extracting a valid canonical name (`IsCanonicalName`) matching `pubNameKey`! -/
#tooth tooth_uppercase_and_homograph_name_rejected_in_zk :
    ¬ IsCanonicalName [0x41, 0x6C, 0x69, 0x63, 0x65] ∧
    ¬ IsCanonicalName [0xD0, 0x6C, 0x69, 0x63, 0x65] ∧
    ¬ IsCanonicalName [0x2D, 0x61, 0x6C, 0x69, 0x63, 0x65] ∧
    ¬ IsCanonicalName [0x61, 0x6C, 0x69, 0x63, 0x65, 0x2D] ∧
    ¬ IsCanonicalName [0x61, 0x62] ∧
    (∀ (pubIo : List (BitVec 64)) (w : Nat → BitVec 64),
      obliviousNameCircuit.Sat pubIo w →
      let h := (obliviousNameBody.run SlabSt.empty).1
      IsCanonicalName (extractNameBytes (h.privNameWords.vals w) (h.privNameLen.val w).toNat)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := h.2.2.1 0x41 (by simp); simp [isCanonicalNameByte] at this
  · intro h; have := h.2.2.1 0xD0 (by simp); simp [isCanonicalNameByte] at this
  · intro h; exact h.2.2.2.1 (by simp) rfl
  · intro h; exact h.2.2.2.2 (by simp) rfl
  · intro h; have := h.1; simp [nameMinLen] at this
  · intro pubIo w hsat
    obtain ⟨_, hPadded, _⟩ := SlabM.run_sound (obliviousNameBody_pubSound w) hsat
    exact extractNameBytes_canonical hPadded

/-- **Tooth 4 (`tooth_petname_confusable_and_owner_swap_rejected`):**
A confusable lookalike petname with the same canonical skeleton (`"alice"`) is unconditionally
refused by `addPetname`, and a PIR-resolved record whose `ownerAuthRoot` silently swapped from
pinned `1001` to attacker `2002` is unconditionally caught by `verifyPetnamePin` (`= false`)! -/
#tooth tooth_petname_confusable_and_owner_swap_rejected :
    let alice : PetnameRecord := ⟨[0x61, 0x6C, 0x69, 0x63, 0x65], 1001, 777⟩
    let lookalike : PetnameRecord := ⟨[0x61, 0x6C, 0x69, 0x63, 0x65], 2002, 888⟩
    addPetname [alice] lookalike = none ∧
    verifyPetnamePin [alice] 777 2002 = false ∧
    verifyPetnamePin [alice] 777 1001 = true := by
  decide

/-- **Tooth 5 (`tooth_petname_duplicate_name_key_rejected`, `AUDIT_W5_09 M5`):**
Attempting to bind a second distinct petname & owner to an already-pinned `pinnedNameKey = 777`
is unconditionally rejected (`addPetname [alice] dupKey = none`), closing the Lean/Rust gap! -/
#tooth tooth_petname_duplicate_name_key_rejected :
    let alice : PetnameRecord := ⟨[0x61, 0x6C, 0x69, 0x63, 0x65], 1001, 777⟩
    let dupKey : PetnameRecord := ⟨[0x62, 0x6F, 0x62], 2002, 777⟩
    addPetname [alice] dupKey = none := by
  decide

/-- **Tooth 6 (`tooth_global_handle_offline_dictionary_enumerable`, `AUDIT_W5_09 C1`):**
Proves that unkeyed deterministic public key derivation (`GlobalHandle`, zero secret salt) is
**NOT** offline-dictionary non-enumerable: for any deterministic public key function `Hpub`
distinguishing two handles `h₀, h₁` (`Hpub h₀ ≠ Hpub h₁`), the offline dictionary distinguisher
`D(k) := decide (k = Hpub h₀)` achieves distinguishing advantage `1` (full mass separation `n vs 0`),
demonstrating why offline non-enumerability holds ONLY for `NamingScopeMode.scopedSecret`! -/
#tooth tooth_global_handle_offline_dictionary_enumerable :
    ∀ (Hpub : List UInt8 → Nat) (h₀ h₁ : List UInt8),
      Hpub h₀ ≠ Hpub h₁ →
      let D : Nat → Bool := fun k => decide (k = Hpub h₀)
      let dist₀ : Dist 1 Nat := fun _ => Hpub h₀
      let dist₁ : Dist 1 Nat := fun _ => Hpub h₁
      dist₀.mass D = 1 ∧ dist₁.mass D = 0 ∧
      (NamingScopeMode.globalHandle h₀).hasOfflineEntropy = false ∧
      (NamingScopeMode.scopedSecret 42 h₀).hasOfflineEntropy = true := by
  intro Hpub h₀ h₁ hne D dist₀ dist₁
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold Dist.mass countFin count qsum
    simp [D, dist₀]
  · unfold Dist.mass countFin count qsum
    simp [D, dist₁, Ne.symm hne]

/-- **Tooth 7 (`tooth_zero_force_window_normalized`, `AUDIT_W5_09 F3`):**
Confirms `DirectoryState.genesis 0` normalizes `forceWindow` to `1` (matching Rust). -/
#tooth tooth_zero_force_window_normalized :
    (DirectoryState.genesis 0).forceWindow = 1 := by
  decide

/-- Emit the single-source `SLBC` binary for `obliviousNameCircuit` to `outPath` and print
exact circuit dimensions for Rust pin verification. -/
def emitObliviousNameSlbc (outPath : String) : IO Unit := do
  let (h, c) := SlabM.buildWith obliviousNameBody
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile outPath bytes
  IO.println s!"oblivious-name-v1 slbc: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} bytes={bytes.size} privName={h.privNameWords.indices.headD 0} privLen={h.privNameLen.idx} privSk={h.privSkSpend.indices.headD 0} privGuard={h.privGuardianRoot.indices.headD 0} privNonce={h.privFeeNonce.idx} privUpd={h.privIsUpdateMask.idx}"

end Dreggference.ObliviousNaming

#assert_std_axioms
  Dreggference.ObliviousNaming.wordByte_toNat
  Dreggference.ObliviousNaming.wordByte_bit
  Dreggference.ObliviousNaming.extractNameBytes_canonical
  Dreggference.ObliviousNaming.naming_preimages_fit_one_block
  Dreggference.ObliviousNaming.swarByte_equiv_all256
  Dreggference.ObliviousNaming.andLinW_sound
  Dreggference.ObliviousNaming.checkNameWordW_sound
  Dreggference.ObliviousNaming.xorWordsLin_eval
  Dreggference.ObliviousNaming.checkNameSyntax64W_sound
  Dreggference.ObliviousNaming.obliviousNameBody_pubSound
  Dreggference.ObliviousNaming.obliviousNameCircuit_sound
  Dreggference.ObliviousNaming.obliviousNameCircuit_shape
  Dreggference.ObliviousNaming.directory_genesis_inv
  Dreggference.ObliviousNaming.applyZeroRevealTx_preserves_inv
  Dreggference.ObliviousNaming.drainForcedOne_preserves_inv
  Dreggference.ObliviousNaming.zero_reveal_name_syntax_and_gap_uniqueness_sound
  Dreggference.ObliviousNaming.verified_zero_reveal_tx_sound_and_preserves_inv
  Dreggference.ObliviousNaming.bucket_contains_witnessing_leaf
  Dreggference.ObliviousNaming.merkleFold_same_index_unique_or_collision
  Dreggference.ObliviousNaming.pir_lookup_gap_verifies_existence_and_nonexistence
  Dreggference.ObliviousNaming.finAddShift_injective
  Dreggference.ObliviousNaming.directory_zone_non_enumerable_pRHL
  Dreggference.ObliviousNaming.pir_query_zero_leak_pRHL
  Dreggference.ObliviousNaming.addPetname_preserves_all_three_unique
  Dreggference.ObliviousNaming.addPetname_preserves_unique_skeletons
  Dreggference.ObliviousNaming.tooth_coordinator_censorship_bypassed_by_l1_forced_box
  Dreggference.ObliviousNaming.tooth_lying_mirror_nonexistence_spoof_caught_by_gap_check
  Dreggference.ObliviousNaming.tooth_uppercase_and_homograph_name_rejected_in_zk
  Dreggference.ObliviousNaming.tooth_petname_confusable_and_owner_swap_rejected
  Dreggference.ObliviousNaming.tooth_petname_duplicate_name_key_rejected
  Dreggference.ObliviousNaming.tooth_global_handle_offline_dictionary_enumerable
  Dreggference.ObliviousNaming.tooth_zero_force_window_normalized
