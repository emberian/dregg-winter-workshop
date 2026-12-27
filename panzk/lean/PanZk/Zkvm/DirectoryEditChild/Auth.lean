-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.Trees

/-!
# Cryptographic Authorization Verifier (`checkEditAuthM`) & Threshold Issuance Receipt Loop

Inside `DirectoryEditChild`, verifies FIPS 204 ML-DSA-44 signatures (`MlDsa44Book.sig44Src` +
`MlDsaBook.zetaSrc`) and binds the verified 1,312-byte public key `pk = arrBytes mem mlDsaBase 1312`
to the directory action via Regions 17, 18, and 19 (`ts12SpongeSrc`, `pkShiftMatchSrc`,
`receiptLoopSrc`):
- `Update` (`op = 3`):
  - `mldsa44Pure pk (d50Bytes stmt) "DRGDIR/UPDATE/v3" σ` (`nMu = 1`)
  - `principalPin P pk = oldOwnerPin`
- `Register` / `EnqueueForced` / `DrainForced` (`op ∈ {0, 1, 2}`), Mode 0 (`ScopedSecret`):
  - `mldsa44Pure pk (d50Bytes stmt) "DRGNAME/SSEC/REGISTER/v3" σ` (`nMu = 2`)
  - `scopedSecretKey P pk = nameKey`
- `Register` / `EnqueueForced` / `DrainForced` (`op ∈ {0, 1, 2}`), Mode 1 (`ScopedPublic`):
  - `mldsa44Pure pk (d50Bytes stmt) "DRGNAME/SPUB/REGISTER/v3" σ` (`nMu = 2`)
  - `hashSpubKey P (principalPin P pk) spubPath = nameKey`
- `Register` / `EnqueueForced` / `DrainForced` (`op ∈ {0, 1, 2}`), Mode 2 (`GlobalHandle`):
  - `mldsa44Pure pk (d50Bytes stmt) "DRGNAME/GLOBAL/REGISTER/v1" σ` (`nMu = 2`)
  - `GlobalCertOk` (`DRGCER04` threshold issuance certificate matching `oblivious-naming`
    `v4::issuance::certified` bit-for-bit):
    - `2 ≤ threshold ≤ totalSeats ≤ 10`, pairwise distinct pinned seat receipt keys `rk[0..totalSeats-1]`
    - `q < 2 ^ totalSeats` (no bit at or above `totalSeats`), `popcountBits q 10 ≥ threshold`
    - For every set bit `i` of `q`, an ML-DSA-44 public key `seatPk` with `ts12Perm32 P 0x1F seatPk = rk[i]`
      and a valid FIPS 204 ML-DSA-44 signature over
      `receiptMsg = ts12Perm32 P 0x1F ("DRGTOPRF/ISSUED/v4" || toprfKey || q_le2 || nameKey || pk || digest)`
      under context `"DRGTOPRF/ISSUED/v4"`.
    - Off-ledger, the TOPRF seats check the Slab proof of the handle before signing receipts; this
      child proves that at least `threshold` distinct seats of the pinned roster signed `receiptMsg`
      (requiring at least one honest seat in any threshold, as in `v4/issuance.rs`).
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
  (Canonical Node d50Zero checkCanonicalM checkCanonicalM_bwp zeroNodeM zeroNodeM_bwp canonical_and_ffff)
open PanZk.Zkvm.MlDsaBook (wd arrBytes wordByte cellsW bwp_cellsW sameL fromW loopW bwp_loopW
  lanes_left vs vs_length vs_take vs_drop vs_append w64_add wd_shift RootsOk
  cZeta cSig zetaC rootsOk_of_zetaC)
open PanZk.Zkvm.MlDsa44Book (aMu44 sig44Cells sig44C signatureAt44 mldsa44Pure mldsa44Decoded)
open PanZk.Zkvm.ProofFission.Book (Below)
open Dsig.Emit.MlDsa (shake256 shakePad)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## Region 19 Constants & Pure Key / Receipt Specifications -/

/-- Region ID of the threshold issuance receipt verification loop (`receiptLoopSrc`). -/
def cReceiptLoop : Word := 19#64

/-- Per-signer arena stride in cells: `sig44Cells` (`19040`) + `110` cells for 10-block `ts12Sponge` output. -/
def receiptStride : Word := 19150#64

/-- `principal_pin(pk) = digest50_framed("bushel.id.principal.v1", [digest50_framed("bushel.id.principal.key.v1", [pk])])[..32]`. -/
def principalPin (P : Permutation) (pk : List UInt8) : Dg :=
  hashPrincipalOuter P (ts12Perm50 P 0x1F (framedBytes (strBytes "bushel.id.principal.key.v1") [pk]))

/-- `ScopedSecret` key derivation: `clamp(H("DRGNAME/SSEC/KEY/v3" || pk))`. -/
def scopedSecretKey (P : Permutation) (pk : List UInt8) : D50 :=
  clampOpenDomain (ts12Perm50 P 0x1F (strBytes "DRGNAME/SSEC/KEY/v3" ++ pk))

/-- 32-byte TurboSHAKE12 hash of a 1,312-byte TOPRF seat receipt public key. -/
def receiptKeyHash (P : Permutation) (pk : List UInt8) : Dg :=
  ts12Perm32 P 0x1F pk

/-- Exact `v4::issuance::receipt` digest (`32` B):
`tshake32("DRGTOPRF/ISSUED/v4" || key_commit || q_le2 || nameKey || pk || digest)`. -/
def receiptMsg (P : Permutation) (toprfKey nameKey : D50) (q : Word) (pk : List UInt8) (digest : Dg) : Dg :=
  ts12Perm32 P 0x1F
    (strBytes "DRGTOPRF/ISSUED/v4" ++ d50Bytes toprfKey ++ leBytesN 2 q ++ d50Bytes nameKey ++ pk ++ dgBytes digest)

/-- Count of set low bits `0 .. k-1` in `q`. -/
def popcountBits (q : Word) : Nat → Nat
  | 0 => 0
  | k + 1 => (if q.getLsbD 0 then 1 else 0) + popcountBits (q >>> 1) k

theorem popcountBits_le (q : Word) : ∀ k, popcountBits q k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold popcountBits
    have ih := popcountBits_le (q >>> 1) k
    split <;> omega

/-- Pinned TOPRF receipt-key roster (`MAX_SEATS = 10`, matching `oblivious-naming/src/toprf/v4.rs`). -/
structure ReceiptRosterVal where
  threshold : Word
  totalSeats : Word
  rk : Fin 10 → Dg

/-- Canonical 11-block `chain` commitment of `ReceiptRosterVal`, pinned into `dirAuthority`. -/
def ReceiptRosterVal.commit (H : Comp) (r : ReceiptRosterVal) : Dg :=
  chain H (⟨r.threshold, r.totalSeats, 0#64, 0#64⟩ :: (List.finRange 10).map r.rk)

structure ReceiptRosterW where
  threshold : Wire
  totalSeats : Wire
  rk : Fin 10 → DW

def ReceiptRosterW.Lt (r : ReceiptRosterW) (n : Nat) : Prop :=
  r.threshold.id < n ∧ r.totalSeats.id < n ∧ ∀ i : Fin 10, (r.rk i).Lt n

theorem ReceiptRosterW.Lt.mono {r : ReceiptRosterW} {x y : Nat} (h : r.Lt x) (hle : x ≤ y) : r.Lt y :=
  ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2.1 hle, fun i => (h.2.2 i).mono hle⟩

def ReceiptRosterW.val (V : Nat → Word) (r : ReceiptRosterW) : ReceiptRosterVal :=
  ⟨V r.threshold.id, V r.totalSeats.id, fun i => (r.rk i).v V⟩

/-- Threshold issuance certificate predicate matching `oblivious-naming/src/toprf/v4/issuance.rs::certified`. -/
def GlobalCertOk (P : Permutation) (mem : Heap) (roster : ReceiptRosterVal)
    (toprfKey nameKey : D50) (pk : List UInt8) : Prop :=
  2 ≤ roster.threshold.toNat ∧
  roster.threshold.toNat ≤ roster.totalSeats.toNat ∧
  roster.totalSeats.toNat ≤ 10 ∧
  (∀ i j : Fin 10, i.val < j.val → j.val < roster.totalSeats.toNat → roster.rk i ≠ roster.rk j) ∧
  ∃ (q : Word) (digest : Dg),
    q.toNat < 2 ^ roster.totalSeats.toNat ∧
    roster.threshold.toNat ≤ popcountBits q 10 ∧
    ∀ i : Fin 10, q.getLsbD i.val = true →
      i.val < roster.totalSeats.toNat ∧
      ∃ seatArena : Word,
        let seatPk := arrBytes mem seatArena 1312
        receiptKeyHash P seatPk = roster.rk i ∧
        mldsa44Pure seatPk (dgBytes (receiptMsg P toprfKey nameKey q pk digest))
          (strBytes "DRGTOPRF/ISSUED/v4") (signatureAt44 mem seatArena)

private theorem len_upd_ctx : (strBytes "DRGDIR/UPDATE/v3").length = 16 := by decide
private theorem len_ssec_ctx : (strBytes "DRGNAME/SSEC/REGISTER/v3").length = 24 := by decide
private theorem len_spub_ctx : (strBytes "DRGNAME/SPUB/REGISTER/v3").length = 24 := by decide
private theorem len_glob_ctx : (strBytes "DRGNAME/GLOBAL/REGISTER/v1").length = 26 := by decide
private theorem len_pin_tag : (strBytes "bushel.id.principal.key.v1").length = 26 := by decide
private theorem len_ssec_key : (strBytes "DRGNAME/SSEC/KEY/v3").length = 19 := by decide
private theorem len_rcpt_tag : (strBytes "DRGTOPRF/ISSUED/v4").length = 18 := by decide

private theorem and_255_mod (n : Nat) : (n &&& 255) % 256 = n % 256 := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp

private theorem getD_list5 {α : Type} (x0 x1 x2 x3 x4 d : α) :
    ([x0, x1, x2, x3, x4].getD 0 d = x0) ∧
    ([x0, x1, x2, x3, x4].getD 1 d = x1) ∧
    ([x0, x1, x2, x3, x4].getD 2 d = x2) ∧
    ([x0, x1, x2, x3, x4].getD 3 d = x3) ∧
    ([x0, x1, x2, x3, x4].getD 4 d = x4) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Byte-Level Bridges for `shakePad` (`M'`) and `ts12Pad` (1,312-Byte `pk` Hashes) -/

private theorem uint8_ofNat_mod256 (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x := by
  apply MlDsaBook.uint8_eq_of_testBit
  intro b hb
  simp [UInt8.toNat_ofNat']

private theorem testBit_wordByte (w : Word) (j b : Nat) (hb : b < 8) :
    (wordByte w j).toNat.testBit b = w.getLsbD (8 * j + b) := by
  simp only [wordByte, UInt8.toNat_ofNat']
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, BitVec.testBit_toNat]
  simp [hb]

private theorem wordByte_of_bytesNat_take8 (bs : List UInt8) (j : Nat) (hj : j < 8) (hlen : 8 ≤ bs.length) :
    wordByte (BitVec.ofNat 64 (bytesNat (bs.take 8))) j = bs[j]'(by omega) := by
  have hlt : bytesNat (bs.take 8) < 2 ^ 64 := by
    have := bytesNat_lt (bs.take 8); rw [List.length_take, Nat.min_eq_left hlen] at this; exact this
  unfold wordByte
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  have hbyte : ∀ (l : List UInt8) (k : Nat) (hk : k < l.length),
      UInt8.ofNat ((bytesNat l / 2 ^ (8 * k)) % 256) = l[k]'hk := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, bytesNat, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt a.toNat_lt, UInt8.ofNat_toNat]; rfl
      | succ k' =>
        simp only [List.getElem_cons_succ, bytesNat, show 8 * (k' + 1) = 8 + 8 * k' by omega,
          Nat.pow_add, show (2 : Nat) ^ 8 = 256 by decide, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt a.toNat_lt, Nat.zero_add]
        exact ih k' (by simp at hk; omega)
  have h := hbyte (bs.take 8) j (by rw [List.length_take]; omega)
  rw [← uint8_ofNat_mod256]
  simpa [List.getElem_take] using h

private theorem wordByte_bytesToWords_getD (bs : List UInt8) (i j : Nat)
    (h8 : bs.length % 8 = 0) (hi : i < bs.length / 8) (hj : j < 8) :
    wordByte ((bytesToWords bs).getD i 0#64) j = bs[8 * i + j]'(by omega) := by
  suffices ∀ k (l : List UInt8) (idx : Nat) (hl : l.length = 8 * k) (hidx : idx < k),
      wordByte ((bytesToWords l).getD idx 0#64) j = l[8 * idx + j]'(by omega) by
    exact this (bs.length / 8) bs i (by omega) hi
  intro k; induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro l idx hl hidx
    match l, hl with
    | [], hl => simp at hl
    | x :: xs, hl =>
      rw [bytesToWords_cons]
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero, Nat.mul_zero, Nat.zero_add]
        exact wordByte_of_bytesNat_take8 (x :: xs) j hj (by omega)
      | succ idx' =>
        simp only [List.getD_cons_succ]
        have h := ih ((x :: xs).drop 8) idx' (by simp only [List.length_drop, hl]; omega) (by omega)
        simpa [List.getElem_drop, show 8 * (idx' + 1) + j = (7 + (8 * idx' + j)) + 1 by omega] using h

private theorem word_eq_of_wordByte {a b : Word} (h : ∀ j, j < 8 → wordByte a j = wordByte b j) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb := congrArg (fun u : UInt8 => u.toNat.testBit (k % 8)) (h (k / 8) (by omega))
  rw [testBit_wordByte a (k / 8) (k % 8) (Nat.mod_lt _ (by decide)),
      testBit_wordByte b (k / 8) (k % 8) (Nat.mod_lt _ (by decide)),
      show 8 * (k / 8) + k % 8 = k by omega] at hb
  exact hb

private theorem wordByte_or_shift {prev curr : Word} {r j : Nat}
    (hr : 1 ≤ r) (hr7 : r < 8) (hj : j < 8) :
    wordByte ((prev >>> (64 - 8 * r)) ||| (curr <<< (8 * r))) j =
      if j < r then wordByte prev (8 - r + j) else wordByte curr (j - r) := by
  apply MlDsaBook.uint8_eq_of_testBit
  intro b hb
  rw [testBit_wordByte _ j b hb, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hjr : j < r
  · simp only [hjr, ↓reduceIte, show 8 * j + b < 64 by omega, show 8 * j + b < 8 * r by omega,
      decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false,
      show 64 - 8 * r + (8 * j + b) = 8 * (8 - r + j) + b by omega, testBit_wordByte prev _ b hb]
  · simp only [hjr, ↓reduceIte, show 8 * j + b < 64 by omega, show ¬ (8 * j + b < 8 * r) by omega,
      decide_true, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge prev (64 - 8 * r + (8 * j + b)) (by omega), Bool.false_or,
      show 8 * j + b - 8 * r = 8 * (j - r) + b by omega, testBit_wordByte curr _ b hb]

private theorem wordByte_tail_or {tail mask : Word} {r j : Nat}
    (_hr : 1 ≤ r) (_hr7 : r < 8) (_hj : j < 8)
    (htail : tail.toNat < 2 ^ (8 * r))
    (hmask : ∀ k, k < 8 * r → mask.getLsbD k = false) :
    wordByte (tail ||| mask) j = if j < r then wordByte tail j else wordByte mask j := by
  apply MlDsaBook.uint8_eq_of_testBit
  intro b hb
  rw [testBit_wordByte _ j b hb, BitVec.getLsbD_or]
  by_cases hjr : j < r
  · rw [hmask (8 * j + b) (by omega), Bool.or_false]
    simp only [hjr, ↓reduceIte, testBit_wordByte tail j b hb]
  · have ht0 : tail.getLsbD (8 * j + b) = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le htail (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [ht0, Bool.false_or]
    simp only [hjr, ↓reduceIte, testBit_wordByte mask j b hb]

private theorem bytesToWords_length_of_mul8 (m : Nat) (l : List UInt8) (hl : l.length = 8 * m) :
    (bytesToWords l).length = m := by
  induction m generalizing l with
  | zero => have := List.eq_nil_of_length_eq_zero hl; subst this; simp [bytesToWords_nil]
  | succ m ih =>
    cases hl' : l with
    | nil => simp [hl'] at hl
    | cons x xs =>
      rw [bytesToWords_cons]; simp only [List.length_cons]
      exact congrArg (· + 1) (ih ((x :: xs).drop 8) (by simp only [List.length_drop, ← hl', hl]; omega))

private theorem wordByte_leBytesN8 (w : Word) (j : Nat) (hj : j < 8) :
    (leBytesN 8 w)[j]'(by simp [leBytesN_length]; omega) = wordByte w j := by
  simp only [leBytesN, List.getElem_map, List.getElem_range, wordByte, Nat.shiftRight_eq_div_pow, uint8_ofNat_mod256]

/-- Unified byte-exact bridge from a verified `pkShiftMatchC` (`shift0 = false`, `r ∈ {2, 3}`)
+ prefix/tail heap buffer to `bytesToWords (ts12Pad 0x1F (prefix ++ arrBytes mem pkPtr 1312))`
for `principal_pin` and `ScopedSecret`. -/
private theorem pkBuf_words_eq_ts12Pad (mem : Heap) (pkPtr bufPtr : Word) {prevW : Word}
    (pref : List UInt8) (k r nBlocks : Nat)
    (hr : r = 2 ∨ r = 3)
    (hprefLen : pref.length = 8 * k + r)
    (hblk : 136 * nBlocks = 136 * ((pref.length + 1312) / 136 + 1))
    (hnot135 : (pref.length + 1312) % 136 ≠ 135)
    (hPrefWords : ∀ i, i < k → wd mem bufPtr i = (bytesToWords (pref.take (8 * k))).getD i 0#64)
    (hPrev : ∀ (j : Nat) (hj : j < r), wordByte prevW (8 - r + j) = pref[8 * k + j]'(by omega))
    (hPkMatch : ∀ i, i < 164 →
      let prev := if i = 0 then prevW else wd mem pkPtr (i - 1)
      wd mem bufPtr (k + i) = (prev >>> (64 - 8 * r)) ||| (wd mem pkPtr i <<< (8 * r)))
    (hTailWord :
      let stopMask : Word := if k + 164 = 17 * nBlocks - 1 then 0x8000000000000000#64 else 0#64
      wd mem bufPtr (k + 164) = (wd mem pkPtr 163 >>> (64 - 8 * r)) ||| (0x1F#64 <<< (8 * r)) ||| stopMask)
    (hMidZero : ∀ i, k + 164 < i → i < 17 * nBlocks - 1 → wd mem bufPtr i = 0#64)
    (hLastStop : k + 164 < 17 * nBlocks - 1 → wd mem bufPtr (17 * nBlocks - 1) = 0x8000000000000000#64) :
    (List.range (17 * nBlocks)).map (fun i => wd mem bufPtr i) =
      bytesToWords (ts12Pad 0x1F (pref ++ arrBytes mem pkPtr 1312)) := by
  let pk := arrBytes mem pkPtr 1312
  let msg := pref ++ pk
  have hpkLen : pk.length = 1312 := MlDsaBook.arrBytes_length mem pkPtr 1312
  have hmsgLen : msg.length = 8 * k + r + 1312 := by simp [msg, hprefLen, hpkLen]
  have hmNot135 : msg.length % 136 ≠ 135 := by omega
  have hpadForm : ts12Pad 0x1F msg = msg ++ [0x1F] ++ List.replicate (134 - msg.length % 136) 0 ++ [0x80] := by
    unfold ts12Pad; simp [hmNot135]
  have hpadLen : (ts12Pad 0x1F msg).length = 136 * nBlocks := by
    rw [hpadForm]; simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
  have hbwLen : (bytesToWords (ts12Pad 0x1F msg)).length = 17 * nBlocks :=
    bytesToWords_length_of_mul8 (17 * nBlocks) (ts12Pad 0x1F msg) (by omega)
  change (List.range (17 * nBlocks)).map (fun i => wd mem bufPtr i) = bytesToWords (ts12Pad 0x1F msg)
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, hbwLen])
  intro i hi1 hi2
  have hiN : i < 17 * nBlocks := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range]
  have hrGet : (bytesToWords (ts12Pad 0x1F msg))[i]'hi2 = (bytesToWords (ts12Pad 0x1F msg)).getD i 0#64 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rw [hrGet]
  apply word_eq_of_wordByte
  intro j hj
  rw [wordByte_bytesToWords_getD (ts12Pad 0x1F msg) i j (by omega) (by omega) hj]
  have hIdxLt : 8 * i + j < 136 * nBlocks := by omega
  have hAt : (ts12Pad 0x1F msg)[8 * i + j]'(by omega) =
      (msg ++ [0x1F] ++ List.replicate (134 - msg.length % 136) 0 ++ [0x80])[8 * i + j]'(by
        simp only [List.length_append, List.length_singleton, List.length_replicate]; omega) := by
    congr 1
  rw [hAt]
  have hr1 : 1 ≤ r := by omega
  have hr7 : r < 8 := by omega
  by_cases hik : i < k
  · rw [hPrefWords i hik, wordByte_bytesToWords_getD (pref.take (8 * k)) i j
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) hj]
    simp only [List.getElem_take]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left (by omega),
      List.getElem_append_left (by omega)]
  · by_cases hiPk : i < k + 164
    · have hM := hPkMatch (i - k) (by omega)
      rw [show k + (i - k) = i by omega] at hM
      rw [hM, wordByte_or_shift hr1 hr7 hj]
      by_cases hjr : j < r
      · simp only [hjr, ↓reduceIte]
        by_cases hik0 : i = k
        · subst hik0
          simp only [Nat.sub_self, ↓reduceIte, hPrev j hjr]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
            List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
            List.getElem_append_left (by omega),
            List.getElem_append_left (by omega)]
        · simp only [show i - k ≠ 0 by omega, ↓reduceIte]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
            List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
            List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
          simp only [pk, MlDsaBook.arrBytes, List.getElem_map, List.getElem_range]
          rw [show (8 * i + j - pref.length) / 8 = i - k - 1 by omega,
              show (8 * i + j - pref.length) % 8 = 8 - r + j by omega]
      · simp only [hjr, ↓reduceIte]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
        simp only [pk, MlDsaBook.arrBytes, List.getElem_map, List.getElem_range]
        rw [show (8 * i + j - pref.length) / 8 = i - k by omega,
            show (8 * i + j - pref.length) % 8 = j - r by omega]
    · by_cases hiTail : i = k + 164
      · subst hiTail
        rw [hTailWord, BitVec.or_assoc]
        have htl : (wd mem pkPtr 163 >>> (64 - 8 * r)).toNat < 2 ^ (8 * r) := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ (64 - 8 * r) * 2 ^ (8 * r) = 2 ^ 64 := by
            rw [← Nat.pow_add, show 64 - 8 * r + 8 * r = 64 by omega]
          have hlt64 := (wd mem pkPtr 163).isLt
          rw [← hpow] at hlt64
          exact Nat.div_lt_of_lt_mul hlt64
        have hmk : ∀ b, b < 8 * r → ((0x1F#64 <<< (8 * r)) |||
            (if k + 164 = 17 * nBlocks - 1 then 0x8000000000000000#64 else 0#64)).getLsbD b = false := by
          intro b hb
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hb, decide_true, Bool.not_true,
            Bool.false_and, Bool.and_false, Bool.false_or]
          split
          · rw [show (0x8000000000000000#64 : Word) = 1#64 <<< 63 by decide, BitVec.getLsbD_shiftLeft]
            simp [show b < 63 by omega]
          · simp
        rw [wordByte_tail_or hr1 hr7 hj htl hmk]
        by_cases hjr : j < r
        · simp only [hjr, ↓reduceIte]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
            List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
            List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
          simp only [pk, MlDsaBook.arrBytes, List.getElem_map, List.getElem_range,
            show (8 * (k + 164) + j - pref.length) / 8 = 163 by omega,
            show (8 * (k + 164) + j - pref.length) % 8 = 8 - r + j by omega]
          apply MlDsaBook.uint8_eq_of_testBit; intro b hb
          rw [testBit_wordByte _ j b hb, testBit_wordByte _ _ b hb, BitVec.getLsbD_ushiftRight,
            show 64 - 8 * r + (8 * j + b) = 8 * (8 - r + j) + b by omega]
        · simp only [hjr, ↓reduceIte]
          by_cases hjeq : j = r
          · subst j
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
              List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
              List.getElem_append_right (by omega)]
            simp only [show 8 * (k + 164) + r - msg.length = 0 by omega, List.getElem_cons_zero]
            rcases hr with rfl | rfl <;> (split <;> decide)
          · by_cases hlast : k + 164 = 17 * nBlocks - 1
            · by_cases hj7 : j = 7
              · subst hj7
                have hpreLen : (msg ++ [0x1F] ++ List.replicate (134 - msg.length % 136) 0).length = 8 * (k + 164) + 7 := by
                  simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
                rw [List.getElem_append_right (by omega)]
                simp only [hpreLen, Nat.sub_self, List.getElem_cons_zero, hlast, ↓reduceIte]
                rcases hr with rfl | rfl <;> decide
              · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
                  List.getElem_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
                simp only [List.getElem_replicate, hlast, ↓reduceIte]
                rcases hr with rfl | rfl
                · have : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
                  rcases this with rfl | rfl | rfl | rfl <;> decide
                · have : j = 4 ∨ j = 5 ∨ j = 6 := by omega
                  rcases this with rfl | rfl | rfl <;> decide
            · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
                List.getElem_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
              simp only [List.getElem_replicate, hlast, ↓reduceIte]
              rcases hr with rfl | rfl
              · have : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
              · have : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
                rcases this with rfl | rfl | rfl | rfl <;> decide
      · by_cases hiLast : i = 17 * nBlocks - 1
        · subst hiLast
          rw [hLastStop (by omega)]
          by_cases hj7 : j = 7
          · subst hj7
            have hpreLen : (msg ++ [0x1F] ++ List.replicate (134 - msg.length % 136) 0).length = 8 * (17 * nBlocks - 1) + 7 := by
              simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
            rw [List.getElem_append_right (by omega)]
            simp only [hpreLen, Nat.sub_self, List.getElem_cons_zero]
            decide
          · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
              List.getElem_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
            simp only [List.getElem_replicate]
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [hMidZero i (by omega) (by omega), MlDsaBook.wordByte_zero]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega),
            List.getElem_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
          simp only [List.getElem_replicate]

/-- Byte-exact bridge for word-aligned 11-block `receiptMsg` (`120` B prefix + `1312` B `pk` + `32` B `digest`). -/
private theorem receiptMsgBuf_words_eq_ts12Pad (mem : Heap) (pkPtr bufPtr : Word)
    (pref : List UInt8) (digest : Dg)
    (hprefLen : pref.length = 120)
    (hPrefWords : ∀ i, i < 15 → wd mem bufPtr i = (bytesToWords pref).getD i 0#64)
    (hPkWords : ∀ i, i < 164 → wd mem bufPtr (15 + i) = wd mem pkPtr i)
    (hDig : wd mem bufPtr 179 = digest.a ∧ wd mem bufPtr 180 = digest.b ∧
            wd mem bufPtr 181 = digest.c ∧ wd mem bufPtr 182 = digest.d)
    (hPad : wd mem bufPtr 183 = 0x1F#64 ∧ wd mem bufPtr 184 = 0#64 ∧
            wd mem bufPtr 185 = 0#64 ∧ wd mem bufPtr 186 = 0x8000000000000000#64) :
    (List.range (17 * 11)).map (fun i => wd mem bufPtr i) =
      bytesToWords (ts12Pad 0x1F (pref ++ arrBytes mem pkPtr 1312 ++ dgBytes digest)) := by
  let pk := arrBytes mem pkPtr 1312
  let dg := dgBytes digest
  let msg := pref ++ pk ++ dg
  have hpkLen : pk.length = 1312 := MlDsaBook.arrBytes_length mem pkPtr 1312
  have hdgLen : dg.length = 32 := by simp [dg, dgBytes, leBytesN_length]
  have hmsgLen : msg.length = 1464 := by simp [msg, hprefLen, hpkLen, hdgLen]
  have hpadForm : ts12Pad 0x1F msg = msg ++ [0x1F] ++ List.replicate 30 0 ++ [0x80] := by
    unfold ts12Pad; simp [hmsgLen]
  have hpadLen : (ts12Pad 0x1F msg).length = 136 * 11 := by rw [hpadForm]; simp [hmsgLen]
  have hbwLen : (bytesToWords (ts12Pad 0x1F msg)).length = 17 * 11 :=
    bytesToWords_length_of_mul8 (17 * 11) (ts12Pad 0x1F msg) (by omega)
  change (List.range (17 * 11)).map (fun i => wd mem bufPtr i) = bytesToWords (ts12Pad 0x1F msg)
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, hbwLen])
  intro i hi1 hi2
  have hiN : i < 187 := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range]
  have hrGet : (bytesToWords (ts12Pad 0x1F msg))[i]'hi2 = (bytesToWords (ts12Pad 0x1F msg)).getD i 0#64 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rw [hrGet]
  apply word_eq_of_wordByte; intro j hj
  rw [wordByte_bytesToWords_getD (ts12Pad 0x1F msg) i j (by omega) (by omega) hj]
  have hAt : (ts12Pad 0x1F msg)[8 * i + j]'(by omega) =
      (msg ++ [0x1F] ++ List.replicate 30 0 ++ [0x80])[8 * i + j]'(by simp [hmsgLen]; omega) := by
    congr 1
  rw [hAt]
  by_cases hi15 : i < 15
  · rw [hPrefWords i hi15, wordByte_bytesToWords_getD pref i j (by omega) (by omega) hj]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]; omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hmsgLen]; omega),
      List.getElem_append_left (by omega),
      List.getElem_append_left (by simp only [List.length_append, hprefLen, hpkLen]; omega),
      List.getElem_append_left (by omega)]
  · by_cases hi179 : i < 179
    · have h := hPkWords (i - 15) (by omega)
      rw [show 15 + (i - 15) = i by omega] at h; rw [h]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]; omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hmsgLen]; omega),
        List.getElem_append_left (by omega),
        List.getElem_append_left (by simp only [List.length_append, hprefLen, hpkLen]; omega),
        List.getElem_append_right (by omega)]
      simp only [pk, MlDsaBook.arrBytes, List.getElem_map, List.getElem_range, hprefLen]
      rw [show (8 * i + j - 120) / 8 = i - 15 by omega, show (8 * i + j - 120) % 8 = j by omega]
    · by_cases hi183 : i < 183
      · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hmsgLen]; omega),
          List.getElem_append_left (by omega),
          List.getElem_append_right (by simp only [List.length_append, hprefLen, hpkLen]; omega)]
        simp only [dg, dgBytes, List.length_append, hprefLen, hpkLen]
        have hiCase : i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 := by omega
        rcases hiCase with rfl | rfl | rfl | rfl
        · rw [hDig.1, List.getElem_append_left (by simp [leBytesN_length]; omega),
            List.getElem_append_left (by simp [leBytesN_length]; omega),
            List.getElem_append_left (by simp [leBytesN_length]; omega)]
          simpa [show 8 * 179 + j - (120 + 1312) = j by omega] using (wordByte_leBytesN8 digest.a j hj).symm
        · rw [hDig.2.1, List.getElem_append_left (by simp [leBytesN_length]; omega),
            List.getElem_append_left (by simp [leBytesN_length]; omega),
            List.getElem_append_right (by simp [leBytesN_length]; omega)]
          simpa [leBytesN_length, show 8 * 180 + j - (120 + 1312) - 8 = j by omega] using (wordByte_leBytesN8 digest.b j hj).symm
        · rw [hDig.2.2.1, List.getElem_append_left (by simp [leBytesN_length]; omega),
            List.getElem_append_right (by simp [leBytesN_length]; omega)]
          simpa [leBytesN_length, show 8 * 181 + j - (120 + 1312) - 16 = j by omega] using (wordByte_leBytesN8 digest.c j hj).symm
        · rw [hDig.2.2.2, List.getElem_append_right (by simp [leBytesN_length]; omega)]
          simpa [leBytesN_length, show 8 * 182 + j - (120 + 1312) - 24 = j by omega] using (wordByte_leBytesN8 digest.d j hj).symm
      · have hiCase : i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 := by omega
        rcases hiCase with rfl | rfl | rfl | rfl
        · rw [hPad.1]
          by_cases hj0 : j = 0
          · subst hj0
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]; omega),
              List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hmsgLen]; omega),
              List.getElem_append_right (by omega)]
            simp only [hmsgLen, show 8 * 183 + 0 - 1464 = 0 by decide, List.getElem_cons_zero]
            decide
          · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]; omega),
              List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hmsgLen]; omega)]
            simp only [List.getElem_replicate]
            have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [hPad.2.1, MlDsaBook.wordByte_zero,
            List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]; omega),
            List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hmsgLen]; omega)]
          simp only [List.getElem_replicate]
        · rw [hPad.2.2.1, MlDsaBook.wordByte_zero,
            List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]; omega),
            List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hmsgLen]; omega)]
          simp only [List.getElem_replicate]
        · rw [hPad.2.2.2]
          by_cases hj7 : j = 7
          · subst hj7
            have hpreLen : (msg ++ [0x1F] ++ List.replicate 30 0).length = 1495 := by
              simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]
            rw [List.getElem_append_right (by omega)]
            simp only [hpreLen, show 8 * 186 + 7 - 1495 = 0 by decide, List.getElem_cons_zero]
            decide
          · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hmsgLen]; omega),
              List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hmsgLen]; omega)]
            simp only [List.getElem_replicate]
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Byte-exact bridge for in-place 10-block `seatPk` (`1312` B `pk` + 6 SHAKE256/TurboSHAKE12 tail words). -/
private theorem seatPk_words_eq_ts12Pad (mem : Heap) (seatPtr : Word)
    (hTail : wd mem seatPtr 164 = 0x1F#64 ∧ wd mem seatPtr 165 = 0#64 ∧
             wd mem seatPtr 166 = 0#64 ∧ wd mem seatPtr 167 = 0#64 ∧
             wd mem seatPtr 168 = 0#64 ∧ wd mem seatPtr 169 = 0x8000000000000000#64) :
    (List.range (17 * 10)).map (fun i => wd mem seatPtr i) =
      bytesToWords (ts12Pad 0x1F (arrBytes mem seatPtr 1312)) := by
  let pk := arrBytes mem seatPtr 1312
  have hpkLen : pk.length = 1312 := MlDsaBook.arrBytes_length mem seatPtr 1312
  have hpadForm : ts12Pad 0x1F pk = pk ++ [0x1F] ++ List.replicate 46 0 ++ [0x80] := by
    unfold ts12Pad; simp [hpkLen]
  have hpadLen : (ts12Pad 0x1F pk).length = 136 * 10 := by rw [hpadForm]; simp [hpkLen]
  have hbwLen : (bytesToWords (ts12Pad 0x1F pk)).length = 17 * 10 :=
    bytesToWords_length_of_mul8 (17 * 10) (ts12Pad 0x1F pk) (by omega)
  change (List.range (17 * 10)).map (fun i => wd mem seatPtr i) = bytesToWords (ts12Pad 0x1F pk)
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, hbwLen])
  intro i hi1 hi2
  have hiN : i < 170 := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range]
  have hrGet : (bytesToWords (ts12Pad 0x1F pk))[i]'hi2 = (bytesToWords (ts12Pad 0x1F pk)).getD i 0#64 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rw [hrGet]
  apply word_eq_of_wordByte; intro j hj
  rw [wordByte_bytesToWords_getD (ts12Pad 0x1F pk) i j (by omega) (by omega) hj]
  have hAt : (ts12Pad 0x1F pk)[8 * i + j]'(by omega) =
      (pk ++ [0x1F] ++ List.replicate 46 0 ++ [0x80])[8 * i + j]'(by simp [hpkLen]; omega) := by
    congr 1
  rw [hAt]
  by_cases hi164 : i < 164
  · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]; omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hpkLen]; omega),
      List.getElem_append_left (by omega)]
    simp only [pk, MlDsaBook.arrBytes, List.getElem_map, List.getElem_range]
    rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]
  · have hiCase : i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 := by omega
    rcases hiCase with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hTail.1]
      by_cases hj0 : j = 0
      · subst hj0
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]; omega),
          List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hpkLen]; omega),
          List.getElem_append_right (by omega)]
        simp only [hpkLen, show 8 * 164 + 0 - 1312 = 0 by decide, List.getElem_cons_zero]
        decide
      · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]; omega),
          List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hpkLen]; omega)]
        simp only [List.getElem_replicate]
        have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [hTail.2.1, MlDsaBook.wordByte_zero,
        List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]; omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hpkLen]; omega)]
      simp only [List.getElem_replicate]
    · rw [hTail.2.2.1, MlDsaBook.wordByte_zero,
        List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]; omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hpkLen]; omega)]
      simp only [List.getElem_replicate]
    · rw [hTail.2.2.2.1, MlDsaBook.wordByte_zero,
        List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]; omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hpkLen]; omega)]
      simp only [List.getElem_replicate]
    · rw [hTail.2.2.2.2.1, MlDsaBook.wordByte_zero,
        List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]; omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hpkLen]; omega)]
      simp only [List.getElem_replicate]
    · rw [hTail.2.2.2.2.2]
      by_cases hj7 : j = 7
      · subst hj7
        have hpreLen : (pk ++ [0x1F] ++ List.replicate 46 0).length = 1359 := by
          simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]
        rw [List.getElem_append_right (by omega)]
        simp only [hpreLen, show 8 * 169 + 7 - 1359 = 0 by decide, List.getElem_cons_zero]
        decide
      · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_replicate, hpkLen]; omega),
          List.getElem_append_right (by simp only [List.length_append, List.length_singleton, hpkLen]; omega)]
        simp only [List.getElem_replicate]
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Bridge from packed `M'` words at `mlDsaBase + aMu44 + 4` to `shakePad 136 (tr ++ M')`
for `sig44C` (`nMu = 1` for `Update` and `DRGCER04` receipts, `nMu = 2` for `Register` / `EnqueueForced` / `DrainForced`). -/
private theorem muBuf_bytes_eq_shakePad (mem : Heap) (b : Word) (pk mPrime : List UInt8) (nMu : Nat)
    (_hnMu : nMu = 1 ∨ nMu = 2)
    (hTr : ∀ i, i < 64 → (shake256 pk 64).getD i 0 = wordByte (wd mem (b + w64 aMu44) (i / 8)) (i % 8))
    (hLen : (64 + mPrime.length) / 136 + 1 = nMu)
    (hNot135 : (64 + mPrime.length) % 136 ≠ 135)
    (hTail : ∀ k, k < 17 * nMu - 8 →
      wd mem (b + w64 aMu44) (8 + k) =
        (bytesToWords ((shakePad 136 (shake256 pk 64 ++ mPrime)).drop 64)).getD k 0#64) :
    ∀ i, i < 136 * nMu →
      (shakePad 136 (shake256 pk 64 ++ mPrime)).getD i 0 =
        wordByte (wd mem (b + w64 aMu44) (i / 8)) (i % 8) := by
  have htrLen : (shake256 pk 64).length = 64 := by
    unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, MlDsaBook.shakeSqueeze_length]; decide
  have hremNe : 136 - 1 - (64 + mPrime.length) % 136 ≠ 0 := by omega
  have hpadEq : shakePad 136 (shake256 pk 64 ++ mPrime) =
      shake256 pk 64 ++ mPrime ++ [0x1F] ++ List.replicate (134 - (64 + mPrime.length) % 136) 0 ++ [0x80] := by
    unfold shakePad
    have hl : (shake256 pk 64 ++ mPrime).length = 64 + mPrime.length := by simp [htrLen]
    rw [hl]; simp only [hremNe, ↓reduceIte, show 136 - 1 - (64 + mPrime.length) % 136 - 1 = 134 - (64 + mPrime.length) % 136 by omega]
  have hpadLen : (shakePad 136 (shake256 pk 64 ++ mPrime)).length = 136 * nMu := by
    rw [hpadEq]; simp only [List.length_append, List.length_singleton, List.length_replicate, htrLen]; omega
  intro i hi
  by_cases hi64 : i < 64
  · rw [← hTr i hi64, hpadEq, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [htrLen]; omega),
      List.getElem?_append_left (by simp [htrLen]; omega),
      List.getElem?_append_left (by simp [htrLen]; omega),
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  · have hk : i / 8 - 8 < 17 * nMu - 8 := by omega
    have hwd := hTail (i / 8 - 8) hk
    rw [show 8 + (i / 8 - 8) = i / 8 by omega] at hwd
    rw [hwd, wordByte_bytesToWords_getD _ (i / 8 - 8) (i % 8)
      (by rw [List.length_drop, hpadLen]; omega)
      (by rw [List.length_drop, hpadLen]; omega)
      (Nat.mod_lt _ (by decide))]
    simp only [List.getElem_drop, show 64 + (8 * (i / 8 - 8) + i % 8) = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hpadLen.symm ▸ hi),
      Option.getD_some]

private theorem drop64_shakePad (tr mPrime : List UInt8) (htr : tr.length = 64)
    (hn135 : (64 + mPrime.length) % 136 ≠ 135) :
    (shakePad 136 (tr ++ mPrime)).drop 64 =
      mPrime ++ [0x1F] ++ List.replicate (134 - (64 + mPrime.length) % 136) 0 ++ [0x80] := by
  have hremNe : 136 - 1 - (64 + mPrime.length) % 136 ≠ 0 := by omega
  unfold shakePad
  have hl : (tr ++ mPrime).length = 64 + mPrime.length := by simp [htr]
  rw [hl]
  simp only [hremNe, ↓reduceIte, show 136 - 1 - (64 + mPrime.length) % 136 - 1 = 134 - (64 + mPrime.length) % 136 by omega,
    List.append_assoc, List.drop_append_of_le_length (by omega : 64 ≤ tr.length),
    List.drop_eq_nil_of_le (by omega : tr.length ≤ 64), List.nil_append]

/-! ## Region 19 (`receiptLoopSrc`): Threshold TOPRF Issuance Receipt Verifier -/

private theorem bwp_sameL_any {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} :
    ∀ (xs ys : List (W .u64)) {n : Nat} {es : ESt}, Below xs n → Below ys n →
      SemBWP mem sponge CallOk V g gVal n es (sameL xs ys) (fun _ n' _ =>
        n ≤ n' ∧ (gVal = true → ∀ i, i < xs.length → i < ys.length → (vs V xs).getD i 0#64 = (vs V ys).getD i 0#64))
  | [], _, _, _, _, _ => by unfold sameL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ i h => absurd h (by simp)⟩
  | _ :: _, [], _, _, _, _ => by unfold sameL; exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ i _ h => absurd h (by simp)⟩
  | x :: xs, y :: ys, n, es, hx, hy => by
    unfold sameL
    refine (SemBWP.of_semWP (wp_requireEqW (hx x List.mem_cons_self) (hy y List.mem_cons_self))).step ?_
    intro _ n₁ _ _ ⟨l₁, _, h⟩
    refine (bwp_sameL_any xs ys
      (fun w m => Nat.lt_of_lt_of_le (hx w (List.mem_cons_of_mem _ m)) (by omega))
      (fun w m => Nat.lt_of_lt_of_le (hy w (List.mem_cons_of_mem _ m)) (by omega))).weaken ?_
    intro _ n₂ _ _ ⟨l₂, hr⟩
    refine ⟨by omega, fun hg i hi hj => ?_⟩
    cases i with
    | zero => exact h hg
    | succ i' => exact hr hg i' (by simpa using hi) (by simpa using hj)

/-- Region 19 (`receiptLoopSrc`): iterates `rem` times (`10` down to `1`) over the pinned
10-slot receipt-key roster starting at `arg0 = seatPtr`. For each bit `0` set in `q`,
verifies `idx < totalSeats`, calls `MlDsa44Book.sig44Src` (`nMu = 1`, context `"DRGTOPRF/ISSUED/v4"`,
message `receiptMsg`), hashes the 1,312-byte seat public key in place via `ts12SpongeSrc` (`10` blocks),
checks the hash equals the pinned `rk[idx]`, and advances `arenaPtr` by `receiptStride` (`19150` cells).
Returns the accumulated count `seen + popcountBits q rem`. -/
def receiptLoopProg : SemM (W .u64) := do
  let seatPtr ← arg0W
  let rem ← arg1W
  let q ← carryInW 0
  let rootsPtr ← carryInW 1
  let arenaPtr ← carryInW 2
  let msg0 ← carryInW 3
  let msg1 ← carryInW 4
  let msg2 ← carryInW 5
  let msg3 ← carryInW 6
  let seen ← carryInW 7
  let idx ← carryInW 8
  let totalSeats ← carryInW 9
  let zero ← constW 0#64
  let one ← constW 1#64
  let pad ← constW 0x1F#64
  let stop ← constW 0x8000000000000000#64
  let c10 ← constW 10#64
  let ks ← constW cSig
  let kt ← constW cTs12
  let selected ← bit0W q
  let r0 ← consReadW seatPtr.toConsPtr
  let r1 ← consReadW (← addKW seatPtr 1#64).toConsPtr
  let muExp ← packSegsM [
    .bytes ([0, 18] ++ strBytes "DRGTOPRF/ISSUED/v4"),
    .dw ⟨msg0, msg1, msg2, msg3⟩,
    .bytes ([0x1F] ++ List.replicate 18 0 ++ [0x80])] zero
  withGuard selected (do
    requireLtW idx totalSeats
    let muTailPtr ← addKW arenaPtr (BitVec.ofNat 64 (aMu44 + 4))
    let muWs ← cellsW muTailPtr 0 5
    sameL (muWs.take 9) muExp.done
    let _ ← callW ks arenaPtr rootsPtr [one]
    let pkTail ← cellsW arenaPtr 82 3
    sameL pkTail [pad, zero, zero, zero, zero, stop]
    let outBase ← addKW arenaPtr (BitVec.ofNat 64 sig44Cells)
    let _ ← callW kt arenaPtr c10 (List.replicate 25 zero ++ [zero, outBase])
    let outAt ← addKW outBase 99#64
    let pkOut ← cellsW outAt 0 2
    sameL pkOut [r0.1, r0.2, r1.1, r1.2])
  let seen' ← seen +w (← muxW selected one zero)
  let arenaNext ← addKW arenaPtr receiptStride
  let arena' ← muxW selected arenaNext arenaPtr
  let q' ← shrW q 1
  let seatPtr' ← addKW seatPtr 2#64
  let idx' ← idx +w one
  let rem' ← rem -w one
  let more ← neZeroW rem'
  loopW cReceiptLoop more seatPtr' rem'
    [q', rootsPtr, arena', msg0, msg1, msg2, msg3, seen', idx', totalSeats] seen'

def receiptLoopSrc : SemSrc := SemM.regionC 19 "dir_receipt_loop" 1 10 receiptLoopProg

def receiptLoopC (P : Permutation) : RegionContract := fun mem seatPtr rem cs ret =>
  rem ≠ 0#64 →
  rem.toNat ≤ 10 →
  let q := cs.getD 0 0#64
  let rootsPtr := cs.getD 1 0#64
  let msg : Dg := ⟨cs.getD 3 0#64, cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64⟩
  let seen := cs.getD 7 0#64
  let idx := cs.getD 8 0#64
  let totalSeats := cs.getD 9 0#64
  idx.toNat + rem.toNat ≤ 10 →
  seen.toNat + rem.toNat ≤ 10 →
  RootsOk mem rootsPtr →
    (∀ k, k < rem.toNat →
      q.getLsbD k = true →
        idx.toNat + k < totalSeats.toNat ∧
        ∃ seatArena : Word,
          let rk : Dg := ⟨wd mem seatPtr (4 * k), wd mem seatPtr (4 * k + 1),
                          wd mem seatPtr (4 * k + 2), wd mem seatPtr (4 * k + 3)⟩
          let seatPk := arrBytes mem seatArena 1312
          receiptKeyHash P seatPk = rk ∧
          mldsa44Pure seatPk (dgBytes msg) (strBytes "DRGTOPRF/ISSUED/v4")
            (signatureAt44 mem seatArena)) ∧
    ret.toNat = seen.toNat + popcountBits q rem.toNat

set_option maxHeartbeats 1600000 in
theorem receiptLoop_region {book : SemBook} {sponge : SpongeRel} {P : Permutation}
    (K : BookContracts book)
    (h₁₆ : K 16 = sig44C) (h₁₇ : K 17 = ts12SpongeC P) (h₁₉ : K 19 = receiptLoopC P) :
    RegionSatisfiesContract book sponge K receiptLoopSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₉]
  unfold receiptLoopProg
  mstep seatPtr hsp; mstep rem hrem
  mstep q hq; mstep rootsPtr hrp; mstep arenaPtr hap
  mstep msg0 hm0; mstep msg1 hm1; mstep msg2 hm2; mstep msg3 hm3
  mstep seen hseen; mstep idx hidx; mstep totalSeats hts
  mstep zero h0; mstep one h1; mstep pad hpad; mstep stop hstop; mstep c10 hc10
  mstep ks hks; mstep kt hkt
  mstep selected hsel
  mstep r0 hr0; mstep sp1 hsp1; mstep r1 hr1
  refine (packSegsM_bwp _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · trivial) (by omega) h0).step ?_
  intro muExp _ _ _ ⟨_, bmuExp, hmuExpOk⟩
  have hmuExpLen : muExp.done.length = 9 := by
    have := hmuExpOk.2.1
    have hctx : (strBytes "DRGTOPRF/ISSUED/v4").length = 18 := by decide
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate, SegW.bytesOf,
      dgBytes, leBytesN_length, hctx] at this
    have := hmuExpOk.1; omega
  refine bwp_withGuard_bind (by omega) (fun gw _ _ _ _ => ?_)
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hltIdx⟩
  mstep muTailPtr hmuTailPtr
  refine (bwp_cellsW (by omega) 5 0 (Nat.le_refl _)).step ?_
  intro muWs _ _ _ ⟨_, bmuWs, lmuWs, hmuWs⟩
  refine (bwp_sameL_any (muWs.take 9) muExp.done
    (fun u hu => bmuWs u (List.mem_of_mem_take hu))
    (fun u hu => Nat.lt_of_lt_of_le (bmuExp.1 u hu) (by omega))).step ?_
  intro _ _ _ _ ⟨_, hsameMu⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (fun u hu => by simp at hu; subst hu; omega)).step ?_
  intro _ _ _ _ ⟨_, _, hcallSig, _⟩
  refine (bwp_cellsW (by omega) 3 82 (Nat.le_refl _)).step ?_
  intro pkTail _ _ _ ⟨_, bpkTail, lpkTail, hpkTail⟩
  refine (bwp_sameL_any pkTail [pad, zero, zero, zero, zero, stop]
    (fun u hu => bpkTail u hu)
    (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro _ _ _ _ ⟨_, hsamePkTail⟩
  mstep outBase houtBase
  refine (bwp_callW (by omega) (by omega) (by omega) (fun u hu => by
    rcases List.mem_append.mp hu with h1' | h2'
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h1'; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'; rcases h2' with rfl | rfl <;> omega)).step ?_
  intro _ _ _ _ ⟨_, _, hcallTs, _⟩
  mstep outAt houtAt
  refine (bwp_cellsW (by omega) 2 0 (Nat.le_refl _)).step ?_
  intro pkOut _ _ _ ⟨_, bpkOut, lpkOut, hpkOut⟩
  refine (bwp_sameL_any pkOut [r0.1, r0.2, r1.1, r1.2]
    (fun u hu => bpkOut u hu)
    (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl | rfl <;> omega)).weaken ?_
  intro _ _ _ _ ⟨_, hsamePkOut⟩
  mstep inc hinc; mstep seen' hseen'; mstep arenaNext harenaNext; mstep arena' harena'
  mstep q' hq'; mstep seatPtr' hsp'; mstep idx' hidx'; mstep rem' hrem'; mstep more hmore
  refine (bwp_loopW (by omega) (by omega) (by omega) (by omega) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) rfl).weaken ?_
  intro ret _ _ _ ⟨hretDone, hnext⟩ nz hremLe
  dsimp only
  intro hidxBound hseenBound hRoots
  have esp : V seatPtr.id = a0 := hsp.trans e0
  have erem : V rem.id = a1 := hrem.trans e1
  have eqv : V q.id = cs.getD 0 0#64 := hq.trans (hvc 0 (by decide))
  have erp : V rootsPtr.id = cs.getD 1 0#64 := hrp.trans (hvc 1 (by decide))
  have eap : V arenaPtr.id = cs.getD 2 0#64 := hap.trans (hvc 2 (by decide))
  have em0 : V msg0.id = cs.getD 3 0#64 := hm0.trans (hvc 3 (by decide))
  have em1 : V msg1.id = cs.getD 4 0#64 := hm1.trans (hvc 4 (by decide))
  have em2 : V msg2.id = cs.getD 5 0#64 := hm2.trans (hvc 5 (by decide))
  have em3 : V msg3.id = cs.getD 6 0#64 := hm3.trans (hvc 6 (by decide))
  have eseen : V seen.id = cs.getD 7 0#64 := hseen.trans (hvc 7 (by decide))
  have eidx : V idx.id = cs.getD 8 0#64 := hidx.trans (hvc 8 (by decide))
  have ets : V totalSeats.id = cs.getD 9 0#64 := hts.trans (hvc 9 (by decide))
  have erem' : V rem'.id = a1 - 1#64 := by rw [hrem', erem, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz erem'
  have esel : (V selected.id).getLsbD 0 = (cs.getD 0 0#64).getLsbD 0 := by
    rw [hsel, eqv]; simp
  have hseen'Val : (V seen'.id).toNat = (cs.getD 7 0#64).toNat + if (cs.getD 0 0#64).getLsbD 0 then 1 else 0 := by
    rw [hseen', eseen, hinc, esel, h1, h0]
    cases (cs.getD 0 0#64).getLsbD 0
    · simp
    · simp only [↓reduceIte, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : (cs.getD 7 0#64).toNat + 1 < 2 ^ 64)]
  have hidx'Val : (V idx'.id).toNat = (cs.getD 8 0#64).toNat + 1 := by
    rw [hidx', eidx, h1, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : (cs.getD 8 0#64).toNat + 1 < 2 ^ 64)]
  -- Proof of seat `k = 0` when `q.getLsbD 0 = true`
  have hSeat0 : (cs.getD 0 0#64).getLsbD 0 = true →
      (cs.getD 8 0#64).toNat < (cs.getD 9 0#64).toNat ∧
      ∃ seatArena : Word,
        let rk : Dg := ⟨wd mem a0 0, wd mem a0 1, wd mem a0 2, wd mem a0 3⟩
        receiptKeyHash P (arrBytes mem seatArena 1312) = rk ∧
        mldsa44Pure (arrBytes mem seatArena 1312) (dgBytes ⟨cs.getD 3 0#64, cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64⟩)
          (strBytes "DRGTOPRF/ISSUED/v4") (signatureAt44 mem seatArena) := by
    intro hbit0
    have hgt : (true && (V selected.id).getLsbD 0) = true := by rw [esel, hbit0]; rfl
    have hlt0 : (cs.getD 8 0#64).toNat < (cs.getD 9 0#64).toNat := by
      have h := hltIdx hgt; rwa [eidx, ets] at h
    refine ⟨hlt0, V arenaPtr.id, ?_, ?_⟩
    · -- `receiptKeyHash P seatPk = rk`
      have hT : wd mem (V arenaPtr.id) 164 = 0x1F#64 ∧ wd mem (V arenaPtr.id) 165 = 0#64 ∧
          wd mem (V arenaPtr.id) 166 = 0#64 ∧ wd mem (V arenaPtr.id) 167 = 0#64 ∧
          wd mem (V arenaPtr.id) 168 = 0#64 ∧ wd mem (V arenaPtr.id) 169 = 0x8000000000000000#64 := by
        have hget : ∀ j, j < 6 → wd mem (V arenaPtr.id) (164 + j) =
            ([0x1F#64, 0#64, 0#64, 0#64, 0#64, 0x8000000000000000#64] : List Word).getD j 0#64 := by
          intro j hj
          have hs := hsamePkTail hgt j (by rw [lpkTail]; omega) (by simp; omega)
          have ht := hpkTail j hj
          simp only [hgt, ↓reduceIte] at ht
          rw [show 164 + j = 2 * 82 + j by omega, ← ht]
          simpa [vs, hpad, h0, hstop] using hs
        exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide),
               hget 3 (by decide), hget 4 (by decide), hget 5 (by decide)⟩
      have hct := hcallTs hgt rfl
      have hr17 : cTs12.toNat = 17 := rfl
      rw [hkt, hr17, h₁₇, hc10] at hct
      have hrun := hct (by dsimp only; decide)
      have hstL : (List.map (fun w => V w.id) (List.replicate 25 zero ++ [zero, outBase])) =
          List.replicate 25 0#64 ++ [0#64, V outBase.id] := by simp [h0]
      rw [hstL] at hrun
      have h25 : (List.replicate 25 (0#64 : Word) ++ [0#64, V outBase.id]).getD 25 0#64 = 0#64 := rfl
      have h26 : (List.replicate 25 (0#64 : Word) ++ [0#64, V outBase.id]).getD 26 0#64 = V outBase.id := rfl
      have hSt0 : (List.range 25).map (fun i => (List.replicate 25 (0#64 : Word) ++ [0#64, V outBase.id]).getD i 0#64) =
          List.replicate 25 0#64 := rfl
      rw [h25, h26, hSt0, show (10#64 : Word).toNat = 10 from rfl] at hrun
      have hAbs := ts12SpongeRuns_eq_absorb 10 (List.replicate 25 0#64) (V arenaPtr.id) false (V outBase.id) hrun (by decide)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, seatPk_words_eq_ts12Pad mem (V arenaPtr.id) hT] at hAbs
      have hrkGet : ∀ j, j < 4 → wd mem (V outBase.id + 99#64) j = wd mem a0 j := by
        intro j hj
        have hs := hsamePkOut hgt j (by rw [lpkOut]; omega) (by simp; omega)
        rw [hpkOut j hj, houtAt, Nat.mul_zero, Nat.zero_add] at hs
        simp only [hgt, ↓reduceIte] at hs
        dsimp only [W.toConsPtr] at hr0 hr1
        rw [esp] at hr0; rw [hsp1, esp] at hr1
        have hlist : vs V [r0.1, r0.2, r1.1, r1.2] = [wd mem a0 0, wd mem a0 1, wd mem a0 2, wd mem a0 3] := by
          simp [vs, hr0.1, hr0.2, hr1.1, hr1.2, wd, w64]
        rw [hlist] at hs
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> exact hs
      simp only [receiptKeyHash, ts12Perm32, ts12State,
        ← hAbs 0 (by decide), ← hAbs 1 (by decide), ← hAbs 2 (by decide), ← hAbs 3 (by decide)]
      rw [show BitVec.ofNat 64 (11 * (10 - 1)) = 99#64 from rfl,
          hrkGet 0 (by decide), hrkGet 1 (by decide), hrkGet 2 (by decide), hrkGet 3 (by decide)]
    · -- `mldsa44Pure seatPk (dgBytes msg) "DRGTOPRF/ISSUED/v4" seatSig`
      have hcsig := hcallSig hgt rfl
      have hr16 : cSig.toNat = 16 := rfl
      rw [hks, hr16, h₁₆, erp] at hcsig
      simp only [List.map_cons, List.map_nil, h1] at hcsig
      obtain ⟨_, hTr, hDec⟩ := hcsig hRoots
      have hctx : (strBytes "DRGTOPRF/ISSUED/v4").length = 18 := by decide
      refine ⟨by decide, hDec _ (by simp [dgBytes, leBytesN_length, hctx]) ?_⟩
      apply muBuf_bytes_eq_shakePad mem (V arenaPtr.id) _ _ 1 (.inl rfl) hTr
        (by simp [dgBytes, leBytesN_length, hctx])
        (by simp [dgBytes, leBytesN_length, hctx])
      intro k hk
      have hk9 : k < 9 := by omega
      have hs := hsameMu hgt k (by simp [lmuWs]; omega) (by rw [hmuExpLen]; omega)
      rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk9, ← List.getD_eq_getElem?_getD,
        hmuWs k (by omega), hmuTailPtr, Nat.mul_zero, Nat.zero_add] at hs
      simp only [hgt, ↓reduceIte] at hs
      have hptr : V arenaPtr.id + BitVec.ofNat 64 (aMu44 + 4) = V arenaPtr.id + w64 aMu44 + w64 4 := by
        simp only [BitVec.add_assoc, ← w64_add]; rfl
      rw [hptr, wd_shift] at hs
      change wd mem (V arenaPtr.id + w64 aMu44) (8 + k) = (muExp.done.map fun w => V w.id).getD k 0#64 at hs
      have hctx : (strBytes "DRGTOPRF/ISSUED/v4").length = 18 := by decide
      rw [hs, hmuExpOk.2.2.1, hmuExpLen,
        drop64_shakePad _ _ (by unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, MlDsaBook.shakeSqueeze_length]; decide)
          (by simp [dgBytes, leBytesN_length, hctx])]
      have hmsgEq : (⟨msg0, msg1, msg2, msg3⟩ : DW).v V = ⟨cs.getD 3 0#64, cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64⟩ :=
        Dg.ext em0 em1 em2 em3
      apply congrArg (fun bs => (bytesToWords bs).getD k 0#64)
      have hlen72 : (List.flatMap (SegW.bytesOf V)
          [SegW.bytes ([0, 18] ++ strBytes "DRGTOPRF/ISSUED/v4"),
           SegW.dw { a := msg0, b := msg1, c := msg2, d := msg3 },
           SegW.bytes ([0x1F] ++ List.replicate 18 0 ++ [0x80])]).length = 72 := by
        simp [SegW.bytesOf, dgBytes, leBytesN_length, hctx]
      rw [show 8 * 9 = 72 from rfl, List.take_of_length_le (by omega)]
      simp [SegW.bytesOf, hmsgEq, dgBytes, leBytesN_length, hctx, List.append_assoc]
  by_cases h0' : V rem'.id = 0#64
  · have hzero : (V rem'.id).toNat = 0 := hz_iff.1 h0'
    have hrem1 : a1.toNat = 1 := by omega
    have hmF : (V more.id).getLsbD 0 = false := by rw [hmore, maskOf_getLsbD_zero, h0']; rfl
    refine ⟨fun k hk hbit => ?_, by rw [hretDone hmF, hseen'Val, hrem1]; simp [popcountBits]⟩
    have hk0 : k = 0 := by omega
    subst hk0; simpa using hSeat0 hbit
  · have hmT : (V more.id).getLsbD 0 = true := by rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact h0'
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr19 : cReceiptLoop.toNat = 19 := rfl
    rw [hr19, h₁₉] at hrec
    simp only [receiptLoopC, vs, List.map_cons, List.map_nil,
      hsp', esp, hq', eqv, erp, em0, em1, em2, em3, ets] at hrec
    have hrec' := hrec h0' (by omega)
      (by change (V idx'.id).toNat + (V rem'.id).toNat ≤ 10; rw [hidx'Val]; omega)
      (by change (V seen'.id).toNat + (V rem'.id).toNat ≤ 10; rw [hseen'Val]; split <;> omega)
      (by change RootsOk mem (cs.getD 1 0#64); exact hRoots)
    change (∀ k, k < (V rem'.id).toNat →
        (cs.getD 0 0#64 >>> 1).getLsbD k = true →
          (V idx'.id).toNat + k < (cs.getD 9 0#64).toNat ∧
          ∃ seatArena : Word,
            let rk : Dg := ⟨wd mem (a0 + 2#64) (4 * k), wd mem (a0 + 2#64) (4 * k + 1),
                            wd mem (a0 + 2#64) (4 * k + 2), wd mem (a0 + 2#64) (4 * k + 3)⟩
            let seatPk := arrBytes mem seatArena 1312
            receiptKeyHash P seatPk = rk ∧
            mldsa44Pure seatPk (dgBytes ⟨cs.getD 3 0#64, cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64⟩)
              (strBytes "DRGTOPRF/ISSUED/v4") (signatureAt44 mem seatArena)) ∧
      (V ret.id).toNat = (V seen'.id).toNat + popcountBits (cs.getD 0 0#64 >>> 1) (V rem'.id).toNat at hrec'
    obtain ⟨hrecAll, hrecRet⟩ := hrec'
    refine ⟨fun k hk hbit => ?_, ?_⟩
    · cases k with
      | zero => simpa using hSeat0 hbit
      | succ k' =>
        have hbit' : (cs.getD 0 0#64 >>> 1).getLsbD k' = true := by
          rw [BitVec.getLsbD_ushiftRight]; simpa [show 1 + k' = k' + 1 by omega] using hbit
        obtain ⟨hlt, seatArena, hhash, hsig⟩ := hrecAll k' (by omega) hbit'
        rw [hidx'Val, show (cs.getD 8 0#64).toNat + 1 + k' = (cs.getD 8 0#64).toNat + (k' + 1) by omega] at hlt
        refine ⟨hlt, seatArena, ?_, hsig⟩
        have hwdShift : ∀ off, wd mem (a0 + 2#64) (4 * k' + off) = wd mem a0 (4 * (k' + 1) + off) := fun off => by
          rw [show (2#64 : Word) = w64 2 from rfl, wd_shift]; congr 1; omega
        have hwdShift0 : wd mem (a0 + 2#64) (4 * k') = wd mem a0 (4 * (k' + 1)) := by
          simpa using hwdShift 0
        simpa [hwdShift0, hwdShift 1, hwdShift 2, hwdShift 3] using hhash
    · rw [hrecRet, hseen'Val, hl]; simp [popcountBits]; omega

/-! ## Pure Authorization Verdict (`EditAuthOk`) -/

/-- Cryptographic authorization guarantee proved by `checkEditAuthM` for every
authenticated operation (`Register`, `EnqueueForced`, `DrainForced`, `Update`) across
modes `0` (`ScopedSecret`), `1` (`ScopedPublic`), and `2` (`GlobalHandle` with `DRGCER04`). -/
def EditAuthOk (P : Permutation) (mem : Heap) (mlDsaBase : Word) (roster : ReceiptRosterVal)
    (op mode : Word) (toprfKey stmt nameKey spubPath : D50) (oldOwnerPin : Dg) : Prop :=
  let pk := arrBytes mem mlDsaBase 1312
  let σ := signatureAt44 mem mlDsaBase
  (op = 3#64 →
    mldsa44Pure pk (d50Bytes stmt) (strBytes "DRGDIR/UPDATE/v3") σ ∧
    principalPin P pk = oldOwnerPin) ∧
  ((op = 0#64 ∨ op = 1#64 ∨ op = 2#64) → mode = 0#64 →
    mldsa44Pure pk (d50Bytes stmt) (strBytes "DRGNAME/SSEC/REGISTER/v3") σ ∧
    scopedSecretKey P pk = nameKey) ∧
  ((op = 0#64 ∨ op = 1#64 ∨ op = 2#64) → mode = 1#64 →
    mldsa44Pure pk (d50Bytes stmt) (strBytes "DRGNAME/SPUB/REGISTER/v3") σ ∧
    hashSpubKey P (principalPin P pk) spubPath = nameKey) ∧
  ((op = 0#64 ∨ op = 1#64 ∨ op = 2#64) → mode = 2#64 →
    mldsa44Pure pk (d50Bytes stmt) (strBytes "DRGNAME/GLOBAL/REGISTER/v1") σ ∧
    GlobalCertOk P mem roster toprfKey nameKey pk)

/-! ## Constant-Shape `checkEditAuthM` Program & `SemBWP` Soundness Proof -/

/-- Require every pair of wires in equal-length lists equal when `cond` holds. -/
def sameListWhenM (cond : W .mask) : List Wire → List Wire → SemM Unit
  | [], _ => pure ()
  | _, [] => pure ()
  | a :: as, b :: bs => do
    requireEqWhenM cond a b
    sameListWhenM cond as bs

theorem sameListWhenM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {cond : W .mask} (as bs : List Wire)
    (hc : cond.id < n) (ha : ∀ w ∈ as, w.id < n) (hb : ∀ w ∈ bs, w.id < n) (hlen : as.length = bs.length) :
    SemBWP mem sponge C V g true n es (sameListWhenM cond as bs) (fun _ m _ =>
      n ≤ m ∧ ((V cond.id).getLsbD 0 = true →
        ∀ i, i < as.length → V (as.getD i ⟨0⟩).id = V (bs.getD i ⟨0⟩).id)) := by
  induction as generalizing bs n es with
  | nil =>
    cases bs with
    | nil => unfold sameListWhenM; exact .pure fun _ _ _ => ⟨Nat.le_refl n, fun _ _ h => by cases h⟩
    | cons _ _ => cases hlen
  | cons a as ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs =>
      obtain ⟨ha1, ha2⟩ := List.forall_mem_cons.mp ha
      obtain ⟨hb1, hb2⟩ := List.forall_mem_cons.mp hb
      unfold sameListWhenM
      refine (requireEqWhenM_bwp hc ha1 hb1).step ?_
      intro _ _ _ _ ⟨_, heq0⟩
      refine (ih bs (by omega)
        (fun u hu => Nat.lt_of_lt_of_le (ha2 u hu) (by omega))
        (fun u hu => Nat.lt_of_lt_of_le (hb2 u hu) (by omega)) (by simpa using hlen)).weaken ?_
      intro _ _ _ _ ⟨_, hrest⟩
      refine ⟨by omega, fun ht i hi => ?_⟩
      cases i with
      | zero => exact heq0 ht
      | succ j => exact hrest ht j (by simpa using hi)

/-- Ordered list of all `45` pairs `(i, j)` with `0 ≤ i < j < 10`. -/
def distinctPairs10 : List (Fin 10 × Fin 10) :=
  (List.finRange 10).flatMap fun i =>
    (List.finRange 10).filterMap fun j => if i.val < j.val then some (i, j) else none

/-- Check pairwise distinctness of `rk[i]` and `rk[j]` whenever `cond` holds and `j < totalSeats`. -/
def checkDistinctPairsM (cond : W .mask) (totalSeats : Wire) (rk : Fin 10 → DW) :
    List (Fin 10 × Fin 10) → SemM Unit
  | [] => pure ()
  | (i, j) :: rest => do
    let cj ← constW (BitVec.ofNat 64 j.val)
    let active ← andW cond (← ltW cj totalSeats)
    requireWhenM active (← ~w (← eqD (rk i) (rk j)))
    checkDistinctPairsM cond totalSeats rk rest

theorem checkDistinctPairsM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {cond : W .mask} {totalSeats : Wire} {rk : Fin 10 → DW}
    (pairs : List (Fin 10 × Fin 10))
    (hc : cond.id < n) (hts : totalSeats.id < n) (hrk : ∀ i, (rk i).Lt n) :
    SemBWP mem sponge C V g true n es (checkDistinctPairsM cond totalSeats rk pairs) (fun _ m _ =>
      n ≤ m ∧ ((V cond.id).getLsbD 0 = true →
        ∀ p ∈ pairs, p.2.val < (V totalSeats.id).toNat → (rk p.1).v V ≠ (rk p.2).v V)) := by
  induction pairs generalizing n es with
  | nil => unfold checkDistinctPairsM; exact .pure fun _ _ _ => ⟨Nat.le_refl n, fun _ _ h => by cases h⟩
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    unfold checkDistinctPairsM
    bstep cj hcj; bstep ltw hltw; bstep act hact
    refine (eqD_bwp ((hrk i).mono (by omega)) ((hrk j).mono (by omega))).step ?_
    intro eqw _ _ _ ⟨_, beqw, heqw⟩
    bstep neqw hneqw
    refine (requireWhenM_bwp (by omega) (by omega)).step ?_
    intro _ _ _ _ ⟨_, hreq⟩
    refine (ih (by omega) (by omega) (fun k => (hrk k).mono (by omega))).weaken ?_
    intro _ _ _ _ ⟨_, hrest⟩
    refine ⟨by omega, fun hcond p' hp' hjlt => ?_⟩
    rcases List.mem_cons.mp hp' with rfl | hmem
    · have hactT : (V act.id).getLsbD 0 = true := by
        rw [hact, BitVec.getLsbD_and, hcond, hltw, maskOf_getLsbD_zero, hcj,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64)]
        simp [hjlt]
      have hneT := hreq hactT
      rw [hneqw, BitVec.getLsbD_not, heqw] at hneT
      intro heq; simp [heq] at hneT
    · exact hrest hcond p' hmem hjlt

private theorem lt_two_pow_of_bits {n k : Nat} (h : ∀ b, n.testBit b = true → b < k) : n < 2 ^ k :=
  Classical.byContradiction fun hge => by
    have hle : 2 ^ k ≤ n := Nat.le_of_not_lt hge
    have hpos : 0 < n / 2 ^ k := Nat.div_pos hle (Nat.two_pow_pos k)
    have hne : n / 2 ^ k ≠ 0 := by omega
    have hlog := Nat.testBit_log2 hne
    have htb : n.testBit (k + Nat.log2 (n / 2 ^ k)) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      simpa [Nat.testBit_eq_decide_div_mod_eq] using hlog
    have hlt := h (k + Nat.log2 (n / 2 ^ k)) htb
    omega

/-- Check ML-DSA-44 signature and bind 1,312-byte `pk` to `oldOwnerPin` / `nameKey` /
pinned `DRGCER04` threshold issuance receipt roster under `withGuard needsSig`. -/
def checkEditAuthM (op mode : Wire) (toprfKey stmt nameKey spubPath : Node) (oldOwnerPin : DW)
    (roster : ReceiptRosterW) (rkPtr rcptQ rcptArenaBase : Wire) (rcptDigest : DW)
    (rootsPtr mlDsaBase pkBufPtr pkOutPtr zero one : Wire) : SemM Unit := do
  let two ← constW 2#64
  let three ← constW 3#64
  let c10 ← constW 10#64
  let isReg ← eqW op zero
  let isEnq ← eqW op one
  let isDrain ← eqW op two
  let isUpd ← eqW op three
  let isRegEnqDrain ← orW (← orW isReg isEnq) isDrain
  let needsSig ← orW isRegEnqDrain isUpd
  let isSsecReg ← andW isRegEnqDrain (← eqW mode zero)
  let isSpubReg ← andW isRegEnqDrain (← eqW mode one)
  let isGlobReg ← andW isRegEnqDrain (← eqW mode two)
  let needsPin ← orW isUpd isSpubReg
  -- Pack expected `M'` head words for all 4 FIPS 204 contexts.
  let updSt ← packSegsM [.bytes ([0, 16] ++ strBytes "DRGDIR/UPDATE/v3"), .node stmt, .bytes [0x1F, 0, 0, 0x80]] zero
  let ssecSt ← packSegsM [.bytes ([0, 24] ++ strBytes "DRGNAME/SSEC/REGISTER/v3"), .node stmt, .bytes [0x1F, 0, 0, 0]] zero
  let spubSt ← packSegsM [.bytes ([0, 24] ++ strBytes "DRGNAME/SPUB/REGISTER/v3"), .node stmt, .bytes [0x1F, 0, 0, 0]] zero
  let globSt ← packSegsM [.bytes ([0, 26] ++ strBytes "DRGNAME/GLOBAL/REGISTER/v1"), .node stmt, .bytes [0x1F, 0]] zero
  -- Read `mu` words `8..33` (`13` cells at `mlDsaBase + aMu44 + 4`) and compare against active `M'`.
  let muTailPtr ← addKW mlDsaBase (BitVec.ofNat 64 (aMu44 + 4))
  let muWords ← cellsW muTailPtr 0 13
  sameListWhenM isUpd (muWords.take 9) updSt.done
  sameListWhenM isSsecReg (muWords.take 10) ssecSt.done
  sameListWhenM isSpubReg (muWords.take 10) spubSt.done
  sameListWhenM isGlobReg (muWords.take 10) globSt.done
  let stop ← constW 0x8000000000000000#64
  sameListWhenM isRegEnqDrain ((muWords.drop 10).take 15) (List.replicate 15 zero)
  requireEqWhenM isRegEnqDrain (muWords.getD 25 zero) stop
  -- Pack the 3 `pk` hash prefixes (`principal_pin` inner `42` B, `SSEC` `19` B, `DRGTOPRF/ISSUED/v4` `120` B).
  let mask8 ← constW 0xFF#64
  let qLo ← andW rcptQ mask8
  let qHi ← andW (← shrW rcptQ 8) mask8
  let pinPref ← packSegsM [.bytes (leBytesN 8 26#64 ++ strBytes "bushel.id.principal.key.v1" ++ leBytesN 8 1312#64)] zero
  let ssecPref ← packSegsM [.bytes (strBytes "DRGNAME/SSEC/KEY/v3")] zero
  let rcptPref ← packSegsM [
    .bytes (strBytes "DRGTOPRF/ISSUED/v4"), .node toprfKey, .byte qLo, .byte qHi, .node nameKey] zero
  -- Read prefix words `0..15` (`8` cells) and tail words `166..187` (`11` cells at `pkBufPtr + 83`) of `pkBufPtr`.
  let bufHead ← cellsW pkBufPtr 0 8
  let bufTail ← cellsW pkBufPtr 83 11
  sameListWhenM needsPin (bufHead.take 5) pinPref.done
  sameListWhenM isSsecReg (bufHead.take 2) ssecPref.done
  sameListWhenM isGlobReg (bufHead.take 15) rcptPref.done
  -- Compute active `cPkMatch` arguments: `(dstPtr, prevW, halfW, shift3W, shift0W)`.
  let dstPin ← addKW pkBufPtr 2#64
  let dstSsec ← addKW pkBufPtr 1#64
  let dstGlob ← addKW pkBufPtr 7#64
  let dst0 ← muxW needsPin dstPin dstSsec
  let dstPtr ← muxW isGlobReg dstGlob dst0
  let prevPin ← shlW pinPref.acc 48
  let prevSsec ← shlW ssecPref.acc 40
  let prev0 ← muxW needsPin prevPin prevSsec
  let prevW ← muxW isGlobReg zero prev0
  let yes ← constW 0xffffffffffffffff#64
  let halfW ← muxW isSsecReg zero yes
  let shift3W ← muxW needsPin zero yes
  let shift0W ← muxW isGlobReg yes zero
  let nMu ← muxW isUpd one two
  let pkBlocks ← muxW isGlobReg (← constW 11#64) c10
  -- Guarded calls to `cZeta`, `cSig`, `cPkMatch`, and `cTs12` (skipped on `AdvanceClock`).
  let kz ← constW cZeta
  let ks ← constW cSig
  let kp ← constW cPkMatch
  let kt ← constW cTs12
  let kr ← constW cReceiptLoop
  let c128 ← constW 128#64
  let c82 ← constW 82#64
  let pkTail ← withGuard needsSig (do
    let rFirst ← consReadW rootsPtr.toConsPtr
    requireEqW rFirst.1 one
    let _ ← callW kz rootsPtr zero [c128]
    let _ ← callW ks mlDsaBase rootsPtr [nMu]
    let tail ← callW kp mlDsaBase c82 [dstPtr, prevW, halfW, shift3W, shift0W]
    let _ ← callW kt pkBufPtr pkBlocks (List.replicate 25 zero ++ [zero, pkOutPtr])
    pure tail)
  -- Check `pkBufPtr` tail padding words.
  let pinTailExp ← orW pkTail (← constW 0x80000000001f0000#64)
  let s3TailExp ← orW pkTail (← constW 0x000000001f000000#64)
  let pad1f ← constW 0x1F#64
  -- Branch A (`needsPin`, 10 blocks): word 169 = `bufTail[3]` = `pinTailExp`.
  requireEqWhenM needsPin (bufTail.getD 3 zero) pinTailExp
  -- Branch B (`isSsecReg`, 10 blocks): word 166 = `bufTail[0]` = `s3TailExp`, words 167..168 = 0, word 169 = `stop`.
  requireEqWhenM isSsecReg (bufTail.getD 0 zero) s3TailExp
  requireEqWhenM isSsecReg (bufTail.getD 1 zero) zero
  requireEqWhenM isSsecReg (bufTail.getD 2 zero) zero
  requireEqWhenM isSsecReg (bufTail.getD 3 zero) stop
  -- Branch C (`isGlobReg`, 11 blocks): words 179..182 = `rcptDigest`, word 183 = `0x1F`, words 184..185 = 0, word 186 = `stop`.
  requireEqWhenM isGlobReg (bufTail.getD 13 zero) rcptDigest.a
  requireEqWhenM isGlobReg (bufTail.getD 14 zero) rcptDigest.b
  requireEqWhenM isGlobReg (bufTail.getD 15 zero) rcptDigest.c
  requireEqWhenM isGlobReg (bufTail.getD 16 zero) rcptDigest.d
  requireEqWhenM isGlobReg (bufTail.getD 17 zero) pad1f
  requireEqWhenM isGlobReg (bufTail.getD 18 zero) zero
  requireEqWhenM isGlobReg (bufTail.getD 19 zero) zero
  requireEqWhenM isGlobReg (bufTail.getD 20 zero) stop
  -- Read `pkDigest` / `receiptMsg` from `pkOutPtr + (if isGlobReg then 110 else 99)`.
  let outOff ← muxW isGlobReg (← constW 110#64) (← constW 99#64)
  let outAt ← addW pkOutPtr outOff
  let outWs ← cellsW outAt 0 4
  let mask16 ← constW 0xffff#64
  let pkDig : Node := ⟨⟨outWs.getD 0 zero, outWs.getD 1 zero, outWs.getD 2 zero, outWs.getD 3 zero⟩,
    outWs.getD 4 zero, outWs.getD 5 zero, ← andW (outWs.getD 6 zero) mask16⟩
  let pkPin ← hashPrincipalOuterM pkDig zero
  let pkClamped ← clampOpenDomainM pkDig
  let pkSpubKey ← hashSpubKeyM pkPin spubPath zero
  sameDWhenM isUpd pkPin oldOwnerPin
  sameNodeWhenM isSsecReg pkClamped nameKey
  sameNodeWhenM isSpubReg pkSpubKey nameKey
  -- Mode 2 (`isGlobReg`): verify pinned roster bounds, distinctness, `q < 2^10`, and `DRGCER04` receipt loop.
  requireLeWhenM isGlobReg two roster.threshold
  requireLeWhenM isGlobReg roster.threshold roster.totalSeats
  requireLeWhenM isGlobReg roster.totalSeats c10
  requireEqWhenM isGlobReg (← shrW rcptQ 10) zero
  checkDistinctPairsM isGlobReg roster.totalSeats roster.rk distinctPairs10
  let seenCount ← withGuard isGlobReg (do
    callW kr rkPtr c10
      [rcptQ, rootsPtr, rcptArenaBase,
       outWs.getD 0 zero, outWs.getD 1 zero, outWs.getD 2 zero, outWs.getD 3 zero,
       zero, zero, roster.totalSeats])
  requireLeWhenM isGlobReg roster.threshold seenCount

set_option maxHeartbeats 5000000 in
theorem checkEditAuthM_bwp {mem : Heap} {sponge : SpongeRel} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {C : SRec → Prop}
    (hZetaC : ∀ r : SRec, C r → r.region = cZeta → r.status = 0#64 → zetaC mem r.arg0 r.arg1 r.carry r.ret)
    (hSigC : ∀ r : SRec, C r → r.region = cSig → r.status = 0#64 → sig44C mem r.arg0 r.arg1 r.carry r.ret)
    (hPkC : ∀ r : SRec, C r → r.region = cPkMatch → r.status = 0#64 → pkShiftMatchC mem r.arg0 r.arg1 r.carry r.ret)
    (hTs12C : ∀ r : SRec, C r → r.region = cTs12 → r.status = 0#64 → ts12SpongeC P mem r.arg0 r.arg1 r.carry r.ret)
    (hRcptC : ∀ r : SRec, C r → r.region = cReceiptLoop → r.status = 0#64 → receiptLoopC P mem r.arg0 r.arg1 r.carry r.ret)
    {op mode : Wire} {toprfKey stmt nameKey spubPath : Node} {oldOwnerPin : DW}
    {roster : ReceiptRosterW} {rkPtr rcptQ rcptArenaBase : Wire} {rcptDigest : DW}
    {rootsPtr mlDsaBase pkBufPtr pkOutPtr zero one : Wire}
    (hop : op.id < n) (hmode : mode.id < n)
    (htop : toprfKey.Lt n) (hstmt : stmt.Lt n) (hname : nameKey.Lt n) (hspub : spubPath.Lt n)
    (hold : oldOwnerPin.Lt n) (hroster : roster.Lt n)
    (hrkPtr : rkPtr.id < n) (hrcptQ : rcptQ.id < n) (hrcptArena : rcptArenaBase.id < n) (hrcptDig : rcptDigest.Lt n)
    (hroots : rootsPtr.id < n) (hml : mlDsaBase.id < n)
    (hbuf : pkBufPtr.id < n) (hout : pkOutPtr.id < n)
    (hz : zero.id < n) (ho : one.id < n)
    (e0 : V zero.id = 0#64) (e1 : V one.id = 1#64)
    (hRkMem : ∀ i : Fin 10, (roster.rk i).v V =
      ⟨wd mem (V rkPtr.id) (4 * i.val), wd mem (V rkPtr.id) (4 * i.val + 1),
       wd mem (V rkPtr.id) (4 * i.val + 2), wd mem (V rkPtr.id) (4 * i.val + 3)⟩) :
    SemBWP mem sponge C V g true n es
      (checkEditAuthM op mode toprfKey stmt nameKey spubPath oldOwnerPin
        roster rkPtr rcptQ rcptArenaBase rcptDigest rootsPtr mlDsaBase pkBufPtr pkOutPtr zero one)
      (fun _ m _ => n ≤ m ∧
        EditAuthOk P mem (V mlDsaBase.id) (roster.val V) (V op.id) (V mode.id)
          (toprfKey.val V) (stmt.val V) (nameKey.val V) (spubPath.val V) (oldOwnerPin.v V)) := by
  have hrT := hroster.1; have hrN := hroster.2.1
  have ⟨hrdA, hrdB, hrdC, hrdD⟩ := hrcptDig
  unfold checkEditAuthM
  bstep two htwo; bstep three hthree; bstep c10 hc10
  bstep isReg hisReg; bstep isEnq hisEnq; bstep isDrain hisDrain; bstep isUpd hisUpd
  bstep isRegEnq hisRE; bstep isRegEnqDrain hisRED; bstep needsSig hneedsSig
  bstep mEq0 hm0; bstep isSsecReg hisSsec
  bstep mEq1 hm1; bstep isSpubReg hisSpub
  bstep mEq2 hm2; bstep isGlobReg hisGlob
  bstep needsPin hneedsPin
  -- Pack `M'` head words
  refine (packSegsM_bwp _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · exact hstmt.mono (by omega)
    · trivial) (by omega) e0).step ?_
  intro updSt _ _ _ ⟨_, bupdSt, hupdOk⟩
  refine (packSegsM_bwp _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · exact hstmt.mono (by omega)
    · trivial) (by omega) e0).step ?_
  intro ssecSt _ _ _ ⟨_, bssecSt, hssecOk⟩
  refine (packSegsM_bwp _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · exact hstmt.mono (by omega)
    · trivial) (by omega) e0).step ?_
  intro spubSt _ _ _ ⟨_, bspubSt, hspubOk⟩
  refine (packSegsM_bwp _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · exact hstmt.mono (by omega)
    · trivial) (by omega) e0).step ?_
  intro globSt _ _ _ ⟨_, bglobSt, hglobOk⟩
  have hupdLen : updSt.done.length = 9 := by
    have := hupdOk.2.1; have hc : (strBytes "DRGDIR/UPDATE/v3").length = 16 := by decide
    simp [SegW.bytesOf, d50Bytes_length, hc] at this; have := hupdOk.1; omega
  have hssecLen : ssecSt.done.length = 10 := by
    have := hssecOk.2.1; have hc : (strBytes "DRGNAME/SSEC/REGISTER/v3").length = 24 := by decide
    simp [SegW.bytesOf, d50Bytes_length, hc] at this; have := hssecOk.1; omega
  have hspubLen : spubSt.done.length = 10 := by
    have := hspubOk.2.1; have hc : (strBytes "DRGNAME/SPUB/REGISTER/v3").length = 24 := by decide
    simp [SegW.bytesOf, d50Bytes_length, hc] at this; have := hspubOk.1; omega
  have hglobLen : globSt.done.length = 10 := by
    have := hglobOk.2.1; have hc : (strBytes "DRGNAME/GLOBAL/REGISTER/v1").length = 26 := by decide
    simp [SegW.bytesOf, d50Bytes_length, hc] at this; have := hglobOk.1; omega
  -- Read `muWords` (`26` words at `mlDsaBase + aMu44 + 4`)
  bstep muTailPtr hmuTailPtr
  refine (bwp_cellsW (by omega) 13 0 (Nat.le_refl _)).step ?_
  intro muWords _ _ _ ⟨_, bmuW, lmuW, hmuW⟩
  refine (sameListWhenM_bwp (muWords.take 9) updSt.done (by omega)
    (fun u hu => bmuW u (List.mem_of_mem_take hu))
    (fun u hu => Nat.lt_of_lt_of_le (bupdSt.1 u hu) (by omega)) (by simp [lmuW, hupdLen])).step ?_
  intro _ _ _ _ ⟨_, hEqUpdM⟩
  refine (sameListWhenM_bwp (muWords.take 10) ssecSt.done (by omega)
    (fun u hu => Nat.lt_of_lt_of_le (bmuW u (List.mem_of_mem_take hu)) (by omega))
    (fun u hu => Nat.lt_of_lt_of_le (bssecSt.1 u hu) (by omega)) (by simp [lmuW, hssecLen])).step ?_
  intro _ _ _ _ ⟨_, hEqSsecM⟩
  refine (sameListWhenM_bwp (muWords.take 10) spubSt.done (by omega)
    (fun u hu => Nat.lt_of_lt_of_le (bmuW u (List.mem_of_mem_take hu)) (by omega))
    (fun u hu => Nat.lt_of_lt_of_le (bspubSt.1 u hu) (by omega)) (by simp [lmuW, hspubLen])).step ?_
  intro _ _ _ _ ⟨_, hEqSpubM⟩
  refine (sameListWhenM_bwp (muWords.take 10) globSt.done (by omega)
    (fun u hu => Nat.lt_of_lt_of_le (bmuW u (List.mem_of_mem_take hu)) (by omega))
    (fun u hu => Nat.lt_of_lt_of_le (bglobSt.1 u hu) (by omega)) (by simp [lmuW, hglobLen])).step ?_
  intro _ _ _ _ ⟨_, hEqGlobM⟩
  bstep stop hstop
  refine (sameListWhenM_bwp ((muWords.drop 10).take 15) (List.replicate 15 zero) (by omega)
    (fun u hu => Nat.lt_of_lt_of_le (bmuW u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) (by omega))
    (fun u hu => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hu; omega) (by simp [lmuW])).step ?_
  intro _ _ _ _ ⟨_, hEqMuZ⟩
  refine (requireEqWhenM_bwp (by omega) (by
    rw [List.getD_eq_getElem?_getD]; cases h : muWords[25]? with
    | none => simp only [Option.getD_none]; omega
    | some u => simp only [Option.getD_some]; exact Nat.lt_of_lt_of_le (bmuW u (List.mem_of_getElem? h)) (by omega)) (by omega)).step ?_
  intro _ _ _ _ ⟨_, hEqMuStop⟩
  -- Pack 3 `pk` prefixes
  bstep mask8 hmask8; bstep qLo hqLo; bstep qShr8 hqShr8; bstep qHi hqHi
  refine (packSegsM_bwp _ (fun s hs => by simp at hs; rcases hs with rfl; trivial) (by omega) e0).step ?_
  intro pinPref _ _ _ ⟨_, bpinP, hpinPOk⟩
  refine (packSegsM_bwp _ (fun s hs => by simp at hs; rcases hs with rfl; trivial) (by omega) e0).step ?_
  intro ssecPref _ _ _ ⟨_, bssecP, hssecPOk⟩
  refine (packSegsM_bwp _ (fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact htop.mono (by omega)
    · dsimp only [SegW.Lt]; omega
    · dsimp only [SegW.Lt]; omega
    · exact hname.mono (by omega)) (by omega) e0).step ?_
  intro rcptPref _ _ _ ⟨_, brcptP, hrcptPOk⟩
  have hpinPLen : pinPref.done.length = 5 ∧ pinPref.len = 2 := by
    have := hpinPOk.2.1; simp [SegW.bytesOf, len_pin_tag, leBytesN_length] at this; have := hpinPOk.1; omega
  have hssecPLen : ssecPref.done.length = 2 ∧ ssecPref.len = 3 := by
    have := hssecPOk.2.1; simp [SegW.bytesOf, len_ssec_key] at this; have := hssecPOk.1; omega
  have hrcptPLen : rcptPref.done.length = 15 ∧ rcptPref.len = 0 := by
    have := hrcptPOk.2.1; simp [SegW.bytesOf, len_rcpt_tag, d50Bytes_length, leBytesN_length] at this; have := hrcptPOk.1; omega
  -- Read `bufHead` (`16` words) and `bufTail` (`22` words at `pkBufPtr + 83`)
  refine (bwp_cellsW (by omega) 8 0 (Nat.le_refl _)).step ?_
  intro bufHead _ _ _ ⟨_, bHead, lHead, hHead⟩
  refine (bwp_cellsW (by omega) 11 83 (Nat.le_refl _)).step ?_
  intro bufTail nTail _ _ ⟨_, bTail, lTail, hTail⟩
  refine (sameListWhenM_bwp (bufHead.take 5) pinPref.done (by omega)
    (fun u hu => Nat.lt_of_lt_of_le (bHead u (List.mem_of_mem_take hu)) (by omega))
    (fun u hu => Nat.lt_of_lt_of_le (bpinP.1 u hu) (by omega)) (by simp [lHead, hpinPLen.1])).step ?_
  intro _ _ _ _ ⟨_, hBufPin⟩
  refine (sameListWhenM_bwp (bufHead.take 2) ssecPref.done (by omega)
    (fun u hu => Nat.lt_of_lt_of_le (bHead u (List.mem_of_mem_take hu)) (by omega))
    (fun u hu => Nat.lt_of_lt_of_le (bssecP.1 u hu) (by omega)) (by simp [lHead, hssecPLen.1])).step ?_
  intro _ _ _ _ ⟨_, hBufSsec⟩
  refine (sameListWhenM_bwp (bufHead.take 15) rcptPref.done (by omega)
    (fun u hu => Nat.lt_of_lt_of_le (bHead u (List.mem_of_mem_take hu)) (by omega))
    (fun u hu => Nat.lt_of_lt_of_le (brcptP.1 u hu) (by omega)) (by simp [lHead, hrcptPLen.1])).step ?_
  intro _ _ _ _ ⟨_, hBufRcpt⟩
  -- Compute `cPkMatch` args & `pkBlocks`
  bstep dstPin hdstPin; bstep dstSsec hdstSsec; bstep dstGlob hdstGlob
  bstep dst0 hdst0; bstep dstPtr hdstPtr
  have := bpinP.2; have := bssecP.2
  bstep prevPin hprevPin; bstep prevSsec hprevSsec
  bstep prev0 hprev0; bstep prevW hprevW
  bstep yes hyes; bstep halfW hhalfW; bstep shift3W hshift3W; bstep shift0W hshift0W
  bstep nMu hnMu; bstep c11 hc11; bstep pkBlocks hpkBlocks
  bstep kz hkz; bstep ks hks; bstep kp hkp; bstep kt hkt; bstep kr hkr; bstep c128 hc128; bstep c82 hc82
  -- Guarded calls block (`withGuard needsSig`)
  refine bwp_withGuard_bind (by omega) (fun gw _ _ _ _ => ?_)
  refine (bwp_consReadW (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro rFirst _ _ _ ⟨_, _, _, hrFirst, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hrFirstEq⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (fun u hu => by simp at hu; subst hu; omega)).step ?_
  intro _ _ _ _ ⟨_, _, hCallZeta, _⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (fun u hu => by simp at hu; subst hu; omega)).step ?_
  intro _ _ _ _ ⟨_, _, hCallSig, _⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro pkTail _ _ _ ⟨_, bpkTail, hCallPk, _⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (fun u hu => by
    rcases List.mem_append.mp hu with h1' | h2'
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h1'; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
      rcases h2' with rfl | rfl <;> omega)).step ?_
  intro _ _ _ _ ⟨_, _, hCallTs12, _⟩
  refine .pure fun _ _ _ => ?_
  -- Check `pkBufPtr` tail padding words
  have hTailGetLt : ∀ idx, ∀ m', nTail ≤ m' → (bufTail.getD idx zero).id < m' := fun idx m' hm' => by
    rw [List.getD_eq_getElem?_getD]; cases h : bufTail[idx]? with
    | none => simp only [Option.getD_none]; omega
    | some u => simp only [Option.getD_some]; exact Nat.lt_of_lt_of_le (bTail u (List.mem_of_getElem? h)) (by omega)
  bstep mPin hmPin; bstep pinTailExp hpinTailExp
  bstep mS3 hmS3; bstep s3TailExp hs3TailExp; bstep pad1f hpad1f
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 3 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTPin⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 0 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTS0⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 1 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTS1⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 2 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTS2⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 3 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTS3⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 13 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTG13⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 14 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTG14⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 15 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTG15⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 16 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTG16⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 17 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTG17⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 18 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTG18⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 19 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTG19⟩
  refine (requireEqWhenM_bwp (by omega) (hTailGetLt 20 _ (by omega)) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTG20⟩
  -- Read `pkDigest` / `receiptMsg` from `pkOutPtr + outOff` (`99` or `110`)
  bstep c110 hc110; bstep c99 hc99; bstep outOff houtOff; bstep outAt houtAt
  refine (bwp_cellsW (by omega) 4 0 (Nat.le_refl _)).step ?_
  intro outWs nOut _ _ ⟨_, boutW, loutW, houtW⟩
  bstep mask16 hmask16
  have houtGetLt : ∀ idx, ∀ m', nOut ≤ m' → (outWs.getD idx zero).id < m' := fun idx m' hm' => by
    rw [List.getD_eq_getElem?_getD]; cases h : outWs[idx]? with
    | none => simp only [Option.getD_none]; omega
    | some u => simp only [Option.getD_some]; exact Nat.lt_of_lt_of_le (boutW u (List.mem_of_getElem? h)) (by omega)
  refine (SemBWP.of_semWP (wp_andW (houtGetLt 6 _ (by omega)) (by omega))).step ?_
  intro digTop nDig _ _ ⟨_, bdigTop, _, hdigTop⟩
  let pkDig : Node := ⟨⟨outWs.getD 0 zero, outWs.getD 1 zero, outWs.getD 2 zero, outWs.getD 3 zero⟩,
    outWs.getD 4 zero, outWs.getD 5 zero, digTop⟩
  have bpkDig : pkDig.Lt nDig :=
    ⟨⟨houtGetLt 0 nDig (by omega), houtGetLt 1 nDig (by omega), houtGetLt 2 nDig (by omega), houtGetLt 3 nDig (by omega)⟩,
     houtGetLt 4 nDig (by omega), houtGetLt 5 nDig (by omega), bdigTop⟩
  refine (hashPrincipalOuterM_bwp hp hPlen bpkDig (by omega) e0).step ?_
  intro pkPin _ _ _ ⟨_, bpkPin, epkPin⟩
  refine (clampOpenDomainM_bwp (bpkDig.mono (by omega)) (by simp [pkDig, Node.val, hdigTop, hmask16]; exact canonical_and_ffff _)).step ?_
  intro pkClamped _ _ _ ⟨_, bpkClamped, epkClamped, _⟩
  refine (hashSpubKeyM_bwp hp hPlen (bpkPin.mono (by omega)) (hspub.mono (by omega)) (by omega) e0).step ?_
  intro pkSpubKey _ _ _ ⟨_, bpkSpub, epkSpub, _⟩
  refine (sameDWhenM_bwp (by omega) (bpkPin.mono (by omega)) (hold.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hMatchUpd⟩
  refine (sameNodeWhenM_bwp (by omega) (bpkClamped.mono (by omega)) (hname.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hMatchSsec⟩
  refine (sameNodeWhenM_bwp (by omega) (bpkSpub.mono (by omega)) (hname.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hMatchSpub⟩
  -- Mode 2 roster bounds, distinctness, `q >>> 10 == 0`, and `receiptLoopSrc` call
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, h2LeT⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hTLeN⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hNLe10⟩
  bstep qShr10 hqShr10
  refine (requireEqWhenM_bwp (by omega) (by omega) (by omega)).step ?_; intro _ _ _ _ ⟨_, hQHi0⟩
  refine (checkDistinctPairsM_bwp distinctPairs10 (by omega) (by omega) (fun i => (hroster.2.2 i).mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hDist⟩
  refine bwp_withGuard_bind (by omega) (fun gw _ _ _ _ => ?_)
  refine (bwp_callW (by omega) (by omega) (by omega) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact houtGetLt 0 _ (by omega)
    · exact houtGetLt 1 _ (by omega)
    · exact houtGetLt 2 _ (by omega)
    · exact houtGetLt 3 _ (by omega)
    · omega
    · omega
    · omega)).weaken ?_
  intro seenCount _ _ _ ⟨_, bseenC, hCallRcpt, _⟩
  refine (requireLeWhenM_bwp (by omega) (by omega) (by omega)).weaken ?_; intro _ _ _ _ ⟨_, hTLeSeen⟩
  -- Assemble `EditAuthOk` across all 4 branches!
  have hRegB : (V isReg.id).getLsbD 0 = decide (V op.id = 0#64) := by rw [hisReg, e0, maskOf_getLsbD_zero]
  have hEnqB : (V isEnq.id).getLsbD 0 = decide (V op.id = 1#64) := by rw [hisEnq, e1, maskOf_getLsbD_zero]
  have hDrainB : (V isDrain.id).getLsbD 0 = decide (V op.id = 2#64) := by rw [hisDrain, htwo, maskOf_getLsbD_zero]
  have hUpdB : (V isUpd.id).getLsbD 0 = decide (V op.id = 3#64) := by rw [hisUpd, hthree, maskOf_getLsbD_zero]
  have hREDB : (V isRegEnqDrain.id).getLsbD 0 = true ↔ V op.id = 0#64 ∨ V op.id = 1#64 ∨ V op.id = 2#64 := by
    rw [hisRED, BitVec.getLsbD_or, hisRE, BitVec.getLsbD_or, hRegB, hEnqB, hDrainB]; simp [Bool.or_eq_true, or_assoc]
  have hSsecB : (V isSsecReg.id).getLsbD 0 = true ↔ (V op.id = 0#64 ∨ V op.id = 1#64 ∨ V op.id = 2#64) ∧ V mode.id = 0#64 := by
    rw [hisSsec, BitVec.getLsbD_and, hm0, e0, maskOf_getLsbD_zero, Bool.and_eq_true, hREDB, decide_eq_true_eq]
  have hSpubB : (V isSpubReg.id).getLsbD 0 = true ↔ (V op.id = 0#64 ∨ V op.id = 1#64 ∨ V op.id = 2#64) ∧ V mode.id = 1#64 := by
    rw [hisSpub, BitVec.getLsbD_and, hm1, e1, maskOf_getLsbD_zero, Bool.and_eq_true, hREDB, decide_eq_true_eq]
  have hGlobB : (V isGlobReg.id).getLsbD 0 = true ↔ (V op.id = 0#64 ∨ V op.id = 1#64 ∨ V op.id = 2#64) ∧ V mode.id = 2#64 := by
    rw [hisGlob, BitVec.getLsbD_and, hm2, htwo, maskOf_getLsbD_zero, Bool.and_eq_true, hREDB, decide_eq_true_eq]
  have hPinB : (V needsPin.id).getLsbD 0 = true ↔ V op.id = 3#64 ∨ ((V op.id = 0#64 ∨ V op.id = 1#64 ∨ V op.id = 2#64) ∧ V mode.id = 1#64) := by
    rw [hneedsPin, BitVec.getLsbD_or, hUpdB, Bool.or_eq_true, hSpubB, decide_eq_true_eq]
  have hNSB : (V needsSig.id).getLsbD 0 = true ↔ V op.id = 0#64 ∨ V op.id = 1#64 ∨ V op.id = 2#64 ∨ V op.id = 3#64 := by
    rw [hneedsSig, BitVec.getLsbD_or, Bool.or_eq_true, hREDB, hUpdB, decide_eq_true_eq]
    constructor
    · rintro ((h | h | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · rintro (h | h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr h))
      · exact .inr h
  -- Common call extraction when `needsSig` holds
  have hCallsOf : (V needsSig.id).getLsbD 0 = true →
      RootsOk mem (V rootsPtr.id) ∧
      sig44C mem (V mlDsaBase.id) (V rootsPtr.id) [V nMu.id] 0#64 ∧
      pkShiftMatchC mem (V mlDsaBase.id) 82#64 [V dstPtr.id, V prevW.id, V halfW.id, V shift3W.id, V shift0W.id] (V pkTail.id) ∧
      ts12SpongeC P mem (V pkBufPtr.id) (V pkBlocks.id) (List.replicate 25 0#64 ++ [0#64, V pkOutPtr.id]) 0#64 := by
    intro hns
    have hgt : (true && (V needsSig.id).getLsbD 0) = true := by simp [hns]
    have hr0 : (mem (V rootsPtr.id)).1 = 1#64 := by
      have h1 := (hrFirst hgt).1.symm.trans ((hrFirstEq hgt).trans e1)
      simpa [W.toConsPtr] using h1
    have hzC := hZetaC _ (hCallZeta hgt) hkz rfl
    have hRoots : RootsOk mem (V rootsPtr.id) :=
      rootsOk_of_zetaC hr0 (by simpa [e0, hc128, zetaC] using hzC)
    have hsC := hSigC _ (hCallSig hgt) hks rfl
    have hpC := hPkC _ (hCallPk hgt) hkp rfl
    rw [hc82] at hpC
    have htC := hTs12C _ (hCallTs12 hgt) hkt rfl
    have hstList : (List.replicate 25 zero ++ [zero, pkOutPtr]).map (fun w => V w.id) =
        List.replicate 25 0#64 ++ [0#64, V pkOutPtr.id] := by simp [e0]
    rw [hstList] at htC
    exact ⟨hRoots, by simpa [sig44C] using hsC, by simpa [pkShiftMatchC] using hpC, by simpa [ts12SpongeC] using htC⟩
  -- Helper: extract `outWs[0..6]` from `ts12SpongeC`
  have hOutAtOf : ∀ (nBlocks : Nat) (msg : List UInt8),
      (nBlocks = 10 ∨ nBlocks = 11) →
      V pkBlocks.id = BitVec.ofNat 64 nBlocks →
      V outOff.id = BitVec.ofNat 64 (11 * (nBlocks - 1)) →
      ts12SpongeC P mem (V pkBufPtr.id) (V pkBlocks.id) (List.replicate 25 0#64 ++ [0#64, V pkOutPtr.id]) 0#64 →
      (List.range (17 * nBlocks)).map (fun i => wd mem (V pkBufPtr.id) i) =
        bytesToWords (ts12Pad 0x1F msg) →
      ∀ j, j < 7 → V (outWs.getD j zero).id = (ts12State P 0x1F msg).getD j 0#64 := by
    intro nBlocks msg hnB hpkBEq houtOffEq htC hBufEq j hj
    rw [hpkBEq] at htC
    have hnz : BitVec.ofNat 64 nBlocks ≠ 0#64 := by rcases hnB with rfl | rfl <;> decide
    have hrun := htC hnz
    have h25 : (List.replicate 25 (0#64 : Word) ++ [0#64, V pkOutPtr.id]).getD 25 0#64 = 0#64 := rfl
    have h26 : (List.replicate 25 (0#64 : Word) ++ [0#64, V pkOutPtr.id]).getD 26 0#64 = V pkOutPtr.id := rfl
    have hSt0 : (List.range 25).map (fun i => (List.replicate 25 (0#64 : Word) ++ [0#64, V pkOutPtr.id]).getD i 0#64) =
        List.replicate 25 0#64 := rfl
    have hnBT : (BitVec.ofNat 64 nBlocks).toNat = nBlocks := by rcases hnB with rfl | rfl <;> rfl
    rw [h25, h26, hSt0, hnBT] at hrun
    have hAbs := ts12SpongeRuns_eq_absorb nBlocks (List.replicate 25 0#64) (V pkBufPtr.id) false (V pkOutPtr.id) hrun (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hAbs
    rw [hBufEq] at hAbs
    have hj8 : j < outWs.length := by rw [loutW]; omega
    have h1 := houtW j (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj8, Option.getD_some]
    have h2 : V (outWs[j]'hj8).id = (MlDsaBook.vs V outWs).getD j 0#64 := by
      simp [MlDsaBook.vs, List.getD_eq_getElem?_getD, hj8]
    rw [h2, h1, houtAt, houtOffEq, Nat.mul_zero, Nat.zero_add, hAbs j (by omega)]
    rfl
  have hPkDigestOf : ∀ (nBlocks : Nat) (msg : List UInt8),
      (nBlocks = 10 ∨ nBlocks = 11) →
      V pkBlocks.id = BitVec.ofNat 64 nBlocks →
      V outOff.id = BitVec.ofNat 64 (11 * (nBlocks - 1)) →
      ts12SpongeC P mem (V pkBufPtr.id) (V pkBlocks.id) (List.replicate 25 0#64 ++ [0#64, V pkOutPtr.id]) 0#64 →
      (List.range (17 * nBlocks)).map (fun i => wd mem (V pkBufPtr.id) i) =
        bytesToWords (ts12Pad 0x1F msg) →
      pkDig.val V = ts12Perm50 P 0x1F msg := by
    intro nBlocks msg hnB hpkBEq houtOffEq htC hBufEq
    have ho := hOutAtOf nBlocks msg hnB hpkBEq houtOffEq htC hBufEq
    simp only [pkDig, Node.val, hdigTop, hmask16, ts12Perm50,
      ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide),
      ho 4 (by decide), ho 5 (by decide), ho 6 (by decide)]
  -- Helpers: extract `wd mem (V pkBufPtr.id) i` from `bufHead` / `bufTail`
  have hBufHeadAt : ∀ i, i < 16 → V (bufHead.getD i zero).id = wd mem (V pkBufPtr.id) i := by
    intro i hi
    have hiL : i < bufHead.length := by rw [lHead]; omega
    have h1 := hHead i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
    have : V (bufHead[i]'hiL).id = (MlDsaBook.vs V bufHead).getD i 0#64 := by
      simp [MlDsaBook.vs, List.getD_eq_getElem?_getD, hiL]
    simpa [Nat.mul_zero, Nat.zero_add] using this.trans h1
  have hBufTailAt : ∀ i, i < 22 → V (bufTail.getD i zero).id = wd mem (V pkBufPtr.id) (166 + i) := by
    intro i hi
    have hiL : i < bufTail.length := by rw [lTail]; omega
    have h1 := hTail i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
    have : V (bufTail[i]'hiL).id = (MlDsaBook.vs V bufTail).getD i 0#64 := by
      simp [MlDsaBook.vs, List.getD_eq_getElem?_getD, hiL]
    simpa using this.trans h1
  have hMuAt : ∀ i, i < 26 → V (muWords.getD i zero).id = wd mem (V mlDsaBase.id + w64 aMu44) (8 + i) := by
    intro i hi
    have hiL : i < muWords.length := by rw [lmuW]; omega
    have h1 := hmuW i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
    have : V (muWords[i]'hiL).id = (MlDsaBook.vs V muWords).getD i 0#64 := by
      simp [MlDsaBook.vs, List.getD_eq_getElem?_getD, hiL]
    rw [this, h1, hmuTailPtr, Nat.mul_zero, Nat.zero_add]
    have hptr : V mlDsaBase.id + BitVec.ofNat 64 (aMu44 + 4) = V mlDsaBase.id + w64 aMu44 + w64 4 := by
      simp only [BitVec.add_assoc, ← w64_add]; rfl
    rw [hptr, wd_shift]; simp only [↓reduceIte]
  have hPrevBytesOf : ∀ (pref : List UInt8) (st : PackSt) (k r : Nat)
      (hdk : st.done.length = k) (hsl : st.len = r) (_hr1 : 1 ≤ r) (_hr7 : r < 8) (hok : PackStOk V st pref)
      (j : Nat) (hj : j < r),
      wordByte (V st.acc.id <<< (64 - 8 * r)) (8 - r + j) = pref[8 * k + j]'(by have := hok.2.1; omega) := by
    intro pref st k r hdk hsl hr1 hr7 hok j hj
    have hplen : pref.length = 8 * k + r := by rw [hok.2.1, hdk, hsl]
    have hacc := hok.2.2.2; rw [hdk] at hacc
    have hdropLen : (pref.drop (8 * k)).length = r := by rw [List.length_drop]; omega
    have haccLt : (V st.acc.id).toNat < 2 ^ (8 * r) := by rw [hacc, ← hdropLen]; exact bytesNat_lt _
    have hbyteAt : ∀ (l : List UInt8) (idx : Nat) (hidx : idx < l.length),
        UInt8.ofNat ((bytesNat l / 2 ^ (8 * idx)) % 256) = l[idx]'hidx := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        intro idx hidx; cases idx with
        | zero => simp [bytesNat, Nat.mod_eq_of_lt x.toNat_lt]
        | succ idx' =>
          simp only [List.getElem_cons_succ, bytesNat, show 8 * (idx' + 1) = 8 + 8 * idx' by omega,
            Nat.pow_add, show (2 : Nat) ^ 8 = 256 by decide, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt x.toNat_lt, Nat.zero_add]
          exact ih idx' (by simp at hidx; omega)
    have hwb : wordByte (V st.acc.id <<< (64 - 8 * r)) (8 - r + j) = wordByte (V st.acc.id) j := by
      apply MlDsaBook.uint8_eq_of_testBit; intro b hb
      rw [testBit_wordByte _ _ b hb, testBit_wordByte _ _ b hb, BitVec.getLsbD_shiftLeft]
      simp [show 8 * (8 - r + j) + b < 64 by omega, show ¬ (8 * (8 - r + j) + b < 64 - 8 * r) by omega,
            show 8 * (8 - r + j) + b - (64 - 8 * r) = 8 * j + b by omega]
    have hstep := (uint8_ofNat_mod256 (bytesNat (pref.drop (8 * k)) / 2 ^ (8 * j))).symm.trans
      (hbyteAt (pref.drop (8 * k)) j (by omega))
    have hlhs : wordByte (V st.acc.id <<< (64 - 8 * r)) (8 - r + j) =
        UInt8.ofNat (bytesNat (pref.drop (8 * k)) / 2 ^ (8 * j)) := by
      rw [hwb]; unfold wordByte; rw [Nat.shiftRight_eq_div_pow, hacc]
    exact hlhs.trans (hstep.trans (by simp [List.getElem_drop]))
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · -- Branch 1: `Update` (`op = 3`)
    intro hop3
    have hUT : (V isUpd.id).getLsbD 0 = true := by rw [hUpdB, hop3]; decide
    have hREDF : (V isRegEnqDrain.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
      rcases hREDB.mp h with h0 | h1 | h2
      · rw [hop3] at h0; cases h0
      · rw [hop3] at h1; cases h1
      · rw [hop3] at h2; cases h2
    have hSsecF : (V isSsecReg.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
      have := hREDB.mpr (hSsecB.mp h).1; rw [hREDF] at this; cases this
    have hGlobF : (V isGlobReg.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
      have := hREDB.mpr (hGlobB.mp h).1; rw [hREDF] at this; cases this
    have hPinT : (V needsPin.id).getLsbD 0 = true := hPinB.mpr (.inl hop3)
    have hNST : (V needsSig.id).getLsbD 0 = true := hNSB.mpr (.inr (.inr (.inr hop3)))
    obtain ⟨hRoots, hSig, hPk, hTs⟩ := hCallsOf hNST
    have hnMu1 : V nMu.id = 1#64 := by rw [hnMu, hUT, e1]; rfl
    rw [hnMu1] at hSig
    obtain ⟨_, hTr, hDec⟩ := hSig hRoots
    have hSigOk : mldsa44Pure (arrBytes mem (V mlDsaBase.id) 1312) (d50Bytes (stmt.val V)) (strBytes "DRGDIR/UPDATE/v3")
        (signatureAt44 mem (V mlDsaBase.id)) := by
      refine ⟨by decide, hDec _ (by simp [len_upd_ctx, d50Bytes_length]) ?_⟩
      apply muBuf_bytes_eq_shakePad mem (V mlDsaBase.id) _ _ 1 (.inl rfl) hTr
        (by simp [len_upd_ctx, d50Bytes_length]) (by simp [len_upd_ctx, d50Bytes_length])
      intro k hk
      have hk9 : k < 9 := by omega
      have hEqk := hEqUpdM hUT k (by simp [lmuW]; omega)
      have hL : V ((muWords.take 9).getD k ⟨0⟩).id = wd mem (V mlDsaBase.id + w64 aMu44) (8 + k) := by
        rw [← hMuAt k (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hk9, List.getElem?_eq_getElem (by rw [lmuW]; omega)]
        rfl
      have hR : V (updSt.done.getD k ⟨0⟩).id = (updSt.done.map fun w => V w.id).getD k 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        have hkD : k < updSt.done.length := by omega
        simp [hkD]
      rw [hL, hR, hupdOk.2.2.1, hupdLen] at hEqk
      rw [hEqk, drop64_shakePad _ _ (by unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, MlDsaBook.shakeSqueeze_length]; decide)
        (by simp [len_upd_ctx, d50Bytes_length])]
      apply congrArg (fun bs => (bytesToWords bs).getD k 0#64)
      have hlen72 : (List.flatMap (SegW.bytesOf V)
          [SegW.bytes ([0, 16] ++ strBytes "DRGDIR/UPDATE/v3"), SegW.node stmt, SegW.bytes [0x1F, 0, 0, 0x80]]).length = 72 := by
        simp [SegW.bytesOf, len_upd_ctx, d50Bytes_length]
      rw [show 8 * 9 = 72 from rfl, List.take_of_length_le (by omega)]
      simp [SegW.bytesOf, len_upd_ctx, d50Bytes_length, List.append_assoc]
    refine ⟨hSigOk, ?_⟩
    have hDst : V dstPtr.id = V pkBufPtr.id + 2#64 := by rw [hdstPtr, hGlobF, hdst0, hPinT, hdstPin]; rfl
    have hPrev : V prevW.id = V pinPref.acc.id <<< 48 := by rw [hprevW, hGlobF, hprev0, hPinT, hprevPin]; rfl
    have hHalf : (V halfW.id).getLsbD 0 = true := by rw [hhalfW, hSsecF, hyes]; simp only [Bool.false_eq_true, ↓reduceIte]; decide
    have hS3 : (V shift3W.id).getLsbD 0 = false := by rw [hshift3W, hPinT, e0]; simp only [↓reduceIte]; decide
    have hS0 : (V shift0W.id).getLsbD 0 = false := by rw [hshift0W, hGlobF, e0]; simp only [Bool.false_eq_true, ↓reduceIte]; decide
    obtain ⟨hPkAll, hPkRet⟩ := hPk (by decide)
    have ⟨hg0, hg1, hg2, hg3, hg4⟩ := getD_list5 (V dstPtr.id) (V prevW.id) (V halfW.id) (V shift3W.id) (V shift0W.id) 0#64
    simp only [hg0, hg1, hg2, hg3, hg4] at hPkAll hPkRet
    simp only [hDst, hPrev, hHalf, hS3, hS0, ↓reduceIte, Bool.false_eq_true] at hPkAll hPkRet
    let pref := leBytesN 8 26#64 ++ strBytes "bushel.id.principal.key.v1" ++ leBytesN 8 1312#64
    have hBufEq : (List.range (17 * 10)).map (fun i => wd mem (V pkBufPtr.id) i) =
        bytesToWords (ts12Pad 0x1F (pref ++ arrBytes mem (V mlDsaBase.id) 1312)) := by
      apply pkBuf_words_eq_ts12Pad mem (V mlDsaBase.id) (V pkBufPtr.id) pref 5 2 10 (.inl rfl)
        (by simp [pref, len_pin_tag, leBytesN_length]) (by simp [pref, len_pin_tag, leBytesN_length])
        (by simp [pref, len_pin_tag, leBytesN_length])
      · intro i hi5
        have hEq := hBufPin hPinT i (by simp [lHead]; omega)
        have hL : V ((bufHead.take 5).getD i ⟨0⟩).id = wd mem (V pkBufPtr.id) i := by
          rw [← hBufHeadAt i (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hi5, List.getElem?_eq_getElem (by rw [lHead]; omega)]
          rfl
        have hR : V (pinPref.done.getD i ⟨0⟩).id = (pinPref.done.map fun w => V w.id).getD i 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          simp [show i < pinPref.done.length by omega]
        rw [hL, hR, hpinPOk.2.2.1, hpinPLen.1] at hEq
        simpa [pref, SegW.bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hEq
      · intro j hj2
        simpa [pref, SegW.bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
          hPrevBytesOf _ pinPref 5 2 hpinPLen.1 hpinPLen.2 (by decide) (by decide) hpinPOk j hj2
      · intro i hi164
        have h := hPkAll i (by simpa using hi164)
        rw [show (2#64 : Word) = w64 2 from rfl, wd_shift] at h
        simpa [show 2 * 2 + (i + 1) = 5 + i by omega] using h
      · have hT := hTPin hPinT
        rw [hBufTailAt 3 (by decide), hpinTailExp, hmPin, hPkRet] at hT
        simpa [BitVec.or_assoc, show (0x80000000001f0000#64 : Word) = (0x1F#64 <<< 16) ||| 0x8000000000000000#64 by decide] using hT
      · intro i h1 h2; omega
      · intro h; omega
    have hDigEq := hPkDigestOf 10 (pref ++ arrBytes mem (V mlDsaBase.id) 1312) (.inl rfl)
      (by rw [hpkBlocks, hGlobF, hc10]; rfl) (by rw [houtOff, hGlobF, hc99]; rfl) hTs hBufEq
    have hPinEq : pkPin.v V = principalPin P (arrBytes mem (V mlDsaBase.id) 1312) := by
      rw [epkPin, hDigEq]; unfold principalPin framedBytes
      simp [pref, len_pin_tag, MlDsaBook.arrBytes_length, List.append_assoc]
    exact hPinEq.symm.trans (hMatchUpd hUT)
  · -- Branch 2: `ScopedSecret` (`op ∈ {0, 1, 2}`, `mode = 0`)
    intro hred hm0eq
    have hSsecT : (V isSsecReg.id).getLsbD 0 = true := hSsecB.mpr ⟨hred, hm0eq⟩
    have hREDT : (V isRegEnqDrain.id).getLsbD 0 = true := hREDB.mpr hred
    have hUpdF : (V isUpd.id).getLsbD 0 = false := by rw [hUpdB]; rcases hred with h | h | h <;> rw [h] <;> decide
    have hGlobF : (V isGlobReg.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
      have := (hGlobB.mp h).2; rw [hm0eq] at this; cases this
    have hPinF : (V needsPin.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
      rcases hPinB.mp h with h3 | ⟨_, h1⟩
      · rcases hred with h0 | h1' | h2
        · rw [h3] at h0; cases h0
        · rw [h3] at h1'; cases h1'
        · rw [h3] at h2; cases h2
      · rw [hm0eq] at h1; cases h1
    have hNST : (V needsSig.id).getLsbD 0 = true := hNSB.mpr (by
      rcases hred with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h)))
    obtain ⟨hRoots, hSig, hPk, hTs⟩ := hCallsOf hNST
    have hnMu2 : V nMu.id = 2#64 := by rw [hnMu, hUpdF, htwo]; rfl
    rw [hnMu2] at hSig
    obtain ⟨_, hTr, hDec⟩ := hSig hRoots
    have hSigOk : mldsa44Pure (arrBytes mem (V mlDsaBase.id) 1312) (d50Bytes (stmt.val V)) (strBytes "DRGNAME/SSEC/REGISTER/v3")
        (signatureAt44 mem (V mlDsaBase.id)) := by
      refine ⟨by decide, hDec _ (by simp [len_ssec_ctx, d50Bytes_length]) ?_⟩
      apply muBuf_bytes_eq_shakePad mem (V mlDsaBase.id) _ _ 2 (.inr rfl) hTr
        (by simp [len_ssec_ctx, d50Bytes_length]) (by simp [len_ssec_ctx, d50Bytes_length])
      intro k hk
      have hk26 : k < 26 := by omega
      rw [drop64_shakePad _ _ (by unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, MlDsaBook.shakeSqueeze_length]; decide)
        (by simp [len_ssec_ctx, d50Bytes_length])]
      let L := List.flatMap (SegW.bytesOf V)
        [SegW.bytes ([0, 24] ++ strBytes "DRGNAME/SSEC/REGISTER/v3"), SegW.node stmt, SegW.bytes [0x1F, 0, 0, 0]]
      have hLlen : L.length = 80 := by simp [L, SegW.bytesOf, len_ssec_ctx, d50Bytes_length]
      have hRSplit : ([0, UInt8.ofNat (strBytes "DRGNAME/SSEC/REGISTER/v3").length] ++ strBytes "DRGNAME/SSEC/REGISTER/v3" ++
          d50Bytes (stmt.val V)) ++ [0x1F] ++
          List.replicate (134 - (64 + ([0, UInt8.ofNat (strBytes "DRGNAME/SSEC/REGISTER/v3").length] ++
            strBytes "DRGNAME/SSEC/REGISTER/v3" ++ d50Bytes (stmt.val V)).length) % 136) 0 ++ [0x80] =
          L ++ List.replicate 127 0 ++ [0x80] := by
        have h130 : 134 - (64 + ([0, UInt8.ofNat (strBytes "DRGNAME/SSEC/REGISTER/v3").length] ++
            strBytes "DRGNAME/SSEC/REGISTER/v3" ++ d50Bytes (stmt.val V)).length) % 136 = 130 := by
          simp [len_ssec_ctx, d50Bytes_length]
        rw [h130, show (List.replicate 130 (0 : UInt8)) = [0, 0, 0] ++ List.replicate 127 0 from rfl]
        simp [L, SegW.bytesOf, len_ssec_ctx, List.append_assoc]
      rw [hRSplit]
      by_cases hk10 : k < 10
      · have hEqk := hEqSsecM hSsecT k (by simp [lmuW]; omega)
        have hL : V ((muWords.take 10).getD k ⟨0⟩).id = wd mem (V mlDsaBase.id + w64 aMu44) (8 + k) := by
          rw [← hMuAt k hk26, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hk10, List.getElem?_eq_getElem (by rw [lmuW]; omega)]
          rfl
        have hR : V (ssecSt.done.getD k ⟨0⟩).id = (ssecSt.done.map fun w => V w.id).getD k 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; simp [show k < ssecSt.done.length by omega]
        rw [hL, hR, hssecOk.2.2.1, hssecLen] at hEqk; rw [hEqk]
        change (bytesToWords (L.take (8 * 10))).getD k 0#64 = _
        rw [show 8 * 10 = 80 from rfl, List.take_of_length_le (by omega)]
        apply word_eq_of_wordByte; intro j hj
        rw [wordByte_bytesToWords_getD L k j (by omega) (by omega) hj,
          wordByte_bytesToWords_getD _ k j (by simp [hLlen]) (by simp [hLlen]; omega) hj]
        rw [List.getElem_append_left (by simp [hLlen]; omega), List.getElem_append_left (by omega)]
      · by_cases hk25 : k < 25
        · have hEqZ := hEqMuZ hREDT (k - 10) (by simp [lmuW]; omega)
          have hL : V (((muWords.drop 10).take 15).getD (k - 10) ⟨0⟩).id = wd mem (V mlDsaBase.id + w64 aMu44) (8 + k) := by
            rw [← hMuAt k hk26, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 10 + (k - 10) = k by omega,
              List.getElem?_eq_getElem (by rw [lmuW]; omega)]
            rfl
          have hR : V ((List.replicate 15 zero).getD (k - 10) ⟨0⟩).id = 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
            simp only [show k - 10 < 15 by omega, ↓reduceIte, Option.getD_some, e0]
          rw [hL, hR] at hEqZ; rw [hEqZ]
          apply word_eq_of_wordByte; intro j hj
          rw [MlDsaBook.wordByte_zero, wordByte_bytesToWords_getD _ k j (by simp [hLlen]) (by simp [hLlen]; omega) hj]
          rw [List.getElem_append_left (by simp [hLlen]; omega),
            List.getElem_append_right (by omega), List.getElem_replicate]
        · have hkEq : k = 25 := by omega
          subst hkEq
          have hSt := (hEqMuStop hREDT).trans hstop
          rw [hMuAt 25 (by decide)] at hSt; rw [hSt]
          apply word_eq_of_wordByte; intro j hj
          rw [wordByte_bytesToWords_getD _ 25 j (by simp [hLlen]) (by simp [hLlen]) hj]
          by_cases hj7 : j = 7
          · subst hj7
            have hpreLen : (L ++ List.replicate 127 (0 : UInt8)).length = 207 := by simp [hLlen]
            rw [List.getElem_append_right (by omega)]
            simp only [hpreLen, show 8 * 25 + 7 - 207 = 0 by decide, List.getElem_cons_zero]; decide
          · rw [List.getElem_append_left (by simp [hLlen]; omega),
              List.getElem_append_right (by omega)]
            simp only [List.getElem_replicate]
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨hSigOk, ?_⟩
    have hDst : V dstPtr.id = V pkBufPtr.id + 1#64 := by rw [hdstPtr, hGlobF, hdst0, hPinF, hdstSsec]; rfl
    have hPrev : V prevW.id = V ssecPref.acc.id <<< 40 := by rw [hprevW, hGlobF, hprev0, hPinF, hprevSsec]; rfl
    have hHalf : (V halfW.id).getLsbD 0 = false := by rw [hhalfW, hSsecT, e0]; simp only [↓reduceIte]; decide
    have hS3 : (V shift3W.id).getLsbD 0 = true := by rw [hshift3W, hPinF, hyes]; simp only [Bool.false_eq_true, ↓reduceIte]; decide
    have hS0 : (V shift0W.id).getLsbD 0 = false := by rw [hshift0W, hGlobF, e0]; simp only [Bool.false_eq_true, ↓reduceIte]; decide
    obtain ⟨hPkAll, hPkRet⟩ := hPk (by decide)
    have ⟨hg0, hg1, hg2, hg3, hg4⟩ := getD_list5 (V dstPtr.id) (V prevW.id) (V halfW.id) (V shift3W.id) (V shift0W.id) 0#64
    simp only [hg0, hg1, hg2, hg3, hg4] at hPkAll hPkRet
    simp only [hDst, hPrev, hHalf, hS3, hS0, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hPkAll hPkRet
    let pref := strBytes "DRGNAME/SSEC/KEY/v3"
    have hBufEq : (List.range (17 * 10)).map (fun i => wd mem (V pkBufPtr.id) i) =
        bytesToWords (ts12Pad 0x1F (pref ++ arrBytes mem (V mlDsaBase.id) 1312)) := by
      apply pkBuf_words_eq_ts12Pad mem (V mlDsaBase.id) (V pkBufPtr.id) pref 2 3 10 (.inr rfl)
        (by simp [pref, len_ssec_key]) (by simp [pref, len_ssec_key]) (by simp [pref, len_ssec_key])
      · intro i hi2
        have hEq := hBufSsec hSsecT i (by simp [lHead]; omega)
        have hL : V ((bufHead.take 2).getD i ⟨0⟩).id = wd mem (V pkBufPtr.id) i := by
          rw [← hBufHeadAt i (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hi2, List.getElem?_eq_getElem (by rw [lHead]; omega)]
          rfl
        have hR : V (ssecPref.done.getD i ⟨0⟩).id = (ssecPref.done.map fun w => V w.id).getD i 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; simp [show i < ssecPref.done.length by omega]
        rw [hL, hR, hssecPOk.2.2.1, hssecPLen.1] at hEq
        simpa [pref, SegW.bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hEq
      · intro j hj3
        simpa [pref, SegW.bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
          hPrevBytesOf _ ssecPref 2 3 hssecPLen.1 hssecPLen.2 (by decide) (by decide) hssecPOk j hj3
      · intro i hi164
        have h := hPkAll i (by simpa using hi164)
        rw [show (1#64 : Word) = w64 1 from rfl, wd_shift] at h
        simpa [show 2 * 1 + i = 2 + i by omega] using h
      · have hT := hTS0 hSsecT
        rw [hBufTailAt 0 (by decide), hs3TailExp, hmS3, hPkRet] at hT
        simpa [show (0x000000001f000000#64 : Word) = 0x1F#64 <<< 24 by decide] using hT
      · intro i h1 h2
        have : i = 167 ∨ i = 168 := by omega
        rcases this with rfl | rfl
        · have h := (hTS1 hSsecT).trans e0; rwa [hBufTailAt 1 (by decide)] at h
        · have h := (hTS2 hSsecT).trans e0; rwa [hBufTailAt 2 (by decide)] at h
      · intro _; have h := (hTS3 hSsecT).trans hstop; rwa [hBufTailAt 3 (by decide)] at h
    have hDigEq := hPkDigestOf 10 (pref ++ arrBytes mem (V mlDsaBase.id) 1312) (.inl rfl)
      (by rw [hpkBlocks, hGlobF, hc10]; rfl) (by rw [houtOff, hGlobF, hc99]; rfl) hTs hBufEq
    have hClEq : pkClamped.val V = scopedSecretKey P (arrBytes mem (V mlDsaBase.id) 1312) := by
      rw [epkClamped, hDigEq]; rfl
    exact hClEq.symm.trans (hMatchSsec hSsecT)
  · -- Branch 3: `ScopedPublic` (`op ∈ {0, 1, 2}`, `mode = 1`)
    intro hred hm1eq
    have hSpubT : (V isSpubReg.id).getLsbD 0 = true := hSpubB.mpr ⟨hred, hm1eq⟩
    have hREDT : (V isRegEnqDrain.id).getLsbD 0 = true := hREDB.mpr hred
    have hUpdF : (V isUpd.id).getLsbD 0 = false := by rw [hUpdB]; rcases hred with h | h | h <;> rw [h] <;> decide
    have hSsecF : (V isSsecReg.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
      have := (hSsecB.mp h).2; rw [hm1eq] at this; cases this
    have hGlobF : (V isGlobReg.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
      have := (hGlobB.mp h).2; rw [hm1eq] at this; cases this
    have hPinT : (V needsPin.id).getLsbD 0 = true := hPinB.mpr (.inr ⟨hred, hm1eq⟩)
    have hNST : (V needsSig.id).getLsbD 0 = true := hNSB.mpr (by
      rcases hred with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h)))
    obtain ⟨hRoots, hSig, hPk, hTs⟩ := hCallsOf hNST
    have hnMu2 : V nMu.id = 2#64 := by rw [hnMu, hUpdF, htwo]; rfl
    rw [hnMu2] at hSig
    obtain ⟨_, hTr, hDec⟩ := hSig hRoots
    have hSigOk : mldsa44Pure (arrBytes mem (V mlDsaBase.id) 1312) (d50Bytes (stmt.val V)) (strBytes "DRGNAME/SPUB/REGISTER/v3")
        (signatureAt44 mem (V mlDsaBase.id)) := by
      refine ⟨by decide, hDec _ (by simp [len_spub_ctx, d50Bytes_length]) ?_⟩
      apply muBuf_bytes_eq_shakePad mem (V mlDsaBase.id) _ _ 2 (.inr rfl) hTr
        (by simp [len_spub_ctx, d50Bytes_length]) (by simp [len_spub_ctx, d50Bytes_length])
      intro k hk
      have hk26 : k < 26 := by omega
      rw [drop64_shakePad _ _ (by unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, MlDsaBook.shakeSqueeze_length]; decide)
        (by simp [len_spub_ctx, d50Bytes_length])]
      let L := List.flatMap (SegW.bytesOf V)
        [SegW.bytes ([0, 24] ++ strBytes "DRGNAME/SPUB/REGISTER/v3"), SegW.node stmt, SegW.bytes [0x1F, 0, 0, 0]]
      have hLlen : L.length = 80 := by simp [L, SegW.bytesOf, len_spub_ctx, d50Bytes_length]
      have hRSplit : ([0, UInt8.ofNat (strBytes "DRGNAME/SPUB/REGISTER/v3").length] ++ strBytes "DRGNAME/SPUB/REGISTER/v3" ++
          d50Bytes (stmt.val V)) ++ [0x1F] ++
          List.replicate (134 - (64 + ([0, UInt8.ofNat (strBytes "DRGNAME/SPUB/REGISTER/v3").length] ++
            strBytes "DRGNAME/SPUB/REGISTER/v3" ++ d50Bytes (stmt.val V)).length) % 136) 0 ++ [0x80] =
          L ++ List.replicate 127 0 ++ [0x80] := by
        have h130 : 134 - (64 + ([0, UInt8.ofNat (strBytes "DRGNAME/SPUB/REGISTER/v3").length] ++
            strBytes "DRGNAME/SPUB/REGISTER/v3" ++ d50Bytes (stmt.val V)).length) % 136 = 130 := by
          simp [len_spub_ctx, d50Bytes_length]
        rw [h130, show (List.replicate 130 (0 : UInt8)) = [0, 0, 0] ++ List.replicate 127 0 from rfl]
        simp [L, SegW.bytesOf, len_spub_ctx, List.append_assoc]
      rw [hRSplit]
      by_cases hk10 : k < 10
      · have hEqk := hEqSpubM hSpubT k (by simp [lmuW]; omega)
        have hL : V ((muWords.take 10).getD k ⟨0⟩).id = wd mem (V mlDsaBase.id + w64 aMu44) (8 + k) := by
          rw [← hMuAt k hk26, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hk10, List.getElem?_eq_getElem (by rw [lmuW]; omega)]
          rfl
        have hR : V (spubSt.done.getD k ⟨0⟩).id = (spubSt.done.map fun w => V w.id).getD k 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; simp [show k < spubSt.done.length by omega]
        rw [hL, hR, hspubOk.2.2.1, hspubLen] at hEqk; rw [hEqk]
        change (bytesToWords (L.take (8 * 10))).getD k 0#64 = _
        rw [show 8 * 10 = 80 from rfl, List.take_of_length_le (by omega)]
        apply word_eq_of_wordByte; intro j hj
        rw [wordByte_bytesToWords_getD L k j (by omega) (by omega) hj,
          wordByte_bytesToWords_getD _ k j (by simp [hLlen]) (by simp [hLlen]; omega) hj]
        rw [List.getElem_append_left (by simp [hLlen]; omega), List.getElem_append_left (by omega)]
      · by_cases hk25 : k < 25
        · have hEqZ := hEqMuZ hREDT (k - 10) (by simp [lmuW]; omega)
          have hL : V (((muWords.drop 10).take 15).getD (k - 10) ⟨0⟩).id = wd mem (V mlDsaBase.id + w64 aMu44) (8 + k) := by
            rw [← hMuAt k hk26, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 10 + (k - 10) = k by omega,
              List.getElem?_eq_getElem (by rw [lmuW]; omega)]
            rfl
          have hR : V ((List.replicate 15 zero).getD (k - 10) ⟨0⟩).id = 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
            simp only [show k - 10 < 15 by omega, ↓reduceIte, Option.getD_some, e0]
          rw [hL, hR] at hEqZ; rw [hEqZ]
          apply word_eq_of_wordByte; intro j hj
          rw [MlDsaBook.wordByte_zero, wordByte_bytesToWords_getD _ k j (by simp [hLlen]) (by simp [hLlen]; omega) hj]
          rw [List.getElem_append_left (by simp [hLlen]; omega),
            List.getElem_append_right (by omega), List.getElem_replicate]
        · have hkEq : k = 25 := by omega
          subst hkEq
          have hSt := (hEqMuStop hREDT).trans hstop
          rw [hMuAt 25 (by decide)] at hSt; rw [hSt]
          apply word_eq_of_wordByte; intro j hj
          rw [wordByte_bytesToWords_getD _ 25 j (by simp [hLlen]) (by simp [hLlen]) hj]
          by_cases hj7 : j = 7
          · subst hj7
            have hpreLen : (L ++ List.replicate 127 (0 : UInt8)).length = 207 := by simp [hLlen]
            rw [List.getElem_append_right (by omega)]
            simp only [hpreLen, show 8 * 25 + 7 - 207 = 0 by decide, List.getElem_cons_zero]; decide
          · rw [List.getElem_append_left (by simp [hLlen]; omega),
              List.getElem_append_right (by omega)]
            simp only [List.getElem_replicate]
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨hSigOk, ?_⟩
    have hDst : V dstPtr.id = V pkBufPtr.id + 2#64 := by rw [hdstPtr, hGlobF, hdst0, hPinT, hdstPin]; rfl
    have hPrev : V prevW.id = V pinPref.acc.id <<< 48 := by rw [hprevW, hGlobF, hprev0, hPinT, hprevPin]; rfl
    have hHalf : (V halfW.id).getLsbD 0 = true := by rw [hhalfW, hSsecF, hyes]; simp only [Bool.false_eq_true, ↓reduceIte]; decide
    have hS3 : (V shift3W.id).getLsbD 0 = false := by rw [hshift3W, hPinT, e0]; simp only [↓reduceIte]; decide
    have hS0 : (V shift0W.id).getLsbD 0 = false := by rw [hshift0W, hGlobF, e0]; simp only [Bool.false_eq_true, ↓reduceIte]; decide
    obtain ⟨hPkAll, hPkRet⟩ := hPk (by decide)
    have ⟨hg0, hg1, hg2, hg3, hg4⟩ := getD_list5 (V dstPtr.id) (V prevW.id) (V halfW.id) (V shift3W.id) (V shift0W.id) 0#64
    simp only [hg0, hg1, hg2, hg3, hg4] at hPkAll hPkRet
    simp only [hDst, hPrev, hHalf, hS3, hS0, ↓reduceIte, Bool.false_eq_true] at hPkAll hPkRet
    let pref := leBytesN 8 26#64 ++ strBytes "bushel.id.principal.key.v1" ++ leBytesN 8 1312#64
    have hBufEq : (List.range (17 * 10)).map (fun i => wd mem (V pkBufPtr.id) i) =
        bytesToWords (ts12Pad 0x1F (pref ++ arrBytes mem (V mlDsaBase.id) 1312)) := by
      apply pkBuf_words_eq_ts12Pad mem (V mlDsaBase.id) (V pkBufPtr.id) pref 5 2 10 (.inl rfl)
        (by simp [pref, len_pin_tag, leBytesN_length]) (by simp [pref, len_pin_tag, leBytesN_length])
        (by simp [pref, len_pin_tag, leBytesN_length])
      · intro i hi5
        have hEq := hBufPin hPinT i (by simp [lHead]; omega)
        have hL : V ((bufHead.take 5).getD i ⟨0⟩).id = wd mem (V pkBufPtr.id) i := by
          rw [← hBufHeadAt i (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hi5, List.getElem?_eq_getElem (by rw [lHead]; omega)]
          rfl
        have hR : V (pinPref.done.getD i ⟨0⟩).id = (pinPref.done.map fun w => V w.id).getD i 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          simp [show i < pinPref.done.length by omega]
        rw [hL, hR, hpinPOk.2.2.1, hpinPLen.1] at hEq
        simpa [pref, SegW.bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hEq
      · intro j hj2
        simpa [pref, SegW.bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
          hPrevBytesOf _ pinPref 5 2 hpinPLen.1 hpinPLen.2 (by decide) (by decide) hpinPOk j hj2
      · intro i hi164
        have h := hPkAll i (by simpa using hi164)
        rw [show (2#64 : Word) = w64 2 from rfl, wd_shift] at h
        simpa [show 2 * 2 + (i + 1) = 5 + i by omega] using h
      · have hT := hTPin hPinT
        rw [hBufTailAt 3 (by decide), hpinTailExp, hmPin, hPkRet] at hT
        simpa [BitVec.or_assoc, show (0x80000000001f0000#64 : Word) = (0x1F#64 <<< 16) ||| 0x8000000000000000#64 by decide] using hT
      · intro i h1 h2; omega
      · intro h; omega
    have hDigEq := hPkDigestOf 10 (pref ++ arrBytes mem (V mlDsaBase.id) 1312) (.inl rfl)
      (by rw [hpkBlocks, hGlobF, hc10]; rfl) (by rw [houtOff, hGlobF, hc99]; rfl) hTs hBufEq
    have hPinEq : pkPin.v V = principalPin P (arrBytes mem (V mlDsaBase.id) 1312) := by
      rw [epkPin, hDigEq]; unfold principalPin framedBytes
      simp [pref, len_pin_tag, MlDsaBook.arrBytes_length, List.append_assoc]
    have hKeyEq : pkSpubKey.val V = hashSpubKey P (principalPin P (arrBytes mem (V mlDsaBase.id) 1312)) (spubPath.val V) := by
      rw [epkSpub, hPinEq]
    exact hKeyEq.symm.trans (hMatchSpub hSpubT)
  · -- Branch 4: `GlobalHandle` (`op ∈ {0, 1, 2}`, `mode = 2`, `DRGCER04` threshold issuance certificate)
    intro hred hm2eq
    have hGlobT : (V isGlobReg.id).getLsbD 0 = true := hGlobB.mpr ⟨hred, hm2eq⟩
    have hREDT : (V isRegEnqDrain.id).getLsbD 0 = true := hREDB.mpr hred
    have hUpdF : (V isUpd.id).getLsbD 0 = false := by rw [hUpdB]; rcases hred with h | h | h <;> rw [h] <;> decide
    have hSsecF : (V isSsecReg.id).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => by
      have := (hSsecB.mp h).2; rw [hm2eq] at this; cases this
    have hNST : (V needsSig.id).getLsbD 0 = true := hNSB.mpr (by
      rcases hred with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h)))
    obtain ⟨hRoots, hSig, hPk, hTs⟩ := hCallsOf hNST
    have hnMu2 : V nMu.id = 2#64 := by rw [hnMu, hUpdF, htwo]; rfl
    rw [hnMu2] at hSig
    obtain ⟨_, hTr, hDec⟩ := hSig hRoots
    have hSigOk : mldsa44Pure (arrBytes mem (V mlDsaBase.id) 1312) (d50Bytes (stmt.val V)) (strBytes "DRGNAME/GLOBAL/REGISTER/v1")
        (signatureAt44 mem (V mlDsaBase.id)) := by
      refine ⟨by decide, hDec _ (by simp [len_glob_ctx, d50Bytes_length]) ?_⟩
      apply muBuf_bytes_eq_shakePad mem (V mlDsaBase.id) _ _ 2 (.inr rfl) hTr
        (by simp [len_glob_ctx, d50Bytes_length]) (by simp [len_glob_ctx, d50Bytes_length])
      intro k hk
      have hk26 : k < 26 := by omega
      rw [drop64_shakePad _ _ (by unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, MlDsaBook.shakeSqueeze_length]; decide)
        (by simp [len_glob_ctx, d50Bytes_length])]
      let L := List.flatMap (SegW.bytesOf V)
        [SegW.bytes ([0, 26] ++ strBytes "DRGNAME/GLOBAL/REGISTER/v1"), SegW.node stmt, SegW.bytes [0x1F, 0]]
      have hLlen : L.length = 80 := by simp [L, SegW.bytesOf, len_glob_ctx, d50Bytes_length]
      have hRSplit : ([0, UInt8.ofNat (strBytes "DRGNAME/GLOBAL/REGISTER/v1").length] ++ strBytes "DRGNAME/GLOBAL/REGISTER/v1" ++
          d50Bytes (stmt.val V)) ++ [0x1F] ++
          List.replicate (134 - (64 + ([0, UInt8.ofNat (strBytes "DRGNAME/GLOBAL/REGISTER/v1").length] ++
            strBytes "DRGNAME/GLOBAL/REGISTER/v1" ++ d50Bytes (stmt.val V)).length) % 136) 0 ++ [0x80] =
          L ++ List.replicate 127 0 ++ [0x80] := by
        have h128 : 134 - (64 + ([0, UInt8.ofNat (strBytes "DRGNAME/GLOBAL/REGISTER/v1").length] ++
            strBytes "DRGNAME/GLOBAL/REGISTER/v1" ++ d50Bytes (stmt.val V)).length) % 136 = 128 := by
          simp [len_glob_ctx, d50Bytes_length]
        rw [h128, show (List.replicate 128 (0 : UInt8)) = [0] ++ List.replicate 127 0 from rfl]
        simp [L, SegW.bytesOf, len_glob_ctx, List.append_assoc]
      rw [hRSplit]
      by_cases hk10 : k < 10
      · have hEqk := hEqGlobM hGlobT k (by simp [lmuW]; omega)
        have hL : V ((muWords.take 10).getD k ⟨0⟩).id = wd mem (V mlDsaBase.id + w64 aMu44) (8 + k) := by
          rw [← hMuAt k hk26, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hk10, List.getElem?_eq_getElem (by rw [lmuW]; omega)]
          rfl
        have hR : V (globSt.done.getD k ⟨0⟩).id = (globSt.done.map fun w => V w.id).getD k 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; simp [show k < globSt.done.length by omega]
        rw [hL, hR, hglobOk.2.2.1, hglobLen] at hEqk; rw [hEqk]
        change (bytesToWords (L.take (8 * 10))).getD k 0#64 = _
        rw [show 8 * 10 = 80 from rfl, List.take_of_length_le (by omega)]
        apply word_eq_of_wordByte; intro j hj
        rw [wordByte_bytesToWords_getD L k j (by omega) (by omega) hj,
          wordByte_bytesToWords_getD _ k j (by simp [hLlen]) (by simp [hLlen]; omega) hj]
        rw [List.getElem_append_left (by simp [hLlen]; omega), List.getElem_append_left (by omega)]
      · by_cases hk25 : k < 25
        · have hEqZ := hEqMuZ hREDT (k - 10) (by simp [lmuW]; omega)
          have hL : V (((muWords.drop 10).take 15).getD (k - 10) ⟨0⟩).id = wd mem (V mlDsaBase.id + w64 aMu44) (8 + k) := by
            rw [← hMuAt k hk26, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 10 + (k - 10) = k by omega,
              List.getElem?_eq_getElem (by rw [lmuW]; omega)]
            rfl
          have hR : V ((List.replicate 15 zero).getD (k - 10) ⟨0⟩).id = 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
            simp only [show k - 10 < 15 by omega, ↓reduceIte, Option.getD_some, e0]
          rw [hL, hR] at hEqZ; rw [hEqZ]
          apply word_eq_of_wordByte; intro j hj
          rw [MlDsaBook.wordByte_zero, wordByte_bytesToWords_getD _ k j (by simp [hLlen]) (by simp [hLlen]; omega) hj]
          rw [List.getElem_append_left (by simp [hLlen]; omega),
            List.getElem_append_right (by omega), List.getElem_replicate]
        · have hkEq : k = 25 := by omega
          subst hkEq
          have hSt := (hEqMuStop hREDT).trans hstop
          rw [hMuAt 25 (by decide)] at hSt; rw [hSt]
          apply word_eq_of_wordByte; intro j hj
          rw [wordByte_bytesToWords_getD _ 25 j (by simp [hLlen]) (by simp [hLlen]) hj]
          by_cases hj7 : j = 7
          · subst hj7
            have hpreLen : (L ++ List.replicate 127 (0 : UInt8)).length = 207 := by simp [hLlen]
            rw [List.getElem_append_right (by omega)]
            simp only [hpreLen, show 8 * 25 + 7 - 207 = 0 by decide, List.getElem_cons_zero]; decide
          · rw [List.getElem_append_left (by simp [hLlen]; omega),
              List.getElem_append_right (by omega)]
            simp only [List.getElem_replicate]
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨hSigOk, ?_⟩
    -- 1. Extract `outWs[0..3] = receiptMsg P toprfKey nameKey rcptQ pk rcptDigest`
    have hDst : V dstPtr.id = V pkBufPtr.id + 7#64 := by rw [hdstPtr, hGlobT, hdstGlob]; rfl
    have hHalf : (V halfW.id).getLsbD 0 = true := by rw [hhalfW, hSsecF, hyes]; simp only [Bool.false_eq_true, ↓reduceIte]; decide
    have hS0 : (V shift0W.id).getLsbD 0 = true := by rw [hshift0W, hGlobT, hyes]; simp only [↓reduceIte]; decide
    obtain ⟨hPkAll, _⟩ := hPk (by decide)
    have ⟨hg0, _, hg2, _, hg4⟩ := getD_list5 (V dstPtr.id) (V prevW.id) (V halfW.id) (V shift3W.id) (V shift0W.id) 0#64
    simp only [hg0, hg2, hg4] at hPkAll
    simp only [hDst, hHalf, hS0, ↓reduceIte] at hPkAll
    have hqSplit : leBytesN 1 (V qLo.id) ++ leBytesN 1 (V qHi.id) = leBytesN 2 (V rcptQ.id) := by
      have h1 : leBytesN 1 (V qLo.id) = leBytesN 1 (V rcptQ.id) := by
        rw [hqLo, hmask8]; unfold leBytesN
        simp [BitVec.toNat_and, and_255_mod]
      have h2 : leBytesN 1 (V qHi.id) = leBytesN 1 (V rcptQ.id >>> 8) := by
        rw [hqHi, hqShr8, hmask8]; unfold leBytesN
        simp [BitVec.toNat_and, and_255_mod]
      rw [h1, h2]; exact (leBytesN_split (a := 1) (b := 1) (V rcptQ.id)).symm
    let pref := strBytes "DRGTOPRF/ISSUED/v4" ++ d50Bytes (toprfKey.val V) ++ leBytesN 2 (V rcptQ.id) ++ d50Bytes (nameKey.val V)
    have hPrefSeg : [SegW.bytes (strBytes "DRGTOPRF/ISSUED/v4"), .node toprfKey, .byte qLo, .byte qHi, .node nameKey].flatMap (SegW.bytesOf V) = pref := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SegW.bytesOf, List.append_assoc, pref]
      rw [← List.append_assoc (leBytesN 1 (V qLo.id)), hqSplit]
    have hBufEq : (List.range (17 * 11)).map (fun i => wd mem (V pkBufPtr.id) i) =
        bytesToWords (ts12Pad 0x1F (pref ++ arrBytes mem (V mlDsaBase.id) 1312 ++ dgBytes (rcptDigest.v V))) := by
      apply receiptMsgBuf_words_eq_ts12Pad mem (V mlDsaBase.id) (V pkBufPtr.id) pref (rcptDigest.v V)
        (by simp [pref, len_rcpt_tag, d50Bytes_length, leBytesN_length])
      · intro i hi15
        have hEq := hBufRcpt hGlobT i (by simp [lHead]; omega)
        have hL : V ((bufHead.take 15).getD i ⟨0⟩).id = wd mem (V pkBufPtr.id) i := by
          rw [← hBufHeadAt i (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hi15, List.getElem?_eq_getElem (by rw [lHead]; omega)]
          rfl
        have hR : V (rcptPref.done.getD i ⟨0⟩).id = (rcptPref.done.map fun w => V w.id).getD i 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; simp [show i < rcptPref.done.length by omega]
        rw [hL, hR, hrcptPOk.2.2.1, hrcptPLen.1, hPrefSeg] at hEq
        simpa [List.take_of_length_le (by simp [pref, len_rcpt_tag, d50Bytes_length, leBytesN_length] : pref.length ≤ 8 * 15)] using hEq
      · intro i hi164
        have h := hPkAll i (by simpa using hi164)
        rw [show (7#64 : Word) = w64 7 from rfl, wd_shift] at h
        simpa [show 2 * 7 + (i + 1) = 15 + i by omega] using h
      · exact ⟨by have h := hTG13 hGlobT; rwa [hBufTailAt 13 (by decide)] at h,
               by have h := hTG14 hGlobT; rwa [hBufTailAt 14 (by decide)] at h,
               by have h := hTG15 hGlobT; rwa [hBufTailAt 15 (by decide)] at h,
               by have h := hTG16 hGlobT; rwa [hBufTailAt 16 (by decide)] at h⟩
      · exact ⟨by have h := (hTG17 hGlobT).trans hpad1f; rwa [hBufTailAt 17 (by decide)] at h,
               by have h := (hTG18 hGlobT).trans e0; rwa [hBufTailAt 18 (by decide)] at h,
               by have h := (hTG19 hGlobT).trans e0; rwa [hBufTailAt 19 (by decide)] at h,
               by have h := (hTG20 hGlobT).trans hstop; rwa [hBufTailAt 20 (by decide)] at h⟩
    have ho := hOutAtOf 11 (pref ++ arrBytes mem (V mlDsaBase.id) 1312 ++ dgBytes (rcptDigest.v V)) (.inr rfl)
      (by rw [hpkBlocks, hGlobT, hc11]; rfl) (by rw [houtOff, hGlobT, hc110]; rfl) hTs hBufEq
    have hRcptMsgEq : (⟨V (outWs.getD 0 zero).id, V (outWs.getD 1 zero).id,
        V (outWs.getD 2 zero).id, V (outWs.getD 3 zero).id⟩ : Dg) =
        receiptMsg P (toprfKey.val V) (nameKey.val V) (V rcptQ.id) (arrBytes mem (V mlDsaBase.id) 1312) (rcptDigest.v V) := by
      simp only [receiptMsg, ts12Perm32, pref, List.append_assoc,
        ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide)]
    -- 2. Extract roster bounds, distinctness, and `receiptLoopC` conclusions
    have h2T : 2 ≤ (V roster.threshold.id).toNat := by
      have h := h2LeT hGlobT; rw [htwo] at h; exact h
    have hTN : (V roster.threshold.id).toNat ≤ (V roster.totalSeats.id).toNat := hTLeN hGlobT
    have hN10 : (V roster.totalSeats.id).toNat ≤ 10 := by
      have h := hNLe10 hGlobT; rw [hc10] at h; exact h
    have hDistAll : ∀ i j : Fin 10, i.val < j.val → j.val < (V roster.totalSeats.id).toNat →
        (roster.rk i).v V ≠ (roster.rk j).v V := by
      intro i j hij hjN
      have hmem : (i, j) ∈ distinctPairs10 := by
        unfold distinctPairs10
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [hij]⟩⟩
      exact hDist hGlobT (i, j) hmem hjN
    have hgtG : (true && (V isGlobReg.id).getLsbD 0) = true := by simp [hGlobT]
    have hrc := hRcptC _ (hCallRcpt hgtG) hkr rfl
    rw [hc10] at hrc
    simp only [receiptLoopC, List.map_cons, List.map_nil, e0] at hrc
    have hrc' := hrc (by decide) (by decide)
      (by change (0#64 : Word).toNat + (10#64 : Word).toNat ≤ 10; decide)
      (by change (0#64 : Word).toNat + (10#64 : Word).toNat ≤ 10; decide)
      (by change RootsOk mem (V rootsPtr.id); exact hRoots)
    change (∀ k, k < (10#64 : Word).toNat →
        (V rcptQ.id).getLsbD k = true →
          (0#64 : Word).toNat + k < (V roster.totalSeats.id).toNat ∧
          ∃ seatArena : Word,
            let rk : Dg := ⟨wd mem (V rkPtr.id) (4 * k), wd mem (V rkPtr.id) (4 * k + 1),
                            wd mem (V rkPtr.id) (4 * k + 2), wd mem (V rkPtr.id) (4 * k + 3)⟩
            let seatPk := arrBytes mem seatArena 1312
            receiptKeyHash P seatPk = rk ∧
            mldsa44Pure seatPk (dgBytes ⟨V (outWs.getD 0 zero).id, V (outWs.getD 1 zero).id,
                                         V (outWs.getD 2 zero).id, V (outWs.getD 3 zero).id⟩)
              (strBytes "DRGTOPRF/ISSUED/v4") (signatureAt44 mem seatArena)) ∧
      (V seenCount.id).toNat = (0#64 : Word).toNat + popcountBits (V rcptQ.id) (10#64 : Word).toNat at hrc'
    obtain ⟨hSeats, hSeenEq⟩ := hrc'
    simp only [show (0#64 : Word).toNat = 0 from rfl, Nat.zero_add, show (10#64 : Word).toNat = 10 from rfl] at hSeats hSeenEq
    have hQLt1024 : (V rcptQ.id).toNat < 2 ^ 10 := by
      have h0 := (hQHi0 hGlobT).trans e0
      rw [hqShr10] at h0
      have hdiv : (V rcptQ.id).toNat / 2 ^ 10 = 0 := by
        have := congrArg BitVec.toNat h0
        simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this
      exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 10)).mp hdiv
    have hQLtPow : (V rcptQ.id).toNat < 2 ^ (V roster.totalSeats.id).toNat := by
      apply lt_two_pow_of_bits
      intro b hb
      by_cases hb10 : b < 10
      · have hlsb : (V rcptQ.id).getLsbD b = true := by rwa [← BitVec.testBit_toNat]
        exact (hSeats b hb10 hlsb).1
      · have hfalse : (V rcptQ.id).toNat.testBit b = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hQLt1024 (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hfalse] at hb; cases hb
    have hPopGe : (V roster.threshold.id).toNat ≤ popcountBits (V rcptQ.id) 10 := by
      have h := hTLeSeen hGlobT; omega
    refine ⟨h2T, hTN, hN10, hDistAll, V rcptQ.id, rcptDigest.v V, hQLtPow, hPopGe, fun i hiBit => ?_⟩
    obtain ⟨hlt, seatArena, hhash, hsig⟩ := hSeats i.val i.isLt hiBit
    refine ⟨hlt, seatArena, ?_, ?_⟩
    · dsimp only [ReceiptRosterW.val]; rw [hRkMem i]; exact hhash
    · rwa [hRcptMsgEq] at hsig

#assert_std_axioms receiptLoop_region sameListWhenM_bwp checkDistinctPairsM_bwp checkEditAuthM_bwp

end PanZk.Zkvm.SolanaSquared.DirectoryEditChild
