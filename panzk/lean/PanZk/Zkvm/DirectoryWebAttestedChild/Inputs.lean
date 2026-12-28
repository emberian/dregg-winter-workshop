-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Absorb
import PanZk.Zkvm.DirectoryWebAttestedChild.Challenge
import PanZk.Zkvm.DirectoryWebAttestedChild.Policy

/-! # Inputs to the two fixed-size response hashes

Read the secret from the advice words themselves, the session ID from
the quorum message, and the record count and tree root from header cells.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (leBytesN dgBytes keccakP12Perm)
open PanZk.Zkvm.MlDsaBook (wd wd_shift wordByte arrBytes arrBytes_length w64_add)
open PanZk.WitnessedCall (Bytes leWords toU8 wordBytes)
open PanZk.WitnessedCall.RecordBook (Secret32 bytesOfWords bytesOfWords_leWords4 toU8_bytesOfWords)
open PanZk.WitnessedCall.Quorum (padWith)
open PqTlsn.Spec.Wire (satsCommitment Core le)
open PqTlsn.Spec.Records (responseDomain)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def constantSlice (off n : Nat) : List UInt8 :=
  (List.range n).map fun i => wordByte (constWords.getD ((off+i)/8) 0#64) ((off+i)%8)

variable {m : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

theorem WebEntryFacts.constant (f : WebEntryFacts sp H Q m pre cfg ret v)
    (off n : Nat) (bytes : List UInt8) (h : off+n ≤ 448)
    (e : constantSlice off n = bytes) :
    regionBytes m (w64 cConst) (w64 off) n = bytes := by
  rw [← e]
  apply List.map_congr_left
  intro i hi
  have il := List.mem_range.mp hi
  have bound : (off+i)/8 < 2*nConstCells := by unfold nConstCells; omega
  rw [byteW, ← w64_add, show (w64 (off+i)).toNat = off+i by
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
  rw [← BitVec.zero_add (w64 cConst), wd_shift, f.consts _ bound]

theorem dgBytes_words (x : Dg) : dgBytes x = toU8 (x.words.flatMap wordBytes) := by
  have e (w : Word) : leBytesN 8 w = Dsig.Compiler.SlabKeccak.le8 w := by
    have eq : leBytesN 8 w = (List.range 8).map (Dsig.Compiler.SlabKeccak.byteOf w) := by
      apply List.ext_getElem (by simp [leBytesN])
      intro i _ _
      simp only [leBytesN, List.getElem_map, List.getElem_range, Dsig.Compiler.SlabKeccak.byteOf,
        PanZk.WitnessedCall.u8_mod]
    rw [eq]
    rfl
  change _ = toU8 (bytesOfWords x.words)
  rw [toU8_bytesOfWords]
  simp only [dgBytes, e, Dg.words, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem advice_secret {p : Word} {s : Bytes} (h : Secret32 s)
    (hw : (List.range 4).map (wd m p) = leWords 4 s) :
    arrBytes m p 32 = toU8 s := by
  rw [array32, dgBytes_words]
  exact congrArg toU8 (show bytesOfWords ((List.range 4).map (wd m p)) = s by
    rw [hw, bytesOfWords_leWords4 s h.1 h.2])

/-- The digest checked at offset 190 commits to the very secret the record
region used for the opening. -/
theorem WebEntryFacts.secret_digest (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hp : Book.IsPerm keccakP12Perm sp) {s : Bytes}
    (hs : Secret32 s) (hw : (List.range 4).map (wd m (v.x 69 + v.x 72)) = leWords 4 s) :
    satsCommitment (toU8 s) = arrBytes m (v.x 80 + 189#64) 32 := by
  obtain ⟨_, run⟩ := f.satsSponge
  have ln : (toU8 s).length = 32 := by simp [toU8, hs.1]
  have full : (PqTlsn.Spec.Wire.ascii "pqtlsn/sats" ++ toU8 s).length = 43 := by
    rw [List.length_append, ln]; rfl
  have eq := digest_of_pieces hb hp run f.satsPieces (PqTlsn.Spec.Wire.ascii "pqtlsn/sats" ++ toU8 s)
    (by rw [full]; rfl) (by decide)
  have addr : (v.x 80 + 189#64) + w64 (11 * ((1#64).toNat - 1)) = v.x 80 + 189#64 := BitVec.add_zero _
  rw [addr] at eq
  apply eq
  have dom := f.constant oSats 11 (PqTlsn.Spec.Wire.ascii "pqtlsn/sats") (by decide +kernel) (by decide +kernel)
  have start := f.constant oPadK 1 [1] (by decide +kernel) (by decide +kernel)
  have zeros := f.constant oZero 91 (List.replicate 91 0) (by decide +kernel) (by decide +kernel)
  have stop := f.constant (oPadK + 2) 1 [128] (by decide +kernel) (by decide +kernel)
  simp only [preimage, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change regionBytes m (w64 cConst) (w64 oSats) 11 ++
    (regionBytes m (v.x 69 + v.x 72) 0#64 32 ++
    (regionBytes m (w64 cConst) (w64 oPadK) 1 ++
    (regionBytes m (w64 cConst) (w64 oZero) 91 ++ regionBytes m (w64 cConst) (w64 (oPadK+2)) 1))) = _
  rw [dom, start, zeros, stop, regionBytes_zero (by decide), advice_secret hs hw, padWith, full]
  simp only [show 136 - 1 - 43 % 136 ≠ 0 by decide, ↓reduceIte, List.append_assoc]

private theorem session_id (m : Heap) (b : Word) :
    regionBytes m (b + 128#64) 39#64 32 =
      (Core.parse (arenaStatement (shifted m b))).sid := by
  have e : arenaStatement (shifted m b) = (arrBytes m (b + 128#64) 408).drop 21 := by
    simp only [arenaStatement, arrBytes, wd, shifted, BitVec.add_assoc]
  rw [e]
  change _ = (((arrBytes m (b + 128#64) 408).drop 21).drop 18).take 32
  rw [List.drop_drop]
  apply List.ext_getElem (by simp [regionBytes, arrBytes_length])
  intro i hi _
  have lt : i < 32 := by simpa [regionBytes] using hi
  simp only [regionBytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, arrBytes]
  have sum : (39#64 + w64 i).toNat = 39 + i := by
    rw [show (39#64 : Word) = w64 39 from rfl, ← w64_add, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [byteW, sum]

private theorem count_field (m : Heap) :
    regionBytes m 35#64 0#64 4 = le 4 (wd m 35#64 0).toNat := by
  rw [regionBytes_zero (by decide)]
  change [wordByte (wd m 35#64 0) 0, wordByte (wd m 35#64 0) 1,
    wordByte (wd m 35#64 0) 2, wordByte (wd m 35#64 0) 3] = _
  simp only [le, wordByte, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, PanZk.WitnessedCall.u8_mod]
  simp

theorem WebEntryFacts.release_digest (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords)
    (hp : Book.IsPerm keccakP12Perm sp) :
    let sid := (Core.parse (arenaStatement (shifted m (v.x 68)))).sid
    PqTlsn.Spec.Keccak.keccak256Sponge
      (responseDomain ++ sid ++ le 4 (v.x 70).toNat ++ toU8 ((v.blk 25).words.flatMap wordBytes)) =
        arrBytes m (v.x 80 + 200#64) 32 := by
  obtain ⟨_, run⟩ := f.respSponge
  have cnt : wd m 35#64 0 = v.x 70 := by rw [f.hdr 70 (by decide)]; rfl
  have root : regionBytes m 50#64 0#64 32 = toU8 ((v.blk 25).words.flatMap wordBytes) := by
    rw [regionBytes_zero (by decide), array32, ← dgBytes_words, WebVals.blk,
      f.hdr _ (by decide), f.hdr _ (by decide), f.hdr _ (by decide), f.hdr _ (by decide)]
    rfl
  let sid := (Core.parse (arenaStatement (shifted m (v.x 68)))).sid
  let msg := responseDomain ++ sid ++ le 4 (v.x 70).toNat ++ toU8 ((v.blk 25).words.flatMap wordBytes)
  have sl : sid.length = 32 := by
    change (PqTlsn.Spec.Wire.slice _ 18 32).length = 32
    simp [PqTlsn.Spec.Wire.slice, arenaStatement, arrBytes_length]
  have full : msg.length = 82 := by
    simp only [msg, List.length_append, sl, PqTlsn.Spec.Wire.le_length, ← dgBytes_words,
      DirectoryEditChild.dgBytes_length]
    rfl
  have eq := digest_of_pieces hb hp run f.respPieces msg (by rw [full]; rfl) (by decide)
  have addr : (v.x 80 + 200#64) + w64 (11 * ((1#64).toNat - 1)) = v.x 80 + 200#64 := BitVec.add_zero _
  rw [addr] at eq
  apply eq
  have dom := f.constant oResp 14 responseDomain (by decide +kernel) (by decide +kernel)
  have start := f.constant oPadK 1 [1] (by decide +kernel) (by decide +kernel)
  have zeros := f.constant oZero 52 (List.replicate 52 0) (by decide +kernel) (by decide +kernel)
  have stop := f.constant (oPadK + 2) 1 [128] (by decide +kernel) (by decide +kernel)
  simp only [preimage, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change regionBytes m (w64 cConst) (w64 oResp) 14 ++
    (regionBytes m (v.x 68 + 128#64) 39#64 32 ++ (regionBytes m 35#64 0#64 4 ++
    (regionBytes m 50#64 0#64 32 ++ (regionBytes m (w64 cConst) (w64 oPadK) 1 ++
    (regionBytes m (w64 cConst) (w64 oZero) 52 ++ regionBytes m (w64 cConst) (w64 (oPadK+2)) 1))))) = _
  rw [dom, session_id, count_field, cnt, root, start, zeros, stop, padWith, full]
  simp only [msg, sid, show 136 - 1 - 82 % 136 ≠ 0 by decide, ↓reduceIte, List.append_assoc]

#assert_std_axioms WebEntryFacts.constant advice_secret WebEntryFacts.secret_digest WebEntryFacts.release_digest
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
