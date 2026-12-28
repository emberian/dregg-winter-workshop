-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreeSpec

/-! # The record leaf of the response tree

Thread the fixed record pointer through the inner tree. The chunk checks
supply the exact padded ciphertext required by the opener, while the
commitment uses only the unpadded part.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Tree

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.MlDsaBook
open PanZk.WitnessedCall (Bytes toU8 leBytes ByteRange)
open PanZk.WitnessedCall.Text (streamBytes streamBytes_add streamBytes_cell streamBytes_byteRange)
open PanZk.WitnessedCall.RecordBook (ctCells RecordAt ctLenOf nextRec hdrWord ctPadded rec_parts
  leBytes_length leBytes_byteRange leNat_leBytes)
open PqTlsn.Spec.Records (mth headerLeaf chunkLeaf chunks64 recordRoot)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

private theorem stream64 (m : Heap) (p : Word) (j k : Nat) :
    streamBytes m (p + w64 (4*j) + 1) 0 (64 + k) =
      streamBytes m (p + w64 (4*j) + 1) 0 64 ++
      streamBytes m (p + w64 (4*(j+1)) + 1) 0 k := by
  rw [streamBytes_add, Nat.zero_add, streamBytes_cell m _ 64 k]
  change _ ++ streamBytes m (p + w64 (4*j) + 1 + w64 4) 0 k = _
  rw [show 4 * (j + 1) = 4 * j + 4 by omega, w64_add, ← BitVec.add_assoc p (w64 (4*j)),
    BitVec.add_assoc (p + _) 1, BitVec.add_comm (1 : Word) (w64 4), BitVec.add_assoc (p + _) (w64 4)]

private theorem streamLen (m : Heap) (p : Word) (k : Nat) :
    (streamBytes m p 0 k).length = k := by simp [streamBytes]

private theorem chunkList {m : Heap} {p q r len : Word} {j : Nat} {ds : List Digest}
    (s : Span (Data m r len) (j+1) p q ds)
    (cnt : j + ds.length = (len.toNat + 63) / 64) :
    let a := p + w64 (4*j) + 1
    let k := len.toNat - 64*j
    let ct := streamBytes m a 0 k
    let cs := chunks64 (toU8 ct)
    streamBytes m a 0 (64*ds.length) = ct ++ List.replicate (64*ds.length-k) 0 ∧
    cs.length = ds.length ∧
    ds = (List.range' j ds.length).zipWith (fun b c => chunkLeaf r.toNat b c) cs := by
  induction ds generalizing p j with
  | nil =>
    dsimp only [List.length_nil] at cnt
    rw [show len.toNat - 64*j = 0 by omega]
    simp [streamBytes, toU8, chunks64]
  | cons d ds ih =>
    cases s with
    | @cons _ _ mid _ _ _ h tail =>
      obtain ⟨he, pad, hash⟩ := h
      subst mid
      dsimp only [List.length_cons] at cnt ⊢
      cases ds with
      | nil =>
        rw [List.length_nil] at cnt
        have hk : len.toNat - 64*j ≤ 64 := by omega
        rw [Nat.min_eq_right hk] at pad hash
        refine ⟨pad, ?_⟩
        let ct := streamBytes m (p + w64 (4*j) + 1) 0 (len.toNat - 64*j)
        have l : (toU8 ct).length = len.toNat - 64*j := by simp [ct, toU8, streamLen]
        have c : chunks64 (toU8 ct) = [toU8 ct] := by
          rw [chunks64, ite_eq_left (by omega), ite_eq_right (fun z => by rw [z, List.length_nil] at l; omega)]
        rw [show chunks64 (toU8 (streamBytes m (p + w64 (4*j) + 1) 0 (len.toNat - 64*j))) = _ from c, hash]
        exact ⟨rfl, by rw [List.range'_succ] <;> rfl⟩
      | cons e es =>
        rw [List.length_cons] at cnt
        have hk : 64 < len.toNat - 64*j := by omega
        rw [Nat.min_eq_left (by omega)] at hash
        obtain ⟨padded, sized, zipped⟩ := ih (j := j+1) tail (by rw [List.length_cons]; omega)
        let k := len.toNat - 64*(j+1)
        have dec : len.toNat - 64*j = 64 + k := by unfold k; omega
        have hcs (a : Word) :
            chunks64 (toU8 (streamBytes m a 0 (64+k))) =
              toU8 (streamBytes m a 0 64) :: chunks64 (toU8 (streamBytes m a 64 k)) := by
          rw [chunks64, ite_eq_right (by simp only [toU8, List.length_map, streamLen]; omega),
            streamBytes_add, Nat.zero_add, toU8, List.map_append]
          have l : ((streamBytes m a 0 64).map UInt8.ofNat).length = 64 := by rw [List.length_map, streamLen]
          rw [List.take_left' l, List.drop_left' l]; rfl
        rw [dec]
        constructor
        · rw [show 64*((e :: es).length+1) = 64 + 64*(e :: es).length by omega, stream64, stream64, padded,
            List.append_assoc, Nat.add_sub_add_left]
        · rw [hcs, streamBytes_cell m _ 64 k]
          have addr : p + w64 (4*j) + 1 + w64 4 = p + w64 (4*(j+1)) + 1 := by
            rw [show 4 * (j + 1) = 4 * j + 4 by omega, w64_add, ← BitVec.add_assoc p (w64 (4*j)),
              BitVec.add_assoc (p + _) 1, BitVec.add_comm (1 : Word) (w64 4), BitVec.add_assoc (p + _) (w64 4)]
          change (_ :: chunks64 (toU8 (streamBytes m (_ + w64 4) 0 k))).length = _ ∧
            _ = List.zipWith _ _ (_ :: chunks64 (toU8 (streamBytes m (_ + w64 4) 0 k)))
          rw [addr, List.length_cons, sized, List.range'_succ, List.zipWith_cons_cons]
          exact ⟨rfl, by rw [hash, ← zipped]⟩

private theorem splitHeader {rec : Bytes} (head : Header rec) (lo : 21 < rec.length)
    (hi : rec.length ≤ 16645) :
    PqTlsn.Spec.Records.split (toU8 rec) =
      some (toU8 (rec.take 5), toU8 ((rec.drop 5).take (ctLenOf rec)), toU8 (rec.drop (rec.length-16))) := by
  have five : (toU8 rec).take 5 =
      [23,3,3, UInt8.ofNat ((rec.length-5)/256), UInt8.ofNat ((rec.length-5)%256)] := by
    rw [toU8, ← List.map_take, head]; rfl
  have at3 : (toU8 rec).getD 3 0 = UInt8.ofNat ((rec.length-5)/256) := by
    have x := congrArg (fun l : List UInt8 => l.getD 3 0) five
    rw [List.getD_eq_getElem?_getD]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 3 < 5 by decide)] at x
    exact x
  have at4 : (toU8 rec).getD 4 0 = UInt8.ofNat ((rec.length-5)%256) := by
    have x := congrArg (fun l : List UInt8 => l.getD 4 0) five
    rw [List.getD_eq_getElem?_getD]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 4 < 5 by decide)] at x
    exact x
  have size : 256 * ((toU8 rec).getD 3 0).toNat + ((toU8 rec).getD 4 0).toNat = rec.length - 5 := by
    rw [at3, at4, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    omega
  have pref : ((toU8 rec).take 5).take 3 = [23,3,3] := by rw [five]; rfl
  unfold PqTlsn.Spec.Records.split
  dsimp only
  rw [size, show (toU8 rec).length = rec.length by simp [toU8], ite_eq_left
    ⟨by omega, pref, rfl, by unfold PqTlsn.Spec.Records.maxPayload; omega,
     by unfold PqTlsn.Spec.Records.tagLen; omega⟩]
  simp only [PqTlsn.Spec.Records.tagLen, toU8, List.map_take, List.map_drop, ctLenOf, Nat.sub_sub]

theorem fromData {m : Heap} {p q r len : Word} {ds : List Digest}
    (s : Span (Data m r len) 0 p q ds) (cnt : ds.length = (len.toNat + 63) / 64 + 1)
    (lo : 1 ≤ len.toNat) (hi : len.toNat ≤ 16624) (h : (m p).2 = len) :
    ∃ rec, RecordAt m p rec ∧ ctLenOf rec = len.toNat ∧
      (Header rec → recordRoot r.toNat (toU8 rec) = some (mth ds)) := by
  cases s with
  | nil => simp at cnt
  | @cons _ _ mid _ d ds head tail =>
    obtain ⟨he, width, dh⟩ := head
    subst mid
    rw [List.length_cons, Nat.succ.injEq] at cnt
    obtain ⟨pad, clen, chunks⟩ := chunkList (j := 0) tail (by omega)
    simp only [Nat.mul_zero, Nat.sub_zero, show w64 0 = 0#64 from rfl, BitVec.add_zero] at pad clen chunks
    let hd := leBytes 5 (m p).1.toNat
    let ct := streamBytes m (p + 1) 0 len.toNat
    let tag := streamBytes m (p + 1 + w64 (ctCells len.toNat)) 0 16
    have lh : hd.length = 5 := leBytes_length ..
    have lc : ct.length = len.toNat := streamLen ..
    have lt : tag.length = 16 := streamLen ..
    obtain ⟨lr, lct, take5, drop5, sl, tg⟩ := rec_parts hd ct tag lh lt
    rw [lc] at lr lct sl
    refine ⟨hd ++ ct ++ tag, ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩, lct, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact leBytes_byteRange _ _ b hb
        · exact streamBytes_byteRange _ _ _ _ b hb
      · exact streamBytes_byteRange _ _ _ _ b hb
    · rw [hdrWord, take5, lct, BitVec.ofNat_toNat, show PanZk.WitnessedCall.leNat hd = (m p).1.toNat by
        unfold hd; rw [leNat_leBytes, Nat.mod_eq_of_lt width], BitVec.ofNat_toNat, ← h]
      <;> rfl
    · rw [ctPadded, lct, sl]
      dsimp only
      rw [lc, show 16 * ctCells len.toNat = 64 * ds.length by unfold ctCells; omega]
      exact pad
    · rw [lct, tg]; rfl
    · intro header
      rw [recordRoot, splitHeader header (by omega) (by omega), take5, lct, drop5, ← lc,
        List.take_left' rfl, tg, Option.map_some]
      dsimp only
      rw [dh, List.range_eq_range', clen, ← chunks]


theorem numChunks {len : Word} (hi : len.toNat ≤ 16624) :
    ((len + 63#64) >>> 6).toNat = (len.toNat + 63) / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  change ((len.toNat + 63) % 2 ^ 64) / 64 = _
  rw [Nat.mod_eq_of_lt (by omega)]

theorem cellCount {len : Word} (hi : len.toNat ≤ 16624) :
    ((len + 63#64) >>> 6) <<< 2 = w64 (ctCells len.toNat) := by
  rw [shl_word, numChunks hi, Nat.mul_comm]
  rfl

private theorem recordPost {m : Heap} {p i len adv count out t u : Word}
    (lo : 1 ≤ len.toNat) (hi : len.toNat ≤ 16624) (hl : (m p).2 = len)
    (early : (decide ((i + 1#64).toNat < count.toNat) &&
      decide ((m (adv + ((i <<< 1) + (i <<< 2)))).2 = 21#64)) = false)
    (tree : treeC m p (((len + 63#64) >>> 6) + 1#64) [1#64, 0#64, i, len, out] t)
    (hu : (m u).1 = (m t).1)
    (endp : afterPtr m u = p + (((len + 63#64) >>> 6) <<< 2) + 2#64)
    (small : i.toNat < 2 ^ 16) : Record m adv count i.toNat p (afterPtr m u) (root m u) := by
  have n : (((len + 63#64) >>> 6) + 1#64).toNat = (len.toNat + 63) / 64 + 1 := by
    rw [BitVec.toNat_add, numChunks hi, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  have v : Valid 1#64 i len 0 (((len + 63#64) >>> 6) + 1#64).toNat := by
    rw [n]; exact ⟨by omega, by omega, fun _ => ⟨small, hi, by omega⟩⟩
  obtain ⟨ds, l, s, h⟩ := tree v
  obtain ⟨rec, laid, size, digest⟩ :=
    fromData (m := m) (p := p) (q := afterPtr m t) (r := i) (len := len) s (l.trans n) lo hi hl
  refine ⟨rec, laid, ?_, ?_, ?_⟩
  · rw [endp, cellCount hi, nextRec, size, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 2),
      BitVec.add_assoc]; rfl
  · intro hlt heq
    have stride : (i <<< 1) + (i <<< 2) = w64 (6 * i.toNat) := by
      rw [shl_word, shl_word, ← BitVec.ofNat_add, show i.toNat * 2^1 + i.toNat * 2^2 = 6*i.toNat by omega]
      rfl
    have j : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; rfl
    simp [stride, j, hlt, heq] at early
  · have eq : root m u = root m t := by rw [root, hu]; rfl
    rw [eq, h]
    exact digest

/-- One successful execution of the installed record region. -/
theorem record_region {big : SemBook} {sp : SpongeRel} (K : BookContracts big)
    (hk : K ridTree = treeC) (hr : K ridRecLeaf = recordC) :
    RegionSatisfiesContract big sp K (SemM.regionC ridRecLeaf "pqtlsn_record" 1 3 recordProg) := by
  apply regionSatisfiesContract_of_bwp
  intro m a0 a1 cs _ V es e0 e1 ec
  rw [hr]
  unfold recordProg lit
  mstep p hp
  mstep i hi
  mstep adv ha
  mstep count hc
  mstep out ho
  mstep hdr hh
  mstep one h1
  mstep zero h0
  mstep maxLen hmax
  mstep _lo lo
  mstep _hi up
  mstep j hj
  mstep more hm
  mstep i2 h2
  mstep i4 h4
  mstep idx hidx
  mstep info hinfo
  mstep kind hkind
  mstep close hclose
  mstep closed hclosed
  mstep past pastEq
  refine (SemBWP.of_semWP (wp_trapWhenW (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, trap⟩
  mstep rounded hrounded
  mstep chunks hchunks
  mstep leaves hleaves
  mstep k hkey
  refine (bwp_callW (by widx) (by widx) (by widx) (by
    repeat' first | refine List.forall_mem_cons.2 ⟨by widx, ?_⟩ | exact fun _ h => nomatch h)).step ?_
  intro t _ _ _ ⟨_, _, call, _⟩
  mstep result hresult
  mstep resTail ht
  mstep cells hcells
  mstep endPtr hend
  mstep next hnext
  refine (bwp_consAllocW (by widx) (by widx)).step ?_
  intro tail _ _ _ ⟨_, _, htail, _⟩
  refine (bwp_consAllocW (by widx) (by widx)).step ?_
  intro ret _ _ _ ⟨_, _, hret, _⟩
  refine .pure fun _ _ _ => ?_
  have c := call rfl rfl
  change K (V k.id).toNat m (V p.id) (V leaves.id)
    [V one.id, V zero.id, V i.id, V hdr.2.id, V out.id] (V t.id) at c
  rw [hkey, show (BitVec.ofNat 64 ridTree).toNat = ridTree from rfl, hk, hleaves,
    hchunks, hrounded, h1, h0] at c
  have bad := trap rfl
  have kk : V kind.2.id = (m (V info.id)).2 := hkind.2
  rw [pastEq, BitVec.getLsbD_and, hm, maskOf_getLsbD_zero, hclosed, maskOf_getLsbD_zero,
    hj, h1, kk, hinfo, hidx, h2, h4, hclose] at bad
  rw [h1] at lo
  rw [hmax] at up
  unfold recordC
  rw [← e0, ← e1, ← ec 0 (by decide), ← ec 1 (by decide), ← hp, ← hi, ← ha, ← hc]
  refine recordPost (len := V hdr.2.id) lo up hh.2.symm bad c ?_ ?_
  · change (m (V ret.id)).1 = _
    rw [hret rfl]; exact hresult.1
  · change (m (m (V ret.id)).2).1 = _
    rw [hret rfl]
    change (m (V tail.id)).1 = _
    rw [htail rfl, hnext, hend, hcells, hchunks, hrounded]; rfl

#assert_std_axioms fromData record_region
#print axioms record_region
end PanZk.Zkvm.SolanaSquared.PublicHttps.Tree
