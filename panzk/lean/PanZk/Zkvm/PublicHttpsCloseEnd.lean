-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsCloseSteps
import PanZk.Zkvm.PublicHttpsTreeSpec

/-! # From the tag check to the final advice cell

`RecordBook.end_record` identifies the authenticated type and content.
The head record is unique at its cell, so the successful `appStream`
step selects the same continuation as the tag region. A key update
resets the sequence number but advances the advice by six cells just
like application data or a ticket.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Close

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRefine (maskOf)
open PanZk.Zkvm.WordCompile (ShiftOp)
open PanZk.WitnessedCall PanZk.WitnessedCall.RecordBook
open PanZk.WitnessedCall.Text (byteOf byteOf_lt)

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem unpack_five {b : Bytes} (hl : b.length = 5) (hb : ByteRange b) :
    leBytes 5 (BitVec.ofNat 64 (leNat b)).toNat = b := by
  have lt : leNat b < 2 ^ 64 := leNat_lt_of_len b hb 8 (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  simpa only [hl] using leBytes_leNat b hb

/-- Recover the tree reader’s five bytes from the checked header word. -/
private theorem header {mem : Heap} {p hdr ct : BitVec 64} {r : Bytes}
    (hr : RecordAt mem p r) (hm : mem p = (hdr, ct))
    (hh : hdr = BitVec.ofNat 64 (leNat [23, 3, 3, (ct.toNat + 16) / 256, (ct.toNat + 16) % 256])) :
    Tree.Header r := by
  unfold Tree.Header
  obtain ⟨hl, hc, hb, he, _⟩ := hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he.symm.trans hm)
  have hlen : (r.take 5).length = 5 := by rw [List.length_take]; omega
  have hr5 : ByteRange (r.take 5) := fun b h => hb b (List.mem_of_mem_take h)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ctLenOf r < 2 ^ 64)] at hh
  unfold ctLenOf at hc hh
  rw [show r.length - 21 + 16 = r.length - 5 by omega] at hh
  have hbr : ByteRange [23, 3, 3, (r.length - 5) / 256, (r.length - 5) % 256] := by
    intro b h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  unfold hdrWord at hh
  exact (unpack_five hlen hr5).symm.trans
    ((congrArg (fun w : BitVec 64 => leBytes 5 w.toNat) hh).trans (unpack_five rfl hbr))

/-- The tag region authenticated a close and the opening has no suffix.
The carried type was read from this record's own advice cell. -/
private theorem terminal {mem : Heap} {adv typ : BitVec 64} {r : Bytes}
    (hh : Tree.Header r) (ht : (mem adv).2 = typ) (he : typ = 21#64) :
    Checked mem adv [r] := by
  refine ⟨⟨0, rfl, ?_⟩, ?_⟩
  · simpa using ht.trans he
  · simpa [Tree.Header] using hh

private theorem prepend {mem : Heap} {adv : BitVec 64} {r : Bytes} {rs : List Bytes}
    (hh : Tree.Header r) (h : Checked mem (adv + 6#64) rs) : Checked mem adv (r :: rs) := by
  obtain ⟨⟨i, hi, he⟩, ht⟩ := h
  refine ⟨⟨i + 1, by rw [List.length_cons, hi], ?_⟩, ?_⟩
  · rw [show 6 * (i + 1) = 6 + 6 * i by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact he
  · intro t hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hh
    · exact ht t hmem

private theorem ku_first {x : Nat → BitVec 64} (h : (isKuW x).getLsbD 0 = true) :
    byteOf (x 46) 0 = 24 := by
  simp only [isKuW, BitVec.getLsbD_and, isZero_bit, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.xor_eq_zero_iff] at h
  have e := byteOf_of_mask (x 46) 1095216660479 16777240 0 h.1.1
  rw [show byteOf (BitVec.ofNat 64 1095216660479) 0 = 255 from rfl, and255 _ (byteOf_lt _ _)] at e
  exact e

private theorem ticket_first {x : Nat → BitVec 64} (h : (isNstW x).getLsbD 0 = true) :
    byteOf (x 46) 0 = 4 := by
  simp only [isNstW, BitVec.getLsbD_and, isZero_bit, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.xor_eq_zero_iff] at h
  have e := byteOf_of_mask (x 46) 255 4 0 h.1.1
  rw [show byteOf (BitVec.ofNat 64 255) 0 = 255 from rfl, and255 _ (byteOf_lt _ _)] at e
  exact e

/-- Invert the specification at the very record authenticated by `end_record`.
For a handshake the two accepted forms have different first bytes. -/
private theorem advance {x : Nat → BitVec 64} {s r plain : Bytes} {rs : List Bytes}
    {pt : Nat → Nat} (hh : r.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ r.length)
    (ho : opened s (x 6).toNat r = some ((List.range (x 32).toNat).map pt, (x 33).toNat))
    (hb : byteOf (x 46) 0 = pt 0)
    (hku : (~~~(isKuW x ||| isNstW x) &&& isZeroMask64 (x 33 ^^^ 22#64)).getLsbD 0 = false)
    (ha : appStream realPrimitives true s (x 6).toNat (r :: rs) = some plain) :
    (x 33 = 21#64 ∧ rs = []) ∨
    (x 33 ≠ 21#64 ∧ ∃ out,
      appStream realPrimitives true
        (if (isKuW x).getLsbD 0 then nextSecret realPrimitives s else s)
        (if (isKuW x).getLsbD 0 then 0 else (x 6).toNat + 1) rs = some out) := by
  have type_eq {bs : Bytes} {n : Nat} (he : opened s (x 6).toNat r = some (bs, n)) :
      (x 33).toNat = n := congrArg Prod.snd (Option.some.inj (ho.symm.trans he))
  have first {a n : Nat} {bs : Bytes} (he : opened s (x 6).toNat r = some (a :: bs, n)) :
      byteOf (x 46) 0 = a := by
    have e : (List.range (x 32).toNat).map pt = a :: bs :=
      congrArg Prod.fst (Option.some.inj (ho.symm.trans he))
    have pos : 0 < (x 32).toNat := by
      have := congrArg List.length e
      simp only [List.length_map, List.length_range, List.length_cons] at this
      omega
    have at0 := congrArg (fun l : Bytes => l[0]?) e
    simpa [List.getElem?_eq_getElem, pos, ← hb] using at0
  rw [appStream_cons _ _ _ _ _ hh] at ha
  split at ha
  · rename_i content he
    have et : x 33 = 23#64 := BitVec.eq_of_toNat_eq (type_eq he)
    have no : (isKuW x).getLsbD 0 = false := by
      simp only [isKuW, BitVec.getLsbD_and, isZero_bit, BitVec.xor_eq_zero_iff, et]
      simp
    right
    refine ⟨by rw [et]; decide, ?_⟩
    simp only [no, Bool.false_eq_true, ↓reduceIte]
    cases ht : appStream realPrimitives true s ((x 6).toNat + 1) rs with
    | none => simp [ht] at ha
    | some out => exact ⟨out, rfl⟩
  · rename_i b he
    have et : x 33 = 22#64 := BitVec.eq_of_toNat_eq (type_eq he)
    have yes : (isKuW x).getLsbD 0 = true := by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, isZero_bit,
        BitVec.xor_eq_zero_iff, et, decide_true, Bool.and_true, Nat.zero_lt_succ,
        Bool.true_and, Bool.not_eq_false', Bool.or_eq_true] at hku
      rcases hku with h | h
      · exact h
      · have := (first he).symm.trans (ticket_first h)
        contradiction
    split at ha
    · exact .inr ⟨by rw [et]; decide, plain, by simpa only [yes, ↓reduceIte] using ha⟩
    · cases ha
  · rename_i l2 l1 l0 body he
    have et : x 33 = 22#64 := BitVec.eq_of_toNat_eq (type_eq he)
    have no : (isKuW x).getLsbD 0 = false := by
      apply Bool.eq_false_of_ne_true
      intro hk
      have := (first he).symm.trans (ku_first hk)
      contradiction
    split at ha
    · exact .inr ⟨by rw [et]; decide, plain, by simpa only [no, Bool.false_eq_true, ↓reduceIte] using ha⟩
    · cases ha
  · rename_i he
    split at ha
    · exact .inl ⟨BitVec.eq_of_toNat_eq (type_eq he), by assumption⟩
    · cases ha
  · cases ha

/-- The key passed to the recursive header call. The KDF call is guarded
by exactly the key update bit. -/
private theorem carry_key {mem : Heap} {x : Nat → BitVec 64} {retk : BitVec 64}
    (d0 d1 d2 d3 : BitVec 64) {s : Bytes} (hs : Secret32 s)
    (hkey : KeyIn ((List.range 51).map x) s)
    (hkdf : (isKuW x).getLsbD 0 = true →
      kdfC mem 0#64 0#64 ([x 7, x 8, x 9, x 10] ++ (List.range 10).map (endAdvW mem x)) retk) :
    let s' := if (isKuW x).getLsbD 0 then nextSecret realPrimitives s else s
    Secret32 s' ∧ KeyIn (endCarry mem x d0 d1 d2 d3) s' := by
  dsimp only
  split
  · rename_i hku
    have hnk := kdfC_words mem retk _ _ _ _ _ (hkdf hku)
    obtain ⟨-, -, -, -, hs'⟩ := keySched_bytes s hs
    have hnx := (keyIn_words _ _ hkey).2.2.2
    simp (disch := decide) only [cw_range] at hnx
    rw [hnx, bytesOfWords_leWords4 _ hs'.1 hs'.2] at hnk
    refine ⟨hs', ?_⟩
    unfold KeyIn
    rw [← hnk]
    simp only [cws, iKey, iNxt, List.range_succ, List.range_zero,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append, Nat.reduceAdd]
    simp (disch := decide) only [endCarry_key, mux_bit, hku, ↓reduceIte]
    rfl
  · rename_i hku
    refine ⟨hs, keyIn_congr _ _ s hkey ?_⟩
    intro i hi h6
    rw [endCarry_key _ _ _ _ _ _ _ hi h6, mux_bit, ite_eq_right hku, cw_range _ _ i (by omega)]

set_option maxHeartbeats 1000000 in
/-- The checks at the tag bind the carried type to the decrypted record.
At a non-close the next header call sees the suffix of this same layout. -/
private theorem finish_step (H : Hash8) (mem : Heap) (a0 a1 ret : BitVec 64) (x : Nat → BitVec 64) (t0 t1 : BitVec 64)
    (hmt : mem a0 = (t0, t1)) (d0 d1 d2 d3 : BitVec 64)
    (htrap : (endBadW mem x t0 t1 d0 d1 d2 d3).getLsbD 0 = false) (retk : BitVec 64)
    (hkdf : (isKuW x).getLsbD 0 = true →
      kdfC mem 0#64 0#64 ([x 7, x 8, x 9, x 10] ++ (List.range 10).map (endAdvW mem x)) retk)
    (hstart : (~~~isZeroMask64 (x 33 ^^^ 21#64)).getLsbD 0 = true →
      start mem (a0 + 1#64) 0#64 (endCarry mem x d0 d1 d2 d3) ret) :
    finish H mem a0 a1 ((List.range 51).map x) ret := by
  intro s dg0 hs hkey hR hy
  have hx : ∀ k < 51, cw ((List.range 51).map x) k = x k := fun k hk => cw_range x 51 k hk
  simp only [endBadW, BitVec.getLsbD_or, Bool.or_eq_false_iff] at htrap
  obtain ⟨⟨⟨⟨⟨⟨hb0, hg0⟩, hg1⟩, hty⟩, hkuB⟩, _⟩, _, hsq⟩ := htrap
  have hb0' := RecordKdf.eq_zero_of_neZero_bit _ hb0
  have hg0' := neZero_false _ _ hg0
  have hg1' := neZero_false _ _ hg1
  have hty' := neZero_false _ _ hty
  rw [show ((checkWordW mem 0#64 (x 38) (x 37) (x 39) (x 40) (x 41) (x 48) (x 43) (x 44) (x 42) (x 15) (x 49) (x 31)
    (x 32)).2.1 : BitVec 64) = 0#64 from BitVec.zero_and, BitVec.or_zero] at hty'
  have hp8 : ∀ j < 3, ((x 32).toNat % 8).testBit j = (x 32).toNat.testBit j := by
    intro j hj
    rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  have hbm : (maskOf ((x 32).getLsbD 0), maskOf (((ShiftOp.srl 1).eval (x 32)).getLsbD 0),
      maskOf (((ShiftOp.srl 2).eval (x 32)).getLsbD 0)) = bitMasks ((x 32).toNat % 8) := by
    simp only [bitMasks, getLsbD_srl _ _ (show (1 : UInt8).toNat < 64 by decide),
      getLsbD_srl _ _ (show (2 : UInt8).toNat < 64 by decide), hp8 0 (by decide), hp8 1 (by decide),
      hp8 2 (by decide)]
    rfl
  have htw : shlVarW (x 33) (maskOf ((x 32).getLsbD 0)) (maskOf (((ShiftOp.srl 1).eval (x 32)).getLsbD 0))
      (maskOf (((ShiftOp.srl 2).eval (x 32)).getLsbD 0)) = x 33 <<< (8 * ((x 32).toNat % 8)) := by
    have e := shlVarW_eq (x 33) _ (Nat.mod_lt (x 32).toNat (show 0 < 8 by decide))
    rw [← hbm] at e
    exact e
  rw [htw] at hty'
  obtain ⟨rec, hRA, hnext, _, hh3, hopen, _, hpt0⟩ :=
    end_record H mem a0 _ s dg0 hR hy t0 t1 hmt
      (by simp (disch := decide) only [hx]; exact Prod.ext hg0' hg1')
      (by simp (disch := decide) only [hx]; exact hty'.symm)
      (by simp (disch := decide) only [hx]; exact hb0')
  have hh := header hRA hR.2.2.2.2.2.1 hR.2.2.2.2.2.2.1
  intro ht recs plain hr ha
  cases recs with
  | nil => simp [appStream] at ha
  | cons r rs =>
    obtain ⟨hr, hrs⟩ := hr
    have eq := recordAt_det hr hRA
    subst r
    rw [hnext] at hrs
    simp (disch := decide) only [hx] at hopen hpt0 ht ha ⊢
    simp only [iSeq, iPt0, iL, iTyp, iAdv] at hopen hpt0 ht ha ⊢
    generalize ptByte mem (hdrCell a0 ((List.range 51).map x)) (trafficKeyIv realPrimitives s).1
      (recordNonce (trafficKeyIv realPrimitives s).2 (x 6).toNat) = pt at hopen hpt0
    have ho : opened s (x 6).toNat rec = some ((List.range (x 32).toNat).map pt, (x 33).toNat) := hopen
    rcases advance (x := x) hh3 ho (hpt0 0 (by decide)) hkuB ha with ⟨he, rfl⟩ | ⟨hne, out, hout⟩
    · exact terminal hh ht he
    · have go : (~~~isZeroMask64 (x 33 ^^^ 21#64)).getLsbD 0 = true := by
        have nz : x 33 ^^^ 21#64 ≠ 0#64 := fun e => hne ((xor_eq_zero_iff_eq _ _).mp e)
        rw [BitVec.getLsbD_not, isZero_bit, decide_eq_false nz]
        decide
      obtain ⟨hs', hk'⟩ := carry_key d0 d1 d2 d3 hs hkey hkdf
      have hseq : (cw (endCarry mem x d0 d1 d2 d3) iSeq).toNat =
          if (isKuW x).getLsbD 0 then 0 else (x 6).toNat + 1 := by
        change (muxVal64 (isKuW x) 0#64 (x 6 + 1#64)).toNat = _
        rw [mux_bit]
        split
        · rfl
        · have nz : x 6 + 1#64 ≠ 0#64 := by simpa only [isZero_bit, decide_eq_false_iff_not] using hsq
          have h6 := (x 6).isLt
          rw [BitVec.toNat_add]
          by_cases hc : (x 6).toNat + 1 < 2 ^ 64
          · simp [Nat.mod_eq_of_lt hc]
          · exfalso; apply nz; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      exact prepend hh (hstart go _ hs' hk' rs out hrs (by rw [hseq]; exact hout))

set_option maxHeartbeats 4000000 in
theorem finish_region (H : Hash8) :
    RegionSatisfiesContract recordBook (spongeOf H) (contracts H) recEndSrc := by
  unfold recEndSrc
  refine regionSatisfiesContract_regionC _ _ _ _ _ _ _ _ ?_
  refine regionSatisfiesContract_of_carried _ _ _ _ (by decide +kernel) rfl ?_
  intro mem a0 a1 fuelIn x
  sop_bvcgen (kernel)
  change finish H mem a0 a1 ((List.range 51).map x) v404
  exact finish_step H mem a0 a1 v404 x v55 v56 rfl v275 v276 v277 v278 htrap299 v384
    (fun h => hcallT316 h rfl) (fun h => hcallT336 h rfl)

#assert_std_axioms header terminal prepend finish_region
end PanZk.Zkvm.SolanaSquared.PublicHttps.Close
