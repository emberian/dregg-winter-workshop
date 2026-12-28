-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonSegment
import PanZk.Zkvm.PublicHttpsJsonTransitions

/-! # Ordered key comparison on the particular logged edge used by reachability -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes jsonLex ser)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}

variable {key seen : Bytes} {big : SemBook} {H : Comp} {Q : Asked}

private theorem equalFlag (w : Wiring cell m sp x y V) (seg : SegAt m (cur x 5) (.key key))
    (md : cur x 4 = 0#64) (depth : cur x 3 = 1#64) (read : SegmentRead m x V)
    (cursor : (cur x 7).toNat = seen.length) (pref : KeyPrefix key seen (cur x 8)) :
    bit V 435 = true ↔ seen = key := by
  obtain ⟨_,_,one,_⟩ := w.literals
  have tag : V 246 = 1#64 := congrArg Prod.fst (read.header.trans seg.2.2.1)
  have size : (V 247).toNat = key.length := by
    have bound := seg.1
    rw [show V 247 = BitVec.ofNat 64 key.length from congrArg Prod.snd (read.header.trans seg.2.2.1)]
    exact Nat.mod_eq_of_lt (by omega)
  have i3 : V 5 = cur x 3 := w.carry 3 (by decide)
  have i4 : V 6 = cur x 4 := w.carry 4 (by decide)
  have i7 : V 9 = cur x 7 := w.carry 7 (by decide)
  have i8 : V 10 = cur x 8 := w.carry 8 (by decide)
  have h361 :
      V 361 = V 6 + V 26 ∧
      V 362 = V 5 ^^^ V 361 ∧
      bit V 363 = decide (V 362 = 0#64) ∧ True :=
    ((w.source.drop 338).take 3).equations
  obtain ⟨e361, e362, e363, _⟩ := h361
  have h424 :
      bit V 424 = decide (V 10 ≠ 0#64) ∧ True :=
    ((w.source.drop 404).take 1).equations
  obtain ⟨e424, _⟩ := h424
  have h428 :
      V 428 = V 9 ^^^ V 247 ∧
      bit V 429 = decide (V 428 = 0#64) ∧
      bit V 430 = (bit V 424 && bit V 429) ∧
      V 431 = V 246 ^^^ V 26 ∧
      bit V 432 = decide (V 431 = 0#64) ∧
      bit V 433 = (bit V 240 && bit V 432) ∧
      bit V 434 = (bit V 363 && bit V 433) ∧
      bit V 435 = (bit V 430 && bit V 434) ∧ True :=
    ((w.source.drop 408).take 8).equations
  obtain ⟨e428, e429, e430, e431, e432, e433, e434, e435, _⟩ := h428
  have eq : bit V 429 = true ↔ seen.length = key.length := by
    simp only [e429, e428, decide_eq_true_eq, BitVec.xor_eq_zero_iff]
    rw [← BitVec.toNat_inj, size, i7, cursor]
  have depthMatch : bit V 363 = true := by rw [e363, e362, e361, i3, depth, i4, md, one]; rfl
  rw [← pref.close]
  simp [e435, e430, e424, i8, eq, e434, depthMatch, e433, read.has, e432, e431, tag, one]

private theorem keyByteStep (w : Wiring cell m sp x y V) (seg : SegAt m (cur x 5) (.key key))
    (read : SegmentRead m x V) (cursor : (cur x 7).toNat = seen.length)
    (pref : KeyPrefix key seen (cur x 8)) (ch : bit V 416 = true) (esc : bit V 374 = false)
    (slash : currentByte m x ≠ 92) (start : bit V 333 = false) :
    cur y 7 = cur x 7 + 1#64 ∧ KeyPrefix key (seen ++ [currentByte m x]) (cur y 8) := by
  obtain ⟨_,z,one,_⟩ := w.literals
  have size : (V 247).toNat = key.length := by
    have bound := seg.1
    rw [show V 247 = BitVec.ofNat 64 key.length from congrArg Prod.snd (read.header.trans seg.2.2.1)]
    exact Nat.mod_eq_of_lt (by omega)
  have out : cur y 7 = V 734 ∧ cur y 8 = V 735 := by unfold cur; rw [w.out]; exact ⟨rfl,rfl⟩
  have i7 : V 9 = cur x 7 := w.carry 7 (by decide)
  have i8 : V 10 = cur x 8 := w.carry 8 (by decide)
  have b169 : bit V 169 = decide ((V 135).toNat = 92) := w.classify.isBackslash.2
  have h375 :
      bit V 375 = !bit V 374 ∧ True :=
    ((w.source.drop 352).take 1).equations
  obtain ⟨e375, _⟩ := h375
  have h417 :
      bit V 417 = !bit V 169 ∧
      bit V 418 = (bit V 375 && bit V 417) ∧
      bit V 419 = decide ((V 9).toNat < (V 247).toNat) ∧
      bit V 420 = (bit V 418 && bit V 419) ∧
      V 421 = V 135 ^^^ V 276 ∧
      bit V 422 = decide (V 421 = 0#64) ∧
      bit V 423 = (bit V 420 && bit V 422) ∧
      bit V 424 = decide (V 10 ≠ 0#64) ∧
      bit V 425 = (bit V 416 && bit V 424) ∧
      V 426 = (if bit V 423 then V 26 else V 25) ∧
      V 427 = (if bit V 425 then V 426 else V 10) ∧ True :=
    ((w.source.drop 397).take 11).equations
  obtain ⟨e417, e418, e419, e420, e421, e422, e423, e424, e425, e426, e427, _⟩ := h417
  have h732 :
      V 732 = V 9 + V 26 ∧
      V 733 = (if bit V 416 then V 732 else V 9) ∧
      V 734 = (if bit V 333 then V 25 else V 733) ∧
      V 735 = (if bit V 333 then V 26 else V 427) ∧ True :=
    ((w.source.drop 714).take 4).equations
  obtain ⟨e732, e733, e734, e735, _⟩ := h732
  have raw : bit V 418 = true := by simp [e418, e375, esc, e417, b169, w.here, slash]
  constructor
  · simp [out.1, e734, start, e733, ch, e732, i7, one]
  · rw [out.2, ← w.here]
    simp only [e735, start, Bool.false_eq_true, ite_false, e427, e425, ch, Bool.true_and,
      e424, e426, e423, e420, raw, e419, i7, cursor, size, e422, e421, i8, z, one,
      Bool.and_eq_true, decide_eq_true_eq, BitVec.xor_eq_zero_iff]
    exact pref.step (V 135) (V 276) (selectedByte w seg read cursor)

/-- This is the next record already selected by the book run. In particular
the result is valid for each edge of a FromEntry proof. -/
theorem keyEdge (hb : HasPublicHttps big cell) (hs : IsComp H Q sp) (e : Edge big m sp x y)
    (seg : SegAt m (cur x 5) (.key key)) (len : cur x 6 = 1#64)
    (st : cur x 1 = 3#64) (mode : cur x 9 = 1#64)
    (depth : cur x 3 = 1#64) (md : cur x 4 = 0#64)
    (cursor : (cur x 7).toNat = seen.length) (pref : KeyPrefix key seen (cur x 8))
    (lex : InString seen seen false) :
    let b := currentByte m x
    y.arg0 = x.arg0 + 1#64 ∧
    if b = 34 then
      cur y 1 = 6#64 ∧ cur y 4 = (if seen = key then 1#64 else 0#64) ∧
      jsonLex (34 :: seen ++ [34]) = some (ser (.str seen))
    else
      cur y 1 = 3#64 ∧ cur y 9 = 1#64 ∧ cur y 4 = 0#64 ∧
      cur y 7 = cur x 7 + 1#64 ∧ KeyPrefix key (seen ++ [b]) (cur y 8) ∧
      InString (seen ++ [b]) (seen ++ [b]) false := by
  obtain ⟨V,w⟩ := e.wiring hb
  have read := readSegment w md len
  obtain ⟨slash, hlex⟩ := key_of_run hb hs e.parent e.reg e.ok st mode lex
  change currentByte m x ≠ 92 at slash
  change (if currentByte m x = 34 then _ else _) at hlex
  have p := w.branches
  have u := w.stringBits
  have t := w.stack
  have quote : bit V 333 = false := by simp [p.key, atState, activeAt, st]
  have keyBit : bit V 372 = true := by rw [u.isKey, mode]; rfl
  have esc : bit V 374 = false := by rw [u.escaped, mode]; rfl
  have noBs : bit V 169 = false := by
    have bs : bit V 169 = decide ((V 135).toNat = 92) := w.classify.isBackslash.2
    simp [bs, w.here, slash]
  have state : cur y 1 = (if currentByte m x = 34 then 6#64 else 3#64) := by
    rw [w.state]
    by_cases q : currentByte m x = 34 <;>
      simp [nextState, p.space, p.obj, p.arr, p.str, p.scalar, p.emptyObj, quote, p.emptyArr,
        p.elem, u.endKey, u.endValue, u.char, keyBit, p.close, esc, p.string, atState, activeAt,
        st, skipSpace, atByte, q]
  have matched : cur y 4 = (if currentByte m x = 34 ∧ seen = key then 1#64 else 0#64) := by
    have full := equalFlag w seg md depth read cursor pref
    rw [t.matched]
    by_cases q : currentByte m x = 34 <;>
      simp [p.elem, u.endKey, keyBit, p.close, esc, full, t.pop, p.emptyObj, p.emptyArr,
        p.endObj, p.endArr, p.comma, atState, activeAt, skipSpace, st, atByte, q, md]
  dsimp only
  refine ⟨by simp [w.position, replay, activeAt, st], ?_⟩
  by_cases q : currentByte m x = 34
  · rw [ite_eq_left q]
    rw [ite_eq_left q] at hlex
    change jsonLex (34 :: seen ++ [currentByte m x]) = some (ser (.str seen)) at hlex
    rw [q] at hlex
    exact ⟨by simpa [q] using state, by simpa [q] using matched, hlex⟩
  · rw [ite_eq_right q]
    rw [ite_eq_right q] at hlex
    have ch : bit V 416 = true := by
      simp [u.keyChar, u.char, p.string, p.close, esc, keyBit, atState, activeAt, st,
        skipSpace, atByte, q]
    obtain ⟨pos, next⟩ := keyByteStep w seg read cursor pref ch esc slash quote
    exact ⟨by simpa [q] using state, by simp [w.mode, nextMode, p.str, quote, esc,
      u.escape, noBs, mode, atState, activeAt, st], by simpa [q] using matched, pos, next, hlex⟩

#assert_std_axioms keyEdge
#print axioms keyEdge
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
