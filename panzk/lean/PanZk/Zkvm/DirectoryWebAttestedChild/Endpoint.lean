-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Challenge
import PanZk.Zkvm.DirectoryWebAttestedChild.Readers

/-! # Interpreting the actual selector, handle checks and path cells -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemDsl (maskOf_getLsbD_zero)
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild
  (bytesNat bytesNat_append leBytesN leBytesN_length bytesNat_leBytesN dgBytes)
open PanZk.Zkvm.MlDsaBook (wd wd_shift arrBytes wordByte arrBytes_length)
open PanZk.WitnessedCall (Bytes ascii ofU8 toU8 ByteRange)
open PanZk.WitnessedCall.Text (streamBytes streamByte byteOf)

set_option autoImplicit false
set_option maxRecDepth 4096

def originAt (mem : Heap) (v : WebVals) : Bytes := ofU8 (arrBytes mem (w64 cOrigin) (v.x 73).toNat)
def handleAt (mem : Heap) (v : WebVals) : Bytes := ofU8 (arrBytes mem (w64 cHandle) (v.x 74).toNat)

private theorem ofU8_range (xs : List UInt8) : ByteRange (ofU8 xs) := by
  intro b hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  exact c.toNat_lt

private theorem not_punct {x : Nat} (h : alnumByte x = true) : handlePunct x = false := by
  simp only [alnumByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [handlePunct, show x ≠ 45 by omega, show x ≠ 46 by omega, show x ≠ 95 by omega]

private theorem nat_inj {a b : List UInt8} (len : a.length = b.length)
    (eq : bytesNat a = bytesNat b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [bytesNat] at eq
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      rw [show x = y from UInt8.toNat_inj.mp (by omega), ih (Nat.succ.inj len) (by omega)]

private theorem word_lanes (w : Word) (n : Nat) : (List.range n).map (wordByte w) = leBytesN n w := by
  apply List.ext_getElem (by simp [leBytesN])
  intro i _ _
  simp only [wordByte, leBytesN, List.getElem_map, List.getElem_range, Nat.shiftRight_eq_div_pow]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]

variable {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

theorem WebEntryFacts.originOk (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    1 ≤ (originAt mem v).length ∧ (originAt mem v).length ≤ 253 ∧ ByteRange (originAt mem v) := by
  have len : (originAt mem v).length = (v.x 73).toNat := by simp [originAt, ofU8, arrBytes_length]
  rw [len]
  exact ⟨f.lens.1, f.lens.2.1, ofU8_range _⟩

theorem WebEntryFacts.handleOk (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    validHandle (handleAt mem v) = true := by
  have len : (handleAt mem v).length = (v.x 74).toNat := by simp [handleAt, ofU8, arrBytes_length]
  obtain ⟨lo, hi⟩ := f.lens.2.2
  have get : ∀ i, i < (v.x 74).toNat → (handleAt mem v).getD i 45 =
      (byteW mem (w64 cHandle) (w64 i)).toNat := by
    intro i h
    simp [handleAt, ofU8, arrBytes, List.getD_eq_getElem?_getD, h, byteW,
      w64, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have all : (handleAt mem v).all handleByte = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hc
    have il := h
    rw [len] at il
    have e := (f.idnPieces.2.2.2.2.1 i il).2.1 rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.zero_add] at e
    rw [← get i il] at e
    simpa [List.getD_eq_getElem?_getD, h] using e
  have first := (f.hFirst.1 0 (by decide)).2.2 rfl
  have last := (f.hLast.1 0 (show 0 < 1 by decide)).2.2 rfl
  simp only [List.getD_cons_zero, List.getD_cons_succ, off_zero] at first last
  have prev : w64 ((v.x 74).toNat - 1) = v.x 74 - 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact lo)]
    rfl
  have firstEq : (handleAt mem v).headD 45 = (handleAt mem v).getD 0 45 := by
    cases handleAt mem v <;> rfl
  have lastEq : (handleAt mem v).getLastD 45 = (handleAt mem v).getD ((v.x 74).toNat - 1) 45 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, len]
  unfold validHandle
  rw [len, firstEq, lastEq, all, get 0 lo, get _ (by omega), prev, show w64 0 = 0#64 from rfl, not_punct first, not_punct last]
  simp [lo, hi]

private theorem shortOrigin (f : WebEntryFacts sp H Q mem pre cfg ret v)
    {k : Nat} (hk : k = 2 ∨ k = 4) {low : Word}
    (hl : low.toNat = (v.ow 1).toNat % 2^(8*k))
    {expected : List UInt8} (len : expected.length = 8+k) {a b : Word}
    (val : bytesNat expected = a.toNat + 2^64 * b.toNat) :
    originAt mem v = ofU8 expected ↔
      v.x 73 = w64 (8+k) ∧ v.ow 0 = a ∧ low = b := by
  have lo : wd mem (w64 cOrigin) 0 = v.ow 0 := by rw [f.owAt 0 (by decide)]; rfl
  have hi : wd mem (w64 cOrigin) 1 = v.ow 1 := by rw [f.owAt 1 (by decide)]; rfl
  have bytes : arrBytes mem (w64 cOrigin) (8+k) =
      leBytesN 8 (v.ow 0) ++ leBytesN k (v.ow 1) := by
    rw [← lo, ← hi, ← word_lanes, ← word_lanes]
    rcases hk with rfl | rfl <;> rfl
  have num : bytesNat (arrBytes mem (w64 cOrigin) (8+k)) =
      (v.ow 0).toNat + 2^64 * low.toNat := by
    rw [bytes, bytesNat_append, leBytesN_length, bytesNat_leBytesN, bytesNat_leBytesN, hl,
      Nat.mod_eq_of_lt (v.ow 0).isLt]
  constructor
  · intro e
    have l := congrArg List.length e
    simp only [originAt, ofU8, List.length_map, arrBytes_length, len] at l
    have back (x : List UInt8) : toU8 (ofU8 x) = x := by
      induction x with
      | nil => rfl
      | cons y ys ih =>
        change UInt8.ofNat y.toNat :: toU8 (ofU8 ys) = _
        rw [UInt8.ofNat_toNat, ih]
    have he := congrArg toU8 e
    rw [originAt, back, back, l] at he
    rw [he, val] at num
    have ha := a.isLt
    have hx := (v.ow 0).isLt
    refine ⟨?_, BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
    rw [← l]; simp [w64]
  · rintro ⟨h, e, g⟩
    unfold originAt
    rw [h, show (w64 (8+k)).toNat = 8+k by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
    exact congrArg ofU8 (nat_inj ((arrBytes_length ..).trans len.symm) (by rw [num, val, e, g]))

theorem WebEntryFacts.selectors (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    (v.isGh.getLsbD 0 = true ↔ originAt mem v = ascii "github.com") ∧
    (v.isBs.getLsbD 0 = true ↔ originAt mem v = ascii "bsky.network") := by
  rw [f.isGh, f.isBs]
  simp only [BitVec.getLsbD_and, maskOf_getLsbD_zero, Bool.and_eq_true, decide_eq_true_eq]
  rw [show ascii "github.com" = ofU8 (strU8 "github.com") by decide +kernel,
    show ascii "bsky.network" = ofU8 (strU8 "bsky.network") by decide +kernel]
  exact ⟨(shortOrigin f (.inl rfl) (low := v.ghLow) f.ghLow
            (expected := strU8 "github.com") rfl (a := strWord "github.c") (b := strWord "om")
            (by decide +kernel)).symm,
         (shortOrigin f (.inr rfl) (low := v.bsLow) f.bsLow
            (expected := strU8 "bsky.network") rfl (a := strWord "bsky.net") (b := strWord "work")
            (by decide +kernel)).symm⟩

private theorem stream32 (m : Heap) (p : Word) :
    streamBytes m p 0 32 = ofU8 (arrBytes m p 32) := by
  unfold streamBytes arrBytes ofU8
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, streamByte, Nat.zero_add, byteOf, wordByte,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, wd, w64,
    show i/8/2 = i/16 by omega, show (i/8%2 = 0) = (i%16 < 8) by apply propext; omega]

theorem WebEntryFacts.path (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    PathAt mem (v.x 75) [.key (endpoint (originAt mem v) (handleAt mem v)).field] := by
  have atKey : mem (v.x 75) = (1#64, v.pc 1) := by
    rw [← f.pc0, f.pcAt 0 (by decide), f.pcAt 1 (by decide)]
    simp [wd, w64]
  have atBytes : streamBytes mem (v.x 75 + 1#64) 0 32 =
      ofU8 (dgBytes ⟨v.pc 2, v.pc 3, 0#64, 0#64⟩) := by
    rw [stream32, array32, show (1#64 : Word) = w64 1 from rfl,
      wd_shift, wd_shift, wd_shift, wd_shift]
    rw [← f.pcAt 2 (by decide), ← f.pcAt 3 (by decide), ← f.pcAt 4 (by decide), ← f.pcAt 5 (by decide),
      f.pc4, f.pc5]
  refine ⟨?_, trivial⟩
  simp only [SegAt, atKey, atBytes, f.pc1, f.pc2, f.pc3, f.selectors.1, f.selectors.2, endpoint]
  by_cases gh : originAt mem v = ascii "github.com"
  · simp only [ite_eq_left gh]
    exact ⟨by decide +kernel, (ofU8_range _), by decide +kernel, by decide +kernel⟩
  · simp only [ite_eq_right gh]
    by_cases bs : originAt mem v = ascii "bsky.network"
    · simp only [ite_eq_left bs]
      exact ⟨by decide +kernel, (ofU8_range _), by decide +kernel, by decide +kernel⟩
    · simp only [ite_eq_right bs]
      exact ⟨by decide +kernel, (ofU8_range _), by decide +kernel, by decide +kernel⟩

#assert_std_axioms WebEntryFacts.originOk WebEntryFacts.handleOk WebEntryFacts.selectors WebEntryFacts.path
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
