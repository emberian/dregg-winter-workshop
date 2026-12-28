-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Request

/-! # The settled identity and locator use the same handle as the signed GET -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (webIdentity webNameKey)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (strBytes leBytesN leBytesN_length bytesToWords
  bytesNat_leBytesN bytesToWords_cons ts12Pad ts12Perm32 ts12State ts12AbsorbLoop
  ts12AbsorbLoop_cons ts12AbsorbLoop_nil keccakP12Perm)
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length wd wordByte w64_add)
open PanZk.WitnessedCall (ofU8 toU8)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem from_array (bs : List UInt8) : toU8 (ofU8 bs) = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    change UInt8.ofNat x.toNat :: toU8 (ofU8 xs) = _
    rw [UInt8.ofNat_toNat, ih]

private theorem word_at (m : Heap) (p : Word) (k : Nat) (small : k < 68) :
    regionBytes m p (w64 (8*k)) 8 = leBytesN 8 (wd m p k) := by
  apply List.ext_getElem (by simp [regionBytes, leBytesN_length])
  intro i hi _
  have lt : i < 8 := by simpa [regionBytes] using hi
  simp only [regionBytes, leBytesN, List.getElem_map, List.getElem_range, byteW, ← w64_add]
  simp only [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8*k+i < 2^64 by omega),
    show (8*k+i)/8 = k by omega, show (8*k+i)%8 = i by omega, wordByte,
    Nat.shiftRight_eq_div_pow, PanZk.WitnessedCall.u8_mod]

private theorem bytes_cons (w : Word) (bs : List UInt8) :
    bytesToWords (leBytesN 8 w ++ bs) = w :: bytesToWords bs := by
  have step (xs : List UInt8) (len : xs.length = 8) :
      bytesToWords (xs ++ bs) = BitVec.ofNat 64 (DirectoryEditChild.bytesNat xs) :: bytesToWords bs := by
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.cons_append, bytesToWords_cons, ← List.cons_append, List.take_left' len, List.drop_left' len]
  rw [step _ (leBytesN_length ..), bytesNat_leBytesN, Nat.mod_eq_of_lt w.isLt]
  simp

private theorem as_words (m : Heap) (p : Word) (off len : Nat) (fit : off + len ≤ 68) :
    bytesToWords (regionBytes m p (w64 (8*off)) (8*len)) =
      (List.range len).map fun i => wd m p (off+i) := by
  induction len generalizing off with
  | zero => simp [regionBytes]
  | succ n ih =>
    rw [show 8*(n+1) = 8+8*n by omega, regionBytes_add, word_at m p off (by omega),
      ← w64_add, show 8*off+8 = 8*(off+1) by omega, bytes_cons, ih _ (by omega),
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    refine congrArg (List.cons _) (List.map_congr_left ?_)
    intro i _
    dsimp only [Function.comp_apply]
    rw [show off+1+i = off+(i+1) by omega]

private theorem absorb_step (st xs : List Word) (k : Nat) (h : 0 < xs.length) :
    ts12AbsorbLoop keccakP12Perm st (xs.take (17+k)) =
      ts12AbsorbLoop keccakP12Perm
        (keccakP12Perm (List.zipWith (· ^^^ ·) (xs.take 17) (st.take 17) ++ st.drop 17))
        ((xs.drop 17).take k) := by
  have hn : xs.take (17+k) ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_take, List.length_nil] at this
    omega
  generalize he : xs.take (17+k) = w at hn ⊢
  cases w with
  | nil => contradiction
  | cons b bs =>
    rw [ts12AbsorbLoop_cons, ← he, List.take_take, List.drop_take]
    simp

variable {sp : SpongeRel} {H : Comp} {Q : Asked} {m : Heap} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

private theorem id_buffer (f : WebEntryFacts sp H Q m pre cfg ret v) :
    let origin := toU8 (originAt m v)
    let handle := toU8 (handleAt m v)
    let msg := strBytes "DRGNAME/WEB/IDENTITY/v1" ++ leBytesN 8 (w64 (4 + origin.length)) ++
        strBytes "WEB:" ++ origin ++ handle
    ts12Pad 31 msg = regionBytes m (v.x 80 + 78#64) 0#64 (136 * (v.x 86).toNat) := by
  simp only [originAt, handleAt, from_array]
  let n := (v.x 86).toNat
  let origin := arrBytes m (w64 cOrigin) (v.x 73).toNat
  let handle := arrBytes m (w64 cHandle) (v.x 74).toNat
  let msg := strBytes "DRGNAME/WEB/IDENTITY/v1" ++ leBytesN 8 (w64 (4 + origin.length)) ++
        strBytes "WEB:" ++ origin ++ handle
  have ln : msg.length = v.idnLen.toNat := by
    have o := f.lens.2.1
    have h := f.lens.2.2.2
    simp only [msg, List.length_append, leBytesN_length, origin, handle, arrBytes_length, f.idnLen,
      BitVec.toNat_add, show (strBytes "DRGNAME/WEB/IDENTITY/v1").length = 23 by decide +kernel,
      show (strBytes "WEB:").length = 4 by decide +kernel,
      show (w64 (kIdn.length + 8 + kWeb.length)).toNat = 35 by decide +kernel]
    omega
  obtain ⟨_, _, a, b⟩ := f.idnBlocks
  change 136*n-136 ≤ v.idnLen.toNat at a
  change v.idnLen.toNat < 136*n at b
  have first := f.constant oIdn 23 (strBytes "DRGNAME/WEB/IDENTITY/v1") (by decide +kernel) (by decide +kernel)
  have tag := f.constant oWeb 4 (strBytes "WEB:") (by decide +kernel) (by decide +kernel)
  have len : regionBytes m 45#64 8#64 8 = leBytesN 8 (w64 (4 + origin.length)) := by
    have hw : wd m 45#64 1 = v.x 91 := by rw [f.hdr _ (by decide)]; rfl
    have e := word_at m 45#64 1 (by decide)
    rw [hw, f.sId] at e
    have o : origin.length = (v.x 73).toNat := arrBytes_length ..
    rw [o, Nat.add_comm 4, w64_add]
    simpa [w64] using e
  let buf := v.x 80 + 78#64
  have heap := f.idnPieces.bytes
  have preEq : preimage m
      [⟨w64 cConst, w64 oIdn, w64 kIdn.length, 0#64⟩, ⟨45#64, 8#64, 8#64, 0#64⟩,
       ⟨w64 cConst, w64 oWeb, w64 kWeb.length, 0#64⟩, ⟨w64 cOrigin, 0#64, v.x 73, 0#64⟩,
       ⟨w64 cHandle, 0#64, v.x 74, 1#64⟩] = msg := by
    simp only [preimage, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change regionBytes m (w64 cConst) (w64 oIdn) 23 ++ (regionBytes m 45#64 8#64 8 ++
      (regionBytes m (w64 cConst) (w64 oWeb) 4 ++ (regionBytes m (w64 cOrigin) 0#64 (v.x 73).toNat ++
        regionBytes m (w64 cHandle) 0#64 (v.x 74).toNat))) = _
    rw [first, len, tag, regionBytes_zero (v.x 73).isLt, regionBytes_zero (v.x 74).isLt]
    simp only [msg, origin, handle, List.append_assoc]
  have combine (ps qs : List PieceV) : preimage m (ps ++ qs) = preimage m ps ++ preimage m qs :=
    List.flatMap_append
  rw [combine, preEq, f.idnPad, ← ln] at heap
  have padded : msg ++ preimage m (padPiecesV (w64 cConst) msg.length n oPadT) = ts12Pad 31 msg := by
    unfold padPiecesV ts12Pad
    dsimp only
    by_cases one : 136*n-msg.length = 1
    · rw [ite_eq_left one, ite_eq_left (by omega)]
      have combined := f.constant (oPadT+1) 1 [159] (by decide +kernel) (by decide +kernel)
      change msg ++ (regionBytes m (w64 cConst) (w64 (oPadT+1)) 1 ++ []) = msg ++ [159]
      rw [combined, List.append_nil]
    · rw [ite_eq_right one, ite_eq_right (by omega)]
      have dom := f.constant oPadT 1 [31] (by decide +kernel) (by decide +kernel)
      have stop := f.constant (oPadT+2) 1 [128] (by decide +kernel) (by decide +kernel)
      have zeros := f.const_zero (134 - msg.length % 136) (by omega)
      have z : (w64 (136*n - msg.length - 2)).toNat = 134 - msg.length % 136 := by
        rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [preimage, List.flatMap_cons, List.flatMap_nil, List.append_nil, z]
      change msg ++ (regionBytes m (w64 cConst) (w64 oPadT) 1 ++
        (regionBytes m (w64 cConst) (w64 oZero) (134-msg.length%136) ++
        regionBytes m (w64 cConst) (w64 (oPadT+2)) 1)) = _
      rw [dom, zeros, stop]
      simp only [List.append_assoc]
  change regionBytes m buf 0#64 (msg ++ preimage m (padPiecesV (w64 cConst) msg.length n oPadT)).length =
    msg ++ preimage m (padPiecesV (w64 cConst) msg.length n oPadT) at heap
  have lp : (ts12Pad 31 msg).length = 136*n := by
    unfold ts12Pad
    dsimp only
    split <;> simp only [List.length_append, List.length_singleton, List.length_replicate] <;> omega
  rw [padded, lp] at heap
  exact heap.symm

private theorem id_words (f : WebEntryFacts sp H Q m pre cfg ret v) :
    let origin := toU8 (originAt m v)
    let handle := toU8 (handleAt m v)
    let msg := strBytes "DRGNAME/WEB/IDENTITY/v1" ++ leBytesN 8 (w64 (4 + origin.length)) ++
        strBytes "WEB:" ++ origin ++ handle
    bytesToWords (ts12Pad 31 msg) = v.iw.take (17 * (v.x 86).toNat) := by
  have fit := f.idnBlocks.2.1
  have he := id_buffer f
  dsimp only at he ⊢
  rw [he, show 136 * (v.x 86).toNat = 8 * (17 * (v.x 86).toNat) by omega,
    show (0#64 : Word) = w64 (8*0) from rfl, as_words _ _ _ _ (by omega)]
  have l := f.iwAt.1
  apply List.ext_getElem (by simp [l]; omega)
  intro i h _
  have hi : i < 17 * (v.x 86).toNat := by simpa using h
  have e := f.iwAt.2 i (by omega)
  simp only [List.getElem_map, List.getElem_range, Nat.zero_add, List.getElem_take]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at e
  exact e.symm

private theorem selected_state (f : WebEntryFacts sp H Q m pre cfg ret v) :
    let st := ts12AbsorbLoop keccakP12Perm (List.replicate 25 0#64) (v.iw.take (17 * (v.x 86).toNat))
    v.ident = ⟨st.getD 0 0#64, st.getD 1 0#64, st.getD 2 0#64, st.getD 3 0#64⟩ := by
  have len := f.iwAt.1
  have step1 (k : Nat) :
      ts12AbsorbLoop keccakP12Perm (List.replicate 25 0#64) (v.iw.take (17+k)) =
      ts12AbsorbLoop keccakP12Perm v.s1 ((v.iw.drop 17).take k) := by
    rw [absorb_step _ _ _ (by omega), f.s1]
  have step2 (k : Nat) :
      ts12AbsorbLoop keccakP12Perm v.s1 ((v.iw.drop 17).take (17+k)) =
      ts12AbsorbLoop keccakP12Perm v.s2 ((v.iw.drop 34).take k) := by
    rw [absorb_step _ _ _ (by rw [List.length_drop]; omega), f.s2, List.drop_drop]
  have step3 (k : Nat) :
      ts12AbsorbLoop keccakP12Perm v.s2 ((v.iw.drop 34).take (17+k)) =
      ts12AbsorbLoop keccakP12Perm v.s3 ((v.iw.drop 51).take k) := by
    rw [absorb_step _ _ _ (by rw [List.length_drop]; omega), f.s3, List.drop_drop]
  have step4 : ts12AbsorbLoop keccakP12Perm v.s3 ((v.iw.drop 51).take 17) = v.s4 := by
    rw [absorb_step _ _ 0 (by rw [List.length_drop]; omega), List.take_zero, ts12AbsorbLoop_nil]
    exact f.s4.symm
  have lo := f.idnBlocks.1
  have hi := f.idnBlocks.2.1
  have nb : v.x 86 = 1#64 ∨ v.x 86 = 2#64 ∨ v.x 86 = 3#64 ∨ v.x 86 = 4#64 := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega
  dsimp only
  rw [f.ident]
  rcases nb with e | e | e | e
  · rw [e, show 17 * (1#64).toNat = 17 + 0 from rfl, step1, List.take_zero, ts12AbsorbLoop_nil] <;> rfl
  · rw [e, show 17 * (2#64).toNat = 17 + (17+0) from rfl, step1, step2, List.take_zero, ts12AbsorbLoop_nil] <;> rfl
  · rw [e, show 17 * (3#64).toNat = 17 + (17+(17+0)) from rfl, step1, step2, step3, List.take_zero, ts12AbsorbLoop_nil] <;> rfl
  · rw [e, show 17 * (4#64).toNat = 17 + (17+(17+17)) from rfl, step1, step2, step3, step4] <;> rfl

/-- No second origin or handle can be chosen for the locator. The bytes
used here are the very arrays from which the request is assembled. -/
theorem WebEntryFacts.identity (f : WebEntryFacts sp H Q m pre cfg ret v) :
    v.ident = webIdentity (toU8 (originAt m v)) (toU8 (handleAt m v)) ∧
    v.nameKey = webNameKey (toU8 (originAt m v)) (toU8 (handleAt m v)) v.tag := by
  have e : v.ident = webIdentity (toU8 (originAt m v)) (toU8 (handleAt m v)) := by
    unfold webIdentity ts12Perm32 ts12State
    have words := id_words f
    dsimp only [w64] at words
    rw [words]
    exact selected_state f
  refine ⟨e, ?_⟩
  rw [f.nameKey, e, webNameKey]
  simp only [List.append_nil, List.append_assoc]

#assert_std_axioms WebEntryFacts.identity
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
