import PanZk.Solana.FoldJoinWords

/-!
# The Join program of the Solana bank fold performs `Fold.JAct`

`joinCircuit_jact`: every application of the registered Join program (`CycleSound.JoinRelation`
of `joinCircuit` under `joinPorts`) joins a left and a right state into a state by one of the three
actions of `Fold.JAct`, on the registers `Fold.dec` reads from the words.

Which action is the selector the trace sets (`concat_sound`, `close_sound`, `chain_sound`). The
hypotheses of `joinCircuit_jact` are the registered relation itself and the left state's length,
which the ports fix (the left child's state is `stateWords` words).
-/

namespace PanZk.Solana.FoldJoin

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u wd oIdx addRow sumLin addRow_sum andRow_eq)
open PanZk.Passkey.Sha256Words (stream stream_congr stream_add length_stream stream_getD beByte vget
  digestBytes_stream list_ext_getD getD_take)
open PanZk.Passkey.Sha256Chain (mIdx hashRows hashRows_sound msgBytes outVec linkByteRow
  linkByteRow_sound length_msgBytes)
open PanZk.Solana.BankSlab (Raw serialize rawOf le64 bankHash)
open PanZk.Solana.Fold (stateWords tagAt h0At hAt kAt nAt firstAt lastAt activeAt accAt Word dec JAct)

set_option autoImplicit false

/-! ## The parts of a satisfying trace -/

structure Parts (w : Nat → BitVec 64) : Prop where
  mode : ∀ r ∈ modeRows, r.Sat w
  add : ∀ r ∈ addNoOverflowRows addX addY addS, r.Sat w
  acc : ∀ r ∈ accRows, r.Sat w
  concat : ∀ r ∈ concatRows, r.Sat w
  close : ∀ r ∈ closeRows, r.Sat w
  chain : ∀ r ∈ chainRows, r.Sat w
  opening : ∀ r ∈ openRows, r.Sat w
  bank : ∀ r ∈ bankRows, r.Sat w

theorem parts {w : Nat → BitVec 64} (h : ∀ r ∈ joinRows, r.Sat w) : Parts w where
  mode r hr := h r (by simp only [joinRows, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hr)))))))
  add r hr := h r (by simp only [joinRows, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hr)))))))
  acc r hr := h r (by simp only [joinRows, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inr hr))))))
  concat r hr := h r (by simp only [joinRows, List.mem_append]; exact .inl (.inl (.inl (.inl (.inr hr)))))
  close r hr := h r (by simp only [joinRows, List.mem_append]; exact .inl (.inl (.inl (.inr hr))))
  chain r hr := h r (by simp only [joinRows, List.mem_append]; exact .inl (.inl (.inr hr)))
  opening r hr := h r (by simp only [joinRows, List.mem_append]; exact .inl (.inr hr))
  bank r hr := h r (by simp only [joinRows, List.mem_append]; exact .inr hr)

/-- The shared adder. -/
theorem add_sound {w : Nat → BitVec 64} (P : Parts w) : (w addX).toNat + (w addY).toNat = (w addS).toNat :=
  addNoOverflowRows_sound P.add

/-- Coordinate `i` of `accS` is `accX i` plus the right state's coordinate `i`, modulo `2^16`. -/
theorem acc_sound {w : Nat → BitVec 64} (P : Parts w) (i : Fin 1024) :
    (w (accS i)).toNat % 65536 = ((w (accX i)).toNat % 65536 + (w (rW (accAt + i.val))).toNat % 65536) % 65536 := by
  have m : ∀ r ∈ [addRow (wd (accX i)) (wd (rW (accAt + i.val))) (accC i),
      SlabAndRow.eqLin (wd (accS i)) (sumLin (wd (accX i)) (wd (rW (accAt + i.val))) (accC i))], r.Sat w :=
    fun r hr => P.acc r (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hr⟩)
  have s := addRow_sum (m _ List.mem_cons_self)
  have e := (eqLin_sat_iff w _ _).1 (m _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [eval_word, s, eval_word, eval_word] at e
  rw [e, BitVec.toNat_add]
  omega

/-- The coordinates `accS` hold are those `accX` holds plus the right state's. -/
theorem rawOf_accS {w : Nat → BitVec 64} (P : Parts w) :
    rawOf w accS = Fold.plus (rawOf w accX) (dec (view w stateWords)).acc := by
  funext i
  apply Fin.ext
  rw [Fold.plus, Fin.val_add, acc_view]
  exact acc_sound P i

/-! ## Byte strings of the hashes -/

theorem stream_take (f : Nat → UInt32) (a b : Nat) : (stream f (a + b)).take (4 * a) = stream f a := by
  rw [stream_add]
  exact List.take_left' (length_stream f a)

/-- The digest of a compression region is the stream of its output words. -/
theorem digest_stream (b : Nat) (w : Nat → BitVec 64) :
    digestBytes (outVec b w) = stream (fun j => u (w (oIdx b j))) 8 := by
  rw [digestBytes_stream]
  apply stream_congr
  intro j hj
  simp [vget, outVec, hj]

/-- Message bytes `32 ..< 2080` of a chain whose words carry `rawLinkRows acc mw` are
`serialize (rawOf w acc)`. -/
theorem rawLink_take {acc : Fin 1024 → Nat} {mw : Nat → Nat} {w : Nat → BitVec 64}
    (h : ∀ r ∈ rawLinkRows acc mw, r.Sat w) :
    (stream (fun j => u (w (mw j))) (16 * (32 + 1))).take 2080 =
      (stream (fun j => u (w (mw j))) (16 * (32 + 1))).take 32 ++ serialize (rawOf w acc) := by
  apply list_ext_getD
  · rw [List.length_take, length_stream, List.length_append, List.length_take, length_stream,
      BankSlab.serialize_length]
    decide
  · intro p hp
    rw [List.length_take, length_stream] at hp
    rw [getD_take _ _ _ (by omega), stream_getD _ _ p (by omega)]
    by_cases lo : p < 32
    · rw [PanZk.Zkvm.Sha256XorAnd.getD_append_left (by rw [List.length_take, length_stream]; omega),
        getD_take _ _ _ lo, stream_getD _ _ p (by omega)]
    · rw [PanZk.Zkvm.Sha256XorAnd.getD_append_right (by rw [List.length_take, length_stream]; omega),
        List.length_take, length_stream, show min 32 (4 * (16 * (32 + 1))) = 32 from rfl]
      have row := h _ (List.mem_map.2 ⟨p - 32, List.mem_range.2 (by omega), rfl⟩)
      have e := linkByteRow_sound (Nat.mod_lt _ (by decide)) (by omega) row
      rw [show 32 + (p - 32) = p by omega] at e
      rw [e]
      simp only [serialize, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        show p - 32 < 2048 by omega, ↓reduceDIte, Option.getD_some, rawOf]
      rw [show (⟨(p - 32) / 2 % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = ⟨(p - 32) / 2, by omega⟩
        from Fin.ext (by simp only; omega)]
      by_cases ev : (p - 32) % 2 = 0
      · simp only [ev, ↓reduceIte, Nat.sub_zero, (BankSlab.beByte_low _).1]
      · simp only [ev, ↓reduceIte, show 3 - (p - 32) % 2 = 2 by omega, (BankSlab.beByte_low _).2]

/-- Eight little-endian bytes are `le64` of their value. -/
theorem leBytes_leNat : ∀ (bs : List UInt8), PanZk.Solana.leBytes bs.length (Fold.leNat bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb := b.toNat_lt
    simp only [List.length_cons, PanZk.Solana.leBytes, Fold.leNat, List.foldr_cons]
    rw [show (b.toNat + 256 * List.foldr (fun b acc => b.toNat + 256 * acc) 0 bs) % 256 = b.toNat by omega,
      show (b.toNat + 256 * List.foldr (fun b acc => b.toNat + 256 * acc) 0 bs) / 256 =
        List.foldr (fun b acc => b.toNat + 256 * acc) 0 bs by omega, UInt8.ofNat_toNat]
    exact congrArg _ (leBytes_leNat bs)

theorem leNat_lt : ∀ (bs : List UInt8), Fold.leNat bs < 256 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have hb := b.toNat_lt
    have ih := leNat_lt bs
    simp only [Fold.leNat, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    have : 256 * (List.foldr (fun b acc => b.toNat + 256 * acc) 0 bs + 1) ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_left _ ih
    rw [Nat.mul_comm (256 ^ bs.length)]
    omega

theorem le64_leNat (bs : List UInt8) (h : bs.length = 8) : le64 (UInt64.ofNat (Fold.leNat bs)) = bs := by
  have lt := leNat_lt bs
  rw [h] at lt
  rw [le64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using lt), ← h, leBytes_leNat]

/-! ## Concatenation -/

/-- The concatenation's head rows. -/
private theorem concatHead {w : Nat → BitVec 64} (P : Parts w) {r : SlabAndRow}
    (hr : r ∈ [bitRow fC (lW tagAt) false, bitRow fC (rW tagAt) false, bitRow fC (lW activeAt) false,
   bitRow fC (rW activeAt) false,
   carryRow (wd (lW nAt)) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero nzA,
   carryRow (wd (rW nAt)) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero nzB,
   ⟨mask nzA, mask nzB, wd gW⟩, ⟨wd fC, wd gW, wd hW⟩, topBitRow (.sel hW) ltC 1#64,
   eqRow fC (oW tagAt) SlabLin.zero, eqRow fC (oW activeAt) SlabLin.zero,
   eqRow fC addX (wd (lW nAt)), eqRow fC addY (wd (rW nAt)), eqRow fC (oW nAt) (wd addS)]) :
    r.Sat w :=
  P.concat r (by unfold concatRows; simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl hr)))))

/-- Output word `firstAt + j` is the left word when the left `n` is nonzero, else the right one;
output word `lastAt + j` the right word when the right `n` is nonzero, else the left one. -/
private theorem selects {w : Nat → BitVec 64} (P : Parts w) (hc : w fC = BitVec.allOnes 64) (j : Nat)
    (hj : j < 8) :
    w (oW (firstAt + j)) = (if (w (lW nAt)).toNat ≠ 0 then w (lW (firstAt + j)) else w (rW (firstAt + j))) ∧
    w (oW (lastAt + j)) = (if (w (rW nAt)).toNat ≠ 0 then w (rW (lastAt + j)) else w (lW (lastAt + j))) := by
  have m : ∀ {r}, r ∈ [⟨mask nzA, (wd (lW (firstAt + j))).xor (wd (rW (firstAt + j))), wd (selF j)⟩,
      eqRow fC (oW (firstAt + j)) ((wd (rW (firstAt + j))).xor (wd (selF j))),
      ⟨mask nzB, (wd (rW (lastAt + j))).xor (wd (lW (lastAt + j))), wd (selL j)⟩,
      eqRow fC (oW (lastAt + j)) ((wd (lW (lastAt + j))).xor (wd (selL j)))] → r.Sat w := fun hr =>
    P.concat _ (by unfold concatRows; simp only [List.mem_append]
                   exact .inl (.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hr⟩)))
  have mA := mask_nonzero (concatHead P (r := carryRow (wd (lW nAt)) (SlabLin.const (BitVec.allOnes 64))
    SlabLin.zero nzA) (by simp))
  have mB := mask_nonzero (concatHead P (r := carryRow (wd (rW nAt)) (SlabLin.const (BitVec.allOnes 64))
    SlabLin.zero nzB) (by simp))
  have sF := andRow_eq (m (r := ⟨mask nzA, (wd (lW (firstAt + j))).xor (wd (rW (firstAt + j))), wd (selF j)⟩)
    (by simp))
  have oF := eqRow_sound (m (r := eqRow fC (oW (firstAt + j)) ((wd (rW (firstAt + j))).xor (wd (selF j))))
    (by simp)) hc
  have sL := andRow_eq (m (r := ⟨mask nzB, (wd (rW (lastAt + j))).xor (wd (lW (lastAt + j))), wd (selL j)⟩)
    (by simp))
  have oL := eqRow_sound (m (r := eqRow fC (oW (lastAt + j)) ((wd (lW (lastAt + j))).xor (wd (selL j))))
    (by simp)) hc
  rw [eval_word, mA, eval_xor, eval_word, eval_word] at sF
  rw [eval_word, mB, eval_xor, eval_word, eval_word] at sL
  rw [eval_xor, eval_word, eval_word] at oF oL
  exact ⟨oF.trans (select_eq sF), oL.trans (select_eq sL)⟩

theorem concat_sound {w : Nat → BitVec 64} (P : Parts w) (hc : w fC = BitVec.allOnes 64) :
    JAct (dec (view w 0)) (dec (view w stateWords)) (dec (view w (2 * stateWords))) := by
  have nA : (dec (view w 0)).n = (w (lW nAt)).toNat := by rw [n_view, Nat.zero_add]; rfl
  have nB : (dec (view w stateWords)).n = (w (rW nAt)).toNat := n_view w stateWords
  have eqs : ∀ {a : Nat} {b : SlabLin}, eqRow fC a b ∈ [bitRow fC (lW tagAt) false, bitRow fC (rW tagAt) false,
      bitRow fC (lW activeAt) false, bitRow fC (rW activeAt) false,
      carryRow (wd (lW nAt)) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero nzA,
      carryRow (wd (rW nAt)) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero nzB,
      ⟨mask nzA, mask nzB, wd gW⟩, ⟨wd fC, wd gW, wd hW⟩, topBitRow (.sel hW) ltC 1#64,
      eqRow fC (oW tagAt) SlabLin.zero, eqRow fC (oW activeAt) SlabLin.zero,
      eqRow fC addX (wd (lW nAt)), eqRow fC addY (wd (rW nAt)), eqRow fC (oW nAt) (wd addS)] →
      w a = b.eval w := fun hr => eqRow_sound (concatHead P hr) hc
  apply JAct.concat
  · rw [banks_view, Nat.zero_add]; exact bitRow_sound (concatHead P (r := bitRow fC (lW tagAt) false) (by simp)) hc
  · rw [banks_view]; exact bitRow_sound (concatHead P (r := bitRow fC (rW tagAt) false) (by simp)) hc
  · rw [active_view, Nat.zero_add]
    exact bitRow_sound (concatHead P (r := bitRow fC (lW activeAt) false) (by simp)) hc
  · rw [active_view]; exact bitRow_sound (concatHead P (r := bitRow fC (rW activeAt) false) (by simp)) hc
  · -- The addresses increase across the seam.
    rw [nA, nB]
    by_cases za : (w (lW nAt)).toNat = 0
    · exact .inl za
    by_cases zb : (w (rW nAt)).toNat = 0
    · exact .inr (.inl zb)
    refine .inr (.inr ?_)
    have mA := mask_nonzero (concatHead P (r := carryRow (wd (lW nAt)) (SlabLin.const (BitVec.allOnes 64))
      SlabLin.zero nzA) (by simp))
    have mB := mask_nonzero (concatHead P (r := carryRow (wd (rW nAt)) (SlabLin.const (BitVec.allOnes 64))
      SlabLin.zero nzB) (by simp))
    have g : w gW = BitVec.allOnes 64 := by
      have e := andRow_eq (concatHead P (r := ⟨mask nzA, mask nzB, wd gW⟩) (by simp))
      rw [eval_word, mA, mB, ite_eq_left za, ite_eq_left zb, BitVec.allOnes_and] at e
      exact e
    have hh : w hW = BitVec.allOnes 64 := by
      have e := andRow_eq (concatHead P (r := ⟨wd fC, wd gW, wd hW⟩) (by simp))
      rw [eval_word, eval_word, eval_word, hc, g, BitVec.allOnes_and] at e
      exact e
    have top := topBitRow_sound (concatHead P (r := topBitRow (.sel hW) ltC 1#64) (by simp)) hh
    have rowsLt : ∀ r ∈ BankStep.ltRows ((List.range 32).map fun p => (wd (byteA p), wd (byteB p))) ltC,
        r.Sat w := fun r hr =>
      P.concat r (by unfold concatRows; simp only [List.mem_append]; exact .inl (.inl (.inr hr)))
    have lt := (BankStep.ltRows_sound w _ ltC (by simp) rowsLt).1 (by rw [top]; rfl)
    simp only [List.map_map, Function.comp_def, eval_word] at lt
    have bytesA : ∀ p, p < 32 → (w (byteA p)).toNat = BankStep.imgByte w lastAt p := fun p hp =>
      BankStep.byteRow_sound (P.concat _ (by
        unfold concatRows; simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (.inr (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩)))))))
    have bytesB : ∀ p, p < 32 → (w (byteB p)).toNat = BankStep.imgByte w (rW firstAt) p := fun p hp =>
      BankStep.byteRow_sound (P.concat _ (by
        unfold concatRows; simp only [List.mem_append]
        exact .inl (.inl (.inl (.inr (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩))))))
    apply BankStep.lex_of_D_lt _ _ (by rw [last_view, first_view, leStream_length, leStream_length])
    rw [last_view, first_view, leStream_toNat, leStream_toNat, Nat.zero_add]
    have eA : (List.range 32).map (BankStep.imgByte w lastAt) = (List.range 32).map fun p => (w (byteA p)).toNat :=
      List.map_congr_left fun p hp => (bytesA p (List.mem_range.1 hp)).symm
    have eB : (List.range 32).map (BankStep.imgByte w (stateWords + firstAt)) =
        (List.range 32).map fun p => (w (byteB p)).toNat :=
      List.map_congr_left fun p hp => (bytesB p (List.mem_range.1 hp)).symm
    rw [eA, eB]
    exact lt
  · rw [banks_view, ← oW, eqs (a := oW tagAt) (b := SlabLin.zero) (by simp), eval_zero]; rfl
  · rw [active_view, ← oW, eqs (a := oW activeAt) (b := SlabLin.zero) (by simp), eval_zero]; rfl
  · rw [n_view, ← oW, eqs (a := oW nAt) (b := wd addS) (by simp), eval_word, ← add_sound P,
      eqs (a := addX) (b := wd (lW nAt)) (by simp), eqs (a := addY) (b := wd (rW nAt)) (by simp),
      eval_word, eval_word, nA, nB]
  · rw [nA, first_view, first_view, first_view]
    by_cases za : (w (lW nAt)).toNat = 0
    · rw [ite_eq_left za]
      apply leStream_congr
      intro j hj
      have s := (selects P hc j hj).1
      rw [ite_eq_right (by simpa using za)] at s
      simp only [oW, rW, Nat.add_assoc] at s ⊢
      rw [s]
    · rw [ite_eq_right za]
      apply leStream_congr
      intro j hj
      have s := (selects P hc j hj).1
      rw [ite_eq_left za] at s
      simp only [oW, lW, Nat.add_assoc, Nat.zero_add] at s ⊢
      rw [s]
  · rw [nB, last_view, last_view, last_view]
    by_cases zb : (w (rW nAt)).toNat = 0
    · rw [ite_eq_left zb]
      apply leStream_congr
      intro j hj
      have s := (selects P hc j hj).2
      rw [ite_eq_right (by simpa using zb)] at s
      simp only [oW, lW, Nat.add_assoc, Nat.zero_add] at s ⊢
      rw [s]
    · rw [ite_eq_right zb]
      apply leStream_congr
      intro j hj
      have s := (selects P hc j hj).2
      rw [ite_eq_left zb] at s
      simp only [oW, rW, Nat.add_assoc] at s ⊢
      rw [s]
  · funext i
    apply Fin.ext
    have m : ∀ {r}, r ∈ [eqRow fC (accX i) (wd (lW (accAt + i.val))), eqRow fC (oW (accAt + i.val)) (wd (accS i))] →
        r.Sat w := fun hr => P.concat _ (by
          unfold concatRows; simp only [List.mem_append]
          exact .inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hr⟩))
    have x := eqRow_sound (m (r := eqRow fC (accX i) (wd (lW (accAt + i.val)))) (by simp)) hc
    have o := eqRow_sound (m (r := eqRow fC (oW (accAt + i.val)) (wd (accS i))) (by simp)) hc
    rw [eval_word] at x o
    rw [Fold.plus, Fin.val_add, acc_view, acc_view, acc_view, ← oW, o, acc_sound P i, x, Nat.zero_add]
    rfl

/-! ## Closing a bank -/

/-- The close's head rows. -/
private theorem closeHead {w : Nat → BitVec 64} (P : Parts w) {r : SlabAndRow}
    (hr : r ∈ [bitRow fK (lW tagAt) true, bitRow fK (rW tagAt) false, bitRow fK (rW activeAt) false,
   carryRow (wd (rW nAt)) (SlabLin.const (BitVec.ofNat 64 (2 ^ 64 - 65537))) SlabLin.zero boundC,
   topBitRow (.sel fK) boundC 0#64,
   eqRow fK (oW tagAt) (SlabLin.const 1#64),
   eqRow fK addX (wd (lW kAt)), eqRow fK addY (SlabLin.const 1#64), eqRow fK (oW kAt) (wd addS)]) :
    r.Sat w :=
  P.close r (List.mem_append_left _ hr)

/-- The close's rows of word `j` of the hashes. -/
private theorem closeWord {w : Nat → BitVec 64} (P : Parts w) {j : Nat} (hj : j < 8) {r : SlabAndRow}
    (hr : r ∈ [lowRow fK (oIdx openOut j) (lW (hAt + j)), lowRow fK (mIdx bankBase j) (lW (hAt + j)),
     eqRow fK (oW (h0At + j)) (wd (lW (h0At + j))), eqRow fK (oW (hAt + j)) (wd (oIdx digestBase j))]) :
    r.Sat w :=
  P.close r (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hr⟩))

/-- The 72-byte inner message of the bank hash. -/
private theorem take72 (M : List UInt8) :
    M.take 72 = M.take 32 ++ (M.drop 32).take 8 ++ (M.drop 40).take 32 := by
  rw [show 72 = 32 + (8 + 32) from rfl, List.take_add, List.take_add, List.drop_drop, List.append_assoc]

theorem close_sound {w : Nat → BitVec 64} (P : Parts w) (hk : w fK = BitVec.allOnes 64) :
    JAct (dec (view w 0)) (dec (view w stateWords)) (dec (view w (2 * stateWords))) := by
  -- The opening: the left chain's hash is SHA-256 of `inner ‖ serialize (rawOf w accX)`.
  have oRows : ∀ r ∈ hashRows openBase 32 2080, r.Sat w := fun r hr => P.opening r (List.mem_append_left _ hr)
  have oLink : ∀ r ∈ rawLinkRows accX (mIdx openBase), r.Sat w := fun r hr =>
    P.opening r (List.mem_append_right _ hr)
  have opening := hashRows_sound openBase 32 2080 w (by decide) oRows
  have hOpen : digestBytes (outVec (openBase + 936 * 32) w) = (dec (view w 0)).h := by
    rw [digest_stream, h_view]
    apply stream_congr
    intro j hj
    have e := lowRow_sound (closeWord P hj (r := lowRow fK (oIdx openOut j) (lW (hAt + j)))
      List.mem_cons_self) hk
    exact e.trans (by simp only [lW, Nat.zero_add])
  -- The bank hash.
  have b1 : ∀ r ∈ hashRows bankBase 1 72, r.Sat w := fun r hr =>
    P.bank r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have b2 : ∀ r ∈ hashRows outerBase 32 2080, r.Sat w := fun r hr =>
    P.bank r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  have b3 : ∀ r ∈ innerLinkRows, r.Sat w := fun r hr =>
    P.bank r (List.mem_append_left _ (List.mem_append_right _ hr))
  have b4 : ∀ r ∈ rawLinkRows accS (mIdx outerBase), r.Sat w := fun r hr =>
    P.bank r (List.mem_append_right _ hr)
  have inner := hashRows_sound bankBase 1 72 w (by decide) b1
  have outer := hashRows_sound outerBase 32 2080 w (by decide) b2
  have innerLink : (stream (fun j => u (w (mIdx outerBase j))) (16 * (32 + 1))).take 32 =
      digestBytes (outVec (bankBase + 936 * 1) w) := by
    have t := stream_take (fun j => u (w (mIdx outerBase j))) 8 520
    rw [show 4 * 8 = 32 from rfl, show 8 + 520 = 16 * (32 + 1) from rfl] at t
    rw [t, digest_stream]
    apply stream_congr
    intro j hj
    have e := (eqLin_sat_iff w _ _).1 (b3 _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
    rw [eval_word, eval_word] at e
    rw [e]
  have hA : (msgBytes bankBase (1 + 1) w).take 32 = (dec (view w 0)).h := by
    have t := stream_take (fun j => u (w (mIdx bankBase j))) 8 24
    rw [show 4 * 8 = 32 from rfl, show 8 + 24 = 16 * (1 + 1) from rfl] at t
    rw [msgBytes, t, h_view]
    apply stream_congr
    intro j hj
    have e := lowRow_sound (closeWord P hj (r := lowRow fK (mIdx bankBase j) (lW (hAt + j)))
      (List.mem_cons_of_mem _ List.mem_cons_self)) hk
    simp only [lW, Nat.zero_add] at e ⊢
    rw [e]
  have lenM : (msgBytes bankBase (1 + 1) w).length = 128 := by rw [length_msgBytes]
  have lenS : (((msgBytes bankBase (1 + 1) w).drop 32).take 8).length = 8 := by
    simp only [List.length_take, List.length_drop, lenM]; rfl
  have dig : (dec (view w (2 * stateWords))).h = digestBytes (outVec digestBase w) := by
    rw [digest_stream, h_view]
    apply stream_congr
    intro j hj
    have e := eqRow_sound (closeWord P hj (r := eqRow fK (oW (hAt + j)) (wd (oIdx digestBase j)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hk
    rw [eval_word] at e
    simp only [oW, Nat.add_assoc] at e ⊢
    rw [e]
  apply JAct.close _ _ _ (UInt64.ofNat (Fold.leNat (((msgBytes bankBase (1 + 1) w).drop 32).take 8)))
    (((msgBytes bankBase (1 + 1) w).drop 40).take 32) ((msgBytes openBase (32 + 1) w).take 32) (rawOf w accX)
  · rw [banks_view, Nat.zero_add]; exact bitRow_sound (closeHead P (r := bitRow fK (lW tagAt) true) (by simp)) hk
  · rw [banks_view]; exact bitRow_sound (closeHead P (r := bitRow fK (rW tagAt) false) (by simp)) hk
  · rw [active_view]; exact bitRow_sound (closeHead P (r := bitRow fK (rW activeAt) false) (by simp)) hk
  · -- At most 65536 changes: no carry out of `n + (2^64 - 65537)`.
    rw [n_view]
    have s := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi)
      (closeHead P (r := carryRow (wd (rW nAt)) (SlabLin.const (BitVec.ofNat 64 (2 ^ 64 - 65537)))
        SlabLin.zero boundC) (by simp))).1
    have t := topBitRow_sound (closeHead P (r := topBitRow (.sel fK) boundC 0#64) (by simp)) hk
    rw [t, eval_word, eval_const, eval_zero] at s
    simp only [BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat] at s
    have : (w (rW nAt)).toNat < 65537 := by
      apply Nat.lt_of_not_le
      intro c
      rw [ite_eq_left (by omega)] at s
      exact absurd s (by decide)
    change (w (rW nAt)).toNat ≤ 65536
    omega
  · simp only [List.length_take, List.length_drop, lenM]; rfl
  · simp only [List.length_take, length_msgBytes]; rfl
  · rw [← hOpen, ← opening, msgBytes, rawLink_take oLink]
  · rw [banks_view, ← oW, eqRow_sound (closeHead P (r := eqRow fK (oW tagAt) (SlabLin.const 1#64)) (by simp)) hk,
      eval_const]
    rfl
  · rw [h0_view, h0_view]
    apply stream_congr
    intro j hj
    have e := eqRow_sound (closeWord P hj (r := eqRow fK (oW (h0At + j)) (wd (lW (h0At + j))))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hk
    rw [eval_word] at e
    simp only [oW, lW, Nat.add_assoc, Nat.zero_add] at e ⊢
    rw [e]
  · rw [dig, show digestBase = outerBase + 936 * 32 from rfl, ← outer, msgBytes, rawLink_take b4, innerLink,
      ← inner, take72, hA, bankHash, le64_leNat _ lenS, ← rawOf_accS P]
  · rw [k_view, k_view, ← oW,
      eqRow_sound (closeHead P (r := eqRow fK (oW kAt) (wd addS)) (by simp)) hk, eval_word, ← add_sound P,
      eqRow_sound (closeHead P (r := eqRow fK addX (wd (lW kAt))) (by simp)) hk,
      eqRow_sound (closeHead P (r := eqRow fK addY (SlabLin.const 1#64)) (by simp)) hk,
      eval_word, eval_const, Nat.zero_add]
    rfl

/-! ## Chaining two chains of banks -/

private theorem chainHead {w : Nat → BitVec 64} (P : Parts w) {r : SlabAndRow}
    (hr : r ∈ [bitRow fH (lW tagAt) true, bitRow fH (rW tagAt) true,
   eqRow fH (oW tagAt) (SlabLin.const 1#64),
   eqRow fH addX (wd (lW kAt)), eqRow fH addY (wd (rW kAt)), eqRow fH (oW kAt) (wd addS)]) :
    r.Sat w :=
  P.chain r (List.mem_append_left _ hr)

private theorem chainWord {w : Nat → BitVec 64} (P : Parts w) {j : Nat} (hj : j < 8) {r : SlabAndRow}
    (hr : r ∈ [lowRow fH (lW (hAt + j)) (rW (h0At + j)),
     eqRow fH (oW (h0At + j)) (wd (lW (h0At + j))), eqRow fH (oW (hAt + j)) (wd (rW (hAt + j)))]) :
    r.Sat w :=
  P.chain r (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hr⟩))

theorem chain_sound {w : Nat → BitVec 64} (P : Parts w) (hh : w fH = BitVec.allOnes 64) :
    JAct (dec (view w 0)) (dec (view w stateWords)) (dec (view w (2 * stateWords))) := by
  apply JAct.chain
  · rw [banks_view, Nat.zero_add]; exact bitRow_sound (chainHead P (r := bitRow fH (lW tagAt) true) (by simp)) hh
  · rw [banks_view]; exact bitRow_sound (chainHead P (r := bitRow fH (rW tagAt) true) (by simp)) hh
  · rw [h_view, h0_view]
    apply stream_congr
    intro j hj
    have e := lowRow_sound (chainWord P hj (r := lowRow fH (lW (hAt + j)) (rW (h0At + j))) (by simp)) hh
    simp only [lW, rW, Nat.add_assoc, Nat.zero_add] at e ⊢
    rw [e]
  · rw [banks_view, ← oW, eqRow_sound (chainHead P (r := eqRow fH (oW tagAt) (SlabLin.const 1#64)) (by simp)) hh,
      eval_const]
    rfl
  · rw [h0_view, h0_view]
    apply stream_congr
    intro j hj
    have e := eqRow_sound (chainWord P hj (r := eqRow fH (oW (h0At + j)) (wd (lW (h0At + j)))) (by simp)) hh
    rw [eval_word] at e
    simp only [oW, lW, Nat.add_assoc, Nat.zero_add] at e ⊢
    rw [e]
  · rw [h_view, h_view]
    apply stream_congr
    intro j hj
    have e := eqRow_sound (chainWord P hj (r := eqRow fH (oW (hAt + j)) (wd (rW (hAt + j)))) (by simp)) hh
    rw [eval_word] at e
    simp only [oW, rW, Nat.add_assoc] at e ⊢
    rw [e]
  · rw [k_view, k_view, k_view, ← oW,
      eqRow_sound (chainHead P (r := eqRow fH (oW kAt) (wd addS)) (by simp)) hh, eval_word, ← add_sound P,
      eqRow_sound (chainHead P (r := eqRow fH addX (wd (lW kAt))) (by simp)) hh,
      eqRow_sound (chainHead P (r := eqRow fH addY (wd (rW kAt))) (by simp)) hh,
      eval_word, eval_word, Nat.zero_add]
    rfl

/-! ## The registered relation -/

/-- The declared input words are the left state's words then the right state's. -/
theorem stateIn_split (w : Nat → Word) :
    joinPorts.stateIn.map w = view w 0 ++ view w stateWords := by
  rw [show joinPorts.stateIn = List.range (stateWords + stateWords) by simp only [joinPorts, Nat.two_mul],
    List.range_add, List.map_append, List.map_map]
  simp only [view, Nat.zero_add]
  rfl

theorem stateOut_view (w : Nat → Word) : joinPorts.stateOut.map w = view w (2 * stateWords) := by
  unfold joinPorts view
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  show w (i + 2 * stateWords) = w (2 * stateWords + i)
  rw [Nat.add_comm]

/-- **The Join program performs `Fold.JAct`.** Every application of the registered Join program to a
left state `l` of `stateWords` words and a right state `r`, ending at `t`, concatenates two runs of
changes, closes a bank on a chain, or chains two chains of banks, on the registers `Fold.dec` reads.
The length of `l` is what `joinPorts` gives the left child's state. -/
theorem joinCircuit_jact {l r x t : List Word}
    (h : PanZk.Zkvm.CycleSound.JoinRelation joinCircuit joinPorts l r x t) (hl : l.length = stateWords) :
    JAct (dec l) (dec r) (dec t) := by
  obtain ⟨w, sat, _, hin, _, hout⟩ := h
  rw [stateIn_split] at hin
  have el : l = view w 0 := (List.append_inj hin (by rw [hl]; simp [view])).1.symm
  have er : r = view w stateWords := (List.append_inj hin (by rw [hl]; simp [view])).2.symm
  rw [el, er, ← hout, stateOut_view]
  have rows : ∀ r ∈ joinRows, r.Sat w := fun r hr =>
    (PanZk.Zkvm.WordCompile.slabRowToWord_sat_iff r w).1 (sat.1 _ (List.mem_map.2 ⟨r, hr, rfl⟩))
  have P := parts rows
  have bools : ∀ i ∈ [fC, fK, fH], w i = 0#64 ∨ w i = BitVec.allOnes 64 := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact boolRow_sound _ w (P.mode _ (by simp [modeRows]))
    · exact boolRow_sound _ w (P.mode _ (by simp [modeRows]))
    · exact boolRow_sound _ w (P.mode _ (by simp [modeRows]))
  obtain ⟨i, hi, on⟩ := oneRow_sound [fC, fK, fH] w (P.mode _ (by simp [modeRows])) bools
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact concat_sound P on
  · exact close_sound P on
  · exact chain_sound P on

#assert_std_axioms concat_sound close_sound chain_sound joinCircuit_jact

end PanZk.Solana.FoldJoin
