import PanZk.Zkvm.TransparentEmit
import PanZk.Zkvm.TransparentRunSound
import PanZk.Zkvm.TransparentReplaySound
import Dsig.Tactics.StdAxioms

/-! # What an accepted run of the transparent child book establishes

`TransparentEmit.book steps calls op` is the book the emitter writes: region 0
is the driver (`driverSrc`), region `i + 1` runs step `i`'s verifier program
(`TransparentRun.runSrc`), region `1 + steps.length` is the duplex replay
chain over the call table `calls` (`TransparentReplay.replaySrc`), region
`2 + steps.length` its hand-off (`TransparentReplay.finishSrc`), region
`3 + steps.length` the binding step (`op.bind`), and the opening's regions
(`op.book`, relocated by `FpPcsLink.relocate`) follow.

`driver_sound`: a record of region 0 that derives in the book's semantics
(`SemVmRefine.BookSem`) with selector `0` and status `0` states, for the
stream pointers `pAbs`, `pSq`, the exports pointer `pExp` and the opening's
arena `pOpen` the descriptor cells at `arg0` hold, that

* the streams at `pAbs` and `pSq` replay the duplex schedule `calls`, the
  final state after the drawn words (`TransparentReplaySound.Replays`);
* every step's program accepts the lane streams `pAbs`, `pSq`, `pExp`
  (`TransparentRun.accepts`);
* the binding step accepts the streams `pAbs`, `pSq`, `pExp`, `pOpen`;
* `pOpen` is an even cell below `2 ^ 32`, and a record of the opening's entry
  (region `4 + steps.length`, arguments `0`, carried `pOpen`) derives in the
  book's semantics with status `0`.

The driver's own checks give the pointer bounds the replay chain needs; the
dense region numbering gives that each region id names one source.
`compiled_run_accepts` needs no bound on any pointer: a step reads cell
`base + off / 2` by a wrapping addition, which is how `heapStream` reads it. -/

namespace PanZk.Zkvm.TransparentDriver

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentRun (VOp wellFormed accepts laneStreams heapStream runSrc runSrc_regionId runs_accepts
  regionC_ops regionC_ncarry regionC_regionId pushAll_vals)
open PanZk.Zkvm.TransparentReplay (OpSat OpsSat outsSum simple run_sat opsSat_append outsSum_append maskOf_bit
  toNat_small replaySrc replaySrc_regionId replay_sound Replays absorbed drawn regionC_ret finishSrc finishSrc_regionId)
open PanZk.Zkvm.TransparentEmit (Step Opening book stepPairs stepSrcs driverSrc driverOps stepOps stepsOps ptrBound
  absorbedWords drawnWords replaySelector openingSelector)

set_option autoImplicit false

/-! ## The driver's operations -/

theorem driverSrc_ops (steps : List (Nat × Nat)) (replayId : Nat) (calls : List (Nat × Bool)) :
    (driverSrc steps replayId calls).ops = driverOps steps replayId calls := by
  unfold driverSrc SP.region
  rw [regionC_ops]
  show ((driverOps steps replayId calls).reverse ++ []).reverse = _
  rw [List.append_nil, List.reverse_reverse]

theorem driverSrc_regionId (steps : List (Nat × Nat)) (replayId : Nat) (calls : List (Nat × Bool)) :
    (driverSrc steps replayId calls).regionId = 0 := regionC_regionId ..

theorem driverSrc_ncarry (steps : List (Nat × Nat)) (replayId : Nat) (calls : List (Nat × Bool)) :
    (driverSrc steps replayId calls).ncarry = 0 := regionC_ncarry ..

theorem stepsOps_simple : ∀ (steps : List (Nat × Nat)) (nw : Nat), (stepsOps nw steps).all simple = true
  | [], _ => rfl
  | (_, _) :: rest, nw => by
    show (stepOps nw _ _ ++ stepsOps (nw + 6) rest).all simple = true
    rw [List.all_append, stepsOps_simple rest (nw + 6)]
    rfl

theorem driverOps_simple (steps : List (Nat × Nat)) (replayId : Nat) (calls : List (Nat × Bool)) :
    (driverOps steps replayId calls).all simple = true := by
  unfold driverOps
  rw [List.all_append, List.all_append, List.all_append, stepsOps_simple]
  rfl

theorem outsSum_stepsOps : ∀ (steps : List (Nat × Nat)) (nw : Nat), outsSum (stepsOps nw steps) = 6 * steps.length
  | [], _ => rfl
  | (_, _) :: rest, nw => by
    show outsSum (stepOps nw _ _ ++ stepsOps (nw + 6) rest) = _
    rw [outsSum_append, outsSum_stepsOps rest (nw + 6), List.length_cons]
    show 6 + _ = _
    omega

theorem outs_not (a : Nat) : (SOp.not a).outs = 1 := rfl

section Sat

variable (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (L : List (Query × Reply))
  (w : Nat → BitVec 64)

/-- The driver's head: the descriptor cells and the two bound checks. -/
theorem driverHead_sat (calls : List (Nat × Bool)) (hsel : w 1 = 0#64)
    (h : OpsSat heap sponge L w 2
      [.const 1#64, .const 0#64, .consRead 2 0, .const 1#64, .add 0 6, .consRead 2 7, .isZero 1,
        .const (BitVec.ofNat 64 (ptrBound (absorbedWords calls))), .ltu 4 11, .not 12, .trap 13,
        .const (BitVec.ofNat 64 (ptrBound (drawnWords calls))), .ltu 5 14, .not 15, .trap 16]) :
    w 3 = 0#64 ∧ w 4 = (heap (w 0)).1 ∧ w 5 = (heap (w 0)).2 ∧ w 8 = (heap (w 0 + 1#64)).1 ∧
      w 9 = (heap (w 0 + 1#64)).2 ∧ w 10 = BitVec.allOnes 64 ∧ (w 4).toNat < ptrBound (absorbedWords calls) ∧
      (w 5).toNat < ptrBound (drawnWords calls) := by
  simp only [OpsSat, OpSat, TransparentReplay.outs_const, TransparentReplay.outs_consRead,
    TransparentReplay.outs_add, TransparentReplay.outs_isZero, TransparentReplay.outs_ltu,
    TransparentReplay.outs_trap, outs_not, Nat.reduceAdd, Nat.reduceLT, true_implies] at h
  obtain ⟨h2, h3, h45, h6, h7, h89, h10, h11, h12, h13, h13t, h14, h15, h16, h16t, -⟩ := h
  have hb2 : (w 2).getLsbD 0 = true := by rw [h2]; decide
  have hB : ∀ t, ptrBound t < 2 ^ 64 := fun t => by unfold ptrBound; omega
  have hlt : ∀ (x : BitVec 64) (t : Nat), (~~~maskOf (decide (x.toNat < (BitVec.ofNat 64 (ptrBound t)).toNat))).getLsbD 0
      = false → x.toNat < ptrBound t := fun x t hx => by
    rw [BitVec.getLsbD_not, maskOf_bit, toNat_small _ (hB t)] at hx
    simpa using hx
  refine ⟨h3, (h45 hb2).1, (h45 hb2).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(h89 hb2).1, h7, h6]
  · rw [(h89 hb2).2, h7, h6]
  · rw [h10, hsel]; rfl
  · rw [h13, h12, h11] at h13t
    exact hlt _ _ h13t
  · rw [h16, h15, h14] at h16t
    exact hlt _ _ h16t

/-- **The steps.** With selector `0` every step's call is enabled: for each
`(sel, region)` the log holds a call of `region` on the two stream pointers
and the exports pointer whose reply has status `0`. -/
theorem steps_sat (hsel : w 1 = 0#64) (h10 : w 10 = BitVec.allOnes 64) :
    ∀ (steps : List (Nat × Nat)) (nw : Nat), 11 ≤ nw → OpsSat heap sponge L w nw (stepsOps nw steps) →
      ∀ p ∈ steps, ∃ f rep, (Query.call (BitVec.ofNat 64 p.2) (w 4) (w 5) f [w 8], rep) ∈ L ∧
        rep.getD 2 0#64 = 0#64
  | [], _, _, _ => fun _ hp => absurd hp (List.not_mem_nil)
  | (sel, region) :: rest, nw, hnw, h => by
    have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
    change OpsSat heap sponge L w nw (stepOps nw sel region ++ stepsOps (nw + 6) rest) at h
    rw [opsSat_append] at h
    obtain ⟨h1, h2⟩ := h
    have h6 : outsSum (stepOps nw sel region) = 6 := rfl
    rw [h6] at h2
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [stepOps, OpsSat, OpSat, TransparentReplay.outs_const, TransparentReplay.outs_xor,
        TransparentReplay.outs_isZero, TransparentReplay.outs_or] at h1
      obtain ⟨-, -, -, hor, hreg, hcall, -⟩ := h1
      have hen : w (nw + 3) = BitVec.allOnes 64 := by
        rw [wc (show nw + 3 = nw + 1 + 1 + 1 by omega), hor (by omega) (by omega), h10, BitVec.allOnes_or]
      obtain ⟨f, rep, hmem, hst, -⟩ := hcall (by omega) (by omega) (by omega) (by omega)
        (fun i hi => by rw [List.mem_singleton.mp hi]; omega) (by rw [hen]; decide)
      refine ⟨f, rep, ?_, hst⟩
      rw [wc (show nw + 1 + 1 + 1 + 1 = nw + 4 by omega)] at hreg
      rw [wc (show nw + 4 = nw + 1 + 1 + 1 + 1 by omega)] at hmem
      rw [← hreg]
      simpa only [List.map_cons, List.map_nil] using hmem
    · exact steps_sat hsel h10 rest (nw + 6) (by omega) h2 p hp

/-- **The replay call.** With selector `0` the log holds a call at row 0 of the
replay chain with call index `0`, the number of calls, the zero state and
counters and the two stream pointers, whose reply has status `0`. -/
theorem tail_sat (n replayId : Nat) (calls : List (Nat × Bool)) (h3 : w 3 = 0#64)
    (h10 : w 10 = BitVec.allOnes 64)
    (h : OpsSat heap sponge L w (17 + 6 * n)
      [.const (BitVec.ofNat 64 replaySelector), .xor 1 (17 + 6 * n), .isZero (18 + 6 * n),
        .or 10 (19 + 6 * n), .const (BitVec.ofNat 64 calls.length),
        .callRow0 (20 + 6 * n) replayId 3 (21 + 6 * n) (List.replicate 27 3 ++ [4, 5])]) :
    ∃ f rep, (Query.call (BitVec.ofNat 64 replayId) 0#64 (BitVec.ofNat 64 calls.length) f
      (List.replicate 27 0#64 ++ [w 4, w 5]), rep) ∈ L ∧ rep.getD 2 0#64 = 0#64 := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  simp only [OpsSat, OpSat, TransparentReplay.outs_const, TransparentReplay.outs_xor,
    TransparentReplay.outs_isZero, TransparentReplay.outs_or] at h
  obtain ⟨-, -, -, hor, hk, hcall, -⟩ := h
  have hen : w (20 + 6 * n) = BitVec.allOnes 64 := by
    rw [wc (show 20 + 6 * n = 17 + 6 * n + 1 + 1 + 1 by omega), hor (by omega) (by omega), h10,
      BitVec.allOnes_or]
  obtain ⟨f, rep, hmem, hst, -⟩ := hcall (by omega) (by omega) (by omega)
    (fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · rw [List.eq_of_mem_replicate hi]; omega
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi; omega)
    (by rw [hen]; decide)
  refine ⟨f, rep, ?_, hst⟩
  rw [wc (show 21 + 6 * n = 17 + 6 * n + 1 + 1 + 1 + 1 by omega), hk, h3] at hmem
  simpa only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, h3] using hmem

/-- **The binding step and the opening.** With selector `0` the log holds a
call of the binding region on the stream pointers, the exports pointer and the
opening's arena, and a call of the opening's entry on zero arguments carrying
the arena, each with a reply of status `0`; and the arena's cell is even and
below `2 ^ 32`. -/
theorem open_sat (n replayId : Nat) (h3 : w 3 = 0#64) (h10 : w 10 = BitVec.allOnes 64)
    (h : OpsSat heap sponge L w (23 + 6 * n)
      [.const (BitVec.ofNat 64 openingSelector), .xor 1 (23 + 6 * n), .isZero (24 + 6 * n), .or 10 (25 + 6 * n),
        .const (BitVec.ofNat 64 (replayId + 2)), .call (26 + 6 * n) (27 + 6 * n) 4 5 [8, 9] false,
        .bit0 9, .shift 9 (.srl 32), .neZero (30 + 6 * n), .or (29 + 6 * n) (31 + 6 * n),
        .and (26 + 6 * n) (32 + 6 * n), .trap (33 + 6 * n), .const (BitVec.ofNat 64 (replayId + 3)),
        .call (26 + 6 * n) (34 + 6 * n) 3 3 [9] false]) :
    (∃ f rep, (Query.call (BitVec.ofNat 64 (replayId + 2)) (w 4) (w 5) f [w 8, w 9], rep) ∈ L ∧
      rep.getD 2 0#64 = 0#64) ∧
    (w 9).getLsbD 0 = false ∧ w 9 >>> 32 = 0#64 ∧
    (∃ f rep, (Query.call (BitVec.ofNat 64 (replayId + 3)) 0#64 0#64 f [w 9], rep) ∈ L ∧ rep.getD 2 0#64 = 0#64) := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  simp only [OpsSat, OpSat, TransparentReplay.outs_const, TransparentReplay.outs_xor,
    TransparentReplay.outs_isZero, TransparentReplay.outs_or, TransparentReplay.outs_bit0,
    TransparentReplay.outs_shift, TransparentReplay.outs_neZero, TransparentReplay.outs_and,
    TransparentReplay.outs_trap, TransparentReplay.outs_call] at h
  obtain ⟨-, -, -, hor, hk1, hc1, hb0, hsh, hnz, hor2, hand, htrap, hk2, hc2, -⟩ := h
  have hen : w (26 + 6 * n) = BitVec.allOnes 64 := by
    rw [wc (show 26 + 6 * n = 23 + 6 * n + 1 + 1 + 1 by omega), hor (by omega) (by omega), h10, BitVec.allOnes_or]
  have hen' : (w (26 + 6 * n)).getLsbD 0 = true := by rw [hen]; decide
  have e27 : w (27 + 6 * n) = BitVec.ofNat 64 (replayId + 2) := by
    rw [wc (show 27 + 6 * n = 23 + 6 * n + 1 + 1 + 1 + 1 by omega)]; exact hk1
  have e34 : w (34 + 6 * n) = BitVec.ofNat 64 (replayId + 3) := by
    rw [wc (show 34 + 6 * n = 23 + 6 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 by omega)]; exact hk2
  obtain ⟨f1, rep1, hm1, hs1, -⟩ := hc1 (by omega) (by omega) (by omega) (by omega)
    (fun i hi => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi; omega) hen'
  obtain ⟨f2, rep2, hm2, hs2, -⟩ := hc2 (by omega) (by omega) (by omega) (by omega)
    (fun i hi => by rw [List.mem_singleton.mp hi]; omega) hen'
  have e29 : w (29 + 6 * n) = maskOf ((w 9).getLsbD 0) := by
    rw [wc (show 29 + 6 * n = 23 + 6 * n + 1 + 1 + 1 + 1 + 1 + 1 by omega)]; exact hb0 (by omega)
  have e30 : w (30 + 6 * n) = w 9 >>> 32 := by
    rw [wc (show 30 + 6 * n = 23 + 6 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega)]; exact hsh (by omega)
  have e31 : w (31 + 6 * n) = maskOf (decide (w (30 + 6 * n) ≠ 0#64)) := by
    rw [wc (show 31 + 6 * n = 23 + 6 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega)]; exact hnz (by omega)
  have e32 : w (32 + 6 * n) = w (29 + 6 * n) ||| w (31 + 6 * n) := by
    rw [wc (show 32 + 6 * n = 23 + 6 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega)]
    exact hor2 (by omega) (by omega)
  have e33 : w (33 + 6 * n) = w (26 + 6 * n) &&& w (32 + 6 * n) := by
    rw [wc (show 33 + 6 * n = 23 + 6 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega)]
    exact hand (by omega) (by omega)
  have ht := htrap (by omega)
  rw [e33, hen, BitVec.allOnes_and, e32, BitVec.getLsbD_or, e29, e31, maskOf_bit, maskOf_bit,
    Bool.or_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not, e30] at ht
  refine ⟨⟨f1, rep1, ?_, hs1⟩, ht.1, ht.2, ⟨f2, rep2, ?_, hs2⟩⟩
  · rw [e27] at hm1
    simpa only [List.map_cons, List.map_nil] using hm1
  · rw [e34, h3] at hm2
    simpa only [List.map_cons, List.map_nil] using hm2

end Sat

/-! ## The book's regions -/

attribute [local irreducible] driverSrc replaySrc runSrc finishSrc FpPcsLink.region SP.regionC

theorem region_regionId (offset : Nat) (src : SemSrc) :
    (FpPcsLink.region offset src).regionId = offset + src.regionId := by
  unfold FpPcsLink.region
  exact regionC_regionId ..

theorem mem_book (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (src : SemSrc)
    (h : src ∈ (book steps calls op).srcs) :
    src = driverSrc (stepPairs steps) (1 + steps.length) calls ∨
      (∃ i, ∃ hi : i < steps.length, src = runSrc (i + 1) steps[i].name 1 steps[i].prog) ∨
      src = replaySrc (1 + steps.length) calls ∨ src = finishSrc (2 + steps.length) (drawnWords calls) ∨
      src = runSrc (3 + steps.length) "transparent_bind" 2 op.bind ∨
      ∃ s ∈ op.book.srcs, src = FpPcsLink.region (4 + steps.length) s := by
  simp only [book, stepSrcs, FpPcsLink.relocate, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at h
  rcases h with ((h | ⟨⟨s, region⟩, hz, h⟩) | (h | h | h)) | ⟨s, hs, h⟩
  · exact Or.inl h
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hz
    obtain ⟨i, rfl⟩ : ∃ i, region = i + 1 := ⟨region - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h3
    rw [h3] at h
    exact Or.inr (Or.inl ⟨i, by omega, h.symm⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, h.symm⟩))))

/-- Every region id of the book is below the book's region count, when the
opening's regions are numbered below their count. -/
theorem book_regionId (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length) (src : SemSrc)
    (h : src ∈ (book steps calls op).srcs) : src.regionId < 4 + steps.length + op.book.srcs.length := by
  rcases mem_book steps calls op src h with rfl | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | ⟨s, hs, rfl⟩
  · rw [driverSrc_regionId]; omega
  · rw [runSrc_regionId]; omega
  · rw [replaySrc_regionId]; omega
  · rw [finishSrc_regionId]; omega
  · rw [runSrc_regionId]; omega
  · rw [region_regionId]; have := hdense s hs; omega

/-- A region id below `2 ^ 64` names the source whose id it is. -/
theorem book_id_eq (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length)
    (hsize : steps.length + 4 + op.book.srcs.length < 2 ^ 64)
    (src : SemSrc) (h : src ∈ (book steps calls op).srcs) (t : Nat) (ht : t < 4 + steps.length)
    (hid : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 t) : src.regionId = t := by
  have h1 := book_regionId steps calls op hdense src h
  have := congrArg BitVec.toNat hid
  rwa [toNat_small _ (by omega), toNat_small _ (by omega)] at this

/-- The source the book holds at region id `t < 4 + steps.length`. -/
theorem book_at (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length)
    (hsize : steps.length + 4 + op.book.srcs.length < 2 ^ 64) (t : Nat) (ht : t < 4 + steps.length)
    (target : SemSrc) (hpick : ∀ src ∈ (book steps calls op).srcs, src.regionId = t → src = target) :
    ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 t → src = target :=
  fun src h hid => hpick src h (book_id_eq steps calls op hdense hsize src h t ht hid)

theorem book_driver (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length)
    (hsize : steps.length + 4 + op.book.srcs.length < 2 ^ 64) :
    ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = 0#64 →
      src = driverSrc (stepPairs steps) (1 + steps.length) calls :=
  book_at steps calls op hdense hsize 0 (by omega) _ fun src h he => by
    rcases mem_book steps calls op src h with h' | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | ⟨s, hs, rfl⟩
    · exact h'
    · rw [runSrc_regionId] at he; omega
    · rw [replaySrc_regionId] at he; omega
    · rw [finishSrc_regionId] at he; omega
    · rw [runSrc_regionId] at he; omega
    · rw [region_regionId] at he; omega

theorem book_step (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length)
    (hsize : steps.length + 4 + op.book.srcs.length < 2 ^ 64) (i : Nat) (hi : i < steps.length) :
    ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (i + 1) →
      src = runSrc (i + 1) steps[i].name 1 steps[i].prog :=
  book_at steps calls op hdense hsize (i + 1) (by omega) _ fun src h he => by
    rcases mem_book steps calls op src h with rfl | ⟨j, hj, rfl⟩ | rfl | rfl | rfl | ⟨s, hs, rfl⟩
    · rw [driverSrc_regionId] at he; omega
    · rw [runSrc_regionId] at he
      obtain rfl : j = i := by omega
      rfl
    · rw [replaySrc_regionId] at he; omega
    · rw [finishSrc_regionId] at he; omega
    · rw [runSrc_regionId] at he; omega
    · rw [region_regionId] at he; omega

theorem book_replay (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length)
    (hsize : steps.length + 4 + op.book.srcs.length < 2 ^ 64) :
    ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (1 + steps.length) →
      src = replaySrc (1 + steps.length) calls :=
  book_at steps calls op hdense hsize (1 + steps.length) (by omega) _ fun src h he => by
    rcases mem_book steps calls op src h with rfl | ⟨j, hj, rfl⟩ | rfl | rfl | rfl | ⟨s, hs, rfl⟩
    · rw [driverSrc_regionId] at he; omega
    · rw [runSrc_regionId] at he; omega
    · rfl
    · rw [finishSrc_regionId] at he; omega
    · rw [runSrc_regionId] at he; omega
    · rw [region_regionId] at he; omega

theorem book_finish (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length)
    (hsize : steps.length + 4 + op.book.srcs.length < 2 ^ 64) :
    ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (1 + steps.length + 1) →
      src = finishSrc (1 + steps.length + 1) (17 * drawn calls) :=
  book_at steps calls op hdense hsize (1 + steps.length + 1) (by omega) _ fun src h he => by
    rcases mem_book steps calls op src h with rfl | ⟨j, hj, rfl⟩ | rfl | rfl | rfl | ⟨s, hs, rfl⟩
    · rw [driverSrc_regionId] at he; omega
    · rw [runSrc_regionId] at he; omega
    · rw [replaySrc_regionId] at he; omega
    · rw [show 2 + steps.length = 1 + steps.length + 1 by omega]; rfl
    · rw [runSrc_regionId] at he; omega
    · rw [region_regionId] at he; omega

theorem book_bind (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length)
    (hsize : steps.length + 4 + op.book.srcs.length < 2 ^ 64) :
    ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (1 + steps.length + 2) →
      src = runSrc (3 + steps.length) "transparent_bind" 2 op.bind :=
  book_at steps calls op hdense hsize (1 + steps.length + 2) (by omega) _ fun src h he => by
    rcases mem_book steps calls op src h with rfl | ⟨j, hj, rfl⟩ | rfl | rfl | rfl | ⟨s, hs, rfl⟩
    · rw [driverSrc_regionId] at he; omega
    · rw [runSrc_regionId] at he; omega
    · rw [replaySrc_regionId] at he; omega
    · rw [finishSrc_regionId] at he; omega
    · rfl
    · rw [region_regionId] at he; omega

/-! ## The driver -/

/-- **What an accepted run of the transparent child book establishes.** A
record of region 0 of `book steps calls op` that derives in the book's
semantics with selector `0` and status `0`: with `pAbs`, `pSq` the descriptor
cell at `arg0`, and `pExp`, `pOpen` the next cell,

* the streams at `pAbs` and `pSq` replay the duplex schedule `calls`
  (`Replays`: the drawn words, and after them the 25-word final state);
* every step's program accepts the lane streams `pAbs`, `pSq`, `pExp`;
* the binding step `op.bind` accepts the streams `pAbs`, `pSq`, `pExp`, `pOpen`;
* `pOpen` is even and below `2 ^ 32`, and a record of region
  `4 + steps.length` (the opening's relocated entry) on arguments `0, 0`
  carrying `pOpen` derives in the book's semantics with status `0`.

Who discharges each hypothesis: `hwf`, `hbind`, `hne`, `hlen16`, `hn`,
`hdense` and `hsize` are decided by `TransparentEmit.emit` on the book it
writes (`bookChecked`); `hder`, `hreg` and `hstatus` are what
`SemVmRefine.book_sound` gives for the entry record; `hsel` is the entry's
selector. -/
theorem driver_sound (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hwf : ∀ s ∈ steps, wellFormed 1 s.prog = true) (hbind : wellFormed 2 op.bind = true) (hne : calls ≠ [])
    (hlen16 : ∀ c ∈ calls, c.1 ≤ 16) (hn : calls.length < 2 ^ 64)
    (hdense : ∀ s ∈ op.book.srcs, s.regionId < op.book.srcs.length)
    (hsize : steps.length + 4 + op.book.srcs.length < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hder : BookSem (book steps calls op) heap sponge r) (hreg : r.region = 0#64) (hsel : r.arg1 = 0#64)
    (hstatus : r.status = 0#64) :
    Replays sponge calls (heapStream heap (heap r.arg0).1) (heapStream heap (heap r.arg0).2) ∧
      (∀ s ∈ steps, accepts s.prog (laneStreams heap (heap r.arg0).1 (heap r.arg0).2 [(heap (r.arg0 + 1#64)).1])) ∧
      accepts op.bind (laneStreams heap (heap r.arg0).1 (heap r.arg0).2
        [(heap (r.arg0 + 1#64)).1, (heap (r.arg0 + 1#64)).2]) ∧
      ((heap (r.arg0 + 1#64)).2.getLsbD 0 = false ∧ (heap (r.arg0 + 1#64)).2 >>> 32 = 0#64) ∧
      ∃ f ret fuel, PanZk.Zkvm.ExecLookup.Derives (Runs (book steps calls op) heap sponge)
        ⟨BitVec.ofNat 64 (4 + steps.length), 0#64, 0#64, f, ret, fuel, 0#64, [(heap (r.arg0 + 1#64)).2]⟩ := by
  unfold BookSem at hder
  cases hder with
  | mk _ rc hruns hall =>
  obtain ⟨src, hmem, hid, hcl, rs, -, -, hst0, hcalls, hlog⟩ := hruns
  have hsrc := book_driver steps calls op hdense hsize src hmem (hid.trans hreg)
  have hops : src.ops = driverOps (stepPairs steps) (1 + steps.length) calls := by rw [hsrc, driverSrc_ops]
  rw [hsrc, driverSrc_ncarry] at hcl
  have eS : (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).status =
      (src.ops.foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1.status := rfl
  have eL : (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log =
      (src.ops.foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1.log := rfl
  rw [eS, hops] at hst0
  rw [eL, hops] at hcalls hlog
  obtain ⟨-, -, Rold, -, Rcond⟩ := run_sat heap sponge _ (driverOps_simple _ _ _)
    (einit src r.arg0 r.arg1 r.fuelIn r.carry rs) []
  have hl0 : (einit src r.arg0 r.arg1 r.fuelIn r.carry rs).vals.length = 2 := by
    show ([r.arg0, r.arg1] ++ r.carry).length = 2
    rw [List.length_append, hcl]; rfl
  generalize (driverOps (stepPairs steps) (1 + steps.length) calls).foldl estepX
    (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, []) = p at Rold Rcond hst0 hcalls hlog
  obtain ⟨e, xs⟩ := p
  dsimp only at Rold Rcond hst0 hcalls hlog
  obtain ⟨-, -, hsat⟩ := Rcond (hst0.trans hstatus) hlog
  rw [hl0] at hsat
  have hw0 : e.v 0 = r.arg0 := by rw [Rold 0 (by rw [hl0]; decide)]; rfl
  have hw1 : e.v 1 = 0#64 := by rw [Rold 1 (by rw [hl0]; decide), ← hsel]; rfl
  unfold driverOps at hsat
  dsimp only at hsat
  rw [opsSat_append, opsSat_append, opsSat_append, outsSum_append, outsSum_append, outsSum_stepsOps, stepPairs,
    List.length_map, List.length_zipIdx] at hsat
  obtain ⟨⟨⟨hhead, hsteps'⟩, htail⟩, hopen⟩ := hsat
  have h15 : outsSum ([.const 1#64, .const 0#64, .consRead 2 0, .const 1#64, .add 0 6, .consRead 2 7, .isZero 1,
      .const (BitVec.ofNat 64 (ptrBound (absorbedWords calls))), .ltu 4 11, .not 12, .trap 13,
      .const (BitVec.ofNat 64 (ptrBound (drawnWords calls))), .ltu 5 14, .not 15, .trap 16] : List SOp) = 15 :=
    rfl
  have h6 : outsSum ([.const (BitVec.ofNat 64 replaySelector), .xor 1 (17 + 6 * steps.length),
      .isZero (18 + 6 * steps.length), .or 10 (19 + 6 * steps.length), .const (BitVec.ofNat 64 calls.length),
      .callRow0 (20 + 6 * steps.length) (1 + steps.length) 3 (21 + 6 * steps.length)
        (List.replicate 27 3 ++ [4, 5])] : List SOp) = 6 := rfl
  simp only [outsSum_append, outsSum_stepsOps, h15, h6, List.length_map, List.length_zipIdx] at hsteps' htail hopen
  obtain ⟨h3, h4, h5, h8, h9, h10, hb4, hb5⟩ := driverHead_sat heap sponge e.log e.v calls hw1 hhead
  rw [hw0] at h4 h5 h8 h9
  rw [h4] at hb4
  rw [h5] at hb5
  have hderives : ∀ (f : BitVec 64) (rep : Reply) (k a0 a1 : BitVec 64) (cs : List (BitVec 64)),
      (Query.call k a0 a1 f cs, rep) ∈ e.log →
      PanZk.Zkvm.ExecLookup.Derives (Runs (book steps calls op) heap sponge)
        ⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩ := fun f rep k a0 a1 cs hm =>
    hall _ (by rw [← hcalls]; exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
  obtain ⟨⟨fb, repb, hmb, hsb⟩, hpar, hhi, ⟨fo, repo, hmo, hso⟩⟩ := open_sat heap sponge e.log e.v steps.length
    (1 + steps.length) h3 h10 (by
      rw [show 2 + (15 + 6 * steps.length + 6) = 23 + 6 * steps.length by omega] at hopen; exact hopen)
  rw [h9] at hpar hhi hmo
  refine ⟨?_, ?_, ?_, ⟨hpar, hhi⟩, ?_⟩
  · obtain ⟨f, rep, hmem', hst⟩ := tail_sat heap sponge e.log e.v steps.length (1 + steps.length) calls h3 h10
      (by rw [show 2 + (15 + 6 * steps.length) = 17 + 6 * steps.length by omega] at htail; exact htail)
    have hd := hderives _ _ _ _ _ _ hmem'
    rw [h4, h5] at hd
    exact (replay_sound (book steps calls op) heap sponge (1 + steps.length) calls
      (book_replay steps calls op hdense hsize) (book_finish steps calls op hdense hsize)
      hne hlen16 hn _ _ (by unfold ptrBound at hb4; unfold absorbedWords at hb4; unfold absorbed; omega)
      (by unfold ptrBound at hb5; unfold drawnWords at hb5; unfold drawn; omega)
      _ hd rfl rfl rfl rfl hst).1
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    have hpair : (steps[i].selector, i + 1) ∈ stepPairs steps := by
      unfold stepPairs
      refine List.mem_map.mpr ⟨(steps[i], 1 + i), ?_, by simp only [Nat.add_comm]⟩
      have hz : i < (steps.zipIdx 1).length := by rw [List.length_zipIdx]; exact hi
      have := List.getElem_mem hz
      rwa [List.getElem_zipIdx] at this
    obtain ⟨f, rep, hmem', hst⟩ := steps_sat heap sponge e.log e.v hw1 h10 _ 17 (by omega)
      (by rw [show 2 + 15 = 17 by rfl] at hsteps'; exact hsteps') _ hpair
    have hd := hderives _ _ _ _ _ _ hmem'
    rw [h4, h5, h8] at hd
    cases hd with
    | mk _ rc' hruns' _ =>
      exact runs_accepts (book steps calls op) (i + 1) steps[i].name 1 steps[i].prog heap sponge
        ⟨BitVec.ofNat 64 (i + 1), (heap r.arg0).1, (heap r.arg0).2, f, rep.getD 0 0#64, rep.getD 1 0#64,
          rep.getD 2 0#64, [(heap (r.arg0 + 1#64)).1]⟩ rc'
        (book_step steps calls op hdense hsize i hi) (hwf _ (List.getElem_mem hi)) hruns' hst
  · have hd := hderives _ _ _ _ _ _ hmb
    rw [h4, h5, h8, h9] at hd
    cases hd with
    | mk _ rc' hruns' _ =>
      exact runs_accepts (book steps calls op) (3 + steps.length) "transparent_bind" 2 op.bind heap sponge
        ⟨BitVec.ofNat 64 (1 + steps.length + 2), (heap r.arg0).1, (heap r.arg0).2, fb, repb.getD 0 0#64,
          repb.getD 1 0#64, repb.getD 2 0#64, [(heap (r.arg0 + 1#64)).1, (heap (r.arg0 + 1#64)).2]⟩ rc'
        (book_bind steps calls op hdense hsize) hbind hruns' hsb
  · refine ⟨fo, repo.getD 0 0#64, repo.getD 1 0#64, ?_⟩
    have hd := hderives _ _ _ _ _ _ hmo
    rw [hso, show 1 + steps.length + 3 = 4 + steps.length by omega] at hd
    exact hd

/-! ## Runs of the driver on one step

With pointers in bounds the run ends with status `0` and logs the step's call
and the replay call; a stream pointer at its bound (`2 ^ 63 - 2` for three
absorbed words, `2 ^ 63 - 9` for one drawn-from call) ends it with status `2`. -/

private def oneCall : List (Nat × Bool) := [(3, true)]

private def driverReplies (pAbs pSq pOpen : BitVec 64) : List Reply :=
  [[pAbs, pSq], [40#64, pOpen], [1#64, 7#64, 0#64], [3#64, 7#64, 0#64], [1#64, 7#64, 0#64], [1#64, 7#64, 0#64]]

#guard (evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 10#64 20#64 30#64)).status == 0#64
#guard ((evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 10#64 20#64 30#64)).log.map (·.1)) ==
  [.read 5#64, .read 6#64, .call 1#64 10#64 20#64 8#64 [40#64],
    .call 2#64 0#64 1#64 7#64 (List.replicate 27 0#64 ++ [10#64, 20#64]),
    .call 4#64 10#64 20#64 7#64 [40#64, 30#64], .call 5#64 0#64 0#64 7#64 [30#64]]
#guard (evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 0x7ffffffffffffffe#64 20#64 30#64)).status
  == 2#64
#guard (evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 10#64 0x7ffffffffffffff7#64 30#64)).status
  == 2#64
/- The opening's arena must start at an even cell below `2 ^ 32`. -/
#guard (evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 10#64 20#64 31#64)).status == 2#64
#guard (evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 10#64 20#64 0x100000000#64)).status
  == 2#64

#assert_std_axioms driverSrc_ops driverHead_sat steps_sat tail_sat open_sat book_driver book_step book_replay book_finish
  book_bind driver_sound

end PanZk.Zkvm.TransparentDriver
