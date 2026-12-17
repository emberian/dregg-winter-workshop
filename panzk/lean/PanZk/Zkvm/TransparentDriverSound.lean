import PanZk.Zkvm.TransparentEmit
import PanZk.Zkvm.TransparentRunSound
import PanZk.Zkvm.TransparentReplaySound
import Dsig.Tactics.StdAxioms

/-! # What an accepted run of the transparent child book establishes

`TransparentEmit.book steps calls` is the book the emitter writes: region 0
is the driver (`driverSrc`), region `i + 1` runs step `i`'s verifier program
(`TransparentRun.runSrc`), region `1 + steps.length` is the duplex replay
chain over the call table `calls` (`TransparentReplay.replaySrc`).

`driver_sound`: a record of region 0 that derives in the book's semantics
(`SemVmRefine.BookSem`) with selector `0` and status `0` states, for the
stream pointers `pAbs`, `pSq` and the exports pointer `pExp` the descriptor
cells at `arg0` hold, that

* the streams at `pAbs` and `pSq` replay the duplex schedule `calls`
  (`TransparentReplaySound.Replays`), and
* every step's program accepts the lane streams `pAbs`, `pSq`, `pExp`
  (`TransparentRun.accepts`).

The driver's own checks give the pointer bounds the replay chain needs; the
dense region numbering gives that each region id names one source.
`compiled_run_accepts` needs no bound on any pointer: a step reads cell
`base + off / 2` by a wrapping addition, which is how `heapStream` reads it. -/

namespace PanZk.Zkvm.TransparentDriver

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentRun (VOp wellFormed accepts laneStreams heapStream runSrc runSrc_regionId runs_accepts
  regionC_ops regionC_ncarry regionC_regionId pushAll_vals)
open PanZk.Zkvm.TransparentReplay (OpSat OpsSat outsSum simple run_sat opsSat_append outsSum_append maskOf_bit
  toNat_small replaySrc replaySrc_regionId replay_sound Replays absorbed drawn regionC_ret)
open PanZk.Zkvm.TransparentEmit (Step book stepPairs stepSrcs driverSrc driverOps stepOps stepsOps ptrBound absorbedWords drawnWords
  replaySelector)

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
  rw [List.all_append, List.all_append, stepsOps_simple]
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
      w 10 = BitVec.allOnes 64 ∧ (w 4).toNat < ptrBound (absorbedWords calls) ∧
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
  refine ⟨h3, (h45 hb2).1, (h45 hb2).2, ?_, ?_, ?_, ?_⟩
  · rw [(h89 hb2).1, h7, h6]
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

end Sat

/-! ## The book's regions -/

attribute [local irreducible] driverSrc replaySrc runSrc SP.regionC

theorem mem_book (steps : List Step) (calls : List (Nat × Bool)) (src : SemSrc) (h : src ∈ (book steps calls).srcs) :
    src = driverSrc (stepPairs steps) (1 + steps.length) calls ∨
      (∃ i, ∃ hi : i < steps.length, src = runSrc (i + 1) steps[i].name 1 steps[i].prog) ∨
      src = replaySrc (1 + steps.length) calls := by
  simp only [book, stepSrcs, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at h
  rcases h with (h | ⟨⟨s, region⟩, hz, h⟩) | h
  · exact Or.inl h
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hz
    obtain ⟨i, rfl⟩ : ∃ i, region = i + 1 := ⟨region - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h3
    rw [h3] at h
    exact Or.inr (Or.inl ⟨i, by omega, h.symm⟩)
  · exact Or.inr (Or.inr h)

theorem book_regionId (steps : List Step) (calls : List (Nat × Bool)) (src : SemSrc)
    (h : src ∈ (book steps calls).srcs) : src.regionId ≤ 1 + steps.length := by
  rcases mem_book steps calls src h with rfl | ⟨i, hi, rfl⟩ | rfl
  · rw [driverSrc_regionId]; omega
  · rw [runSrc_regionId]; omega
  · rw [replaySrc_regionId]; omega

/-- A region id below `2 ^ 64` names the source whose id it is. -/
theorem book_id_eq (steps : List Step) (calls : List (Nat × Bool)) (hsteps : steps.length + 1 < 2 ^ 64)
    (src : SemSrc) (h : src ∈ (book steps calls).srcs) (t : Nat) (ht : t ≤ 1 + steps.length)
    (hid : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 t) : src.regionId = t := by
  have h1 := book_regionId steps calls src h
  have := congrArg BitVec.toNat hid
  rwa [toNat_small _ (by omega), toNat_small _ (by omega)] at this

theorem book_driver (steps : List Step) (calls : List (Nat × Bool)) (hsteps : steps.length + 1 < 2 ^ 64)
    (src : SemSrc) (h : src ∈ (book steps calls).srcs) (hid : BitVec.ofNat 64 src.regionId = 0#64) :
    src = driverSrc (stepPairs steps) (1 + steps.length) calls := by
  have he := book_id_eq steps calls hsteps src h 0 (by omega) hid
  rcases mem_book steps calls src h with h' | ⟨i, hi, rfl⟩ | rfl
  · exact h'
  · rw [runSrc_regionId] at he; omega
  · rw [replaySrc_regionId] at he; omega

theorem book_step (steps : List Step) (calls : List (Nat × Bool)) (hsteps : steps.length + 1 < 2 ^ 64)
    (i : Nat) (hi : i < steps.length) :
    ∀ src ∈ (book steps calls).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (i + 1) →
      src = runSrc (i + 1) steps[i].name 1 steps[i].prog := by
  intro src h hid
  have he := book_id_eq steps calls hsteps src h (i + 1) (by omega) hid
  rcases mem_book steps calls src h with rfl | ⟨j, hj, rfl⟩ | rfl
  · rw [driverSrc_regionId] at he; omega
  · rw [runSrc_regionId] at he
    obtain rfl : j = i := by omega
    rfl
  · rw [replaySrc_regionId] at he; omega

theorem book_replay (steps : List Step) (calls : List (Nat × Bool)) (hsteps : steps.length + 1 < 2 ^ 64) :
    ∀ src ∈ (book steps calls).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (1 + steps.length) →
      src = replaySrc (1 + steps.length) calls := by
  intro src h hid
  have he := book_id_eq steps calls hsteps src h (1 + steps.length) (by omega) hid
  rcases mem_book steps calls src h with rfl | ⟨j, hj, rfl⟩ | rfl
  · rw [driverSrc_regionId] at he; omega
  · rw [runSrc_regionId] at he; omega
  · rfl

/-! ## The driver -/

/-- **What an accepted run of the transparent child book establishes.** A
record of region 0 of `book steps calls` that derives in the book's semantics
with selector `0` and status `0`: with `pAbs`, `pSq` the descriptor cell at
`arg0` and `pExp` the first word of the next cell, the streams at `pAbs` and
`pSq` replay the duplex schedule `calls`, and every step's program accepts the
lane streams `pAbs`, `pSq`, `pExp`.

Who discharges each hypothesis: `hwf` is checked by the emitter for every
step it adds (`emit` refuses a program naming a stream the region does not
have); `hne` and `hlen16` are checked by `emit` on the call table; `hn` and
`hsteps` bound the lengths of the call table and the step list; `hder`,
`hreg` and `hstatus` are what `SemVmRefine.book_sound` gives for the entry
record; `hsel` is the entry's selector. -/
theorem driver_sound (steps : List Step) (calls : List (Nat × Bool))
    (hwf : ∀ s ∈ steps, wellFormed 1 s.prog = true) (hne : calls ≠ []) (hlen16 : ∀ c ∈ calls, c.1 ≤ 16)
    (hn : calls.length < 2 ^ 64) (hsteps : steps.length + 1 < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (r : SRec)
    (hder : BookSem (book steps calls) heap sponge r) (hreg : r.region = 0#64) (hsel : r.arg1 = 0#64)
    (hstatus : r.status = 0#64) :
    Replays sponge calls (heapStream heap (heap r.arg0).1) (heapStream heap (heap r.arg0).2) ∧
      ∀ s ∈ steps, accepts s.prog (laneStreams heap (heap r.arg0).1 (heap r.arg0).2 [(heap (r.arg0 + 1#64)).1]) := by
  unfold BookSem at hder
  cases hder with
  | mk _ rc hruns hall =>
  obtain ⟨src, hmem, hid, hcl, rs, -, -, hst0, hcalls, hlog⟩ := hruns
  have hsrc := book_driver steps calls hsteps src hmem (hid.trans hreg)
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
  generalize (driverOps (stepPairs steps) (1 + steps.length) calls).foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, []) = p at Rold Rcond hst0 hcalls hlog
  obtain ⟨e, xs⟩ := p
  dsimp only at Rold Rcond hst0 hcalls hlog
  obtain ⟨-, -, hsat⟩ := Rcond (hst0.trans hstatus) hlog
  rw [hl0] at hsat
  have hw0 : e.v 0 = r.arg0 := by rw [Rold 0 (by rw [hl0]; decide)]; rfl
  have hw1 : e.v 1 = 0#64 := by rw [Rold 1 (by rw [hl0]; decide), ← hsel]; rfl
  unfold driverOps at hsat
  rw [opsSat_append, opsSat_append, outsSum_append, outsSum_stepsOps, stepPairs, List.length_map,
    List.length_zipIdx] at hsat
  obtain ⟨⟨hhead, hsteps'⟩, htail⟩ := hsat
  have h15 : outsSum ([.const 1#64, .const 0#64, .consRead 2 0, .const 1#64, .add 0 6, .consRead 2 7, .isZero 1,
      .const (BitVec.ofNat 64 (ptrBound (absorbedWords calls))), .ltu 4 11, .not 12, .trap 13,
      .const (BitVec.ofNat 64 (ptrBound (drawnWords calls))), .ltu 5 14, .not 15, .trap 16] : List SOp) = 15 :=
    rfl
  rw [h15] at hsteps' htail
  obtain ⟨h3, h4, h5, h8, h10, hb4, hb5⟩ := driverHead_sat heap sponge e.log e.v calls hw1 hhead
  rw [hw0] at h4 h5 h8
  rw [h4] at hb4
  rw [h5] at hb5
  have hderives : ∀ (f : BitVec 64) (rep : Reply) (k a0 a1 : BitVec 64) (cs : List (BitVec 64)),
      (Query.call k a0 a1 f cs, rep) ∈ e.log →
      PanZk.Zkvm.ExecLookup.Derives (Runs (book steps calls) heap sponge)
        ⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩ := fun f rep k a0 a1 cs hm =>
    hall _ (by rw [← hcalls]; exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
  refine ⟨?_, ?_⟩
  · obtain ⟨f, rep, hmem', hst⟩ := tail_sat heap sponge e.log e.v steps.length (1 + steps.length) calls h3 h10
      (by rw [show 2 + (15 + 6 * steps.length) = 17 + 6 * steps.length by omega] at htail; exact htail)
    have hd := hderives _ _ _ _ _ _ hmem'
    rw [h4, h5] at hd
    exact (replay_sound (book steps calls) heap sponge (1 + steps.length) calls (book_replay steps calls hsteps)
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
      exact runs_accepts (book steps calls) (i + 1) steps[i].name 1 steps[i].prog heap sponge
        ⟨BitVec.ofNat 64 (i + 1), (heap r.arg0).1, (heap r.arg0).2, f, rep.getD 0 0#64, rep.getD 1 0#64,
          rep.getD 2 0#64, [(heap (r.arg0 + 1#64)).1]⟩ rc'
        (book_step steps calls hsteps i hi) (hwf _ (List.getElem_mem hi)) hruns' hst

/-! ## Runs of the driver on one step

With pointers in bounds the run ends with status `0` and logs the step's call
and the replay call; a stream pointer at its bound (`2 ^ 63 - 2` for three
absorbed words, `2 ^ 63 - 9` for one drawn-from call) ends it with status `2`. -/

private def oneCall : List (Nat × Bool) := [(3, true)]

private def driverReplies (pAbs pSq : BitVec 64) : List Reply :=
  [[pAbs, pSq], [40#64, 0#64], [1#64, 7#64, 0#64], [3#64, 7#64, 0#64]]

#guard (evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 10#64 20#64)).status == 0#64
#guard ((evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 10#64 20#64)).log.map (·.1)) ==
  [.read 5#64, .read 6#64, .call 1#64 10#64 20#64 8#64 [40#64],
    .call 2#64 0#64 1#64 7#64 (List.replicate 27 0#64 ++ [10#64, 20#64])]
#guard (evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 0x7ffffffffffffffe#64 20#64)).status
  == 2#64
#guard (evalSrc (driverSrc [(1, 1)] 2 oneCall) 5#64 0#64 9#64 [] (driverReplies 10#64 0x7ffffffffffffff7#64)).status
  == 2#64

#assert_std_axioms driverSrc_ops driverHead_sat steps_sat tail_sat book_driver book_step book_replay driver_sound

end PanZk.Zkvm.TransparentDriver
