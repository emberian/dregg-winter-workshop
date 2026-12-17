import PanZk.Zkvm.SemVmTabTurn
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmTabBatch` — many tab escrow calls in one proof

`SemVmTabTurn` proves one call of the Bushel tab escrow per proof: eight cells opened against
`pre_root` by one sponge block, the step, a second block for the post-state root. Here one proof
carries `n ≥ 1` calls made under one verified call context: the escrow is opened once, the eight
cells cross from call to call as carried words of adjacent lanes, and the last lane commits them.

* **The book (`tabBatchBook`, `tabBatchAbi`).** The root call's public words are `arg0 = n`,
  `arg1 = caller` and six carried argument words `actor0, actor1, actor2, floor, ceil, era` after
  `pre_root`: the principal each of the three operations is done for, the caller's allowance slice
  and the verified era. Region `0` reads the eight cells (arena cells `0..3`), requires their
  digest to be `pre_root`, requires `n ≠ 0`, and calls the first lane of region `1` on the
  operation list at arena cell `4`. Lane `i` of region `1` reads operation `i` as the cell
  `(tag, x)`, steps the carried cells, adds the call's outputs to three carried totals, and passes
  cells and totals to the next lane; the last lane hashes the cells into the post-state root and
  returns the cell `(root_ptr, [accepted, asset, delta])`.
* **The operations are the prover's.** They are read from the arena and appear in no public word:
  the statement names the context they were made under, the two roots, their number and the
  totals. `tabBatch_root` says some list of `n` operations with known tags takes the opened cells
  to the committed ones.
* **`runW`, `aggW`**: the fold of `SemVmTabTurn.tabStepW` over operations and the totals of its
  outputs (`accepted` counts calls with reason `0`; `asset` is the OR of the calls' `dAsset`;
  `delta` the sum of their `dDelta`).

* **`tabLoop_region`, `tabBatch_region`, `tabBatchBook_regions`**: every region of the compiled
  book meets its contract.

`PanZk.Zkvm.SemVmTabBatchSound` states what an accepted proof means for `Bushel.tabStep`. -/

namespace PanZk.Zkvm.SemVmTabBatch

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmTabTurn

set_option autoImplicit false

/-! ## The word-level batch -/

/-- The seven argument words of one call under the context words
`caller, actor0, actor1, actor2, floor, ceil, era`: the operation `(tag, x)`, then the caller, the
principal the operation with that tag is done for, the slice and the era. -/
def opArgs (ctx : List (BitVec 64)) (o : BitVec 64 × BitVec 64) : List (BitVec 64) :=
  [o.1, o.2, ctx.getD 0 0#64,
    if o.1 = 0#64 then ctx.getD 1 0#64 else if o.1 = 1#64 then ctx.getD 2 0#64 else ctx.getD 3 0#64,
    ctx.getD 4 0#64, ctx.getD 5 0#64, ctx.getD 6 0#64]

/-- The totals `[accepted, asset, delta]` after a call with outputs `[why, dAsset, dDelta]`. -/
def aggW (acc outs : List (BitVec 64)) : List (BitVec 64) :=
  [acc.getD 0 0#64 - maskOf (decide (outs.getD 0 0#64 = 0#64)), acc.getD 1 0#64 ||| outs.getD 1 0#64,
    acc.getD 2 0#64 + outs.getD 2 0#64]

/-- The fold of the tab step over operations, from cells and totals. -/
def runW (ctx : List (BitVec 64)) :
    List (BitVec 64 × BitVec 64) → List (BitVec 64) × List (BitVec 64) → List (BitVec 64) × List (BitVec 64)
  | [], st => st
  | o :: os, st =>
      runW ctx os ((tabStepW (opArgs ctx o) st.1).1, aggW st.2 (tabStepW (opArgs ctx o) st.1).2)

/-- An operation's tag is one of settle, roll, expire. -/
def KnownTag (o : BitVec 64 × BitVec 64) : Prop := o.1 = 0#64 ∨ o.1 = 1#64 ∨ o.1 = 2#64

theorem maskOf_getElem0 (b : Bool) : (maskOf b)[0] = b := by cases b <;> rfl

/-! ## The regions -/

/-- One lane of the batch: `arg0` is the pointer to this call's operation cell, `arg1` the calls
left (this one included); carried inputs `0..7` are the escrow's cells, `8..14` the context words,
`15..17` the totals. -/
def tabLoopProg : SemM (W .consPtr) := do
  let p ← arg0W
  let n ← arg1W
  let asset ← carryInW 0
  let budget ← carryInW 1
  let grace ← carryInW 2
  let expiry ← carryInW 3
  let settled ← carryInW 4
  let closed ← carryInW 5
  let payer ← carryInW 6
  let payee ← carryInW 7
  let caller ← carryInW 8
  let actor0 ← carryInW 9
  let actor1 ← carryInW 10
  let actor2 ← carryInW 11
  let floor ← carryInW 12
  let ceil ← carryInW 13
  let era ← carryInW 14
  let nAcc ← carryInW 15
  let sAsset ← carryInW 16
  let sDelta ← carryInW 17
  let c0 ← constW 0#64
  let c1 ← constW 1#64
  let c2 ← constW 2#64
  let c3 ← constW 3#64
  let c4 ← constW 4#64
  let c5 ← constW 5#64
  let c6 ← constW 6#64
  let (tag, x) ← consReadW p.toConsPtr
  let isSettle ← tag === c0
  let isRoll ← tag === c1
  let isExpire ← tag === c2
  let known0 ← isSettle ||w isRoll
  let known ← known0 ||w isExpire
  requireW known
  let actorLate ← muxW isRoll actor1 actor2
  let actor ← muxW isSettle actor0 actorLate
  let actorOk ← actor === payer
  let callerOk ← caller === payee
  let settleAuth ← callerOk &&w actorOk
  let auth ← muxW isSettle settleAuth actorOk
  let isOpen ← closed === c0
  let fresh ← settled <w x
  let b1 ← x <=w budget
  let b2 ← floor <=w settled
  let b3 ← x <=w ceil
  let b12 ← b1 &&w b2
  let inBudget ← b12 &&w b3
  let whyBudget ← muxW inBudget c0 c2
  let whySettle ← muxW fresh whyBudget c5
  let noRegress ← expiry <=w x
  let whyRoll ← muxW noRegress c0 c6
  let g1 ← expiry <=w era
  let since ← era -w expiry
  let g2 ← grace <=w since
  let graceOk ← g1 &&w g2
  let whyExpire ← muxW graceOk c0 c3
  let whyLate ← muxW isRoll whyRoll whyExpire
  let whyOp ← muxW isSettle whySettle whyLate
  let whyOpen ← muxW isOpen whyOp c4
  let why ← muxW auth whyOpen c1
  let acc ← why === c0
  let accSettle ← acc &&w isSettle
  let accRoll ← acc &&w isRoll
  let accExpire ← acc &&w isExpire
  let settled' ← muxW accSettle x settled
  let expiry' ← muxW accRoll x expiry
  let closed' ← muxW accExpire c1 closed
  let drawn ← x -w settled
  let rest ← budget -w settled
  let negDrawn ← c0 -w drawn
  let negRest ← c0 -w rest
  let dExpire ← muxW accExpire negRest c0
  let dDelta ← muxW accSettle negDrawn dExpire
  let pays ← accSettle ||w accExpire
  let dAsset ← muxW pays asset c0
  let nAcc' ← nAcc -w (⟨acc.id⟩ : W .u64)
  let sAsset' ← sAsset ||w dAsset
  let sDelta' ← sDelta +w dDelta
  let more ← c1 <w n
  let n1 ← n -w c1
  let p1 ← p +w c1
  let r ← withGuard more (callNextW c1 p1 n1
    [asset, budget, grace, expiry', settled', closed', payer, payee,
     caller, actor0, actor1, actor2, floor, ceil, era, nAcc', sAsset', sDelta'])
  let last ← ~w more
  let fin ← withGuard last (do
    let h ← hash8W asset budget grace expiry' settled' closed' payer payee
    let rootPtr ← hashAllocW h.1 h.2.1 h.2.2.1 h.2.2.2
    let s2 ← consAllocW sDelta' c0
    let s1 ← consAllocW sAsset' s2
    let s0 ← consAllocW nAcc' s1
    consAllocW rootPtr s0)
  muxW more (⟨r.id⟩ : W .consPtr) fin

/-- The root region. Wires `0, 1` are `n, caller`; carried inputs `0..3` are `pre_root`, `4..9`
are `actor0, actor1, actor2, floor, ceil, era`. -/
def tabBatchProg : SemM (W .consPtr) := do
  let n ← arg0W
  let caller ← arg1W
  let pre0 ← carryInW 0
  let pre1 ← carryInW 1
  let pre2 ← carryInW 2
  let pre3 ← carryInW 3
  let actor0 ← carryInW 4
  let actor1 ← carryInW 5
  let actor2 ← carryInW 6
  let floor ← carryInW 7
  let ceil ← carryInW 8
  let era ← carryInW 9
  let c0 ← constW 0#64
  let c1 ← constW 1#64
  let c2 ← constW 2#64
  let c3 ← constW 3#64
  let c4 ← constW 4#64
  let (asset, budget) ← consReadW c0.toConsPtr
  let (grace, expiry) ← consReadW c1.toConsPtr
  let (settled, closed) ← consReadW c2.toConsPtr
  let (payer, payee) ← consReadW c3.toConsPtr
  let h ← hash8W asset budget grace expiry settled closed payer payee
  requireEqW h.1 pre0
  requireEqW h.2.1 pre1
  requireEqW h.2.2.1 pre2
  requireEqW h.2.2.2 pre3
  let some ← neZeroW n
  requireW some
  let r ← callW c1 c4 n
    [asset, budget, grace, expiry, settled, closed, payer, payee,
     caller, actor0, actor1, actor2, floor, ceil, era, c0, c0, c0]
  pure (⟨r.id⟩ : W .consPtr)

/-- Six public argument words after `n, caller`; three public output words
`accepted, asset, delta`. -/
def tabBatchAbi : StateAbi := ⟨6, 3⟩

def tabBatchSrc : SemSrc := SemM.regionC 0 "tab_batch" 1 10 tabBatchProg

def tabLoopSrc : SemSrc := SemM.regionC 1 "tab_batch_call" 1 18 tabLoopProg

def tabBatchBook : SemBook :=
  { name := "tab_batch_v1", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [tabBatchSrc, tabLoopSrc] }

theorem tabBatchBook_anchors_ok : checkBookAnchors tabBatchBook 0 = true := by decide +kernel

/-! ## The contracts -/

/-- What a lane of region `1` on `n ≠ 0` calls left returns: some `n` operations with known tags
take the carried cells and totals to cells whose sponge is the hash record the return cell names
and to the totals it lists. -/
def LoopTurn (sponge : SpongeRel) (mem : Heap) (n : BitVec 64) (carry : List (BitVec 64))
    (ret : BitVec 64) : Prop :=
  n ≠ 0#64 →
  ∃ ops : List (BitVec 64 × BitVec 64), ops.length = n.toNat ∧ (∀ o ∈ ops, KnownTag o) ∧
    sponge ((runW ((carry.drop 8).take 7) ops (carry.take 8, carry.drop 15)).1 ++
      hashRec mem (mem ret).1) ∧
    (List.range 3).map (spineWord mem (mem ret).2) =
      (runW ((carry.drop 8).take 7) ops (carry.take 8, carry.drop 15)).2

/-- What the root region proves, at the level of words: it opened eight cells against `pre`, and
some `n` operations with known tags under the context words `ctx` take them, from zero totals, to
cells whose sponge is `post` and to the totals `outs`. -/
def BatchTurn (sponge : SpongeRel) (pre : List (BitVec 64)) (n : BitVec 64) (ctx post outs : List (BitVec 64)) :
    Prop :=
  ∃ cells : List (BitVec 64), cells.length = 8 ∧ sponge (cells ++ pre) ∧
    ∃ ops : List (BitVec 64 × BitVec 64), ops.length = n.toNat ∧ (∀ o ∈ ops, KnownTag o) ∧
      sponge ((runW ctx ops (cells, [0#64, 0#64, 0#64])).1 ++ post) ∧
      outs = (runW ctx ops (cells, [0#64, 0#64, 0#64])).2

def tabBatchContracts (sponge : SpongeRel) : BookContracts tabBatchBook
  | 0, mem, a0, a1, carry, ret =>
      BatchTurn sponge (carry.take 4) a0 (a1 :: carry.drop 4) (hashRec mem (mem ret).1)
        ((List.range 3).map (spineWord mem (mem ret).2))
  | 1, mem, _, a1, carry, ret => LoopTurn sponge mem a1 carry ret
  | _, _, _, _, _, _ => True

set_option maxHeartbeats 16000000 in
/-- **A lane of the batch steps one call and passes on, or commits.** Every run of `tabLoopSrc` that
ends with status `0`, with its reads and allocations answered by `mem`, its hashes by `sponge` and
its next lane by `LoopTurn` (the contract of region `1`, by induction over the lanes in
`book_sound`), satisfies `LoopTurn`. -/
theorem tabLoop_region (sponge : SpongeRel) :
    RegionSatisfiesContract tabBatchBook sponge (tabBatchContracts sponge) tabLoopSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨asset, budget, grace, expiry, settled, closed, payer, payee, caller, actor0, actor1, actor2,
      floor, ceil, era, nAcc, sAsset, sDelta, rfl⟩ :
      ∃ asset budget grace expiry settled closed payer payee caller actor0 actor1 actor2 floor ceil era
        nAcc sAsset sDelta, cs = [asset, budget, grace, expiry, settled, closed, payer, payee, caller,
          actor0, actor1, actor2, floor, ceil, era, nAcc, sAsset, sDelta] := by
    match cs, hcs with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r], _ =>
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  have hv0 : V (2 + 0) = asset := hvc 0 (by decide)
  have hv1 : V (2 + 1) = budget := hvc 1 (by decide)
  have hv2 : V (2 + 2) = grace := hvc 2 (by decide)
  have hv3 : V (2 + 3) = expiry := hvc 3 (by decide)
  have hv4 : V (2 + 4) = settled := hvc 4 (by decide)
  have hv5 : V (2 + 5) = closed := hvc 5 (by decide)
  have hv6 : V (2 + 6) = payer := hvc 6 (by decide)
  have hv7 : V (2 + 7) = payee := hvc 7 (by decide)
  have hv8 : V (2 + 8) = caller := hvc 8 (by decide)
  have hv9 : V (2 + 9) = actor0 := hvc 9 (by decide)
  have hv10 : V (2 + 10) = actor1 := hvc 10 (by decide)
  have hv11 : V (2 + 11) = actor2 := hvc 11 (by decide)
  have hv12 : V (2 + 12) = floor := hvc 12 (by decide)
  have hv13 : V (2 + 13) = ceil := hvc 13 (by decide)
  have hv14 : V (2 + 14) = era := hvc 14 (by decide)
  have hv15 : V (2 + 15) = nAcc := hvc 15 (by decide)
  have hv16 : V (2 + 16) = sAsset := hvc 16 (by decide)
  have hv17 : V (2 + 17) = sDelta := hvc 17 (by decide)
  clear hvc hcs
  dsimp only [tabLoopProg, W.toConsPtr, W.fromConsPtr, W.fromHashPtr]
  sem_bvcgen
  have hknown : KnownTag ((mem a0).1, (mem a0).2) := by
    rcases ‹((mem a0).fst = 0#64 ∨ (mem a0).fst = 1#64) ∨ (mem a0).fst = 2#64› with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h64 : 0 < 64 := by decide
  show LoopTurn sponge mem a1 _ _
  intro hn0
  by_cases hm : (1#64).toNat < a1.toNat
  · obtain ⟨-, -, hcall, -⟩ :=
      ‹True ∧ True ∧ ((1#64).toNat < a1.toNat → ContractCallOk (tabBatchContracts sponge) mem _) ∧ _›
    have hc := hcall hm rfl
    change LoopTurn sponge mem (a1 - 1#64) _ _ at hc
    have hm1 : 1 < a1.toNat := hm
    have hne : a1 - 1#64 ≠ 0#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub] at this
      simp at this
      omega
    have hlen1 : (a1 - 1#64).toNat + 1 = a1.toNat := by
      rw [BitVec.toNat_sub]
      simp
      omega
    obtain ⟨ops', hlen', hk', hsp', hsl'⟩ := hc hne
    simp only [hm, ↓reduceIte]
    refine ⟨((mem a0).1, (mem a0).2) :: ops', by rw [List.length_cons, hlen', hlen1], ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hknown
      · exact hk' o ho
    · clear hsl'
      simp only [List.map_cons, List.map_nil, *] at hsp'
      rcases hknown with h | h | h <;> simp only at h <;>
        simpa [runW, tabStepW, opArgs, aggW, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, List.getD_cons_zero, List.getD_cons_succ, h, maskOf_getElem0] using hsp'
    · clear hsp'
      simp only [List.map_cons, List.map_nil, *] at hsl'
      rcases hknown with h | h | h <;> simp only at h <;>
        simpa [runW, tabStepW, opArgs, aggW, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, List.getD_cons_zero, List.getD_cons_succ, h, maskOf_getElem0] using hsl'
  · have ha1 : a1.toNat = 1 := by
      have h0' : a1.toNat ≠ 0 := fun h => hn0 (BitVec.eq_of_toNat_eq (by simpa using h))
      have hm' : ¬ 1 < a1.toNat := hm
      omega
    have hd : decide ((1#64).toNat < a1.toNat) = false := decide_eq_false hm
    simp only [hm, ↓reduceIte]
    refine ⟨[((mem a0).1, (mem a0).2)], by rw [ha1]; rfl, ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_singleton.mp ho with rfl
      exact hknown
    · have hG : 0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true := ⟨by decide, by rw [hd]; rfl⟩
      have hFin := ‹0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true → mem (V _) = (V _, V _)› hG
      obtain ⟨hP0, hP1⟩ := ‹0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true →
        mem (V _) = (V _, V _) ∧ mem (V _ ^^^ 1#64) = (V _, V _)› hG
      have hH := ‹0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true →
        sponge ([asset, budget, grace, _, _, _, payer, payee] ++ _)› hG
      simp only [hashRec, hFin, hP0, hP1]
      rcases hknown with h | h | h <;> simp only at h <;>
        simpa [runW, tabStepW, opArgs, aggW, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, List.getD_cons_zero, List.getD_cons_succ, h, maskOf_getElem0] using hH
    · have hG : 0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true := ⟨by decide, by rw [hd]; rfl⟩
      have hFin := ‹0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true → mem (V _) = (V _, V _)› hG
      have hS0 := ‹0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true → mem (V _) = (nAcc - _, V _)› hG
      have hS1 := ‹0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true → mem (V _) = (sAsset ||| _, V _)› hG
      have hS2 := ‹0 < 64 ∧ (!decide ((1#64).toNat < a1.toNat)) = true → mem (V _) = (sDelta + _, 0#64)› hG
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, hFin, hS0, hS1,
        hS2]
      rcases hknown with h | h | h <;> simp only at h <;>
        simp [runW, tabStepW, opArgs, aggW, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, h, maskOf_getElem0]

set_option maxHeartbeats 16000000 in
/-- **The root region opens the escrow and starts the lanes.** Every run of `tabBatchSrc` that ends
with status `0` satisfies `BatchTurn`: the eight cells it read hash to `pre_root`, and the first
lane's `LoopTurn` on them with zero totals is the batch. -/
theorem tabBatch_region (sponge : SpongeRel) :
    RegionSatisfiesContract tabBatchBook sponge (tabBatchContracts sponge) tabBatchSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨p0, p1, p2, p3, actor0, actor1, actor2, floor, ceil, era, rfl⟩ :
      ∃ p0 p1 p2 p3 actor0 actor1 actor2 floor ceil era,
        cs = [p0, p1, p2, p3, actor0, actor1, actor2, floor, ceil, era] := by
    match cs, hcs with
    | [a, b, c, d, e, f, g, h, i, j], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  have hv0 : V (2 + 0) = p0 := hvc 0 (by decide)
  have hv1 : V (2 + 1) = p1 := hvc 1 (by decide)
  have hv2 : V (2 + 2) = p2 := hvc 2 (by decide)
  have hv3 : V (2 + 3) = p3 := hvc 3 (by decide)
  have hv4 : V (2 + 4) = actor0 := hvc 4 (by decide)
  have hv5 : V (2 + 5) = actor1 := hvc 5 (by decide)
  have hv6 : V (2 + 6) = actor2 := hvc 6 (by decide)
  have hv7 : V (2 + 7) = floor := hvc 7 (by decide)
  have hv8 : V (2 + 8) = ceil := hvc 8 (by decide)
  have hv9 : V (2 + 9) = era := hvc 9 (by decide)
  clear hvc hcs
  dsimp only [tabBatchProg, W.toConsPtr, W.fromConsPtr, W.fromHashPtr]
  sem_bvcgen
  have hc := ‹ContractCallOk (tabBatchContracts sponge) mem _› rfl
  change LoopTurn sponge mem a0 _ _ at hc
  obtain ⟨ops, hlen, hk, hsp, hsl⟩ := hc ‹a0 ≠ 0#64›
  simp only [List.map_cons, List.map_nil, *] at hsp hsl
  refine ⟨[(mem 0#64).1, (mem 0#64).2, (mem 1#64).1, (mem 1#64).2, (mem 2#64).1, (mem 2#64).2,
    (mem 3#64).1, (mem 3#64).2], rfl, ‹sponge _›, ops, hlen, hk, ?_, ?_⟩
  · simpa [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] using hsp
  · simpa [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] using hsl

/-- Every region of the book meets its contract. -/
theorem tabBatchBook_regions (sponge : SpongeRel) :
    ∀ src ∈ tabBatchBook.srcs, RegionSatisfiesContract tabBatchBook sponge (tabBatchContracts sponge) src := by
  intro src hsrc
  simp only [tabBatchBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with rfl | rfl
  · exact tabBatch_region sponge
  · exact tabLoop_region sponge

end PanZk.Zkvm.SemVmTabBatch

#assert_std_axioms
  PanZk.Zkvm.SemVmTabBatch.tabLoop_region
  PanZk.Zkvm.SemVmTabBatch.tabBatch_region
  PanZk.Zkvm.SemVmTabBatch.tabBatchBook_regions
