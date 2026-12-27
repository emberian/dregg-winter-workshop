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
  digest to be `pre_root`, requires `n ≠ 0`, and runs the first call itself on the operation at
  arena cell `4`. Every call is `tabLaneM`: read the operation as the cell `(tag, x)`, step the
  cells (`SemVmTabTurn.tabStepM`), add the call's outputs to three totals, and pass cells and
  totals to the next call, a lane of region `1` (the root calls the first, each lane the next as
  an adjacent lane); the last call hashes the cells into the post-state root and returns the cell
  `(root_ptr, [accepted, asset, delta])`. A batch of one runs region `0` alone.
* **The operations are the prover's.** They are read from the arena and appear in no public word:
  the statement names the context they were made under, the two roots, their number and the
  totals. `tab_batch_sound` (`SemVmTabBatchSound`) says some list of `n` operations with known tags takes the opened cells
  to the committed ones.
* **`runW`, `aggW`**: the fold of `SemVmTabTurn.tabStepW` over operations and the totals of its
  outputs (`accepted` counts calls with reason `0`; `asset` is the OR of the calls' `dAsset`;
  `delta` the sum of their `dDelta`).

* **`tabLaneM_bwp`**: a call meets `LoopTurn` of the words it is handed, proved once for both
  regions; **`tabLoop_region`, `tabBatch_region`, `tabBatchBook_regions`**: every region of the
  compiled book meets its contract.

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

/-- One call of the batch from its operation cell on: read the operation `(tag, x)` at `p`, step the
cells (`SemVmTabTurn.tabStepM`) under the principal its tag names, add the outputs to the totals,
and either call the next lane of region `1` on `p + 1` with `n - 1` calls left (`callNextW` from a
lane of region `1`, `callW` from the root) or, on the last call, hash the cells into the post-state
root and return `(root_ptr, [accepted, asset, delta])`. -/
def tabLaneM (adjacent : Bool) (p n caller actor0 actor1 actor2 floor ceil era : W .u64)
    (asset budget grace expiry settled closed payer payee nAcc sAsset sDelta : W .u64)
    (c0 c1 c2 c3 c4 c5 c6 : W .u64) : SemM (W .consPtr) := do
  let (tag, x) ← consReadW p.toConsPtr
  let isSettle ← tag === c0
  let isRoll ← tag === c1
  let isExpire ← tag === c2
  let known0 ← isSettle ||w isRoll
  let known ← known0 ||w isExpire
  requireW known
  let actorLate ← muxW isRoll actor1 actor2
  let actor ← muxW isSettle actor0 actorLate
  let o ← tabStepM isSettle isRoll isExpire x caller actor floor ceil era asset budget grace expiry settled closed
    payer payee c0 c1 c2 c3 c4 c5 c6
  let nAcc' ← nAcc -w (⟨o.acc.id⟩ : W .u64)
  let sAsset' ← sAsset ||w o.dAsset
  let sDelta' ← sDelta +w o.dDelta
  let more ← c1 <w n
  let n1 ← n -w c1
  let p1 ← p +w c1
  let r ← withGuard more (
    if adjacent then
      callNextW c1 p1 n1 [asset, budget, grace, o.expiry', o.settled', o.closed', payer, payee,
        caller, actor0, actor1, actor2, floor, ceil, era, nAcc', sAsset', sDelta']
    else
      callW c1 p1 n1 [asset, budget, grace, o.expiry', o.settled', o.closed', payer, payee,
        caller, actor0, actor1, actor2, floor, ceil, era, nAcc', sAsset', sDelta'])
  let last ← ~w more
  let fin ← withGuard last (do
    let h ← hash8W asset budget grace o.expiry' o.settled' o.closed' payer payee
    let rootPtr ← hashAllocW h.1 h.2.1 h.2.2.1 h.2.2.2
    let s2 ← consAllocW sDelta' c0
    let s1 ← consAllocW sAsset' s2
    let s0 ← consAllocW nAcc' s1
    consAllocW rootPtr s0)
  muxW more (⟨r.id⟩ : W .consPtr) fin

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
  tabLaneM true p n caller actor0 actor1 actor2 floor ceil era asset budget grace expiry settled closed payer payee
    nAcc sAsset sDelta c0 c1 c2 c3 c4 c5 c6

/-- The root region: opens the escrow and runs the first call. Wires `0, 1` are `n, caller`;
carried inputs `0..3` are `pre_root`, `4..9` are `actor0, actor1, actor2, floor, ceil, era`. -/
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
  let c5 ← constW 5#64
  let c6 ← constW 6#64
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
  tabLaneM false c4 n caller actor0 actor1 actor2 floor ceil era asset budget grace expiry settled closed payer payee
    c0 c0 c0 c0 c1 c2 c3 c4 c5 c6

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

/-- Decode the successful nested OR of the three equality masks that
`tabLaneM` requires on the operation it read. -/
theorem knownTag_of_lane (mem : Heap) (p : BitVec 64)
    (ok : ((mem p).1 = 0#64 ∨ (mem p).1 = 1#64) ∨ (mem p).1 = 2#64) :
    KnownTag (mem p) := or_assoc.mp ok

set_option maxHeartbeats 4000000 in
/-- **A lane steps one call and passes on, or commits.** `tabLaneM` run on the operation pointer
`p`, the calls left `n`, the context words, cells and totals it is handed and constants holding
`0..6`, with its reads and allocations answered by `mem`, its hashes by `sponge` and its call by
the contract of region `1`, returns a cell satisfying `LoopTurn` of the words it was handed. The
region proofs discharge the hypotheses from their own steps (`tabLoop_region`, `tabBatch_region`). -/
theorem tabLaneM_bwp (sponge : SpongeRel) {mem : Heap} {V : Nat → BitVec 64} {g : W .mask} {n0 : Nat} {es : ESt}
    (adjacent : Bool) {p n caller actor0 actor1 actor2 floor ceil era : W .u64}
    {asset budget grace expiry settled closed payer payee nAcc sAsset sDelta : W .u64}
    {c0 c1 c2 c3 c4 c5 c6 : W .u64}
    (hb : p.id < n0 ∧ n.id < n0 ∧ caller.id < n0 ∧ actor0.id < n0 ∧ actor1.id < n0 ∧ actor2.id < n0 ∧
      floor.id < n0 ∧ ceil.id < n0 ∧ era.id < n0 ∧ asset.id < n0 ∧ budget.id < n0 ∧ grace.id < n0 ∧
      expiry.id < n0 ∧ settled.id < n0 ∧ closed.id < n0 ∧ payer.id < n0 ∧ payee.id < n0 ∧
      nAcc.id < n0 ∧ sAsset.id < n0 ∧ sDelta.id < n0 ∧
      c0.id < n0 ∧ c1.id < n0 ∧ c2.id < n0 ∧ c3.id < n0 ∧ c4.id < n0 ∧ c5.id < n0 ∧ c6.id < n0)
    (hc0 : V c0.id = 0#64) (hc1 : V c1.id = 1#64) (hc2 : V c2.id = 2#64) (hc3 : V c3.id = 3#64)
    (hc4 : V c4.id = 4#64) (hc5 : V c5.id = 5#64) (hc6 : V c6.id = 6#64) :
    SemBWP mem sponge (ContractCallOk (tabBatchContracts sponge) mem) V g true n0 es
      (tabLaneM adjacent p n caller actor0 actor1 actor2 floor ceil era asset budget grace expiry settled closed
        payer payee nAcc sAsset sDelta c0 c1 c2 c3 c4 c5 c6)
      (fun r _ _ => LoopTurn sponge mem (V n.id)
        [V asset.id, V budget.id, V grace.id, V expiry.id, V settled.id, V closed.id, V payer.id, V payee.id,
          V caller.id, V actor0.id, V actor1.id, V actor2.id, V floor.id, V ceil.id, V era.id,
          V nAcc.id, V sAsset.id, V sDelta.id] (V r.id)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hb
  unfold tabLaneM
  dsimp only [W.toConsPtr, W.fromConsPtr, W.fromHashPtr]
  repeat sem_bvcgen_step
  refine (tabStepM_bwp (tag := _) ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩ ‹_› ‹_› ‹_› hc0 hc1 hc2 hc3 hc4 hc5 hc6).step ?_
  intro o n1 es1 hle ⟨_, _, _, _, _, _, _, _, hacc, hstep⟩
  cases adjacent <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> sem_bvcgen
  all_goals
    have hknown := knownTag_of_lane mem (V p.id)
      ‹((mem (V p.id)).fst = 0#64 ∨ (mem (V p.id)).fst = 1#64) ∨ (mem (V p.id)).fst = 2#64›
    intro hn0
    by_cases hm : (1#64).toNat < (V n.id).toNat
    · obtain ⟨-, -, hcall, -⟩ :=
        ‹True ∧ True ∧ ((1#64).toNat < (V n.id).toNat → ContractCallOk (tabBatchContracts sponge) mem _) ∧ _›
      have hc := hcall hm rfl
      change LoopTurn sponge mem (V n.id - 1#64) _ _ at hc
      have hm1 : 1 < (V n.id).toNat := hm
      have hne : V n.id - 1#64 ≠ 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_sub] at this
        simp at this
        omega
      have hlen1 : (V n.id - 1#64).toNat + 1 = (V n.id).toNat := by
        rw [BitVec.toNat_sub]
        simp
        omega
      obtain ⟨ops', hlen', hk', hsp', hsl'⟩ := hc hne
      simp only [hm, ↓reduceIte]
      simp only [List.map_cons, List.map_nil, ‹V _ = V nAcc.id - _›, ‹V _ = V sAsset.id ||| V o.dAsset.id›,
        ‹V _ = V sDelta.id + V o.dDelta.id›] at hsp' hsl'
      refine ⟨((mem (V p.id)).1, (mem (V p.id)).2) :: ops', by rw [List.length_cons, hlen', hlen1], ?_, ?_, ?_⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact hknown
        · exact hk' o ho
      · simpa [runW, opArgs, aggW, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.getD_cons_zero, List.getD_cons_succ, hstep] using hsp'
      · simpa [runW, opArgs, aggW, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.getD_cons_zero, List.getD_cons_succ, hstep] using hsl'
    · have ha1 : (V n.id).toNat = 1 := by
        have h0' : (V n.id).toNat ≠ 0 := fun h => hn0 (BitVec.eq_of_toNat_eq (by simpa using h))
        have hm' : ¬ 1 < (V n.id).toNat := hm
        omega
      have hd : decide ((1#64).toNat < (V n.id).toNat) = false := decide_eq_false hm
      have hG : 0 < 64 ∧ (!decide ((1#64).toNat < (V n.id).toNat)) = true := ⟨by decide, by rw [hd]; rfl⟩
      simp only [hm, ↓reduceIte]
      refine ⟨[((mem (V p.id)).1, (mem (V p.id)).2)], by rw [ha1]; rfl, ?_, ?_, ?_⟩
      · intro o ho
        rcases List.mem_singleton.mp ho with rfl
        exact hknown
      · simp only [hG, and_self, true_implies] at *
        simp only [runW, opArgs, aggW, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.getD_cons_zero, List.getD_cons_succ, hashRec, *]
      · simp only [hG, and_self, true_implies] at *
        simp only [runW, opArgs, aggW, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.getD_cons_zero, List.getD_cons_succ, spineWord, spinePtr, List.range, List.range.loop,
          List.map_cons, List.map_nil, *]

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
  dsimp only [tabLoopProg]
  repeat sem_bvcgen_step
  refine (tabLaneM_bwp sponge true (by and_intros <;> sem_omega) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›).weaken ?_
  intro r _ _ _ h
  show LoopTurn sponge mem a1 _ _
  simpa only [*] using h

/-- **The root region opens the escrow and runs the first call.** Every run of `tabBatchSrc` that ends
with status `0` satisfies `BatchTurn`: the eight cells it read hash to `pre_root`, and the first
call's `LoopTurn` on them with zero totals is the batch. -/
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
  repeat sem_bvcgen_step
  refine (tabLaneM_bwp sponge false (by and_intros <;> sem_omega) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›).weaken ?_
  intro r _ _ _ h
  show BatchTurn sponge _ a0 _ _ _
  simp_all only [maskOf_getLsbD_zero, decide_eq_true_eq, true_implies]
  obtain ⟨ops, hlen, hk, hsp, hsl⟩ := h ‹a0 ≠ 0#64›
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
  PanZk.Zkvm.SemVmTabBatch.tabLaneM_bwp
  PanZk.Zkvm.SemVmTabBatch.tabLoop_region
  PanZk.Zkvm.SemVmTabBatch.tabBatch_region
  PanZk.Zkvm.SemVmTabBatch.tabBatchBook_regions
