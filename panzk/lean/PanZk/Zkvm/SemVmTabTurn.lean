import PanZk.Zkvm.SemVmState
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmTabTurn` — the Bushel tab escrow step as a state book of `sem_vm`

A state book (`SemVmState`) whose one region performs a tab escrow call (`PanZk.Bushel.Examples`,
`tabStep`: settle up to a tick under the caller's allowance slice, roll the lease, expire after
the grace window) on a committed escrow.

* **The book (`tabTurnBook`, `tabTurnAbi`).** The root call's arguments are the seven words of
  `Bushel.tabArgs`: `arg0 = tag`, `arg1 = x`, and five carried public argument words
  `caller, actor, floor, ceil, era` after the four words of `pre_root`. The region reads the
  escrow's eight cells `asset budget grace expiry settled closed payer payee` as advice (arena
  cells `0..3`), hashes them and requires the digest to be `pre_root`; decides the call
  (authority, closed, stale tick, budget and slice, expiry regress, grace); hashes the successor
  cells into the post-state root; and returns the cell `(root_ptr, [why, dAsset, dDelta])`: the
  refusal code (`0` when accepted) and the conservation delta. A refused call is a successful run
  that leaves the cells as they were; an unknown tag or advice that does not open `pre_root`
  traps, and the entry then settles `pre_root`.
* **The word-level step (`tabStepW`)**: the function of `(args, cells)` the region computes.
* **The step as a fragment (`tabStepM`, `tabStepM_bwp`)**: the operations after the tag's
  classification, shared with `SemVmTabBatch`, proved once to compute `tabStepW`; the region
  proofs use the lemma instead of stepping through the step's forty operations again.
* **The region's contract (`tabTurn_region`)**: for every run of the compiled region's source
  that ends with status `0` against a heap and a sponge, `SemVmState.CellTurn` holds of
  `(pre_root, args, post_root, outs)` with `tabStepW`: some eight cells hash to `pre_root`, the
  post-state root is the hash of the stepped cells, and the outputs are the step's.

`PanZk.Zkvm.SemVmTabTurnSound` relates `tabStepW` to `tabStep` and states what an accepted proof
of this book means. -/

namespace PanZk.Zkvm.SemVmTabTurn

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-- **The word-level step**: the successor cells and the outputs `[why, dAsset, dDelta]` as a
function of the seven argument words and the eight cells, written with the forms the region's
operations compute (masks, and selections on a mask's bit 0). -/
def tabStepW (args cells : List (BitVec 64)) : List (BitVec 64) × List (BitVec 64) :=
  let tag := args.getD 0 0#64
  let x := args.getD 1 0#64
  let caller := args.getD 2 0#64
  let actor := args.getD 3 0#64
  let floor := args.getD 4 0#64
  let ceil := args.getD 5 0#64
  let era := args.getD 6 0#64
  let asset := cells.getD 0 0#64
  let budget := cells.getD 1 0#64
  let grace := cells.getD 2 0#64
  let expiry := cells.getD 3 0#64
  let settled := cells.getD 4 0#64
  let closed := cells.getD 5 0#64
  let payer := cells.getD 6 0#64
  let payee := cells.getD 7 0#64
  let isSettle := maskOf (decide (tag = 0#64))
  let isRoll := maskOf (decide (tag = 1#64))
  let isExpire := maskOf (decide (tag = 2#64))
  let actorOk := maskOf (decide (actor = payer))
  let callerOk := maskOf (decide (caller = payee))
  let auth := if isSettle.getLsbD 0 then callerOk &&& actorOk else actorOk
  let isOpen := maskOf (decide (closed = 0#64))
  let fresh := maskOf (decide (settled.toNat < x.toNat))
  let inBudget := maskOf (decide (x.toNat ≤ budget.toNat)) &&& maskOf (decide (floor.toNat ≤ settled.toNat)) &&&
    maskOf (decide (x.toNat ≤ ceil.toNat))
  let whyBudget := if inBudget.getLsbD 0 then 0#64 else 2#64
  let whySettle := if fresh.getLsbD 0 then whyBudget else 5#64
  let noRegress := maskOf (decide (expiry.toNat ≤ x.toNat))
  let whyRoll := if noRegress.getLsbD 0 then 0#64 else 6#64
  let graceOk := maskOf (decide (expiry.toNat ≤ era.toNat)) &&& maskOf (decide (grace.toNat ≤ (era - expiry).toNat))
  let whyExpire := if graceOk.getLsbD 0 then 0#64 else 3#64
  let whyLate := if isRoll.getLsbD 0 then whyRoll else whyExpire
  let whyOp := if isSettle.getLsbD 0 then whySettle else whyLate
  let whyOpen := if isOpen.getLsbD 0 then whyOp else 4#64
  let why := if auth.getLsbD 0 then whyOpen else 1#64
  let acc := maskOf (decide (why = 0#64))
  let accSettle := acc &&& isSettle
  let accRoll := acc &&& isRoll
  let accExpire := acc &&& isExpire
  let settled' := if accSettle.getLsbD 0 then x else settled
  let expiry' := if accRoll.getLsbD 0 then x else expiry
  let closed' := if accExpire.getLsbD 0 then 1#64 else closed
  let dExpire := if accExpire.getLsbD 0 then 0#64 - (budget - settled) else 0#64
  let dDelta := if accSettle.getLsbD 0 then 0#64 - (x - settled) else dExpire
  let dAsset := if (accSettle ||| accExpire).getLsbD 0 then asset else 0#64
  ([asset, budget, grace, expiry', settled', closed', payer, payee], [why, dAsset, dDelta])

/-- What a tab call computes once its tag is classified: the refusal code, the acceptance mask, the
three cells a call can change and the two conservation outputs. -/
structure StepOut where
  why : W .u64
  acc : W .mask
  expiry' : W .u64
  settled' : W .u64
  closed' : W .u64
  dAsset : W .u64
  dDelta : W .u64

/-- The tab step after the tag's classification (`isSettle`, `isRoll`, `isExpire`), over the call's
words, the eight cells and the constants `c0..c6` (wires holding `0..6`). The single-turn book and
both regions of `SemVmTabBatch` run it. -/
def tabStepM (isSettle isRoll isExpire : W .mask) (x caller actor floor ceil era : W .u64)
    (asset budget grace expiry settled closed payer payee : W .u64)
    (c0 c1 c2 c3 c4 c5 c6 : W .u64) : SemM StepOut := do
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
  pure ⟨why, acc, expiry', settled', closed', dAsset, dDelta⟩

set_option maxHeartbeats 4000000 in
/-- **`tabStepM` computes `tabStepW`.** Run on wires whose classification masks are the equality
tests of `tag` against `c0, c1, c2` and whose constants hold `0..6`, under any guard, heap, sponge
and call contracts, it ends with output wires whose values are `tabStepW` of the call's words and
the cells, and an acceptance mask that is the test `why = 0`. The caller discharges the hypotheses
from its own steps (`tabTurn_region`, `SemVmTabBatch.tabLaneM_bwp`). -/
theorem tabStepM_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {tag : W .u64} {isSettle isRoll isExpire : W .mask} {x caller actor floor ceil era : W .u64}
    {asset budget grace expiry settled closed payer payee : W .u64}
    {c0 c1 c2 c3 c4 c5 c6 : W .u64}
    (hb : isSettle.id < n ∧ isRoll.id < n ∧ isExpire.id < n ∧ x.id < n ∧ caller.id < n ∧ actor.id < n ∧
      floor.id < n ∧ ceil.id < n ∧ era.id < n ∧ asset.id < n ∧ budget.id < n ∧ grace.id < n ∧
      expiry.id < n ∧ settled.id < n ∧ closed.id < n ∧ payer.id < n ∧ payee.id < n ∧
      c0.id < n ∧ c1.id < n ∧ c2.id < n ∧ c3.id < n ∧ c4.id < n ∧ c5.id < n ∧ c6.id < n)
    (hS : V isSettle.id = maskOf (decide (V tag.id = V c0.id)))
    (hR : V isRoll.id = maskOf (decide (V tag.id = V c1.id)))
    (hE : V isExpire.id = maskOf (decide (V tag.id = V c2.id)))
    (hc0 : V c0.id = 0#64) (hc1 : V c1.id = 1#64) (hc2 : V c2.id = 2#64) (hc3 : V c3.id = 3#64)
    (hc4 : V c4.id = 4#64) (hc5 : V c5.id = 5#64) (hc6 : V c6.id = 6#64) :
    SemBWP mem sponge CallOk V g gVal n es
      (tabStepM isSettle isRoll isExpire x caller actor floor ceil era asset budget grace expiry settled closed
        payer payee c0 c1 c2 c3 c4 c5 c6)
      (fun o n' _ => n ≤ n' ∧ o.why.id < n' ∧ o.acc.id < n' ∧ o.expiry'.id < n' ∧ o.settled'.id < n' ∧
        o.closed'.id < n' ∧ o.dAsset.id < n' ∧ o.dDelta.id < n' ∧
        V o.acc.id = maskOf (decide (V o.why.id = 0#64)) ∧
        tabStepW [V tag.id, V x.id, V caller.id, V actor.id, V floor.id, V ceil.id, V era.id]
          [V asset.id, V budget.id, V grace.id, V expiry.id, V settled.id, V closed.id, V payer.id, V payee.id] =
        ([V asset.id, V budget.id, V grace.id, V o.expiry'.id, V o.settled'.id, V o.closed'.id, V payer.id,
          V payee.id], [V o.why.id, V o.dAsset.id, V o.dDelta.id])) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hb
  unfold tabStepM
  repeat sem_bvcgen_step
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try omega)
  · simp only [*]
  · simp only [tabStepW, List.getD_cons_zero, List.getD_cons_succ, BitVec.getLsbD_or, BitVec.getLsbD_and,
      maskOf_getLsbD_zero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, *]

/-- The tab escrow turn. Wires `0, 1` are `tag, x`; carried inputs `0..3` are `pre_root`, `4..8`
are `caller, actor, floor, ceil, era`. -/
def tabTurnProg : SemM (W .consPtr) := do
  let tag ← arg0W
  let x ← arg1W
  let pre0 ← carryInW 0
  let pre1 ← carryInW 1
  let pre2 ← carryInW 2
  let pre3 ← carryInW 3
  let caller ← carryInW 4
  let actor ← carryInW 5
  let floor ← carryInW 6
  let ceil ← carryInW 7
  let era ← carryInW 8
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
  let isSettle ← tag === c0
  let isRoll ← tag === c1
  let isExpire ← tag === c2
  let known0 ← isSettle ||w isRoll
  let known ← known0 ||w isExpire
  requireW known
  let o ← tabStepM isSettle isRoll isExpire x caller actor floor ceil era asset budget grace expiry settled closed
    payer payee c0 c1 c2 c3 c4 c5 c6
  let r ← hash8W asset budget grace o.expiry' o.settled' o.closed' payer payee
  let rootPtr ← hashAllocW r.1 r.2.1 r.2.2.1 r.2.2.2
  let s2 ← consAllocW o.dDelta c0
  let s1 ← consAllocW o.dAsset s2
  let s0 ← consAllocW o.why s1
  consAllocW rootPtr s0

/-- Five public argument words after `tag, x`; three public output words `why, dAsset, dDelta`. -/
def tabTurnAbi : StateAbi := ⟨5, 3⟩

/-- The root region: nine carried inputs (`pre_root`, then the five argument words). -/
def tabTurnSrc : SemSrc := SemM.regionC 0 "tab_turn" 1 9 tabTurnProg

def tabTurnBook : SemBook :=
  { name := "tab_turn_v1", hashKind := .turboShake12, rootMode := .arenaHashPtr, srcs := [tabTurnSrc] }

theorem tabTurnBook_anchors_ok : checkBookAnchors tabTurnBook 0 = true := by decide +kernel

/-- The root region's contract: a `CellTurn` of `tabStepW` from the carried `pre_root` on the
argument words, to the hash record the return cell names, with the three words of the list it
names as outputs. -/
def tabTurnContracts (sponge : SpongeRel) : BookContracts tabTurnBook
  | 0, mem, a0, a1, carry, ret =>
      CellTurn sponge tabStepW (carry.take 4) (a0 :: a1 :: carry.drop 4) (hashRec mem (mem ret).1)
        ((List.range 3).map (spineWord mem (mem ret).2))
  | _, _, _, _, _, _ => True

/-- **The compiled region computes the tab step on committed cells.** Every run of `tabTurnSrc`
that ends with status `0`, with its reads and allocations answered by `mem` and its hashes by
`sponge`, satisfies `tabTurnContracts`. -/
theorem tabTurn_region (sponge : SpongeRel) :
    RegionSatisfiesContract tabTurnBook sponge (tabTurnContracts sponge) tabTurnSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨p0, p1, p2, p3, caller, actor, floor, ceil, era, rfl⟩ :
      ∃ p0 p1 p2 p3 caller actor floor ceil era, cs = [p0, p1, p2, p3, caller, actor, floor, ceil, era] := by
    match cs, hcs with
    | [p0, p1, p2, p3, c, a, f, ce, e], _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  have hv0 : V (2 + 0) = p0 := hvc 0 (by decide)
  have hv1 : V (2 + 1) = p1 := hvc 1 (by decide)
  have hv2 : V (2 + 2) = p2 := hvc 2 (by decide)
  have hv3 : V (2 + 3) = p3 := hvc 3 (by decide)
  have hv4 : V (2 + 4) = caller := hvc 4 (by decide)
  have hv5 : V (2 + 5) = actor := hvc 5 (by decide)
  have hv6 : V (2 + 6) = floor := hvc 6 (by decide)
  have hv7 : V (2 + 7) = ceil := hvc 7 (by decide)
  have hv8 : V (2 + 8) = era := hvc 8 (by decide)
  clear hvc hcs
  dsimp only [tabTurnProg, W.toConsPtr, W.fromConsPtr, W.fromHashPtr]
  repeat sem_bvcgen_step
  refine (tabStepM_bwp (by and_intros <;> sem_omega) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›).step ?_
  intro o n₁ es₁ _ ⟨_, _, _, _, _, _, _, _, _, hstep⟩
  sem_bvcgen
  refine ⟨[(mem 0#64).1, (mem 0#64).2, (mem 1#64).1, (mem 1#64).2, (mem 2#64).1, (mem 2#64).2,
    (mem 3#64).1, (mem 3#64).2], rfl, ‹sponge _›, ?_, ?_⟩
  · simp only [List.drop_succ_cons, List.drop_zero, hashRec, *]
  · simp only [List.drop_succ_cons, List.drop_zero, spineWord, spinePtr, List.range, List.range.loop,
      List.map_cons, List.map_nil, *]

/-- Every region of the book meets its contract. -/
theorem tabTurnBook_regions (sponge : SpongeRel) :
    ∀ src ∈ tabTurnBook.srcs, RegionSatisfiesContract tabTurnBook sponge (tabTurnContracts sponge) src := by
  intro src hsrc
  simp only [tabTurnBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  subst hsrc
  exact tabTurn_region sponge

end PanZk.Zkvm.SemVmTabTurn

#assert_std_axioms
  PanZk.Zkvm.SemVmTabTurn.tabStepM_bwp
  PanZk.Zkvm.SemVmTabTurn.tabTurn_region
  PanZk.Zkvm.SemVmTabTurn.tabTurnBook_regions
