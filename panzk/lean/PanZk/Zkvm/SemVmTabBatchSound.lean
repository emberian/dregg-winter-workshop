import PanZk.Zkvm.SemVmTabBatch
import PanZk.Zkvm.SemVmTabTurnSound
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmTabBatchSound` — what an accepted batch of tab calls means

By `SemVmTabBatch.tabBatchBook_regions` and the state entry, the compiled book opened eight cells
against `pre_root` and some `n` operations with known tags, folded by `tabStepW` under the public context words, end
in the committed cells with the public totals. Here:

* **`tabCtxWords c`**: the public context words of a verified call context, `caller`, the
  principal each of settle, roll and expire is done for (`c.actsFor 0, 1, 2`), the allowance slice
  and the verified era. With them `opArgs` is `Bushel.tabArgs c` of the decoded operation
  (`tabStepW_opArgs`).
* **`runW_spec`**: on the cells of an escrow state, the word-level fold is the fold of
  `Bushel.tabStep` made total (`SemVmState.runTurns` of `tabTurnStep`), and the totals are `tabAgg`
  of its outputs.
* **`tab_batch_sound`**: an accepted state entry of `tabBatchBook` with status `0` whose public
  words are `n` and `tabCtxWords c` gives a list of `n` operations such that some escrow state
  opens `pre_root`, and from every escrow state that opens it the fold of `tabStep c` over those
  operations ends in a state that opens `settled_root`, with the public totals `tabAgg` of the
  calls' outputs; or two different eight-word blocks have one sponge digest. The operations are
  not public: the statement fixes who made them and under which allowance, not what they were.
* **`tabBatchStateBook`, `tabBatchDigest`**: the `SVS1` bytes Rust loads (`panzk-semstate-emit` writes them)
  and the book's digest. -/

namespace PanZk.Zkvm.SemVmTabBatch

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmTabTurn
open PanZk.Bushel PanZk.Bushel.Examples

set_option autoImplicit false

/-- The public context words of a batch made under the verified call context `c`. -/
def tabCtxWords (c : AuthCtx) : List (BitVec 64) :=
  [c.caller, c.actsFor 0, c.actsFor 1, c.actsFor 2, c.grant.offset, c.sliceEnd, c.verifiedEra]

/-- The operation an operation cell `(tag, x)` with a known tag names. -/
def opOf (o : BitVec 64 × BitVec 64) : TabOp :=
  if o.1 = 0#64 then .settle o.2 else if o.1 = 1#64 then .roll o.2 else .expire

/-- The totals of a list of calls' outputs, from zero. -/
def tabAgg (outs : List (List (BitVec 64))) : List (BitVec 64) := outs.foldl aggW [0#64, 0#64, 0#64]

/-- **Under the context words of `c`, an operation cell steps as its operation's call.** For a
known tag the step on `opArgs (tabCtxWords c) o` is the step on `Bushel.tabArgs c (opOf o)`; for
an expiry the operand word is not read. -/
theorem tabStepW_opArgs (c : AuthCtx) (o : BitVec 64 × BitVec 64) (hk : KnownTag o) (cells : List (BitVec 64)) :
    tabStepW (opArgs (tabCtxWords c) o) cells = tabStepW (tabArgs c (opOf o)) cells := by
  obtain ⟨t, x⟩ := o
  rcases hk with h | h | h <;> simp only at h <;> subst h
  · rfl
  · rfl
  · simp [tabStepW, opArgs, tabCtxWords, opOf, tabArgs, maskOf]

/-- **The word-level fold is the fold of the escrow rule.** For operation cells with known tags,
from the cells of an escrow state and any totals. -/
theorem runW_spec (sponge : SpongeRel) (c : AuthCtx) :
    ∀ (ops : List (BitVec 64 × BitVec 64)), (∀ o ∈ ops, KnownTag o) → ∀ (s : TabState) (acc : List (BitVec 64)),
      runW (tabCtxWords c) ops (tabCells s, acc) =
        (tabCells (runTurns (tabCellStep.sys sponge) s ((ops.map opOf).map fun o => (c, o))).1,
          (runTurns (tabCellStep.sys sponge) s ((ops.map opOf).map fun o => (c, o))).2.foldl aggW acc)
  | [], _, _, _ => rfl
  | o :: os, hk, s, acc => by
    have ho := tabStepW_opArgs c o (hk o List.mem_cons_self) (tabCells s)
    have hs := tabStepW_spec c s (opOf o)
    have ih := runW_spec sponge c os (fun p hp => hk p (List.mem_cons_of_mem _ hp))
      (tabTurnStep s (c, opOf o)).1 (aggW acc (tabTurnStep s (c, opOf o)).2)
    simp only [runW, ho, hs, ih, List.map_cons, runTurns, List.foldl_cons]
    rfl

/-- **An accepted batch is a chain of transitions of the escrow between two committed states.**

Take an accepted proof of `tabBatchBook` under its state entry: lanes satisfying their compiled
circuits (`hSat`, what the region coprocessor proves), the entry's circuit satisfied
(`hEntrySat`) with the root call enabled on region `0` (`hwe`, `hEntryReg`: pinned by the
statement), status `0` (`hOk`: the statement's outcome), and the link facts (`hExec`, `hArena`,
`hHash`, `hTable`, `hRoot`, `hEntryArena`: what the pointer links certify about one committed
arena and sponge table; `PanZk.Zkvm.SemVmLinks`). Let the public words after the count be the
context words of a verified call context `c` (`hctx`; whoever admits the batch checks the grant,
as for a single call). Then there are `n` operations, `n` the public count, such that some escrow
state opens `pre_root`, and from every escrow state `s` that opens it the fold of `tabStep c`
over the operations (a refused call leaves the state) ends in a state that opens `settled_root`,
and the public outputs are the totals of the calls' outputs: accepted calls, the asset paid in,
the sum of the conservation deltas; or two different eight-word blocks have one sponge digest. -/
theorem tab_batch_sound (sponge : SpongeRel) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ tabBatchBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit tabBatchAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord tabBatchAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts tabBatchAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64)
    (hOk : we entryWStatus = 0#64)
    (c : AuthCtx)
    (hctx : tabCtxWords c = we entryWArg1 :: (stateEntryArgs tabBatchAbi obl).map we) :
    ∃ os : List TabOp, os.length = (we entryWArg0).toNat ∧
      (∃ s, (tabCellStep.sys sponge).commits s (entryPreRoots.map we)) ∧
      ∀ s, (tabCellStep.sys sponge).commits s (entryPreRoots.map we) →
        ((tabCellStep.sys sponge).commits
            (runTurns (tabCellStep.sys sponge) s (os.map fun o => (c, o))).1 (entrySettledRoots.map we) ∧
          tabAgg (runTurns (tabCellStep.sys sponge) s (os.map fun o => (c, o))).2 =
            (stateEntryOuts tabBatchAbi obl).map we) ∨
        BlockClash sponge := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract tabBatchBook tabBatchAbi 0 obl tabBatchBook_anchors_ok sponge
    (tabBatchContracts sponge) (tabBatchBook_regions sponge) mem lanes hSat hExec hArena hHash hTable we
    hEntrySat hwe hRoot hEntryArena hEntryReg).1 hOk
  have hpre : (entryPreRoots.map we ++ (stateEntryArgs tabBatchAbi obl).map we).take 4 = entryPreRoots.map we := by
    simp [entryPreRoots, List.range, List.range.loop]
  have hdrop : (entryPreRoots.map we ++ (stateEntryArgs tabBatchAbi obl).map we).drop 4 =
      (stateEntryArgs tabBatchAbi obl).map we := by
    simp [entryPreRoots, List.range, List.range.loop]
  have houts : (stateEntryOuts tabBatchAbi obl).map we =
      (List.range 3).map (spineWord mem (mem (we entryWRet0)).2) := by
    simp only [stateEntryOuts, tabBatchAbi, List.map_map]
    apply List.map_congr_left
    intro j hj
    exact hOuts j (List.mem_range.mp hj)
  simp only [tabBatchContracts, hpre, hdrop, ← hctx] at hC
  obtain ⟨cells, hlen, hopen, ops, hn, hknown, hpost, htot⟩ := hC
  obtain ⟨s0, hs0⟩ := tabCells_surj cells hlen
  refine ⟨ops.map opOf, by rw [List.length_map, hn], ⟨s0, ?_⟩, fun s hs => ?_⟩
  · show sponge (tabCells s0 ++ _)
    have h0 : tabCells s0 = cells := hs0
    rw [h0]
    exact hopen
  · by_cases heq : tabCells s = cells
    · left
      have hrun := runW_spec sponge c ops hknown s [0#64, 0#64, 0#64]
      rw [← heq, hrun] at hpost htot
      refine ⟨?_, ?_⟩
      · rw [hSettled]
        exact hpost
      · rw [houts, htot]
        rfl
    · right
      exact ⟨tabCells s, cells, entryPreRoots.map we, rfl, hlen, heq, hs, hopen⟩

/-! ## The artifact -/

/-- The `SVS1` bytes of the batch book with its state entries. -/
def tabBatchStateBook : ByteArray := encodeStateBook tabBatchBook tabBatchAbi

/-- The digest that names the state book in a statement: TurboSHAKE256 of its `SVS1` bytes
(Rust `SemVmProgram::book_digest` of the loaded state book). -/
def tabBatchDigest : List UInt8 :=
  Dsig.Emit.turboShake256List tabBatchStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

end PanZk.Zkvm.SemVmTabBatch

#assert_std_axioms
  PanZk.Zkvm.SemVmTabBatch.tabStepW_opArgs
  PanZk.Zkvm.SemVmTabBatch.runW_spec
  PanZk.Zkvm.SemVmTabBatch.tab_batch_sound
