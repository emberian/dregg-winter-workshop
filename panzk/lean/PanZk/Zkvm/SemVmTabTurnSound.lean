import PanZk.Zkvm.SemVmTabTurn
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Bushel.TabStepEmit
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmTabTurnSound` — what an accepted tab turn means

`SemVmTabTurn.tabTurn_region` says the compiled region computes `tabStepW` on cells it opened
against `pre_root`. Here:

* **`tabStepW_spec`**: on the argument words of a verified call context (`Bushel.tabArgs c o`)
  and the cells of an escrow state (`tabCells s`), `tabStepW` is the Bushel escrow rule
  `Examples.tabStep c s o` made total (`tabTurnStep`): an accepted call gives the accepted state
  and outputs `[0, dAsset, dDelta]` (its conservation delta, `deltaPort`); a refused call gives
  the state unchanged and `[tabWhy reason, 0, 0]`.
* **`tabCellStep`**: the escrow as a `SemVmState.CellStep` (a state is its eight cells).
* **`tab_turn_sound`**: an accepted state entry of `tabTurnBook` with status `0`, whose public
  argument words are `tabArgs c o`, is a `SemVmState.Turn`: some escrow state opens `pre_root`,
  and from every escrow state that opens it, `tabStep c · o` leads to a state that opens
  `settled_root` with exactly the public outputs, unless two different eight-word blocks have
  one sponge digest. By `SemVmState.turns_sound` a chain of such proofs whose roots meet is the
  fold of `tabStep` over the calls.
* **`tabTurnStateBook`, `tabTurnDigest`**: the `SVS1` bytes Rust loads, and their digest
  (written by `panzk-semstate-emit`, `SemStateEmit.lean`). -/

namespace PanZk.Zkvm.SemVmTabTurn

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmState
open PanZk.Bushel PanZk.Bushel.Examples

set_option autoImplicit false

/-- **The escrow step made total, with the turn's outputs**: an accepted call moves to the accepted
state with outputs `0` and the conservation delta; a refused call stays and outputs its reason. -/
def tabTurnStep (s : TabState) (a : AuthCtx × TabOp) : TabState × List (BitVec 64) :=
  match tabStep a.1 s a.2 with
  | .accepted (t, ds) => (t, 0#64 :: deltaPort ds)
  | .refused r => (s, [tabWhy r, 0#64, 0#64])

theorem maskOf_getElem_zero (b : Bool) : (maskOf b)[0] = b := by cases b <;> rfl

/-- **The word-level step is the Bushel escrow rule.** For every verified call context, escrow
state and operation, `tabStepW` on the call's argument words and the state's cells returns the
cells of `tabTurnStep`'s successor and its outputs. -/
theorem tabStepW_spec (c : AuthCtx) (s : TabState) (o : TabOp) :
    tabStepW (tabArgs c o) (tabCells s) = (tabCells (tabTurnStep s (c, o)).1, (tabTurnStep s (c, o)).2) := by
  cases o with
  | settle tick =>
    simp only [tabStepW, tabArgs, tabCells, tabTurnStep, tabStep, List.getD_cons_zero, List.getD_cons_succ,
      maskOf_and, maskOf_getLsbD_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_true, Bool.true_and,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, ite_true]
    by_cases hA : c.caller = s.payee ∧ c.actsFor 0 = s.payer <;>
    by_cases hC : s.closed = 0#64 <;>
    by_cases hF : s.settled.toNat < tick.toNat <;>
    by_cases hB : tick.toNat ≤ s.budget.toNat ∧ c.grant.offset.toNat ≤ s.settled.toNat ∧
        tick.toNat ≤ c.sliceEnd.toNat <;>
    simp [hA, hC, hF, hB, and_assoc, tabWhy, deltaPort, maskOf_getElem_zero]
  | roll e =>
    simp only [tabStepW, tabArgs, tabCells, tabTurnStep, tabStep, List.getD_cons_zero, List.getD_cons_succ,
      maskOf_and, maskOf_getLsbD_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_true, Bool.true_and,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, ite_true]
    by_cases hA : c.actsFor 1 = s.payer <;>
    by_cases hC : s.closed = 0#64 <;>
    by_cases hR : s.expiry.toNat ≤ e.toNat <;>
    simp [hA, hC, hR, tabWhy, deltaPort, maskOf_getElem_zero]
  | expire =>
    simp only [tabStepW, tabArgs, tabCells, tabTurnStep, tabStep, List.getD_cons_zero, List.getD_cons_succ,
      maskOf_and, maskOf_getLsbD_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, decide_true, Bool.true_and,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, ite_true]
    by_cases hA : c.actsFor 2 = s.payer <;>
    by_cases hC : s.closed = 0#64 <;>
    by_cases hG1 : s.expiry.toNat ≤ c.verifiedEra.toNat <;>
    by_cases hG2 : s.grace.toNat ≤ (c.verifiedEra - s.expiry).toNat <;>
    simp [-BitVec.toNat_sub, hA, hC, hG1, hG2, tabWhy, deltaPort, maskOf_getElem_zero]


theorem tabCells_inj (s t : TabState) (h : tabCells s = tabCells t) : s = t := by
  cases s; cases t
  simp only [tabCells, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h0 h1 h2 h3 h4 h5 h6 h7
  rfl

/-- The tab escrow as a state of eight cells under one sponge block. -/
def tabCellStep : CellStep TabState (AuthCtx × TabOp) where
  enc := tabCells
  enc_len _ := rfl
  enc_inj := tabCells_inj
  args a := tabArgs a.1 a.2
  stepW := tabStepW
  step := tabTurnStep
  step_enc s a := tabStepW_spec a.1 s a.2

/-- Every eight words are the cells of an escrow state. -/
theorem tabCells_surj (cells : List (BitVec 64)) (h : cells.length = 8) : ∃ s, tabCellStep.enc s = cells := by
  match cells, h with
  | [a, b, c, d, e, f, g, i], _ => exact ⟨⟨a, b, c, d, e, f, g, i⟩, rfl⟩

/-- The status-zero state entry binds both roots, the argument carry and
the output spine to the cells that the tab region opened and committed. -/
theorem tab_cell_turn (sponge : SpongeRel) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ tabTurnBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit tabTurnAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord tabTurnAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts tabTurnAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64)
    (hOk : we entryWStatus = 0#64)
    (c : AuthCtx) (o : TabOp)
    (hargs : tabArgs c o = we entryWArg0 :: we entryWArg1 :: (stateEntryArgs tabTurnAbi obl).map we) :
    CellTurn sponge tabStepW (entryPreRoots.map we) (tabArgs c o) (entrySettledRoots.map we)
      ((stateEntryOuts tabTurnAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract tabTurnBook tabTurnAbi 0 obl tabTurnBook_anchors_ok sponge
    (tabTurnContracts sponge) (tabTurnBook_regions sponge) mem lanes hSat hExec hArena hHash hTable we
    hEntrySat hwe hRoot hEntryArena hEntryReg).1 hOk
  have hpre : (entryPreRoots.map we ++ (stateEntryArgs tabTurnAbi obl).map we).take 4 = entryPreRoots.map we := by
    simp [entryPreRoots, List.range, List.range.loop]
  have hdrop : (entryPreRoots.map we ++ (stateEntryArgs tabTurnAbi obl).map we).drop 4 =
      (stateEntryArgs tabTurnAbi obl).map we := by
    simp [entryPreRoots, List.range, List.range.loop]
  have houts : (stateEntryOuts tabTurnAbi obl).map we =
      (List.range 3).map (spineWord mem (mem (we entryWRet0)).2) := by
    simp only [stateEntryOuts, tabTurnAbi, List.map_map]
    apply List.map_congr_left
    intro j hj
    exact hOuts j (List.mem_range.mp hj)
  simp only [tabTurnContracts, hpre, hdrop] at hC
  rw [hSettled, houts]
  rw [hargs]
  exact hC

/-- **An accepted tab turn is a transition of the escrow between two committed states.**

Take an accepted proof of `tabTurnBook` under its state entry: lanes satisfying their compiled
circuits (`hSat`), the entry's circuit satisfied (`hEntrySat`) with the root call enabled on
region `0` (`hwe`, `hEntryReg`: pinned by the statement), status `0` (`hOk`: the statement's
outcome), and the link facts (`hExec`, `hArena`, `hHash`, `hTable`, `hRoot`, `hEntryArena`: what
the pointer links certify about one committed arena and sponge table). Let the public argument words be those of a verified call `tabArgs c o`
(`hargs`). Then `Turn`: some escrow state opens `pre_root`; and from every escrow state `s` that
opens `pre_root`, the state of `tabStep c s o` (unchanged when refused) opens `settled_root`, and
the public outputs are `[0, dAsset, dDelta]` or `[reason, 0, 0]`; or two different eight-word
blocks have one sponge digest. -/
theorem tab_turn_sound (sponge : SpongeRel) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ tabTurnBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit tabTurnAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord tabTurnAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts tabTurnAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64)
    (hOk : we entryWStatus = 0#64)
    (c : AuthCtx) (o : TabOp)
    (hargs : tabArgs c o = we entryWArg0 :: we entryWArg1 :: (stateEntryArgs tabTurnAbi obl).map we) :
    Turn (tabCellStep.sys sponge) (entryPreRoots.map we) (c, o) (entrySettledRoots.map we)
      ((stateEntryOuts tabTurnAbi obl).map we) := by
  exact cellTurn_gives_turn tabCellStep sponge (c, o) tabCells_surj
    (tab_cell_turn sponge obl mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
      hEntryArena hEntryReg hOk c o hargs)

/-! ## The artifact -/

/-- The `SVS1` bytes of the tab turn book with its state entries. -/
def tabTurnStateBook : ByteArray := encodeStateBook tabTurnBook tabTurnAbi

/-- The digest that names the state book in a statement: TurboSHAKE256 of its `SVS1` bytes
(Rust `SemVmProgram::book_digest` of the loaded state book). -/
def tabTurnDigest : List UInt8 :=
  Dsig.Emit.turboShake256List tabTurnStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

end PanZk.Zkvm.SemVmTabTurn

#assert_std_axioms
  PanZk.Zkvm.SemVmTabTurn.tabStepW_spec
  PanZk.Zkvm.SemVmTabTurn.tab_turn_sound
