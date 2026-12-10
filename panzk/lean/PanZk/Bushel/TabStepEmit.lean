import PanZk.Bushel.CompiledExamples
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.TabStepEmit` — the whole tab escrow step, refusal reason included, as a circuit

`tabProg` (`PanZk.Bushel.CompiledExamples`) is the proving circuit of the tab escrow: a refused
call returns `0` and leaves memory as it was, so the circuit does not say *why* a call was
refused. A host that steps escrows needs the reason too (it is journaled in the refusal
receipt), and so far the host computed the whole step with a hand transcription of `tabStep`
and only cross-checked the accept bit and the cells against `tabProg`.

This file closes that gap. `TabStepTotal` is the escrow step made total: a refused call is
*accepted* by the total step with the state unchanged and the reason's code (`tabWhy`) written
to an extra cell, and an accepted call writes `0` there and the number of deltas it emits to
a second extra cell. `tabStepProg` is the `BushelProg` of that total step, over the twelve cells

  `asset budget grace expiry settled closed payer payee dAsset dDelta why nDeltas`

(slots `7 .. 18`, after the same seven argument words as `tabProg`, `tabArgs`).

* `tab_step_prog_step`: `BushelProg.run` of `tabStepProg` computes `TabStepTotal.step?` on
  encodings, for every context, state and operation;
* `tabStepCert : OpCert tabStepSrc tabStepBody` and `tab_step_fits`: the compiled circuit computes
  the total step on its ports and its `WPRG` bytes decode to it;
* `tab_step_decode`: `tabDecode` of the twelve output cells of the total step is exactly
  `tabStep` — the accepted state and deltas, or the refusal with its reason;
* `tab_step_circuit_refines`: **every satisfying trace** of the compiled circuit that carries the
  encoded call on its input ports has output memory cells whose `tabDecode` is `tabStep`.

`tabStepWprg` is what `panzk-zkvm-emit bushel-tab-step` writes; the Rust host pins those bytes
and computes every tab step by evaluating them and applying `tabDecode`, so the Rust host holds
no transcription of `tabStep` (Law #1). -/

namespace PanZk.Bushel.Examples

open PanZk.Pancake PanZk.Pancake.Compile
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Zkvm.WordCompile
open Dsig.Compiler.PanCatenaWeld Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## The total step -/

/-- The code of a refusal reason in the `why` cell; `0` is an accepted call. -/
def tabWhy : TabRefusal → Word
  | .unauthorizedCaller => 1#64
  | .budgetExceeded => 2#64
  | .graceNotElapsed => 3#64
  | .alreadyClosed => 4#64
  | .staleTick => 5#64
  | .expiryRegress => 6#64

/-- The reason with code `w`, if `w` is a code. -/
def tabWhyDecode (w : Word) : Option TabRefusal :=
  if w = 1#64 then some .unauthorizedCaller
  else if w = 2#64 then some .budgetExceeded
  else if w = 3#64 then some .graceNotElapsed
  else if w = 4#64 then some .alreadyClosed
  else if w = 5#64 then some .staleTick
  else if w = 6#64 then some .expiryRegress
  else none

theorem tabWhyDecode_tabWhy (r : TabRefusal) : tabWhyDecode (tabWhy r) = some r := by
  cases r <;> decide

theorem tabWhy_ne_zero (r : TabRefusal) : tabWhy r ≠ 0#64 := by
  cases r <;> decide

/-- The escrow step made total: a refusal is reported in the second component of the state. -/
def tabTotalStep (c : AuthCtx) (_ : TabParams) (s : TabState × Word) (o : TabOp) :
    StepOutcome Empty ((TabState × Word) × DeltaVec) :=
  match tabStep c s.1 o with
  | .accepted (s', ds) => .accepted ((s', 0#64), ds)
  | .refused r => .accepted ((s.1, tabWhy r), [])

/-- The total escrow step as a bushel. It refuses nothing, and keeps no invariant of its own:
the escrow's invariants are `TabEscrowBushel`'s, of which this is an encoding. -/
def TabStepTotal : BushelSpec where
  State := TabState × Word
  Params := TabParams
  Op := TabOp
  Refusal := Empty
  init := fun p => (⟨p.asset, p.budget, p.grace, p.expiry, 0#64, 0#64, p.payer, p.payee⟩, 0#64)
  step := tabTotalStep
  Inv := fun _ _ => True
  inv_init := fun _ => trivial
  inv_step := fun _ _ _ _ _ _ _ _ => trivial

/-- The input cells: the escrow, an empty delta port, the previous `why` and no deltas. -/
def tabStepMem (s : TabState × Word) : List Word := tabCells s.1 ++ [0#64, 0#64, s.2, 0#64]

/-- The output cells: the escrow, the delta port, `why`, and the number of deltas. -/
def tabStepOut (r : (TabState × Word) × DeltaVec) : List Word :=
  tabCells r.1.1 ++ deltaPort r.2 ++ [r.1.2, BitVec.ofNat 64 r.2.length]

/-- Twelve cells in slots `7 .. 18` after the seven argument words of `tabArgs`. -/
def tabStepSg : ProgSig := ⟨7, 12, tabBase⟩

/-- Store a refusal code and accept (in the total step a refusal is an accepted call). -/
def tabRefuse (r : TabRefusal) : BushelProg := .block (.set 17 (.const (tabWhy r))) .accept

/-- `tabProg`, arm for arm, with every `reject` replaced by the code of `tabStep`'s reason on
that path, every `accept` clearing `why`, and the delta-emitting arms counting their delta. -/
def tabStepProg : BushelProg :=
  .ite (.eq (.var 0) (.lit 0))
    (.ite (.eq (.var 2) (.var 14))
      (.ite (.eq (.var 3) (.var 13))
        (.ite (.eq (.var 12) (.lit 0))
          (.ite (.ltu (.var 11) (.var 1))
            (.ite (.le (.var 1) (.var 8))
              (.ite (.le (.var 4) (.var 11))
                (.ite (.le (.var 1) (.var 5))
                  (.block (.seq (.set 15 (.var 7))
                    (.seq (.set 16 (.sub (.lit 0) (.sub (.var 1) (.var 11))))
                      (.seq (.set 11 (.var 1)) (.seq (.set 17 (.lit 0)) (.set 18 (.lit 1))))))
                    .accept)
                  (tabRefuse .budgetExceeded))
                (tabRefuse .budgetExceeded))
              (tabRefuse .budgetExceeded))
            (tabRefuse .staleTick))
          (tabRefuse .alreadyClosed))
        (tabRefuse .unauthorizedCaller))
      (tabRefuse .unauthorizedCaller))
    (.ite (.eq (.var 0) (.lit 1))
      (.ite (.eq (.var 3) (.var 13))
        (.ite (.eq (.var 12) (.lit 0))
          (.ite (.le (.var 10) (.var 1))
            (.block (.seq (.set 10 (.var 1)) (.set 17 (.lit 0))) .accept)
            (tabRefuse .expiryRegress))
          (tabRefuse .alreadyClosed))
        (tabRefuse .unauthorizedCaller))
      (.ite (.eq (.var 0) (.lit 2))
        (.ite (.eq (.var 3) (.var 13))
          (.ite (.eq (.var 12) (.lit 0))
            (.ite (.le (.var 10) (.var 6))
              (.ite (.le (.var 9) (.sub (.var 6) (.var 10)))
                (.block (.seq (.set 15 (.var 7))
                  (.seq (.set 16 (.sub (.lit 0) (.sub (.var 8) (.var 11))))
                    (.seq (.set 12 (.lit 1)) (.seq (.set 17 (.lit 0)) (.set 18 (.lit 1))))))
                  .accept)
                (tabRefuse .graceNotElapsed))
              (tabRefuse .graceNotElapsed))
            (tabRefuse .alreadyClosed))
          (tabRefuse .unauthorizedCaller))
        .reject))

/-- Evaluate `tabStepProg` on a symbolic state. -/
macro "tab_step_run" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [tabStepProg, tabRefuse, tabWhy, tabStepSg, opEnv, BushelProg.run, BBody.run,
      BExp.eval, cellsOf, wordCmp, PanZk.Pancake.boolWord, binopW, tabStep, tabArgs, tabCells,
      deltaPort, List.range_succ, TabStepTotal, tabTotalStep, tabStepMem, tabStepOut,
      BushelSpec.step?, StepOutcome.toOption, -BitVec.toNat_sub, $ls,*])

theorem tab_step_prog_step (c : AuthCtx) (q : TabParams) (s : TabState × Word) (o : TabOp) :
    (tabStepProg.run tabStepSg (opEnv (tabArgs c o) (tabStepMem s))).1 =
      (TabStepTotal.step? c q s o).map tabStepOut := by
  obtain ⟨⟨asset, budget, grace, expiry, settled, closed, payer, payee⟩, w⟩ := s
  cases o with
  | settle tick =>
    by_cases h1 : c.caller = payee
    · by_cases h2 : c.actsFor 0 = payer
      · by_cases h3 : closed = 0#64
        · by_cases h4 : settled.toNat < tick.toNat
          · by_cases h5 : tick.toNat ≤ budget.toNat
            · by_cases h6 : c.grant.offset.toNat ≤ settled.toNat
              · by_cases h7 : tick.toNat ≤ c.sliceEnd.toNat
                · tab_step_run [h1, h2, h3, h4, h5, h6, h7, Nat.not_lt.mpr h5,
                    Nat.not_lt.mpr h6, Nat.not_lt.mpr h7]
                · tab_step_run [h1, h2, h3, h4, h5, h6, h7, Nat.not_lt.mpr h5,
                    Nat.not_lt.mpr h6, Nat.lt_of_not_le h7]
              · tab_step_run [h1, h2, h3, h4, h5, h6, Nat.not_lt.mpr h5, Nat.lt_of_not_le h6]
            · tab_step_run [h1, h2, h3, h4, h5, Nat.lt_of_not_le h5]
          · tab_step_run [h1, h2, h3, h4]
        · tab_step_run [h1, h2, h3]
      · tab_step_run [h1, h2]
    · tab_step_run [h1]
  | roll e =>
    by_cases h2 : c.actsFor 1 = payer
    · by_cases h3 : closed = 0#64
      · by_cases h4 : expiry.toNat ≤ e.toNat
        · tab_step_run [h2, h3, h4, Nat.not_lt.mpr h4]
        · tab_step_run [h2, h3, h4, Nat.lt_of_not_le h4]
      · tab_step_run [h2, h3]
    · tab_step_run [h2]
  | expire =>
    by_cases h2 : c.actsFor 2 = payer
    · by_cases h3 : closed = 0#64
      · by_cases h4 : expiry.toNat ≤ c.verifiedEra.toNat
        · by_cases h5 : grace.toNat ≤ (c.verifiedEra - expiry).toNat
          · tab_step_run [h2, h3, h4, h5, Nat.not_lt.mpr h4, Nat.not_lt.mpr h5]
          · tab_step_run [h2, h3, h4, h5, Nat.not_lt.mpr h4, Nat.lt_of_not_le h5]
        · tab_step_run [h2, h3, h4, Nat.lt_of_not_le h4]
      · tab_step_run [h2, h3]
    · tab_step_run [h2]

theorem tabStepOut_length (r : (TabState × Word) × DeltaVec) : (tabStepOut r).length = 12 := by
  obtain ⟨⟨s, w⟩, ds⟩ := r
  match ds with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

def tabStepSrc : OpSource TabStepTotal :=
  progSrc TabStepTotal tabStepSg .small tabStepProg tabStepMem tabStepOut (fun c _ o => tabArgs c o)

def tabStepBody : Stmt := progBody tabStepSg (padProg .small tabStepProg)

theorem tabStepCert : OpCert tabStepSrc tabStepBody :=
  progOpCert _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ => rfl) tabStepOut_length (fun _ _ o => by cases o <;> rfl) tab_step_prog_step

set_option maxHeartbeats 4000000 in
theorem tab_step_counts : CountsFit (opCircuit tabStepSrc tabStepBody) := by bushel_counts

theorem tab_step_fits : (opCircuit tabStepSrc tabStepBody).FitsU32 :=
  tabStepCert.fitsU32 tab_step_counts

/-- The `WPRG` v1 bytes of the total tab step (`panzk-zkvm-emit bushel-tab-step`). -/
def tabStepWprg : ByteArray := encodeWordCircuitWprg (opCircuit tabStepSrc tabStepBody)

/-! ## Decoding the output cells -/

/-- The outcome the twelve output cells of the total step from state `s` report: `why = 0` is an
accepted call with the state in cells `0 .. 7` and, when `nDeltas = 1`, the delta in cells `8, 9`
(both `0` when `nDeltas = 0`); any other `why` is the refusal with that code, with the cells
holding `s` and an empty delta port. Decoding is canonical: `none` for any twelve cells no
total step from `s` produces in that shape, so no cell is ignored. -/
def tabDecode (s : TabState) (cells : List Word) :
    Option (StepOutcome TabRefusal (TabState × DeltaVec)) :=
  let g := fun k => cells.getD k 0#64
  let st : TabState := ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7⟩
  if cells.length ≠ 12 then none
  else if g 10 = 0#64 then
    if g 11 = 0#64 ∧ g 8 = 0#64 ∧ g 9 = 0#64 then some (.accepted (st, []))
    else if g 11 = 1#64 then some (.accepted (st, [⟨g 8, g 9⟩]))
    else none
  else if tabCells st = tabCells s ∧ g 8 = 0#64 ∧ g 9 = 0#64 ∧ g 11 = 0#64 then
    (tabWhyDecode (g 10)).map .refused
  else none

/-- An accepted escrow step emits at most one delta. -/
theorem tabStep_deltas_le_one {c : AuthCtx} {s s' : TabState} {o : TabOp} {ds : DeltaVec}
    (h : tabStep c s o = .accepted (s', ds)) : ds = [] ∨ ∃ d, ds = [d] := by
  cases o with
  | settle tick =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := tabStep_settle_accepted h
    exact .inr ⟨_, rfl⟩
  | roll e =>
    obtain ⟨_, _, _, _, rfl⟩ := tabStep_roll_accepted h
    exact .inl rfl
  | expire =>
    obtain ⟨_, _, _, _, _, rfl⟩ := tabStep_expire_accepted h
    exact .inr ⟨_, rfl⟩

/-- **Decoding the total step is the escrow step.** -/
theorem tab_step_decode (c : AuthCtx) (q : TabParams) (s : TabState × Word) (o : TabOp)
    (r : (TabState × Word) × DeltaVec) (h : TabStepTotal.step c q s o = .accepted r) :
    tabDecode s.1 (tabStepOut r) = some (tabStep c s.1 o) := by
  change tabTotalStep c q s o = .accepted r at h
  unfold tabTotalStep at h
  cases hs : tabStep c s.1 o with
  | accepted v =>
    obtain ⟨s', ds⟩ := v
    rw [hs] at h
    cases h
    rcases tabStep_deltas_le_one hs with rfl | ⟨d, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _⟩ := s'
      simp [tabDecode, tabStepOut, tabCells, deltaPort]
    · obtain ⟨_, _, _, _, _, _, _, _⟩ := s'
      obtain ⟨_, _⟩ := d
      simp [tabDecode, tabStepOut, tabCells, deltaPort]
  | refused why =>
    rw [hs] at h
    cases h
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩ := s
    simp [tabDecode, tabStepOut, tabCells, deltaPort, tabWhy_ne_zero, tabWhyDecode_tabWhy]

/-- The total step accepts every call. -/
theorem tabTotalStep_accepted (c : AuthCtx) (q : TabParams) (s : TabState × Word) (o : TabOp) :
    ∃ r, TabStepTotal.step c q s o = .accepted r := by
  change ∃ r, tabTotalStep c q s o = .accepted r
  unfold tabTotalStep
  cases tabStep c s.1 o with
  | accepted v => exact ⟨_, rfl⟩
  | refused why => exact ⟨_, rfl⟩

/-- **Every satisfying trace of the emitted circuit computes `tabStep`, reason included.** A word
trace that satisfies the compiled total-step circuit and carries the encoded call on its input
ports returns `1`, and its twelve output memory cells decode (`tabDecode`) to `tabStep c s o`. -/
theorem tab_step_circuit_refines (c : AuthCtx) (q : TabParams) (s : TabState) (why : Word)
    (o : TabOp) (tmp : List Word) (clock : Word)
    (htmp : tmp.length = tabStepSrc.ntmp) (hfuel : tabStepSrc.bucket.fuel ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (opCircuit tabStepSrc tabStepBody).Sat w)
    (hin : ∀ i : Fin (nPortsP tabStepSrc.L),
      (w i.val).toNat = encodeP tabStepSrc.L (tabStepSrc.inSt c q (s, why) o tmp clock) i) :
    w ((opCircuit tabStepSrc tabStepBody).outputOffset + (nPorts tabStepSrc.L + 1)) = 1#64 ∧
    ∃ cells : List Word, cells.length = 12 ∧
      (∀ k, k < tabStepSrc.L.ncells →
        w ((opCircuit tabStepSrc tabStepBody).outputOffset + (tabStepSrc.L.nvars + k)) =
          cells.getD k 0) ∧
      tabDecode s cells = some (tabStep c s o) := by
  obtain ⟨r, hr⟩ := tabTotalStep_accepted c q (s, why) o
  obtain ⟨hrv, hmem⟩ := bushel_wprg_ports tabStepCert c q (s, why) o tmp clock htmp hfuel w hsat hin
  have hsome : TabStepTotal.step? c q (s, why) o = some r := TabStepTotal.step?_eq_some.mpr hr
  unfold OpSource.image at hrv hmem
  rw [hsome] at hrv hmem
  exact ⟨hrv, tabStepOut r, tabStepOut_length r, hmem, tab_step_decode c q (s, why) o r hr⟩

#assert_std_axioms tabStepCert
#assert_std_axioms tab_step_fits
#assert_std_axioms tab_step_decode
#assert_std_axioms tab_step_circuit_refines

end PanZk.Bushel.Examples
