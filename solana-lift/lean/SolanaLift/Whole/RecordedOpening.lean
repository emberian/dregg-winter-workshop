-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedSeed
import SolanaLift.Whole.RecordedRows
import SolanaLift.Whole.KnownRead
import SolanaLift.Whole.RecordedWeightMain
import SolanaLift.LastProof.CircuitRuns

/-!
# From recorded machine calls to a receipt opening

Use the installed commitment of the room and the proof in the first
selected body. Column positions can be present. The oracle at a place is
chosen from its two caps before the query is known. Its soundness hypothesis
uses the full field and the plan's computed distances.

A conflict in an authenticated row is reported before constructing a view.
Every emitted weight update equals the reference schedule
(`Weight.weight_actual_eq_expected`), so `ArithmeticFault` is ruled out
unconditionally (`no_arithmetic_fault`) and `OracleView.View.agrees` follows
from the recorded run without any external check. Only the phase draws in
`Hit` have a counting bound. Table identity and the fixed cells enter at
`evidence`, after `accepted`.
-/

namespace SolanaLift.SolanaSquared.Whole

open SolanaLift.Asm SolanaLift.LastProof SolanaLift.LastProof.OpeningRun
open Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (AcceptsH cellAt bitE memWord)
open PanZk.Zkvm.LastProofSteps (Circuit colsOf pubOf)
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open SolanaLift.Vault (Past_)
open SolanaLift.Vault.Clean (Settlement)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

variable {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}

namespace RecordedOpening

/-- The emitted rows test aligns both sets of columns. The last copied
lane also has a row in the checked circuit. Only the upper bound on the
other set needs the emitter's plan selection test. -/
theorem columns (R : Room Ext) (size : p.k = R.circuit.k) (cols : p.cols = colsOf R.circuit)
    (fits : p.cols.isSome = true → R.circuit.base + 64 ≤ 2 ^ p.k)
    (D U : Nat) (h : p.cols = some (D, U)) :
    (D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k) ∧ (D % 64 = 0 ∧ U % 64 = 0) := by
  have left := fits (by rw [h]; rfl)
  have found := cols.symm.trans h
  unfold colsOf at found
  obtain ⟨⟨off, row⟩, loc, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  have lanes : R.circuit.lanesOk = true := (Bool.and_eq_true_iff.mp R.checked).2
  unfold Circuit.lanesOk at lanes
  rw [loc] at lanes
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at lanes
  have atLast := lanes.1.2 63 (by decide)
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp atLast
  have sz := R.circuit.check_size R.progs R.checked
  rw [← size] at sz
  exact ⟨⟨left, by omega⟩, lanes.1.1.2, lanes.1.1.1⟩

end RecordedOpening

/-- The recorded calls and their input identifications. Neither an oracle
view nor the success of a second opening comparison is part of the data. -/
structure RecordedOpening (R : Room Ext) (c : Check Ext P) (p : Plan) (I state : Bytes) (base : UInt64) where
  image : MachineCalls.Image p (RecordedOpening.cap R p)
  calls : List (MachineCalls.Call image.out)
  runs : MachineCalls.Recorded image calls I state base
  load : ∀ x ∈ calls, x.vm.mem.rodata.data = image.out.image.rodata
  size : p.k = R.circuit.k
  cols : p.cols = colsOf R.circuit
  fits : p.cols.isSome = true → R.circuit.base + 64 ≤ 2 ^ p.k
  statement : c.stmt = (stmtOf I).take 32
  padding : ∀ j, 32 ≤ j → j < statementWords → get64 I (adr (statementAt + 8*j)) = 0
  challenges : c.coins = Front.coins p (circuitName p (RecordedOpening.cap R p)) I
  messages : c.sent = Front.sent p (circuitName p (RecordedOpening.cap R p)) I
  sound : Opening.OpeningSound p Opening.alphabet OracleView.roots (Opening.msOf p) False

namespace RecordedOpening

/-- Fill the statement, challenges and proof messages from the first
input. The table and the outside ledger records remain the caller's. -/
def observed (R : Room Ext) (p : Plan) (I : Bytes) (c : Check Ext P) : Check Ext P :=
  let name := circuitName p (cap R p)
  { c with stmt := (stmtOf I).take 32, coins := Front.coins p name I, sent := Front.sent p name I }

/-- Starting with the plan selected by size, substitute the rows as in
the emitter. Only the projection of the checked circuit is in the image.
No identification of the decoded front transcript is required. -/
def from_rows (R : Room Ext) (c : Check Ext P) {q : Plan}
    (found : plans.find? (fun plan => decide (plan.k = (rowsOnly R.circuit).k)) = some q)
    (a : MachineCalls.Image {q with cols := colsOf (rowsOnly R.circuit)}
      (Cap.capBytes {q with cols := colsOf (rowsOnly R.circuit)} (rowsOnly R.circuit) R.hashing))
    {calls : List (MachineCalls.Call a.out)} (runs : MachineCalls.Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata)
    (fits : (colsOf R.circuit).isSome = true → R.circuit.base + 64 ≤ 2 ^ q.k)
    (padding : ∀ j, 32 ≤ j → j < statementWords → get64 I (adr (statementAt + 8*j)) = 0)
    (sound : Opening.OpeningSound {q with cols := colsOf R.circuit} Opening.alphabet OracleView.roots
       (Opening.msOf {q with cols := colsOf R.circuit}) False) :
    let p := {q with cols := colsOf R.circuit}
    RecordedOpening R (observed R p I c) p I state base := by
  let p := {q with cols := colsOf R.circuit}
  have selected := List.find?_some found
  have size : q.k = R.circuit.k := of_decide_eq_true selected
  have same : Cap.capBytes p (rowsOnly R.circuit) R.hashing = cap R p := (projection R p).2.1
  have transfer (k : ByteArray) (eq : k = cap R p) (image : MachineCalls.Image p k)
      (xs : List (MachineCalls.Call image.out)) (h : MachineCalls.Recorded image xs I state base)
      (loaded : ∀ x ∈ xs, x.vm.mem.rodata.data = image.out.image.rodata) :
      RecordedOpening R (observed R p I c) p I state base := by
    subst k
    exact ⟨image, xs, h, loaded, size, rfl, fits,
      rfl, padding, rfl, rfl, sound⟩
  exact transfer _ same a calls runs load

variable (r : RecordedOpening R c p I state base)

include r in
/-- The read audit applies to the same plan, input and recorded calls. -/
theorem known : KnownInputs p (cap R p) I :=
  KnownInputs.of_recorded r.runs r.load

/-- The fixed tree of the first word is the very one installed in each call. -/
theorem installed :
    r.calls.length = p.cuts.length + 1 ∧ get64 state base = 2 ∧
    chunks I 224 (2 ^ p.fixed.cap) = (List.range (2 ^ p.fixed.cap)).map
      (CircuitRuns.fixedNode p R.circuit R.hashing) ∧
    ∀ x ∈ r.calls, chunks x.entry.mem.byte 224 (2 ^ p.fixed.cap) =
      (List.range (2 ^ p.fixed.cap)).map (CircuitRuns.fixedNode p R.circuit R.hashing) := by
  have depth := CircuitRuns.cap_depth r.size (.inr r.image.plan)
  obtain ⟨loaded, every⟩ := r.runs.installed r.load
  exact ⟨r.runs.count, r.runs.checked.1, (CircuitRuns.loaded_nodes loaded depth).2,
    fun x hx => (CircuitRuns.loaded_nodes (every x hx) depth).2⟩

/-- The sets are chosen by soundness for these specific commitments and
this claim, before inspecting the transcript at which a hit is alleged. -/
noncomputable def bad :=
  let name := circuitName p (cap R p)
  Classical.choose (r.sound id (oracle p I 0) (OracleView.weight p name I) (OracleView.value p name I))

def Draw (tr : List OracleView.Message)
    (sets : Nat → List OracleView.Message → Opening.Msg Ext → Opening.Coin Ext → Bool) : Prop :=
  ∃ i, ∃ h : i < tr.length, sets i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = true

def Hit : Prop := Draw (trOf p (cap R p) I) r.bad

theorem bounded (i : Nat) (pre : List OracleView.Message) (m : Opening.Msg Ext)
    (hi : i < (Opening.phases p).length) :
    let cs := Opening.coinsOf p Opening.alphabet ((Opening.phases p)[i]!)
    2 ^ 128 * cs.countP (r.bad i pre m) ≤ cs.length := by
  let name := circuitName p (cap R p)
  have hb := (Classical.choose_spec (r.sound id (oracle p I 0)
    (OracleView.weight p name I) (OracleView.value p name I))).2 i pre m hi
  apply multi_phase_count r.image.plan _ _ _ hb
  rw [getElem!_def, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-- Both computations refer to the same circuit name. An arithmetic
failure is reported only in the absence of an authentication conflict.
It identifies the first differing update input, even inside the separately
generated hashing function. -/
def ArithmeticFault (R : Room Ext) (p : Plan) (I : Bytes) : Prop :=
  ¬ collisionAt p (cap R p) I ∧ WeightMismatch p (cap R p) I ∧ Weight.Different p (cap R p) I

attribute [local irreducible] mainSteps runV beforeClose Sections.sentAddr Sections.weightAddr

private theorem without_conflict {k : ByteArray} (v : OracleView.View p k I) (clear : ¬ v.collision) :
    v.Broke ↔ Draw (OracleView.transcript p (circuitName p k) I v.words) (v.bad clear) := by
  constructor
  · rintro (h | ⟨_, hit⟩)
    · exact (clear h).elim
    · exact hit
  · exact fun hit => .inr ⟨clear, hit⟩

attribute [local irreducible] Draw circuitName Cap.capBytes OracleView.transcript collisionAt oracle

include r in
/-- Every update to the weight accumulator matches the reference schedule,
so no recorded run can exhibit an arithmetic fault. -/
theorem no_arithmetic_fault : ¬ ArithmeticFault R p I := by
  intro fault
  have bounds := fun D U h => (columns R r.size r.cols r.fits D U h).1
  have aligned := fun D U h => (columns R r.size r.cols r.fits D U h).2
  have ok := r.known _ rfl
  obtain ⟨loaded, facts⟩ := r.runs.accepts_installed r.load ok
  exact Weight.no_weight_mismatch r.image.plan bounds aligned loaded ok facts fault.2.1

include r in
/-- If the recorded run succeeded and the reference comparison did not,
the saved weight differs at a nonzero evaluation. Locate the first
differing operand on this run's schedule. -/
theorem fault_of_rejection (clear : ¬ collisionAt p (cap R p) I)
    (rejected : ¬ decoded p (cap R p) I) : ArithmeticFault R p I := by
  have bounds := fun D U h => (columns R r.size r.cols r.fits D U h).1
  have aligned := fun D U h => (columns R r.size r.cols r.fits D U h).2
  have ok := r.known _ rfl
  obtain ⟨loaded, facts⟩ := r.runs.accepts_installed r.load ok
  have mismatch : WeightMismatch p (cap R p) I := Classical.byContradiction fun same =>
    rejected ((multi_decoded_iff r.image.plan bounds aligned loaded ok facts clear).mpr same)
  exact ⟨clear, mismatch, Weight.different_of_mismatch r.image.plan bounds aligned ok facts mismatch⟩

private noncomputable def buildView (S : List Ext) (ms : Nat → Nat)
    (sound : Opening.OpeningSound p S OracleView.roots ms False) : OracleView.View p (cap R p) I := by
  have bounds := fun D U h => (columns R r.size r.cols r.fits D U h).1
  have aligned := fun D U h => (columns R r.size r.cols r.fits D U h).2
  have ok := r.known _ rfl
  have loaded := (r.runs.accepts_installed r.load ok).1
  exact ⟨S, ms, listed_of_multi r.image.plan, bounds, aligned, loaded, ok, fun _ => sound id⟩

private noncomputable def asView := r.buildView Opening.alphabet (Opening.msOf p) r.sound

private noncomputable def asExecution : MultiExecution R c p I state base :=
  ⟨r.size, r.cols, r.asView.bounds, r.image, r.calls, r.runs, r.load,
      r.statement.trans (congrArg (List.take 32) r.runs.receipt.statement.symm),
      fun j lo hi => (r.runs.checked.2 j hi).trans (r.padding j lo hi),
      r.challenges, r.messages, r.asView⟩

/-- Identify the two choice predicates before supplying the enumerated
alphabet. Both choices may use any proof of the same existence statement. -/
private theorem buildView_bad (S : List Ext) (ms : Nat → Nat)
    (sound : Opening.OpeningSound p S OracleView.roots ms False)
    (clear : ¬ (r.buildView S ms sound).collision) :
    (r.buildView S ms sound).bad clear =
      Classical.choose (sound id (oracle p I 0) (OracleView.weight p (circuitName p (cap R p)) I)
        (OracleView.value p (circuitName p (cap R p)) I)) := by
  unfold OracleView.View.bad OracleView.View.words
  rfl

private theorem view_bad_eq (clear : ¬ r.asView.collision) :
    r.asView.bad clear = r.bad := by
  unfold asView bad
  exact buildView_bad r _ _ r.sound clear

private theorem view_hit (clear : ¬ r.asView.collision) :
    r.asView.Broke ↔ r.Hit := by
  rw [without_conflict r.asView clear, view_bad_eq]
  unfold Hit trOf OracleView.View.words
  exact Iff.rfl

/-- Use the recorded success to recover the actual final comparison.
Since `Weight.weight_actual_eq_expected` rules out any weight mismatch,
no arithmetic-fault disjunct remains. -/
theorem execution :
    collisionAt p (cap R p) I ∨
    ∃ e : MultiExecution R c p I state base, e.view.words = oracle p I ∧ e.view.ms = Opening.msOf p ∧
      (e.view.Broke ↔ r.Hit) := by
  by_cases clash : collisionAt p (cap R p) I
  · exact .inl clash
  right
  exact ⟨r.asExecution, rfl, rfl, view_hit r clash⟩

/-- Use the receipt consumer itself. Identification of a candidate table
and any assumption about the fixed cells are unnecessary at this stage. -/
theorem accepted :
    collisionAt p (cap R p) I ∨
    (∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T ∧
      AcceptsH p.k p.nch (pubOf c.stmt) p.cols T c.coins c.sent) ∨ r.Hit := by
  rcases r.execution with clash | ⟨e, words, ms, broke⟩
  · exact .inl clash
  refine .inr ?_
  rw [← words, ← ms, ← broke]
  exact e.accepted

/-- The two additional premises identify the finite table and all five
fixed blocks. Neither condition is supplied by the receipt's circuit name. -/
theorem evidence
    (binding : ∀ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ row b u, row < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt row (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing row b u)) :
    collisionAt p (cap R p) I ∨
    ∃ e : MultiEvidence R c p I state base, e.view.words = oracle p I ∧ e.view.ms = Opening.msOf p ∧
      (e.view.Broke ↔ r.Hit) := by
  rcases r.execution with clash | ⟨e, words, ms, broke⟩
  · exact .inl clash
  rw [← words, ← ms] at binding
  exact .inr ⟨⟨e, binding, cells⟩, words, ms, broke⟩

/-- The same receipt as in `settled_batch`. A draw in an opening phase
and the fifteen counted cases of the binary proof remain distinct. -/
theorem settled_run {program vault receipt : Dg} {tx : Past_} {book : List (BitVec 64)}
    (binding : ∀ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ row b u, row < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt row (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing row b u))
    (room : CustodyRoom R book) (same : ReceiptAt (tx.before receipt) state base)
    (s : Settlement program tx vault receipt) :
    collisionAt p (cap R p) I ∨
      SettledRun R book c.stmt tx vault receipt (R.circuit.streams (memWord c.table)) ∨ c.Unlucky R ∨ r.Hit := by
  rcases r.evidence binding cells with clash | ⟨e, _, _, broke⟩
  · exact .inl clash
  rw [← broke]
  exact .inr (e.settled_run room same s)

/-- Removing every recorded call also removes the final verifier call. -/
#tooth no_empty_calls : ∀ (x : RecordedOpening R c p I state base), x.calls ≠ [] := by
  intro x empty
  have len := x.installed.1
  rw [empty, List.length_nil] at len
  cases len

#assert_std_axioms no_empty_calls from_rows known no_arithmetic_fault columns installed bounded fault_of_rejection execution accepted evidence settled_run

end RecordedOpening
end SolanaLift.SolanaSquared.Whole
