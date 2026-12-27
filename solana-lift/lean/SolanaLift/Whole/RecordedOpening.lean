-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedSeed
import SolanaLift.Whole.RecordedRows
import SolanaLift.Whole.KnownRead
import SolanaLift.LastProof.CircuitRuns

/-!
# From recorded machine calls to a receipt opening

Use the installed commitment of the room and the proof in the first
selected body. Column positions can be present. The oracle at a place is
chosen from its two caps before the query is known. Its soundness hypothesis
uses the full field and the plan's computed distances.

A conflict in an authenticated row is reported before constructing a view.
A discrepancy in the closing arithmetic exhibits the first wrong input
to an update of the weight. The seed and every coordinate factor agree.
The seven products and the opening batches remain to be identified.
Only the phase draws in `Hit` have a counting bound. Table identity and the
fixed cells enter at `evidence`, after `accepted`.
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

attribute [local irreducible] Draw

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

/-- Use the recorded success to recover the actual final comparison.
The mismatch here is an outcome. A zero last polynomial never yields it. -/
theorem execution :
    collisionAt p (cap R p) I ∨ ArithmeticFault R p I ∨
    ∃ e : MultiExecution R c p I state base, e.view.words = oracle p I ∧ e.view.ms = Opening.msOf p ∧
      (e.view.Broke ↔ r.Hit) := by
  by_cases clash : collisionAt p (cap R p) I
  · exact .inl clash
  right
  by_cases accepted : decoded p (cap R p) I
  · right
    have bounds := fun D U h => (columns R r.size r.cols r.fits D U h).1
    let view : OracleView.View p (cap R p) I :=
      ⟨Opening.alphabet, Opening.msOf p, oracle p I, False, r.sound, fun _ => accepted⟩
    let e : MultiExecution R c p I state base :=
      ⟨r.size, r.cols, bounds, r.image, r.calls, r.runs, r.load,
        r.statement.trans (congrArg (List.take 32) r.runs.receipt.statement.symm),
        fun j lo hi => (r.runs.checked.2 j hi).trans (r.padding j lo hi),
        r.challenges, r.messages, view⟩
    refine ⟨e, rfl, rfl, ?_⟩
    have same : view.bad id = r.bad := by kernel_rfl
    change view.Broke ↔ r.Hit
    rw [without_conflict view id, same]
    exact Iff.rfl
  · exact .inl (r.fault_of_rejection clash accepted)

/-- Use the receipt consumer itself. Identification of a candidate table
and any assumption about the fixed cells are unnecessary at this stage. -/
theorem accepted :
    collisionAt p (cap R p) I ∨ ArithmeticFault R p I ∨
    (∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T ∧
      AcceptsH p.k p.nch (pubOf c.stmt) p.cols T c.coins c.sent) ∨ r.Hit := by
  rcases r.execution with clash | mismatch | ⟨e, words, ms, broke⟩
  · exact .inl clash
  · exact .inr (.inl mismatch)
  refine .inr (.inr ?_)
  rw [← words, ← ms, ← broke]
  exact e.accepted

include r in
/-- All initial coordinate factors are proved by `Weight.seed`. It
suffices to match the inputs to the seven product additions and each
batch addition. This test does not read the final weight, polynomial,
claim or outcome of the comparison. -/
theorem no_fault_of_addends
    (each : ∀ i, p.n + 1 ≤ i → i < (Weight.schedule p).length →
      (Weight.actual p (cap R p) I)[i]? = (Weight.expected p (circuitName p (cap R p)) I)[i]?) :
    ¬ ArithmeticFault R p I := by
  intro fault
  obtain ⟨i, lo, hi, _, _, _, _, left, right, ne, _⟩ :=
    Weight.first_addend r.image.plan fault.2.2
  exact ne (Prod.mk.inj (Option.some.inj (left.symm.trans ((each i lo hi).trans right)))).2

theorem accepted_of_addends
    (each : ∀ i, p.n + 1 ≤ i → i < (Weight.schedule p).length →
      (Weight.actual p (cap R p) I)[i]? = (Weight.expected p (circuitName p (cap R p)) I)[i]?) :
    collisionAt p (cap R p) I ∨
    (∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T ∧
      AcceptsH p.k p.nch (pubOf c.stmt) p.cols T c.coins c.sent) ∨ r.Hit := by
  exact r.accepted.imp_right fun ok => ok.resolve_left (r.no_fault_of_addends each)

/-- Compare inputs to the individual updates only. Neither the final
weight, the polynomial, nor the decoded acceptance test is compared. -/
theorem accepted_of_terms
    (each : ∀ i, i < (Weight.schedule p).length →
      (Weight.actual p (cap R p) I)[i]? = (Weight.expected p (circuitName p (cap R p)) I)[i]?) :
    collisionAt p (cap R p) I ∨
    (∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T ∧
      AcceptsH p.k p.nch (pubOf c.stmt) p.cols T c.coins c.sent) ∨ r.Hit := by
  exact r.accepted_of_addends fun i _ hi => each i hi

/-- The two additional premises identify the finite table and all five
fixed blocks. Neither condition is supplied by the receipt's circuit name. -/
theorem evidence
    (binding : ∀ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ row b u, row < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt row (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing row b u)) :
    collisionAt p (cap R p) I ∨ ArithmeticFault R p I ∨
    ∃ e : MultiEvidence R c p I state base, e.view.words = oracle p I ∧ e.view.ms = Opening.msOf p ∧
      (e.view.Broke ↔ r.Hit) := by
  rcases r.execution with clash | mismatch | ⟨e, words, ms, broke⟩
  · exact .inl clash
  · exact .inr (.inl mismatch)
  rw [← words, ← ms] at binding
  exact .inr (.inr ⟨⟨e, binding, cells⟩, words, ms, broke⟩)

/-- The same receipt as in `settled_batch`. A draw in an opening phase
and the fifteen counted cases of the binary proof remain distinct. -/
theorem settled_run {program vault receipt : Dg} {tx : Past_} {book : List (BitVec 64)}
    (binding : ∀ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ row b u, row < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt row (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing row b u))
    (room : CustodyRoom R book) (same : ReceiptAt (tx.before receipt) state base)
    (s : Settlement program tx vault receipt) :
    collisionAt p (cap R p) I ∨ ArithmeticFault R p I ∨
      SettledRun R book c.stmt tx vault receipt (R.circuit.streams (memWord c.table)) ∨ c.Unlucky R ∨ r.Hit := by
  rcases r.evidence binding cells with clash | mismatch | ⟨e, _, _, broke⟩
  · exact .inl clash
  · exact .inr (.inl mismatch)
  rw [← broke]
  exact .inr (.inr (e.settled_run room same s))

/-- A discrepancy at a nonzero polynomial cannot be explained away by
choosing another alphabet, collision proposition or set of exceptions.
No view with these same committed words can then agree with the run. -/
#tooth no_substitute : ∀ (_r : RecordedOpening R c p I state base),
    ArithmeticFault R p I → ∀ v : OracleView.View p (cap R p) I, v.words ≠ oracle p I := by
  intro recd fault v same
  have bounds := fun D U h => (columns R recd.size recd.cols recd.fits D U h).1
  have aligned := fun D U h => (columns R recd.size recd.cols recd.fits D U h).2
  have ok := recd.known _ rfl
  obtain ⟨loaded, facts⟩ := recd.runs.accepts_installed recd.load ok
  have verdict := v.agrees facts
  rw [same] at verdict
  exact (multi_decoded_iff recd.image.plan bounds aligned loaded ok facts fault.1).mp verdict fault.2.1

#assert_std_axioms from_rows known no_substitute columns installed bounded fault_of_rejection execution accepted no_fault_of_addends accepted_of_addends accepted_of_terms evidence settled_run

end RecordedOpening
end SolanaLift.SolanaSquared.Whole
