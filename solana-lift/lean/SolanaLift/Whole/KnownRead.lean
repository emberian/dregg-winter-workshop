-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.ReadAudit
import SolanaLift.LastProof.Cap

/-!
# All reads of the emitted multi-call verifier are defined

The kernel checks the flattened body, including each generated function.
Column row numbers choose which factor is read by some multiplications.
Check both operands at each such position and identify the resulting
family of programs with the actual generator for arbitrary column rows.

The only input-dependent premise of definedness is loading the root table.
Recorded machine calls supply that premise from the assembled read-only data.
-/

namespace SolanaLift.SolanaSquared.Whole

open SolanaLift.Asm SolanaLift.LastProof SolanaLift.LastProof.ReadAudit

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- All reads of the value-level simulation have defined entries. -/
def KnownInputs (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  ∀ final : VSt, runV (envOf p cap false) I (mainSteps p cap false) (initV I) = final → final.ok

/-- Each separately generated function runs its body with the primitive
interpreter, exactly one level deep. A nested part fails that interpreter. -/
def primitiveSteps (steps : List Step) : List Step :=
  steps.flatMap fun st => match st with
    | .part _ body => body
    | _ => [st]

noncomputable def afterSteps (E : Env) (I : Bytes) (σ : VSt) (xs : List Step) : VSt :=
  xs.foldl (fun s op => Step.val1 E I op s) σ

private theorem primitive_run (E : Env) (I : Bytes) (σ : VSt) (xs : List Step) :
    runV E I xs σ = afterSteps E I σ (primitiveSteps xs) := by
  induction xs generalizing σ with
  | nil => rfl
  | cons st tail ih =>
    change runV E I tail (Step.val E I st σ) = _
    rw [ih]
    unfold afterSteps primitiveSteps
    rw [List.flatMap_cons, List.foldl_append]
    cases st <;> rfl

private theorem primitive_ok (E : Env) (I : Bytes) (σ : VSt) (xs : List Step) (initial : σ.ok)
    (each : ∀ before st rest, xs = before ++ st :: rest →
      (Step.val1 E I st { afterSteps E I σ before with ok := True }).ok) :
    (afterSteps E I σ xs).ok := by
  induction xs generalizing σ with
  | nil => exact initial
  | cons st rest ih =>
    have one := each [] st rest rfl
    have reset : { afterSteps E I σ [] with ok := True } = σ := by
      change { σ with ok := True } = σ
      rw [← propext (iff_true_intro initial)]
    rw [reset] at one
    refine ih (Step.val1 E I st σ) one ?_
    intro before next suffix split
    exact each (st :: before) next suffix (by rw [split]; rfl)

attribute [local irreducible] mainSteps runV

/-- The local check resets the accumulated flag and tests just this
opcode's operands, layout and bounds at its actual incoming state. -/
theorem KnownInputs.of_instructions {p : Plan} {cap : ByteArray} {I : Bytes}
    (each : ∀ before st rest, primitiveSteps (mainSteps p cap false) = before ++ st :: rest →
      (Step.val1 (envOf p cap false) I st
        { afterSteps (envOf p cap false) I (initV I) before with ok := True }).ok) :
    KnownInputs p cap I := by
  rintro _ rfl
  rw [primitive_run]
  exact primitive_ok (envOf p cap false) I (initV I) _ True.intro each

/-- Losing the source of a copy anywhere in the flattened code prevents
definedness of the entire run. -/
#tooth missing_copy_source : ∀ {p : Plan} {cap : ByteArray} {I : Bytes}
    {before rest : List Step} {d src : Nat},
    primitiveSteps (mainSteps p cap false) = before ++ .copy d src :: rest →
    ¬ (afterSteps (envOf p cap false) I (initV I) before).has src →
    ¬ KnownInputs p cap I := by
  intro p cap I before rest d src split missing known
  have all := known (runV (envOf p cap false) I (mainSteps p cap false) (initV I)) rfl
  rw [primitive_run, split, afterSteps, List.foldl_append, List.foldl_cons] at all
  have ok := foldl1_ok (envOf p cap false) I rest _ all
  exact missing ok.2.2.1

namespace KnownRead

/-- Losing the first 8 bytes of an element to a word write invalidates
its next read. The adjacent element remains readable. -/
#tooth partial_write : ∀ E : Env,
    let s := (({} : Marks).put origin 2).putWords origin 1
    check E s (.copy (origin + 48) origin) = false ∧
    check E s (.copy (origin + 48) (origin + 24)) = true := by
  intro E
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- The generator's operand swap keeps a possible aliased factor on the left. -/
private def times (d b : Nat) : Step :=
  .op .mul d (if d = b then b else d) (if d = b then d else b)

private inductive Slot where
  | fixed (st : Step)
  | factor (d zero one : Nat)

/-- Candidate positions come from comparing the two constant column patterns.
The equality with the emitted trace below checks this classification. -/
private def slot : Step → Step → Slot
  | st@(.op .mul d _ b), .op .mul _ _ c =>
    if b = c then .fixed st else .factor d b c
  | st, _ => .fixed st

private def select : List Slot → List Nat → List Step
  | [], _ => []
  | .fixed st :: xs, bits => st :: select xs bits
  | .factor d b c :: xs, bits =>
    times d (if bits.headD 0 = 1 then c else b) :: select xs bits.tail

private def scan (E : Env) : Marks → List Slot → Bool
  | _, [] => true
  | s, .fixed st :: xs => check E s st && scan E (write E.p s st) xs
  | s, .factor d b c :: xs =>
    check E s (times d b) && check E s (times d c) && scan E (s.put d 1) xs

private theorem select_ok {E : Env} {s : Marks} {xs : List Slot} (bits : List Nat)
    (h : scan E s xs = true) : audit E s (select xs bits) = true := by
  induction xs generalizing s bits with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | fixed st =>
      rw [scan, Bool.and_eq_true] at h
      rw [select, audit, Bool.and_eq_true]
      exact ⟨h.1, ih _ h.2⟩
    | factor d b c =>
      simp only [scan, Bool.and_eq_true] at h
      rw [select, audit, Bool.and_eq_true]
      refine ⟨?_, ih bits.tail h.2⟩
      split
      · exact h.1.2
      · exact h.1.1

private noncomputable def fast (p : Plan) (name : List UInt64) :=
  (CutTrace.Fast.mainG p name rootTable.size).run { marks := false, partsAt := fParts p }

private noncomputable def ops (p : Plan) (name : List UInt64) :=
  primitiveSteps (CutTrace.rev (fast p name).2).steps.toList

private noncomputable def env (p : Plan) (name : List UInt64) : Env := ⟨p, (fast p name).1.2⟩

private noncomputable def slots (p : Plan) (name : List UInt64) :=
  let high := 2 ^ p.k - 1
  List.zipWith slot (ops {p with cols := some (0,0)} name)
    (ops {p with cols := some (high,high)} name)

private def bits (p : Plan) (x y : Nat) : List Nat :=
  [x, y].flatMap fun first => (List.range' 6 (p.k - 6)).map fun j => (first >>> j) % 2

section
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- Each bit choice in the row-dependent part of `hashWeightsG` matches
the actual operand address, with exactly the same surrounding code. -/
private theorem emitted (q : Plan) (hq : q ∈ [plan9, plan10, plan17, plan18, plan19])
    (name : List UInt64) (x y : Nat) :
    ops {q with cols := some (x,y)} name = select (slots q name) (bits q x y) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> kernel_rfl

private theorem passes (q : Plan) (hq : q ∈ [plan9, plan10, plan17, plan18, plan19])
    (cols : Option (Nat × Nat)) (cap : ByteArray) :
    let p := {q with cols}
    let name := circuitName p cap
    audit (env p name) {} (ops p name) = true := by
  dsimp only
  rcases cols with _ | ⟨x, y⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> kernel_rfl
  · rw [emitted q hq _ x y]
    apply select_ok
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> kernel_rfl

end

attribute [local irreducible] audit

/-- Project both the step sequence and the end of the products table
through the generator equivalence before specializing either build. -/
private theorem transfer (p : Plan) (b t : (List Code × Nat) × Build)
    (same : t = (b.1, CutTrace.rev b.2))
    (h : audit ⟨p, t.1.2⟩ {} (primitiveSteps (CutTrace.rev t.2).steps.toList) = true) :
    audit ⟨p, b.1.2⟩ {} (primitiveSteps b.2.steps.toList) = true := by
  subst t
  simp only [CutTrace.rev_rev] at h
  exact h

/-- The byte cap may be arbitrary. Only the four-word length of the name
is used, so the check never needs to compute the circuit commitment. -/
theorem checked (p : Plan) (hp : MultiPlan p) (cap : ByteArray) :
    audit (envOf p cap false) {} (primitiveSteps (mainSteps p cap false)) = true := by
  have h := CutTrace.same_mainG p (circuitName p cap) rootTable.size
    { marks := false, partsAt := fParts p }
  rw [show CutTrace.rev { marks := false, partsAt := fParts p } =
    { marks := false, partsAt := fParts p } by rfl] at h
  have good : audit (env p (circuitName p cap)) {} (ops p (circuitName p cap)) = true := by
    obtain ⟨q, hq, eq⟩ := hp
    rw [eq]
    exact passes q hq p.cols cap
  unfold envOf mainSteps
  unfold env ops at good
  exact transfer p (built p cap false) (fast p (circuitName p cap)) h good

end KnownRead

variable {p : Plan} {cap : ByteArray} {I state : Bytes} {base : UInt64}

attribute [local irreducible] audit KnownInputs

/-- No proof acceptance or simulated run is required. -/
theorem KnownInputs.of_layout (hp : MultiPlan p) (roots : LoadedRoots I) :
    KnownInputs p cap I := by
  apply KnownInputs.of_instructions
  intro before op rest split
  have checked := KnownRead.checked p hp cap
  rw [split] at checked
  exact ReadAudit.sound roots checked

theorem KnownInputs.of_recorded {a : MachineCalls.Image p cap}
    {calls : List (MachineCalls.Call a.out)} (runs : MachineCalls.Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata) :
    KnownInputs p cap I :=
  KnownInputs.of_layout a.plan (runs.installed load).1.roots

open Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (cellAt bitE)
open PanZk.Zkvm.LastProofSteps (Circuit Hashing colsOf)

/-- Same size lookup and column substitution as `SolanaLiftLastProof.planOf`.
This also covers the custody rows, whose two column offsets come from
the circuit and whose cap is computed over its fixed cells. -/
theorem KnownInputs.of_selection {C : Circuit} {q : Plan} (H : Hashing)
    (chosen : plans.find? (fun r => decide (r.k = C.k)) = some q) (large : 9 ≤ C.k)
    (roots : LoadedRoots I) :
    let plan := {q with cols := colsOf C}
    KnownInputs plan (Cap.capBytes plan C H) I := by
  have found := List.find?_some chosen
  have size : q.k = C.k := of_decide_eq_true found
  have listed := List.mem_of_find?_eq_some chosen
  refine KnownInputs.of_layout ?_ roots
  refine ⟨q, ?_, rfl⟩
  rw [← size] at large
  simp only [plans, List.mem_cons, List.mem_nil_iff, or_false] at listed ⊢
  rcases listed with rfl | rfl | rfl | rest
  · exact absurd large (by decide)
  · exact absurd large (by decide)
  · exact absurd large (by decide)
  · exact rest

/-- Concrete non-vacuity check. Use the column offsets of the custody
rows emitted at b984dd4fd6 with the current schedule. The layout passes
the emitter's column checks and has defined reads with the root bytes
alone. Neither an old circuit name nor a successful receipt is assumed. -/
theorem KnownInputs.custody_layout (cap : ByteArray) :
    let x := 159424
    let y := 64
    let q := {plan18 with cols := some (x, y)}
    plans.find? (fun r => decide (r.k = 18)) = some plan18 ∧
    x % 64 = 0 ∧ y % 64 = 0 ∧ x + 64 ≤ 2 ^ q.k ∧ y + 64 ≤ 2 ^ q.k ∧
    1 < q.cuts.length + 1 ∧ KnownInputs q cap rootWordByte := by
  dsimp only
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, ?_⟩
  exact KnownInputs.of_layout ⟨plan18, by simp, rfl⟩ rootWordByte_loaded

#assert_std_axioms KnownRead.partial_write KnownRead.checked KnownInputs.of_layout KnownInputs.of_recorded
  KnownInputs.of_selection KnownInputs.custody_layout KnownInputs.of_instructions missing_copy_source

end SolanaLift.SolanaSquared.Whole
