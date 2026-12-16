import Lease

/-!
A participant sees a sequence of labelled Boolean replies and must know
what to do next. A local label may mean either "perform this operation" or
"receive this signal". A hidden step contributes neither a label nor a
reply. Termination is visible, but whether success and refusal are
distinguished is part of the observation policy.

The checker quantifies over all answer schedules, including schedules a
particular host may rule out. Thus a conflict refutes a uniform endpoint
at this interface. It need not refute one exploiting extra host invariants.
Payload availability, communication, timing and confidentiality of the
observations are separate obligations.
-/
namespace Activity.Projection

variable {Op A S : Type}

inductive Next (A : Type) where
  | stop (ok : Bool)
  | offer (op : A)
  deriving Repr, DecidableEq

abbrev Trace (A : Type) := List (A × Bool)
abbrev Point (A : Type) := Trace A × Next A

def answers (trace : Trace A) := trace.map Prod.snd

def prepend (a : A) (b : Bool) (rest : Point A) : Point A :=
  ((a,b) :: rest.1, rest.2)

/-- Drive the source with separate visible and hidden replies. Pause at
the next visible operation, or report the terminal. Missing private bits
default to true. This also gives a canonical schedule for the checker. -/
def observe (see : Op → Option A) (terminal : Bool → Bool) :
    Program Op → List Bool → List Bool → Point A
  | .done, _, _ => ([], .stop (terminal true))
  | .refuse, _, _ => ([], .stop (terminal false))
  | .step op y n, vs, hs =>
    match see op with
    | none => match hs with
      | [] => observe see terminal y vs []
      | true :: bs => observe see terminal y vs bs
      | false :: bs => observe see terminal n vs bs
    | some a => match vs with
      | [] => ([], .offer a)
      | true :: bs => prepend a true (observe see terminal y bs hs)
      | false :: bs => prepend a false (observe see terminal n bs hs)

def localAt : Program A → List Bool → Point A
  | .done, _ => ([], .stop true)
  | .refuse, _ => ([], .stop false)
  | .step a _ _, [] => ([], .offer a)
  | .step a y _, true :: bs => prepend a true (localAt y bs)
  | .step a _ n, false :: bs => prepend a false (localAt n bs)

/-- The all-true private schedule suggests the only possible deterministic
strategy. The validation pass checks every omitted alternative. -/
def candidate (see : Op → Option A) (terminal : Bool → Bool) : Program Op → Program A
  | .done => if terminal true then .done else .refuse
  | .refuse => if terminal false then .done else .refuse
  | .step op y n => match see op with
    | none => candidate see terminal y
    | some a => .step a (candidate see terminal y) (candidate see terminal n)

variable (see : Op → Option A) (terminal : Bool → Bool)

theorem canonical (p : Program Op) (vs : List Bool) :
    observe see terminal p vs [] = localAt (candidate see terminal p) vs := by
  induction p generalizing vs with
  | done => cases h : terminal true <;> simp [candidate, observe, h, localAt]
  | refuse => cases h : terminal false <;> simp [candidate, observe, h, localAt]
  | step op y n hy hn =>
    cases h : see op with
    | none => simp [candidate, observe, h, hy]
    | some a =>
      cases vs with
      | nil => simp [candidate, observe, h, localAt]
      | cons b bs => cases b <;> simp [candidate, observe, h, hy, hn, localAt]

structure Conflict (A : Type) where
  prior : Trace A
  privateBits : List Bool
  actual : Next A
  expected : Next A
  deriving Repr, DecidableEq

def Conflict.hide (b : Bool) (c : Conflict A) : Conflict A :=
  { c with privateBits := b :: c.privateBits }

def Conflict.showStep (a : A) (b : Bool) (c : Conflict A) : Conflict A :=
  { c with prior := (a,b) :: c.prior }

def front : Program A → Next A
  | .done => .stop true
  | .refuse => .stop false
  | .step a _ _ => .offer a

def mismatch (m n : Next A) : Option (Conflict A) := some ⟨[], [], m, n⟩

def first (left right : Option (Conflict A)) : Option (Conflict A) :=
  match left with
  | some c => some c
  | none => right

variable [DecidableEq A]

/-- A hidden test cannot pick different visible continuations in secret.
Both children must agree with the *same* proposed local program. -/
def check : Program Op → Program A → Option (Conflict A)
  | .done, q =>
    if .stop (terminal true) = front q then none else mismatch (.stop (terminal true)) (front q)
  | .refuse, q =>
    if .stop (terminal false) = front q then none else mismatch (.stop (terminal false)) (front q)
  | .step op y n, q =>
    match see op with
    | none => first ((check y q).map (Conflict.hide true)) ((check n q).map (Conflict.hide false))
    | some a => match q with
      | .step z l r =>
        if a = z then
          first ((check y l).map (Conflict.showStep a true))
            ((check n r).map (Conflict.showStep a false))
        else mismatch (.offer a) (.offer z)
      | .done => mismatch (.offer a) (.stop true)
      | .refuse => mismatch (.offer a) (.stop false)

def project (p : Program Op) : Except (Conflict A) (Program A) :=
  let q := candidate see terminal p
  match check see terminal p q with
  | some c => .error c
  | none => .ok q

def Valid (p : Program Op) (q : Program A) : Option (Conflict A) → Prop
  | none => ∀ vs hs, observe see terminal p vs hs = localAt q vs
  | some c =>
    c.actual ≠ c.expected ∧
    observe see terminal p (answers c.prior) c.privateBits = (c.prior, c.actual) ∧
    localAt q (answers c.prior) = (c.prior, c.expected)

theorem check_valid (p : Program Op) (q : Program A) :
    Valid see terminal p q (check see terminal p q) := by
  induction p generalizing q with
  | done =>
    cases q <;> cases h : terminal true <;>
      simp [check, Valid, front, h, mismatch, observe, localAt, answers]
  | refuse =>
    cases q <;> cases h : terminal false <;>
      simp [check, Valid, front, h, mismatch, observe, localAt, answers]
  | step op y n hy hn =>
    rw [check]
    cases h : see op with
    | none =>
      specialize hy q
      specialize hn q
      cases ey : check see terminal y q with
      | some c =>
        rw [ey] at hy
        obtain ⟨neq, lhs, rhs⟩ := hy
        simp [first, Valid, Conflict.hide, observe, h, neq, lhs, rhs]
      | none =>
        rw [ey] at hy
        cases en : check see terminal n q with
        | some c =>
          rw [en] at hn
          obtain ⟨neq, lhs, rhs⟩ := hn
          simp [first, Valid, Conflict.hide, observe, h, neq, lhs, rhs]
        | none =>
          rw [en] at hn
          simp only [Valid] at hy hn
          simp only [Option.map_none, first, Valid]
          intro vs hs
          cases hs with
          | nil => simp [observe, h, hy]
          | cons b bs => cases b <;> simp [observe, h, hy, hn]
    | some a =>
      cases q with
      | done => simp [mismatch, Valid, answers, observe, h, localAt]
      | refuse => simp [mismatch, Valid, answers, observe, h, localAt]
      | step z l r =>
        by_cases eq : a = z
        · subst z
          specialize hy l
          specialize hn r
          cases ey : check see terminal y l with
          | some c =>
            rw [ey] at hy
            obtain ⟨neq, lhs, rhs⟩ := hy
            simp [ey, first, Valid, Conflict.showStep, observe, h, neq, prepend, localAt,
              show answers ((a, true) :: c.prior) = true :: answers c.prior from rfl, lhs, rhs]
          | none =>
            rw [ey] at hy
            cases en : check see terminal n r with
            | some c =>
              rw [en] at hn
              obtain ⟨neq, lhs, rhs⟩ := hn
              simp [ey, en, first, Valid, Conflict.showStep, observe, h, neq, prepend, localAt,
                show answers ((a, false) :: c.prior) = false :: answers c.prior from rfl, lhs, rhs]
            | none =>
              rw [en] at hn
              simp only [Valid] at hy hn
              simp only [ey, en, Option.map_none, first, Valid, ↓reduceIte]
              intro vs hs
              cases vs with
              | nil => simp [observe, h, localAt]
              | cons b bs => cases b <;> simp [observe, h, hy, hn, localAt]
        · simp [eq, mismatch, Valid, answers, observe, h, localAt]

theorem project_sound {p : Program Op} {q : Program A}
    (ok : project see terminal p = .ok q) (vs hs : List Bool) :
    observe see terminal p vs hs = localAt q vs := by
  unfold project at ok
  dsimp only at ok
  split at ok
  · contradiction
  · injection ok with he
    subst q
    have result := check_valid see terminal p (candidate see terminal p)
    rename_i h
    rw [h] at result
    exact result vs hs

/-- The checker returns two reply schedules requiring incompatible next
moves after the very same visible operation-and-answer trace. -/
theorem project_conflict {p : Program Op} {c : Conflict A}
    (bad : project see terminal p = .error c) :
    c.actual ≠ c.expected ∧
    observe see terminal p (answers c.prior) c.privateBits = (c.prior, c.actual) ∧
    observe see terminal p (answers c.prior) [] = (c.prior, c.expected) := by
  unfold project at bad
  dsimp only at bad
  split at bad
  · injection bad with he
    subst c
    rw [canonical]
    have result := check_valid see terminal p (candidate see terminal p)
    rename_i h
    rw [h] at result
    exact result
  · contradiction

/-- A local strategy sees its transcript so far and nothing else. -/
def Uniform (p : Program Op) : Prop :=
  ∃ policy : Trace A → Next A, ∀ vs hs,
    let point := observe see terminal p vs hs
    policy point.1 = point.2

omit [DecidableEq A] in
private theorem replay_visible (q : Program A) (vs : List Bool) :
    localAt q (answers (localAt q vs).1) = localAt q vs := by
  induction q generalizing vs with
  | done | refuse => simp [localAt]
  | step a l r hl hr =>
    cases vs with
    | nil => rfl
    | cons b bs =>
      cases b <;> simp only [localAt, prepend, answers, List.map_cons] at *
      · rw [hr]
      · rw [hl]

theorem project_impossible {p : Program Op} {c : Conflict A}
    (bad : project see terminal p = .error c) : ¬ Uniform see terminal p := by
  obtain ⟨neq,left,right⟩ := project_conflict see terminal bad
  rintro ⟨policy,choose⟩
  have x := choose (answers c.prior) c.privateBits
  have y := choose (answers c.prior) []
  rw [left] at x
  rw [right] at y
  exact neq (Eq.trans x.symm y)

/-- Successful extraction is equivalent to the existence of *any*
deterministic strategy on the visible history, even a noncomputable one. -/
theorem project_iff (p : Program Op) :
    (∃ q, project see terminal p = .ok q) ↔ Uniform see terminal p := by
  constructor
  · rintro ⟨q,ok⟩
    refine ⟨fun t => (localAt q (answers t)).2, ?_⟩
    intro vs hs
    rw [project_sound see terminal ok]
    exact congrArg Prod.snd (replay_visible q vs)
  · intro uni
    cases h : project see terminal p with
    | error c => exact False.elim (project_impossible see terminal h uni)
    | ok q => exact ⟨q,rfl⟩

/-! ## From global events to a compiled observer -/

def visible (t : Trace Op) : Trace A :=
  t.filterMap fun (op,b) => (see op).map (fun a => (a,b))

def hidden (t : Trace Op) : List Bool :=
  t.filterMap fun (op,b) => if (see op).isSome then none else some b

omit [DecidableEq A] in
/-- Reconstruct the schedule from a concrete run. The responder may depend
on arbitrary data, previous answers and effects, including private ones. -/
theorem observe_run (f : S → Op → Bool × S) (p : Program Op) (s : S) :
    let out := run f p s
    observe see terminal p (answers (visible see out.1)) (hidden see out.1) =
      (visible see out.1, .stop (terminal out.2.1)) := by
  induction p generalizing s with
  | done | refuse => rfl
  | step op y n hy hn =>
    obtain ⟨b,s',r⟩ : ∃ b s', f s op = (b,s') := ⟨_,_,rfl⟩
    specialize hy s'
    specialize hn s'
    cases b <;> cases h : see op <;>
      simp [run, r, observe, visible, hidden, h, answers, prepend] at * <;>
      first | exact hn | exact hy | simp [hn] | simp [hy]

/-- Consume one reply per visible operation, without invoking the global
responder. `project_exec` below rules out exhausting this list early. -/
def feed (vs : List Bool) (_ : A) : Bool × List Bool := (vs.headD false,vs.tail)

omit [DecidableEq A] in
private theorem replay_end (q : Program A) (trace : Trace A) (ok : Bool)
    (h : localAt q (answers trace) = (trace,.stop ok)) :
    run feed q (answers trace) = (trace,ok,[]) := by
  induction q generalizing trace with
  | done | refuse => simp [localAt] at h; obtain ⟨rfl,rfl⟩ := h; rfl
  | step a y n hy hn =>
    cases trace with
    | nil => simp [localAt,answers] at h
    | cons x tail =>
      obtain ⟨z,b⟩ := x
      have step : answers ((z,b)::tail) = b::answers tail := rfl
      rw [step] at h ⊢
      cases b <;> simp only [localAt, prepend, Prod.mk.injEq, List.cons.injEq] at h
      · obtain ⟨⟨⟨rfl,_⟩,h₁⟩,h₂⟩ := h
        simp [run,feed,hn tail (Prod.ext h₁ h₂)]
      · obtain ⟨⟨⟨rfl,_⟩,h₁⟩,h₂⟩ := h
        simp [run,feed,hy tail (Prod.ext h₁ h₂)]

/-- A compiled local observer, given only visible replies, emits exactly
the visible operations with their replies, reaches the required terminal
and consumes the replies exactly. This is control correctness conditional
on being given those replies. It does not authenticate their payloads. -/
theorem project_exec [DecidableEq Op] {p : Program Op} {q : Program A}
    (ok : project see terminal p = .ok q)
    (f : S → Op → Bool × S) (s : S) {trace : Trace Op} {done : Bool} {final : S}
    (global : exec f (compile p) s = some (trace,done,final)) :
    let t := visible see trace
    exec feed (compile q) (answers t) = some (t,terminal done,[]) := by
  rw [compile_correct] at global
  have h := observe_run see terminal f p s
  rw [Option.some.inj global] at h
  dsimp only at h ⊢
  rw [project_sound see terminal ok] at h
  rw [compile_correct, replay_end _ _ _ h]

/-! ## Interrupted invocations -/

/-- A visible dispatch with no answer must occur at the projected PC.
A hidden dispatch with no answer imposes *no* observation of termination. -/
def Consistent (next : Next A) : Stop Op → Prop
  | .completed ok => next = .stop (terminal ok)
  | .interrupted op => ∀ a, see op = some a → next = .offer a

omit [DecidableEq A] in
private theorem quiet (p : Program Op) :
    (observe see terminal p [] []).1 = [] := by
  induction p with
  | done | refuse => rfl
  | step op y n hy hn => cases h : see op <;> simp [observe,h,hy]

omit [DecidableEq A] in
private theorem observe_attempt {f : S → Op → Option Bool → S → Prop}
    {p : Program Op} {t : Trace Op} {z : Stop Op} {s u : S}
    (h : Attempts f p s t z u) :
    let point := observe see terminal p (answers (visible see t)) (hidden see t)
    point.1 = visible see t ∧ Consistent see terminal point.2 z := by
  induction h with
  | done | refuse => exact ⟨rfl,rfl⟩
  | @interrupt s op u y n act =>
    cases h : see op <;> simp [visible, answers, hidden, observe, Consistent, h, quiet]
  | @answer s op b v y n tail z u act rest ih =>
    cases b <;> cases h : see op <;>
      simp [visible, answers, hidden, observe, h, prepend] at ih ⊢ <;> exact ih

private theorem replay_seek (q : Program A) (trace : Trace A)
    (h : (localAt q (answers trace)).1 = trace) :
    ∃ next, seek q trace = some next ∧ front next = (localAt q (answers trace)).2 := by
  induction q generalizing trace with
  | done | refuse => simp [localAt] at h; subst trace; exact ⟨_, rfl, rfl⟩
  | step a y n hy hn =>
    cases trace with
    | nil => exact ⟨_,rfl,rfl⟩
    | cons x tail =>
      obtain ⟨z,b⟩ := x
      have step : answers ((z,b)::tail) = b::answers tail := rfl
      rw [step] at h ⊢
      cases b <;> simp only [localAt, prepend, Prod.mk.injEq, List.cons.injEq] at h
      · obtain ⟨⟨rfl,_⟩,h₁⟩ := h
        simpa [seek, localAt, prepend] using hn tail h₁
      · obtain ⟨⟨rfl,_⟩,h₁⟩ := h
        simpa [seek, localAt, prepend] using hy tail h₁

def instrNext : Instr A → Next A
  | .done => .stop true
  | .refuse => .stop false
  | .step a _ _ => .offer a

/-- The projected *table* accepts every observed prefix, even in a run
that is interrupted mid-effect. Neither a successful jump nor a refusal
can be inferred from observing an unanswered operation. -/
theorem project_prefix [DecidableEq Op] {p : Program Op} {q : Program A}
    (ok : project see terminal p = .ok q)
    {f : S → Op → Option Bool → S → Prop} {s u : S} {trace : Trace Op} {z : Stop Op}
    (global : Executes f (compile p).rows (compile p).entry s trace z u) :
    ∃ pc instr, locate (compile q) (visible see trace) = some pc ∧
      (compile q).rows[pc]? = some instr ∧ Consistent see terminal (instrNext instr) z := by
  have obs := observe_attempt see terminal ((compile_attempts_iff f p s trace z u).mpr global)
  dsimp only at obs
  rw [project_sound see terminal ok] at obs
  obtain ⟨next,found,frontier⟩ := replay_seek q _ obs.1
  have ready : Consistent see terminal (front next) z := frontier.symm ▸ obs.2
  rcases compile_prefix q (visible see trace) with ⟨bad,_⟩ | ⟨r,pc,src,dst,sim⟩
  · rw [found] at bad; contradiction
  · cases Option.some.inj (src.symm.trans found)
    cases sim with
    | done hit | refuse hit | step hit _ _ _ _ => exact ⟨pc,_,dst,hit,ready⟩

/-! ## ETH inference: a cut between retaining the signed wire and relaying it -/

/-- An audit endpoint can ignore the worker's storage format. Its
`exactWire` event observes whether the selected wire was obtained,
independent of whether this required restoring it from an old journal.
It cannot turn a hash-only journal into a relay credential. -/
def wireBoundary : Lease.Op → Option Lease.Op
  | .hasWire => none
  | .restoreWire => some .exactWire
  | op => some op

def observer : Lease.Process := candidate wireBoundary id Lease.worker

theorem worker_projection : project wireBoundary id Lease.worker = .ok observer := by
  rfl

theorem reconcile_projection :
    project wireBoundary id (Lease.reconcile .worker) = .ok (Lease.reconcile .relay) := by
  rfl

def withoutKnown : Lease.Op → Option Lease.Op
  | .known => none
  | op => wireBoundary op

def knownConflict : Conflict Lease.Op :=
  ⟨[(.receipt,false), (.openForRetry,true)], [false], .offer .nonceMatches, .offer .receipt⟩

theorem known_obstruction :
    project withoutKnown id (Lease.reconcile .worker) = .error knownConflict := by
  rfl

theorem known_needed : ¬Uniform withoutKnown id (Lease.reconcile .worker) :=
  project_impossible _ _ known_obstruction

private def name : Next Lease.Op → String
  | .stop true => "done"
  | .stop false => "refuse"
  | .offer op => op.name

def report : String :=
  match project wireBoundary id Lease.worker, project withoutKnown id (Lease.reconcile .worker) with
  | .ok reader, .error c =>
    let steps := c.prior.map fun (op,b) => op.name ++ "=" ++ toString b
    s!"Worker observer: {(compile reader).rows.length} rows, hasWire hidden, restoreWire seen as exactWire.\n" ++
    s!"Without known after [{String.intercalate ", " steps}]: " ++
    s!"hidden replies {c.privateBits} require {name c.actual}; " ++
    s!"all true require {name c.expected}."
  | _, _ => "Unexpected lease projection"

end Activity.Projection
