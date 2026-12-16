import Std

/-!
Finite activities and a compiler to shared-tail control tables.

A step first offers one operation to the host and then branches on its
answer. Even a negative answer can change host state. Terminal refusal
neither erases that history nor asks the host for another action.

The host may keep all prior questions, answers and private data in `S`.
The simulation below also works independently of any host: it relates
every prefix, including prefixes whose answers no given host produces.
A PC belongs to its particular immutable code table. It is not a durable
business identity, an authorization, or evidence for any recorded answer.
-/

namespace Activity

inductive Program (Op : Type) where
  | done
  | refuse
  | step (op : Op) (yes no : Program Op)
  deriving Repr, DecidableEq

inductive Instr (Op : Type) where
  | done
  | refuse
  | step (op : Op) (yes no : Nat)
  deriving Repr, DecidableEq

structure Code (Op : Type) where
  entry : Nat
  rows : List (Instr Op)
  deriving Repr, DecidableEq

variable {Op S : Type}

/-- A host call records both its tag and observed branch. The terminal
bit is true for `done`, false for `refuse`. -/
def run (f : S → Op → Bool × S) : Program Op → S → List (Op × Bool) × Bool × S
  | .done, s => ([], true, s)
  | .refuse, s => ([], false, s)
  | .step op y n, s =>
    let (b, s') := f s op
    let (t, ok, final) := if b then run f y s' else run f n s'
    ((op, b) :: t, ok, final)

/-- Replay a transcript of answered steps, rejecting a changed operation
or an attempt to answer after either terminal. -/
def seek [DecidableEq Op] : Program Op → List (Op × Bool) → Option (Program Op)
  | p, [] => some p
  | .step op y n, (a,b) :: t =>
    if op = a then seek (if b then y else n) t else none
  | _, _ :: _ => none

def locateFrom [DecidableEq Op] (rows : List (Instr Op)) : Nat → List (Op × Bool) → Option Nat
  | pc, [] => some pc
  | pc, (a,b) :: t =>
    match rows[pc]? with
    | some (.step op y n) => if op = a then locateFrom rows (if b then y else n) t else none
    | _ => none

def locate [DecidableEq Op] (c : Code Op) (t : List (Op × Bool)) : Option Nat :=
  locateFrom c.rows c.entry t

/-- Target execution has no access to the source program. Bad jump or
exhausted fuel is `none`, distinct from an actual `refuse` result. -/
def execFrom (f : S → Op → Bool × S) (rows : List (Instr Op)) :
    Nat → Nat → S → Option (List (Op × Bool) × Bool × S)
  | 0, _, _ => none
  | fuel+1, pc, s =>
    match rows[pc]? with
    | none => none
    | some .done => some ([], true, s)
    | some .refuse => some ([], false, s)
    | some (.step op y n) =>
      let (b, s') := f s op
      (execFrom f rows fuel (if b then y else n) s').map fun (t, ok, final) =>
        ((op, b) :: t, ok, final)

def exec (f : S → Op → Bool × S) (c : Code Op) (s : S) :=
  execFrom f c.rows c.rows.length c.entry s

/-- A source continuation and a target PC agree on their observable
instruction and on both successors, with strictly decreasing addresses. -/
inductive Realizes (rows : List (Instr Op)) : Nat → Program Op → Prop where
  | done {pc} (atPC : rows[pc]? = some .done) : Realizes rows pc .done
  | refuse {pc} (atPC : rows[pc]? = some .refuse) : Realizes rows pc .refuse
  | step {pc op a b y n} (atPC : rows[pc]? = some (.step op a b))
      (ltY : a < pc) (ltN : b < pc)
      (yes : Realizes rows a y) (no : Realizes rows b n) :
      Realizes rows pc (.step op y n)

def Descends (rows : List (Instr Op)) : Prop :=
  ∀ (pc : Nat) (op : Op) (a b : Nat), rows[pc]? = some (.step op a b) → a < pc ∧ b < pc

-- Compile each subtree into the extension of the prior table. Reuse an
-- existing instruction only when both successor PCs and its tag coincide.
private def intern [DecidableEq Op] (rows : List (Instr Op)) (i : Instr Op) : Code Op :=
  if i ∈ rows then ⟨rows.idxOf i, rows⟩ else ⟨rows.length, rows ++ [i]⟩

private def emit [DecidableEq Op] : Program Op → List (Instr Op) → Code Op
  | .done, rows => ⟨0, rows⟩
  | .refuse, rows => ⟨1, rows⟩
  | .step op y n, rows =>
    let a := emit y rows
    let b := emit n a.rows
    intern b.rows (.step op a.entry b.entry)

def compile [DecidableEq Op] (p : Program Op) : Code Op := emit p [.done, .refuse]

private def Ext (r t : List (Instr Op)) : Prop :=
  ∀ {pc : Nat} {i : Instr Op}, r[pc]? = some i → t[pc]? = some i

private theorem Ext.trans {r s t : List (Instr Op)} (h : Ext r s) (k : Ext s t) :
    Ext r t := fun e => k (h e)

private theorem Realizes.weaken {r t : List (Instr Op)} {pc : Nat} {p : Program Op}
    (h : Realizes r pc p) (e : Ext r t) : Realizes t pc p := by
  induction h with
  | done hit => exact .done (e hit)
  | refuse hit => exact .refuse (e hit)
  | step hit a b _ _ lhs rhs => exact .step (e hit) a b lhs rhs

theorem Realizes.bound {r : List (Instr Op)} {pc : Nat} {p : Program Op}
    (h : Realizes r pc p) : pc < r.length := by
  cases h with
  | done hit | refuse hit | step hit _ _ _ _ => exact (List.getElem?_eq_some_iff.mp hit).choose

private structure Table (r : List (Instr Op)) : Prop where
  done : r[0]? = some .done
  refuse : r[1]? = some .refuse
  desc : Descends r

private theorem initial : Table ([.done, .refuse] : List (Instr Op)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro pc op a b hit
  cases pc with
  | zero => simp at hit
  | succ pc => cases pc <;> simp at hit

private theorem intern_ok [DecidableEq Op] {r : List (Instr Op)} (t : Table r)
    (op : Op) {a b : Nat} (x : a < r.length) (y : b < r.length) :
    let c := intern r (.step op a b)
    Ext r c.rows ∧ Table c.rows ∧ c.rows[c.entry]? = some (.step op a b) := by
  simp only [intern]
  split
  · rename_i mem
    have lt := List.idxOf_lt_length_iff.mpr mem
    exact ⟨fun h => h, t, List.getElem?_eq_some_iff.mpr ⟨lt, List.getElem_idxOf lt⟩⟩
  · let i := Instr.step op a b
    have ext : Ext r (r ++ [i]) := by
      intro pc row h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
      exact h
    refine ⟨ext, ⟨ext t.done, ext t.refuse, ?_⟩, List.getElem?_concat_length⟩
    intro pc tag u v h
    by_cases lt : pc < r.length
    · rw [List.getElem?_append_left lt] at h
      exact t.desc pc tag u v h
    · have bound := (List.getElem?_eq_some_iff.mp h).choose
      simp only [List.length_append, List.length_cons, List.length_nil] at bound
      have : pc = r.length := by omega
      subst pc
      rw [List.getElem?_concat_length] at h
      cases h
      exact ⟨x,y⟩

private theorem emit_ok [DecidableEq Op] (p : Program Op) {r : List (Instr Op)} (t : Table r) :
    let c := emit p r
    Ext r c.rows ∧ Table c.rows ∧ Realizes c.rows c.entry p := by
  induction p generalizing r with
  | done => exact ⟨fun h => h, t, .done t.done⟩
  | refuse => exact ⟨fun h => h, t, .refuse t.refuse⟩
  | step op y n ihy ihn =>
    obtain ⟨extY,ty,simY⟩ := ihy t
    obtain ⟨extN,tn,simN⟩ := ihn ty
    have sim := simY.weaken extN
    obtain ⟨ext,last,hit⟩ := intern_ok tn op sim.bound simN.bound
    obtain ⟨a,b⟩ := last.desc _ _ _ _ hit
    exact ⟨Ext.trans extY (Ext.trans extN ext), last,
      .step hit a b (sim.weaken ext) (simN.weaken ext)⟩

variable [DecidableEq Op]

theorem compile_realizes (p : Program Op) :
    Realizes (compile p).rows (compile p).entry p :=
  (emit_ok p initial).2.2

theorem compile_wellFormed (p : Program Op) :
    let c := compile p
    c.entry < c.rows.length ∧ c.rows[0]? = some .done ∧ c.rows[1]? = some .refuse ∧
      Descends c.rows :=
  let ok := (emit_ok p initial).2.1
  ⟨(compile_realizes p).bound, ok.done, ok.refuse, ok.desc⟩

theorem Realizes.replay {r : List (Instr Op)} {pc : Nat} {p : Program Op}
    (sim : Realizes r pc p) (t : List (Op × Bool)) :
    (seek p t = none ∧ locateFrom r pc t = none) ∨
    ∃ q k, seek p t = some q ∧ locateFrom r pc t = some k ∧ Realizes r k q := by
  induction sim generalizing t with
  | done hit =>
    cases t with
    | nil => exact .inr ⟨_, _, rfl, rfl, .done hit⟩
    | cons e es => cases e; exact .inl (by simp [seek, locateFrom, hit])
  | refuse hit =>
    cases t with
    | nil => exact .inr ⟨_, _, rfl, rfl, .refuse hit⟩
    | cons e es => cases e; exact .inl (by simp [seek, locateFrom, hit])
  | @step pc op a b y n hit ltY ltN yes no iy ino =>
    cases t with
    | nil => exact .inr ⟨_, _, rfl, rfl, .step hit ltY ltN yes no⟩
    | cons e es =>
      obtain ⟨name,bit⟩ := e
      by_cases same : op = name
      · cases bit
        · simpa only [seek, locateFrom, hit, ite_eq_left same, Bool.false_eq_true, ite_false] using ino es
        · simpa only [seek, locateFrom, hit, ite_eq_left same, ite_true] using iy es
      · exact .inl (by simp [seek, locateFrom, hit, same])

/-- Exact prefix correspondence without assuming replies were honest,
timely or even realizable by a single deterministic host. -/
theorem compile_prefix (p : Program Op) (t : List (Op × Bool)) :
    (seek p t = none ∧ locate (compile p) t = none) ∨
    ∃ q pc, seek p t = some q ∧ locate (compile p) t = some pc ∧
      Realizes (compile p).rows pc q :=
  (compile_realizes p).replay t

section
omit [DecidableEq Op]

theorem Realizes.correct {r : List (Instr Op)} {pc : Nat} {p : Program Op}
    (sim : Realizes r pc p) (f : S → Op → Bool × S) (s : S) {fuel : Nat} (enough : pc < fuel) :
    execFrom f r fuel pc s = some (run f p s) := by
  induction sim generalizing s fuel with
  | done hit | refuse hit =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [execFrom, hit, run]
  | @step pc op a b y n hit ltY ltN _ _ iy ino =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨bit, next, reply⟩ : ∃ bit next, f s op = (bit, next) := ⟨_, _, rfl⟩
      cases bit
      · simp [execFrom, hit, run, reply, ino next (show b < fuel by omega)]
      · simp [execFrom, hit, run, reply, iy next (show a < fuel by omega)]
end

/-- The emitted table produces exactly the source trace, terminal
status and host state. Fuel exhaustion and bad PCs are impossible. -/
theorem compile_correct (f : S → Op → Bool × S) (p : Program Op) (s : S) :
    exec f (compile p) s = some (run f p s) :=
  (compile_realizes p).correct f s (compile_realizes p).bound

/-! ## A dispatch with no observed reply

The host is now an arbitrary relation. `f s op none s'` includes crashes
both before and after any external effect. The unanswered operation is
visible separately from the list of answered operations. In particular
the host may lose the reply to an accepted transfer. These are finite
behaviours, without an assumption that the host will ever respond.
-/

inductive Stop (Op : Type) where
  | completed (accepted : Bool)
  | interrupted (op : Op)
  deriving Repr, DecidableEq

/-- Big-step semantics of a source invocation. -/
inductive Attempts (f : S → Op → Option Bool → S → Prop) :
    Program Op → S → List (Op × Bool) → Stop Op → S → Prop where
  | done {s} : Attempts f .done s [] (.completed true) s
  | refuse {s} : Attempts f .refuse s [] (.completed false) s
  | interrupt {s op u y n} (act : f s op none u) :
      Attempts f (.step op y n) s [] (.interrupted op) u
  | answer {s op b v y n t z u} (act : f s op (some b) v)
      (rest : Attempts f (if b then y else n) v t z u) :
      Attempts f (.step op y n) s ((op,b) :: t) z u

/-- The table machine fetches the requested operation and jumps only on
an observed answer. State may have changed even when there is no jump. -/
inductive Executes (f : S → Op → Option Bool → S → Prop) (r : List (Instr Op)) :
    Nat → S → List (Op × Bool) → Stop Op → S → Prop where
  | done {pc s} (hit : r[pc]? = some .done) :
      Executes f r pc s [] (.completed true) s
  | refuse {pc s} (hit : r[pc]? = some .refuse) :
      Executes f r pc s [] (.completed false) s
  | interrupt {pc s op u a b} (hit : r[pc]? = some (.step op a b)) (act : f s op none u) :
      Executes f r pc s [] (.interrupted op) u
  | answer {pc s op bit v a b t z u} (hit : r[pc]? = some (.step op a b))
      (act : f s op (some bit) v)
      (rest : Executes f r (if bit then a else b) v t z u) :
      Executes f r pc s ((op,bit) :: t) z u

section
omit [DecidableEq Op]

theorem Realizes.attempts_iff {r : List (Instr Op)} {pc : Nat} {p : Program Op}
    (sim : Realizes r pc p) (f : S → Op → Option Bool → S → Prop)
    (s : S) (t : List (Op × Bool)) (z : Stop Op) (u : S) :
    Attempts f p s t z u ↔ Executes f r pc s t z u := by
  induction sim generalizing s t z u with
  | done hit =>
    constructor
    · intro h; cases h; exact .done hit
    · intro h
      cases h with
      | done => exact .done
      | refuse e | interrupt e _ | answer e _ _ => simp [hit] at e
  | refuse hit =>
    constructor
    · intro h; cases h; exact .refuse hit
    · intro h
      cases h with
      | refuse => exact .refuse
      | done e | interrupt e _ | answer e _ _ => simp [hit] at e
  | @step pc op a b y n hit _ _ _ _ iy ino =>
    have branch (bit : Bool) (v : S) (tr : List (Op × Bool)) :
        Attempts f (if bit then y else n) v tr z u ↔
        Executes f r (if bit then a else b) v tr z u := by
      cases bit
      · exact ino _ _ _ _
      · exact iy _ _ _ _
    constructor
    · intro h
      cases h with
      | interrupt act => exact .interrupt hit act
      | answer act rest => exact .answer hit act ((branch _ _ _).mp rest)
    · intro h
      cases h with
      | done e | refuse e => simp [hit] at e
      | interrupt e act =>
        rw [hit] at e
        cases e
        exact .interrupt act
      | answer e act rest =>
        rw [hit] at e
        cases e
        exact .answer act ((branch _ _ _).mpr rest)

end

/-- The two machines have exactly the same finite behaviours, including
the state after a dispatch with uncertain outcome. Each retry starts a
new invocation; reuse of a persisted PC is not implicit here. -/
theorem compile_attempts_iff (f : S → Op → Option Bool → S → Prop) (p : Program Op)
    (s : S) (trace : List (Op × Bool)) (stop : Stop Op) (s' : S) :
    Attempts f p s trace stop s' ↔
    Executes f (compile p).rows (compile p).entry s trace stop s' :=
  (compile_realizes p).attempts_iff f s trace stop s'

end Activity
