import Hfhss.ProbeLifetime

/-!
# One live packed verifier per projection

The indexed client retains the registration context and digest. The reference
client additionally holds the registered bytes. A call supplies the current
view of the indexed file, which may differ on every visit to the same name.
Successful loads authenticate the bytes *before* the common projection starts.

The comparison fixes the registered groups, input order and all other tapes.
Session state includes the active and staged limb sessions, consumed row slots,
receipt sequence, clocks, payer state and any randomness used by the common
runner. Restoring that state after a successful call is part of the conclusion.
Restarting from a different session is covered by the admission and retirement
rules, without assuming that the two sessions would emit identical receipts.

Scope: ordinary indexed DRGSKT04 groups in dpw_packed_gpu.rs. The independent
rotating-bank path and rebuilding a fresh verifier after a failure lie outside
the lifetime of a fixed registration. An observation is a completed projection
and its immediately taken external evidence. It does not describe payments
already due for earlier barriers or imply settlement.
-/

namespace Hfhss.PackedWindow

abbrev Bytes := ByteArray

/-- The authenticated scale bytes and connection-local handle travel with
the fixed registration. The manifest index is a different identifier. -/
structure Group where
  pin : Bytes
  gid : Nat
  manifestIndex : Nat
  manifestRoot : Bytes
  scales : Bytes
  profile : Bytes
  packedRows : Nat

/-- Ghost copy for comparison. The indexed path never projects with this field. -/
structure Registration where
  group : Group
  resident : Bytes

/-- Domain restricted to names already registered. Registration validity
(quantization or its authenticated memo, model and profile) is a premise.
The hash is that of a packed body, under the fixed entry domain. -/
structure Table where
  lookup : String → Registration
  hash : Bytes → Bytes
  pinned : ∀ n, hash (lookup n).resident = (lookup n).group.pin
  nonzero : ∀ n, (lookup n).resident ≠ ByteArray.mk (Array.replicate (lookup n).resident.size 0)

/-- A fresh read from the authenticated index. A missing, zeroed or unreadable
entry yields none. The local checks include packed kind, live sketch, CRS,
weight digest and dimensions. They do not consult a projection response. -/
structure Entry where
  name : String
  digest : Bytes
  body : Bytes
  packed : Bool
  live : Bool
  bound : Bool

abbrev View := String → Option Entry

structure Request where
  name : String
  rows : Nat
  input : Bytes

structure Call where
  request : Request
  disk : View

/-- The name, pin, digest of the bytes just read and record checks all
gate the same returned buffer. No second read after checking it. -/
def load (T : Table) (c : Call) : Option Bytes :=
  let n := c.request.name
  match c.disk n with
  | none => none
  | some e =>
    if e.name = n ∧ e.digest = (T.lookup n).group.pin ∧ T.hash e.body = e.digest ∧
       e.packed = true ∧ e.live = true ∧ e.bound = true then some e.body else none

def Available (T : Table) (c : Call) : Prop := (load T c).isSome = true

/-- Exclude a second preimage only among actual reads in this execution.
No global injectivity assumption on a finite digest. -/
def Collision (T : Table) (c : Call) : Prop :=
  ∃ e, c.disk c.request.name = some e ∧
    e.body ≠ (T.lookup c.request.name).resident ∧
    T.hash e.body = T.hash (T.lookup c.request.name).resident

theorem load_spec {T : Table} {c : Call} {b : Bytes} (h : load T c = some b) :
    ∃ e, c.disk c.request.name = some e ∧ e.name = c.request.name ∧
      e.digest = (T.lookup c.request.name).group.pin ∧ T.hash b = e.digest ∧
      e.packed = true ∧ e.live = true ∧ e.bound = true ∧ b = e.body := by
  unfold load at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i e he
    split at h
    · rename_i checks
      obtain ⟨hn, hd, hh, hp, hl, hb⟩ := checks
      cases h
      exact ⟨e, he, hn, hd, hh, hp, hl, hb, rfl⟩
    · contradiction

theorem same_body {T : Table} {c : Call} {b : Bytes} (safe : ¬Collision T c)
    (h : load T c = some b) : b = (T.lookup c.request.name).resident := by
  obtain ⟨e, he, _, hd, hh, _, _, _, rfl⟩ := load_spec h
  exact Classical.byContradiction (fun ne =>
    safe ⟨e, he, ne, hh.trans (hd.trans (T.pinned _).symm)⟩)

/-! ## Evidence exported by one completed projection -/

/-- Contents of an already verified stream receipt. Its authenticity, slot
and worker checks are obligations of the common receipt verifier. -/
structure Receipt where
  wire : Bytes
  digest : Bytes
  response : Bytes
  fee : Nat
  observedSlot : Nat

/-- One accepted query. The response fingerprint and integer output digest
come from its successful local sketch check and decryption. -/
structure Leg where
  receipt : Option Receipt
  response : Bytes
  outputDigest : Bytes

structure Payment where
  receiptDigest : Bytes
  outputDigest : Bytes
  observedSlot : Nat

abbrev Evidence := Receipt × Payment

/-- Model the response binding of VerifiedPayment, the zero-fee filter
and the one-query projection rule. A split projection cannot export its
last limb as evidence for the whole projection. -/
def external (q : Request) (g : Group) (payer : Bool) (legs : List Leg) : Option Evidence :=
  if q.rows = 1 ∧ g.packedRows = 1 ∧ payer = false then
    match legs with
    | [⟨some r, fp, out⟩] =>
      if r.fee = 0 ∧ r.response = fp then some (r, ⟨r.digest, out, r.observedSlot⟩) else none
    | _ => none
  else none

theorem external_iff {q : Request} {g : Group} {payer : Bool} {legs : List Leg}
    {r : Receipt} {p : Payment} :
    external q g payer legs = some (r, p) ↔
      q.rows = 1 ∧ g.packedRows = 1 ∧ payer = false ∧ r.fee = 0 ∧
      legs = [⟨some r, r.response, p.outputDigest⟩] ∧
      p.receiptDigest = r.digest ∧ p.observedSlot = r.observedSlot := by
  constructor
  · unfold external
    split
    · rename_i h
      split
      · split
        · rename_i h'
          intro he
          cases he
          simp [h.1, h.2.1, h.2.2, h'.1, h'.2]
        · simp
      · simp
    · simp
  · rintro ⟨hq, hg, hp, hf, rfl, hd, hs⟩
    cases p
    simp_all [external]

/-! ## Ordered executions -/

inductive Halt where
  | reload
  | other
  | burned (name : String)

structure Observation where
  name : String
  value : Bytes
  evidence : Option Evidence

inductive Reply (S : Type) where
  | accepted (updated : S) (value : Bytes) (legs : List Leg)
  | algebraicMismatch
  | otherFailure

/-- After fixing all tapes the common runner is a function. Its accepted
value includes recombination, scaling and padding removal. The callback has
no disk argument and receives only the authorized body. -/
structure Engine (S : Type) where
  tabPayer : S → Bool
  project : S → Request → Group → Bytes → Reply S

variable {S : Type}

/-- No live session is returned on an error in this ordered execution.
An ordinary failure ends the attempted projection sequence but need not burn
a sketch. A different attempt may start with a new session. -/
structure Trace (S : Type) where
  accepted : List Observation
  finish : Except Halt S

abbrev Source := Call → Option Bytes

def resident (T : Table) : Source := fun c => some (T.lookup c.request.name).resident

def run (T : Table) (E : Engine S) (read : Source) : S → List Call → Trace S
  | s, [] => ⟨[], .ok s⟩
  | s, c :: cs =>
    match read c with
    | none => ⟨[], .error .reload⟩
    | some b =>
      let g := (T.lookup c.request.name).group
      match E.project s c.request g b with
      | .otherFailure => ⟨[], .error .other⟩
      | .algebraicMismatch => ⟨[], .error (.burned c.request.name)⟩
      | .accepted s' value legs =>
        let obs := ⟨c.request.name, value, external c.request g (E.tabPayer s) legs⟩
        let tail := run T E read s' cs
        ⟨obs :: tail.accepted, tail.finish⟩

theorem reject_before_projection (T : Table) (E : Engine S) (s : S) (c : Call) (cs : List Call)
    (h : load T c = none) :
    run T E (load T) s (c :: cs) = ⟨[], .error .reload⟩ := by
  rw [run, h]

/-- Successful prefixes return their *updated* sessions to the following
calls. Failed prefixes are absorbing, including on an attempted resume. -/
def Trace.resume (t : Trace S) (more : S → Trace S) : Trace S :=
  match t.finish with
  | .error _ => t
  | .ok s =>
    let u := more s
    ⟨t.accepted ++ u.accepted, u.finish⟩

theorem run_append (T : Table) (E : Engine S) (read : Source) (s : S) (xs ys : List Call) :
    run T E read s (xs ++ ys) =
      (run T E read s xs).resume (fun s' => run T E read s' ys) := by
  induction xs generalizing s with
  | nil => simp [run, Trace.resume]
  | cons c cs ih =>
    rw [List.cons_append, run, run]
    cases read c with
    | none => rfl
    | some b =>
      dsimp only
      cases E.project s c.request (T.lookup c.request.name).group b with
      | otherFailure | algebraicMismatch => rfl
      | accepted next value legs =>
        simp only [ih, Trace.resume]
        cases ht : (run T E read next cs).finish <;> simp [ht]

theorem ordered_equivalence (T : Table) (E : Engine S) (s : S) (cs : List Call)
    (safe : ∀ c ∈ cs, ¬Collision T c) (openable : ∀ c ∈ cs, Available T c) :
    run T E (load T) s cs = run T E (resident T) s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc, ht⟩ := List.forall_mem_cons.mp safe
    obtain ⟨ha, hs⟩ := List.forall_mem_cons.mp openable
    have h : load T c = resident T c := by
      cases he : load T c with
      | none => simp [Available, he] at ha
      | some b => exact congrArg some (same_body hc he)
    rw [run, run, h]
    simp only [ih _ ht hs]

private theorem available_of_success (T : Table) (E : Engine S) (s s' : S) (cs : List Call)
    (done : (run T E (load T) s cs).finish = .ok s') : ∀ c ∈ cs, Available T c := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    rw [run] at done
    cases he : load T c with
    | none => simp [he] at done
    | some b =>
      rw [List.forall_mem_cons]
      refine ⟨by simp [Available, he], ?_⟩
      cases hp : E.project s c.request (T.lookup c.request.name).group b with
      | otherFailure | algebraicMismatch => simp [he, hp] at done
      | accepted next value legs => exact ih next (by simpa only [he, hp] using done)

/-- Exact success characterization, with no assumption that every frame
remains readable. The same ordered observations and restored session occur
on the resident execution. Conversely, success needs a fresh valid read on
*every* call, even repeated names within one sequence. -/
theorem completed_iff (T : Table) (E : Engine S) (s s' : S) (cs : List Call)
    (out : List Observation) (safe : ∀ c ∈ cs, ¬Collision T c) :
    run T E (load T) s cs = ⟨out, .ok s'⟩ ↔
      (∀ c ∈ cs, Available T c) ∧ run T E (resident T) s cs = ⟨out, .ok s'⟩ := by
  constructor
  · intro h
    have ha := available_of_success T E s s' cs (by rw [h])
    exact ⟨ha, (ordered_equivalence T E s cs safe ha).symm.trans h⟩
  · rintro ⟨ha, h⟩
    exact (ordered_equivalence T E s cs safe ha).trans h

/-- Isolate the ordered accepted prefix even when the next step failed.
In particular the successful part of a failed batch cannot skip ahead,
permute matrix names, or suppress an earlier occurrence of a repeated name. -/
theorem accepted_prefix (T : Table) (E : Engine S) (s : S) (cs : List Call) :
    let out := (run T E (load T) s cs).accepted
    ∃ xs ys s', cs = xs ++ ys ∧ out.map Observation.name = xs.map (fun c => c.request.name) ∧
      run T E (load T) s xs = ⟨out, .ok s'⟩ := by
  induction cs generalizing s with
  | nil => exact ⟨[], [], s, rfl, rfl, rfl⟩
  | cons c cs ih =>
    cases he : load T c with
    | none => exact ⟨[], c :: cs, s, rfl, by simp [run, he], by simp [run, he]⟩
    | some b =>
      cases hp : E.project s c.request (T.lookup c.request.name).group b with
      | otherFailure | algebraicMismatch =>
        exact ⟨[], c :: cs, s, rfl, by simp [run, he, hp], by simp [run, he, hp]⟩
      | accepted next value legs =>
        obtain ⟨xs, ys, s', hcs, hn, hout⟩ := ih next
        exact ⟨c :: xs, ys, s', by rw [hcs]; rfl, by simp [run, he, hp, hn],
          by simp [run, he, hp, hout]⟩

/-- A consumer of the ordered output/evidence pairs gets the identical
resident prefix even if the remainder of a window failed. No assumption
on the contents of an unread suffix is needed: a collision witness, if any,
is localized to an accepted read. -/
theorem resident_or_collision (T : Table) (E : Engine S) (s : S) (cs : List Call) :
    let out := (run T E (load T) s cs).accepted
    ∃ xs ys, cs = xs ++ ys ∧ out.map Observation.name = xs.map (fun c => c.request.name) ∧
      ((∃ s', run T E (resident T) s xs = ⟨out, .ok s'⟩) ∨ ∃ c ∈ xs, Collision T c) := by
  obtain ⟨xs, ys, s', hcs, hn, hout⟩ := accepted_prefix T E s cs
  refine ⟨xs, ys, hcs, hn, ?_⟩
  by_cases h : ∃ c ∈ xs, Collision T c
  · exact Or.inr h
  · have safe : ∀ c ∈ xs, ¬Collision T c := fun c hc bad => h ⟨c, hc, bad⟩
    exact Or.inl ⟨s', ((completed_iff T E s s' xs _ safe).mp hout).2⟩

/-- A missing or corrupted body after a successful prefix stops the trace
at that exact boundary. The prefix is retained, including the evidence
already consumed. No observation of the failed call or its suffix appears. -/
theorem reload_after_prefix (T : Table) (E : Engine S) (s s' : S)
    (xs ys : List Call) (bad : Call) (out : List Observation)
    (prefixOK : run T E (load T) s xs = ⟨out, .ok s'⟩)
    (invalid : load T bad = none) :
    run T E (load T) s (xs ++ bad :: ys) = ⟨out, .error .reload⟩ := by
  rw [run_append, prefixOK]
  simp [Trace.resume, reject_before_projection T E s' bad ys invalid]

/-- The pending R1 slot is cleared on projection entry. A failed projection
cannot expose a receipt left over from an earlier successful projection. -/
def Trace.pending (t : Trace S) (old : Option Evidence) : Option Evidence :=
  match t.finish with
  | .error _ => none
  | .ok _ =>
    match t.accepted.getLast? with
    | none => old
    | some a => a.evidence

def take (pending : Option Evidence) : Option Evidence × Option Evidence := (pending, none)

theorem failure_clears (t : Trace S) (old : Option Evidence) (h : Halt)
    (failed : t.finish = .error h) : (take (t.pending old)).1 = none := by
  simp [take, Trace.pending, failed]

/-- Exact, single-use evidence of this invocation. In particular a
multi-query result or a tab payment cannot fall back to the previous pair. -/
theorem accepted_evidence (T : Table) (E : Engine S) (s s' : S) (c : Call)
    (b value : Bytes) (legs : List Leg) (old : Option Evidence)
    (ready : load T c = some b)
    (ok : E.project s c.request (T.lookup c.request.name).group b = .accepted s' value legs) :
    let first := take ((run T E (load T) s [c]).pending old)
    first.1 = external c.request (T.lookup c.request.name).group (E.tabPayer s) legs ∧
      (take first.2).1 = none := by
  simp [run, ready, ok, take, Trace.pending]

/-! ## Burn, persistence and restart -/

/-- In-memory termination is independent of whether the file write succeeds.
A shape, transport or receipt error is not necessarily an algebraic mismatch. -/
theorem burn_stops (T : Table) (E : Engine S) (s s' : S)
    (xs ys : List Call) (c : Call) (out : List Observation) (b : Bytes)
    (before : run T E (load T) s xs = ⟨out, .ok s'⟩)
    (ready : load T c = some b)
    (bad : E.project s' c.request (T.lookup c.request.name).group b = .algebraicMismatch) :
    run T E (load T) s (xs ++ c :: ys) = ⟨out, .error (.burned c.request.name)⟩ := by
  rw [run_append, before]
  simp [Trace.resume, run, ready, bad]

/-- Effect of a *successful, synced* zero_range against the same captured file
and index. Leave every other name alone. The old digest stays in the index.
Even an erroneously retained live flag cannot authenticate the erased bytes. -/
def erase (v : View) (n : String) : View :=
  fun k => if k = n then
    (v k).map (fun e => { e with body := ByteArray.mk (Array.replicate e.body.size 0) })
  else v k

theorem erase_other (v : View) {n k : String} (h : k ≠ n) : erase v n k = v k := by
  simp [erase, h]

def Erased (v : View) (n : String) : Prop :=
  ∀ e, v n = some e → e.body = ByteArray.mk (Array.replicate e.body.size 0)

theorem erase_effect (v : View) (n : String) : Erased (erase v n) n := by
  intro e h
  simp only [erase, ite_true] at h
  cases hr : v n with
  | none => simp [hr] at h
  | some old =>
    rw [hr] at h
    cases h
    simp only [ByteArray.size, Array.size_replicate]

/-- Persistence condition for the affected identity. Unrelated names can
change, including further burns. Keeping a valid old MAC is insufficient. -/
def Extends (past future : View) : Prop :=
  ∀ n, Erased past n → Erased future n

theorem erase_extends (v : View) (n : String) : Extends v (erase v n) := by
  intro k hk
  by_cases h : k = n
  · subst k
    exact erase_effect v n
  · intro e he
    rw [erase_other v h] at he
    exact hk e he

theorem Extends.trans {v w z : View} (a : Extends v w) (b : Extends w z) :
    Extends v z := fun n h => b n (a n h)

/-- The exact preimage assumption used here concerns only the bytes at this
read. In particular, an arbitrary second-preimage-free corrupted body fails. -/
theorem erased_refused {T : Table} {c : Call} (safe : ¬Collision T c)
    (dead : Erased c.disk c.request.name) : load T c = none := by
  cases h : load T c with
  | none => rfl
  | some b =>
    have id := same_body safe h
    obtain ⟨e, he, _, _, _, _, _, _, hb⟩ := load_spec h
    have zero := dead e he
    rw [← hb, id] at zero
    exact False.elim (T.nonzero _ zero)

/-- After persistence, no sequence on a restored session can include an
accepted use of the retired name, even if other names project successfully
first. The caller may replace all in-memory state and tapes at restart. -/
theorem restored_excludes (T : Table) (E : Engine S) (s s' : S)
    (v : View) (n : String) (cs : List Call)
    (safe : ∀ c ∈ cs, ¬Collision T c)
    (durable : ∀ c ∈ cs, Extends (erase v n) c.disk)
    (done : (run T E (load T) s cs).finish = .ok s') :
    ∀ c ∈ cs, c.request.name ≠ n := by
  intro c hc h
  have erased := durable c hc n (erase_effect v n)
  rw [← h] at erased
  have ready := available_of_success T E s s' cs done c hc
  simp [Available, erased_refused (safe c hc) erased] at ready

/-- The exclusion applies to every accepted observation, even on a new
connection whose final projection aborts. -/
theorem restored_no_observation (T : Table) (E : Engine S) (s : S)
    (v : View) (n : String) (cs : List Call)
    (safe : ∀ c ∈ cs, ¬Collision T c)
    (durable : ∀ c ∈ cs, Extends (erase v n) c.disk) :
    n ∉ (run T E (load T) s cs).accepted.map Observation.name := by
  obtain ⟨xs, ys, s', hcs, hn, hout⟩ := accepted_prefix T E s cs
  rw [hn]
  intro occurs
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp occurs
  have mem (a : Call) (ha : a ∈ xs) : a ∈ cs := hcs ▸ List.mem_append_left ys ha
  exact restored_excludes T E s s' v n xs
    (fun a ha => safe a (mem a ha)) (fun a ha => durable a (mem a ha))
    (by rw [hout]) c hc eq

/-- If the sync fails or an older valid snapshot can be restored, the same
admission can recur without breaking a hash. A fresh session alone cannot
enforce the retirement policy. -/
theorem rollback_reopens {T : Table} {c : Call} {b : Bytes}
    (safe : ¬Collision T c) (admitted : load T c = some b) :
    ¬Extends (erase c.disk c.request.name) c.disk ∧ b = (T.lookup c.request.name).resident := by
  refine ⟨fun rollback => ?_, same_body safe admitted⟩
  have he := erased_refused safe (rollback _ (erase_effect _ _))
  rw [he] at admitted
  contradiction

/-! ## One ideal probe tuple across successful projections

This section fixes a *single* tuple lifetime. The table and file contents
may depend on the hidden tuple. The next public request/continuation cannot
depend on it except through the verdict. Bind all aliases of this tuple to
the same retirement policy. An algebraic failure terminates this lifetime,
including across restarts. Other failures terminate this modeled sequence.
Independent lifetimes require separate accounting.

This is an ideal-field soundness transfer. The packed resident per-request
bound must be supplied. Neither the digest assumption nor confidentiality of
the underlying query tapes follows from it. In particular, the reused-query
counterexample in StreamReinsPireGame still applies to replayed encryption
coins even when every file admission is correct.
-/

open ProbeLifetime DarkPouw

variable {p v t : Nat}

/-- All client-side tapes outside the tuple are fixed. A state can include
the entire ordered history, the current request and the committed reply. -/
structure Schedule (S : Type) (p v t : Nat) where
  table : Coins p v t → Table
  engine : Engine S
  request : S → Request
  disk : S → Coins p v t → View
  valid : S → Prop
  next : S → S

namespace Schedule

variable (A : Schedule S p v t)

def call (s : S) (r : Coins p v t) : Call := ⟨A.request s, A.disk s r⟩

def attempt (read : Table → Source) (s : S) (r : Coins p v t) : Trace S :=
  run (A.table r) A.engine (read (A.table r)) s [A.call s r]

def passed (read : Table → Source) (s : S) (r : Coins p v t) : Bool :=
  match (A.attempt read s r).finish with
  | .ok _ => true
  | .error _ => false

def Bound : Prop :=
  ∀ s, ¬A.valid s → tupleCount p v t (A.passed resident s) * p^t ≤ p^(v*t)

def NoCollision : Prop := ∀ s r, ¬Collision (A.table r) (A.call s r)

/-- The reference session update on an accepted true response cannot reveal
the tuple through an extra channel (including timing or selective restore).
The history state is chosen so that the next request is a function of it. -/
def StableUpdate : Prop :=
  ∀ s r next, A.valid s → (A.attempt resident s r).finish = .ok next → next = A.next s

theorem accepted_same (safe : A.NoCollision) (s : S) (r : Coins p v t) (next : S)
    (ok : (A.attempt load s r).finish = .ok next) :
    A.attempt load s r = A.attempt resident s r := by
  apply ordered_equivalence
  · simpa using safe s r
  · exact available_of_success _ _ _ next _ ok

theorem transfer (safe : A.NoCollision) (bound : A.Bound) (s : S) (wrong : ¬A.valid s) :
    tupleCount p v t (A.passed load s) * p^t ≤ p^(v*t) := by
  have h := count_union (A.passed load s) (A.passed resident s) (fun _ => false) (by
    intro r hr
    left
    unfold passed at hr ⊢
    split at hr
    · rename_i next ok
      rw [← A.accepted_same safe s r next ok, ok]
    · contradiction)
  rw [count_empty, Nat.add_zero] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (bound s wrong)

def game (safe : A.NoCollision) (bound : A.Bound) : Session S p v t where
  valid := A.valid
  verify := A.passed load
  next s pass := if pass then some (A.next s) else none
  sound := A.transfer safe bound

open scoped Classical in
/-- Follow the actual session returned by each successful indexed call.
Stop on the first error or false acceptance, whichever comes first. -/
noncomputable def falseAcceptance : Nat → S → Coins p v t → Bool
  | 0, _, _ => false
  | k+1, s, r =>
    match (A.attempt load s r).finish with
    | .error _ => false
    | .ok next => if A.valid s then falseAcceptance k next r else true

private theorem coupled (safe : A.NoCollision) (bound : A.Bound) (stable : A.StableUpdate)
    (k : Nat) (s : S) (r : Coins p v t) :
    A.falseAcceptance k s r = (A.game safe bound).win k (some s) r := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [falseAcceptance, Session.win]
    cases h : (A.attempt load s r).finish with
    | error e =>
      have hp : A.passed load s r = false := by simp [passed, h]
      cases k <;> simp [game, hp, Session.win]
    | ok next =>
      have hp : A.passed load s r = true := by simp [passed, h]
      by_cases hv : A.valid s
      · have update := stable s r next hv (by rw [← A.accepted_same safe s r next h, h])
        subst next
        simpa [game, hp, hv] using ih (A.next s)
      · simp [game, hp, hv]

/-- Every finite horizon carries the resident single-attempt bound when a
rejected tuple is never retried. The probability denominator is p^(v*t). -/
theorem lifetime (safe : A.NoCollision) (bound : A.Bound) (stable : A.StableUpdate)
    (k : Nat) (s : S) :
    tupleCount p v t (A.falseAcceptance k s) * p^t ≤ p^(v*t) := by
  rw [funext (A.coupled safe bound stable k s)]
  exact (A.game safe bound).retire (fun _ => rfl) k (some s)

end Schedule

/-! ## Kernel controls with a one-byte body and an identity digest -/

namespace Controls
private def byte (n : UInt8) : Bytes := ByteArray.mk #[n]
private def g : Group := ⟨byte 7, 1, 24, byte 8, byte 9, byte 10, 1⟩
private def tab : Table :=
  ⟨fun _ => ⟨g, byte 7⟩, id, fun _ => rfl, fun _ => by decide +kernel⟩
private def req : Request := ⟨"block", 1, byte 1⟩
private def entry : Entry := ⟨"block", byte 7, byte 7, true, true, true⟩
private def visit (e : Entry) : Call := ⟨req, fun _ => some e⟩
private def sr : Receipt := ⟨byte 2, byte 3, byte 4, 0, 100⟩
private def leg : Leg := ⟨some sr, byte 4, byte 5⟩
private def engine : Engine UInt8 :=
  ⟨fun _ => false, fun s _ _ _ => .accepted (s + 1) (byte s) [leg]⟩

/-- The second occurrence must load again. A swapped body, a swapped
pin or a cleared live bit stops the sequence. The old pair is inaccessible. -/
theorem repeat_then_corrupt :
    let c := visit entry
    let bad := visit { entry with body := byte 6 }
    let result := run tab engine (load tab) 1 [c,c,bad,c]
    result.accepted.map Observation.value = [byte 1, byte 2] ∧
    result.accepted.map (fun x => x.evidence.isSome) = [true, true] ∧
    (match result.finish with | .error .reload => true | _ => false) = true ∧
    (result.pending (external req g false [leg])).isNone = true ∧
    (load tab (visit { entry with digest := byte 6, body := byte 6 })).isNone = true ∧
    (load tab (visit { entry with live := false })).isNone = true ∧
    (load tab (visit { entry with name := "other" })).isNone = true := by
  decide +kernel

theorem payment_controls :
    (external req g false [leg]).isSome = true ∧
    (external req g false [leg,leg]).isNone = true ∧
    (external req g true [leg]).isNone = true ∧
    (external req g false [{leg with response := byte 3}]).isNone = true ∧
    (external req g false [{leg with receipt := some {sr with fee := 1}}]).isNone = true := by
  decide +kernel
/-- Erasing one name preserves a neighbour. Restoring only the updated
session cannot bypass the erase. Restoring the old file can. -/
theorem restore_controls :
    let c := visit entry
    let dead := erase c.disk "block"
    let cold : Call := ⟨req, dead⟩
    (run tab engine (load tab) 42 [cold]).accepted.length = 0 ∧
    (run tab engine (load tab) 42 [c]).accepted.map Observation.value = [byte 42] ∧
    (load tab ⟨req, erase c.disk "other"⟩).isSome = true := by
  decide +kernel

end Controls

#assert_std_axioms load_spec same_body external_iff reject_before_projection
  run_append ordered_equivalence completed_iff accepted_prefix resident_or_collision
  reload_after_prefix failure_clears
  accepted_evidence burn_stops erase_other erase_effect erase_extends erased_refused
  restored_excludes restored_no_observation rollback_reopens
  Schedule.accepted_same Schedule.transfer Schedule.lifetime
  Controls.repeat_then_corrupt Controls.payment_controls Controls.restore_controls

end Hfhss.PackedWindow
