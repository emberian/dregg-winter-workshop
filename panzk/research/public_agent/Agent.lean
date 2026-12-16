import Std

/-! Public agent semantics for one fixed scope.

Indices count requests. Two indices may ask about the very same payment.
The history is a mathematical witness for a checkpoint. The operator need
not retain this list. The extraction of authenticated requests, answers,
and history openings from bytes remains outside this model.

Only the resulting answer has to agree across verification plans.
No stability or availability of executors or proof bytes is assumed. -/
namespace PublicAgent

abbrev Bytes := List UInt8

inductive Kind where
  | fill
  | expiry
  deriving DecidableEq, Repr

structure Answer where
  kind : Kind
  projection : Bytes
  deriving DecidableEq, Repr

structure Record where
  id : Nat
  answer : Answer
  deriving DecidableEq, Repr

/-- One pinned demand tree and one fixed policy for authoritative observations.
Evidence can be a fresh proof or an admissible locally checked result. -/
structure Policy where
  demand : Nat → Option Bytes
  accepts : Nat → Bytes → Bytes → Answer → Prop
  stable : ∀ {i q x y u v}, accepts i q x u → accepts i q y v → u = v

def Answers (p : Policy) (r : Record) : Prop :=
  ∃ q witness, p.demand r.id = some q ∧ p.accepts r.id q witness r.answer

theorem answer_unique {p : Policy} {r s : Record}
    (a : Answers p r) (b : Answers p s) (same : r.id = s.id) : r = s := by
  rcases r with ⟨i, u⟩
  rcases s with ⟨j, v⟩
  change i = j at same
  subst j
  obtain ⟨q, x, hq, hu⟩ := a
  obtain ⟨q', y, hq', hv⟩ := b
  have e : q = q' := Option.some.inj (hq.symm.trans hq')
  subst q'
  exact congrArg (Record.mk i) (p.stable hu hv)

structure State where
  revision : Nat
  fills : Nat
  expiries : Nat
  history : List Record
  deriving DecidableEq, Repr

def initial : State := ⟨0, 0, 0, []⟩

def inc (k : Kind) (r : Record) : Nat := if r.answer.kind = k then 1 else 0

def count (k : Kind) (rs : List Record) : Nat := (rs.map (inc k)).sum

def advance (s : State) (r : Record) : State :=
  ⟨s.revision + 1, s.fills + inc .fill r, s.expiries + inc .expiry r, s.history ++ [r]⟩

def Valid (p : Policy) (s : State) (r : Record) : Prop :=
  r.id = s.revision ∧ Answers p r

/-- Successive steps use arbitrary witnesses. A stopped run is a valid prefix. -/
inductive Extends (p : Policy) : State → State → Prop
  | stop (s) : Extends p s s
  | step {s t r} (ok : Valid p s r) (later : Extends p (advance s r) t) : Extends p s t

abbrev Live (p : Policy) (s : State) := Extends p initial s

variable {p : Policy} {s t u : State} {r q : Record}

theorem count_append (k : Kind) (a b : List Record) :
    count k (a ++ b) = count k a + count k b := by
  simp [count]

theorem partition (a : List Record) : count .fill a + count .expiry a = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.answer.kind <;> simp [count, inc, h] at * <;> omega

/-- Exact effects on both counters and the ordered log for any starting point. -/
theorem suffix (run : Extends p s t) :
    ∃ rs, t.history = s.history ++ rs ∧ t.revision = s.revision + rs.length ∧
      t.fills = s.fills + count .fill rs ∧ t.expiries = s.expiries + count .expiry rs ∧
      rs.map Record.id = List.range' s.revision rs.length ∧ ∀ x ∈ rs, Answers p x := by
  induction run with
  | stop s => exact ⟨[], by simp [count]⟩
  | @step s t r ok _ ih =>
    obtain ⟨rs, log, rev, fills, exps, ids, auth⟩ := ih
    refine ⟨r :: rs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [advance] using log
    · simp [advance] at rev
      simp only [List.length_cons]
      omega
    · simpa [advance, count, Nat.add_assoc] using fills
    · simpa [advance, count, Nat.add_assoc] using exps
    · simp [List.range', ids, ok.1, advance] at *
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ok.2
      · exact auth x hx

/-- The revision alone excludes reusing a request index. -/
theorem live_facts (live : Live p s) :
    s.history.map Record.id = List.range s.revision ∧
    (s.history.map Record.id).Nodup ∧ s.history.length = s.revision ∧
    s.fills = count .fill s.history ∧ s.expiries = count .expiry s.history ∧
    s.fills + s.expiries = s.revision ∧ ∀ x ∈ s.history, Answers p x := by
  obtain ⟨rs, log, rev, fills, exps, ids, auth⟩ := suffix live
  simp [initial] at log rev fills exps ids
  have ordered : s.history.map Record.id = List.range s.revision := by
    rw [log, rev]
    simpa [List.range_eq_range'] using ids
  refine ⟨ordered, ordered ▸ List.nodup_range, ?_, ?_, ?_, ?_, log.symm ▸ auth⟩ <;>
    simp [log, rev, fills, exps, partition]

theorem no_replay (live : Live p s) (seen : r ∈ s.history) (same : q.id = r.id) :
    ¬ Valid p s q := by
  intro ok
  have h : r.id ∈ s.history.map Record.id := List.mem_map.mpr ⟨r,seen,rfl⟩
  rw [(live_facts live).1, ← same, ok.1] at h
  exact Nat.lt_irrefl _ (List.mem_range.mp h)

/-- Deterministic answer and sequence imply logical comparability even if
two competing operators have no way to decide who published first. -/
theorem comparable (a : Extends p s t) (b : Extends p s u) :
    Extends p t u ∨ Extends p u t := by
  induction a generalizing u with
  | stop s => exact Or.inl b
  | @step s t r h tail ih =>
    cases b with
    | stop => exact Or.inr (.step h tail)
    | @step _ u q g rest =>
      have eq := answer_unique h.2 g.2 (h.1.trans g.1.symm)
      subst q
      exact ih rest

theorem monotone (run : Extends p s t) : s.revision ≤ t.revision := by
  obtain ⟨rs, _, h, _⟩ := suffix run
  omega

theorem equal_revision (a : Live p s) (b : Live p t) (eq : s.revision = t.revision) :
    s = t := by
  have same {x y : State} (run : Extends p x y) (e : x.revision = y.revision) : x = y := by
    cases run with
    | stop => rfl
    | step _ rest =>
      have m := monotone rest
      simp [advance] at m
      omega
  exact (comparable a b).elim (fun h => same h eq) (fun h => (same h eq.symm).symm)

/-- A reader at a later checkpoint may use a new opening. This proves the
answer remains unchanged, not that an archive will retain the bytes. -/
theorem historical (run : Extends p s t) {i : Nat}
    (read : s.history[i]? = some r) : t.history[i]? = some r := by
  obtain ⟨rs, log, _⟩ := suffix run
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  rw [log, List.getElem?_append_left lt, read]

theorem different_answer_refused (run : Extends p s t) {i : Nat}
    (read : s.history[i]? = some r) (wrong : q ≠ r) : t.history[i]? ≠ some q := by
  rw [historical run read]
  exact fun h => wrong (Option.some.inj h.symm)

theorem trans (a : Extends p s t) (b : Extends p t u) : Extends p s u := by
  induction a with
  | stop => exact b
  | step ok _ ih => exact .step ok (ih b)

/-- F is the appendable frontier, including its length. The witness can
come from an untrusted archive. Only soundness of a successful opening
against an authentic checkpoint is required. -/
structure Archive (F : Type) where
  empty : F
  push : F → Record → F
  verifies : F → Nat → Nat → Record → Bytes → Prop
  sound : ∀ rs : List Record, ∀ i x w,
    verifies (rs.foldl push empty) rs.length i x w → rs[i]? = some x

structure Checkpoint (F : Type) where
  revision : Nat
  fills : Nat
  expiries : Nat
  frontier : F

variable {F : Type}

def checkpoint (a : Archive F) (s : State) : Checkpoint F :=
  ⟨s.revision, s.fills, s.expiries, s.history.foldl a.push a.empty⟩

/-- The request transition needs no archive or list of spent indices. -/
def resume (a : Archive F) (c : Checkpoint F) (r : Record) : Checkpoint F :=
  ⟨c.revision + 1, c.fills + inc .fill r, c.expiries + inc .expiry r, a.push c.frontier r⟩

theorem resume_correct (a : Archive F) (live : Live p s)
    (next : r.id = (checkpoint a s).revision) (auth : Answers p r) :
    Live p (advance s r) ∧ resume a (checkpoint a s) r = checkpoint a (advance s r) := by
  refine ⟨trans live (.step ⟨next, auth⟩ (.stop _)), ?_⟩
  simp [advance, checkpoint, resume, List.foldl_append]

def Opened (a : Archive F) (c : Checkpoint F) (i : Nat) (r : Record) : Prop :=
  ∃ w, a.verifies c.frontier c.revision i r w

theorem read_sound (a : Archive F) (live : Live p s) {i : Nat}
    (read : Opened a (checkpoint a s) i r) :
    s.history[i]? = some r ∧ r.id = i ∧ Answers p r := by
  obtain ⟨ids, _, len, _, _, _, auth⟩ := live_facts live
  obtain ⟨w, hw⟩ := read
  change a.verifies (s.history.foldl a.push a.empty) s.revision i r w at hw
  rw [← len] at hw
  have got := a.sound s.history i r w hw
  have valid : i < s.revision := len ▸ (List.getElem?_eq_some_iff.mp got).choose
  have eq := congrArg (fun xs : List Nat => xs[i]?) ids
  simp only [List.getElem?_map, got, Option.map_some, List.getElem?_range valid,
    Option.some.injEq] at eq
  exact ⟨got, eq, auth r (List.mem_of_getElem? got)⟩

/-- A newer witness may use new siblings and a new count. Its answer is
the same even if the two operators never exchange their archives. -/
theorem recovered_answer (a : Archive F) (live : Live p s) (run : Extends p s t) {i : Nat}
    (old : Opened a (checkpoint a s) i r) (new : Opened a (checkpoint a t) i q) :
    r = q ∧ r.id = i ∧ Answers p r := by
  have first := read_sound a live old
  have later := read_sound a (trans live run) new
  exact ⟨Option.some.inj ((historical run first.1).symm.trans later.1), first.2⟩

/-- The token distinguishes publication attempts, even for equal logical data. -/
structure Attempt where
  before : State
  record : Record
  token : Nat

def Eligible (p : Policy) (a : Attempt) : Prop := Live p a.before ∧ Valid p a.before a.record

/-- On one ordered ledger the publication primitive selects at most one
winning token per actual predecessor. This does not assert liveness. -/
def OneWinner (won : Attempt → Prop) : Prop :=
  ∀ a b, won a → won b → a.before = b.before → a.token = b.token

theorem one_live_publication {won : Attempt → Prop} (single : OneWinner won)
    {a b : Attempt} (ha : Eligible p a) (hb : Eligible p b)
    (pa : won a) (pb : won b) (eq : a.record.id = b.record.id) : a = b := by
  have prior := equal_revision ha.1 hb.1 (ha.2.1.symm.trans (eq.trans hb.2.1))
  have record := answer_unique ha.2.2 hb.2.2 eq
  have token := single a b pa pb prior
  cases a
  cases b
  simp_all

theorem eligible_race (s0 : Live p s) (ok : Valid p s r) :
    ∃ a b, Eligible p a ∧ Eligible p b ∧ a ≠ b ∧
      advance a.before a.record = advance b.before b.record := by
  exact ⟨⟨s,r,0⟩, ⟨s,r,1⟩, ⟨s0,ok⟩, ⟨s0,ok⟩, by simp, rfl⟩

#print axioms one_live_publication
#print axioms different_answer_refused
#print axioms no_replay
#print axioms resume_correct
#print axioms recovered_answer
end PublicAgent

/-! A ready reply may be read before an earlier request commits.
Fix the unique observation history for the chosen program and signed inputs.
A release needs both an eligible slot and the relevant authenticated bank.
This model concerns logical availability, not exactly-once network delivery. -/
namespace PublicAgent.Delayed

structure Knowledge where
  slot : Nat
  admitted : Nat → Prop

structure Schedule where
  atSlot : Nat → Nat
  bank : Nat → Nat

def Ready (q : Schedule) (k : Knowledge) (i : Nat) : Prop :=
  q.atSlot i ≤ k.slot ∧ k.admitted (q.bank i)

def Grows (k l : Knowledge) : Prop :=
  k.slot ≤ l.slot ∧ ∀ b, k.admitted b → l.admitted b

def Emitted (q : Schedule) (k l : Knowledge) (i : Nat) : Prop :=
  ¬ Ready q k i ∧ Ready q l i

def Prefix (q : Schedule) (k : Knowledge) (n : Nat) : Prop :=
  ∀ i, i < n → Ready q k i

theorem ready_grows {q : Schedule} {k l : Knowledge} {i : Nat}
    (g : Grows k l) (a : Ready q k i) : Ready q l i :=
  ⟨Nat.le_trans a.1 g.1, g.2 _ a.2⟩

theorem prefix_grows {q : Schedule} {k l : Knowledge} {n : Nat}
    (g : Grows k l) (a : Prefix q k n) : Prefix q l n :=
  fun i hi => ready_grows g (a i hi)

theorem no_second_emit {q : Schedule} {a b c d : Knowledge} {i : Nat}
    (first : Emitted q a b i) (g : Grows b c) : ¬ Emitted q c d i :=
  fun later => later.1 (ready_grows g first.2)

theorem partition_delivery {q : Schedule} {a b c : Knowledge} {i : Nat}
    (ab : Grows a b) (bc : Grows b c) :
    Emitted q a c i ↔ Emitted q a b i ∨ Emitted q b c i := by
  constructor
  · intro h
    by_cases hb : Ready q b i
    · exact Or.inl ⟨h.1,hb⟩
    · exact Or.inr ⟨hb,h.2⟩
  · rintro (h|h)
    · exact ⟨h.1,ready_grows bc h.2⟩
    · exact ⟨fun ha => h.1 (ready_grows ab ha),h.2⟩

def tick (k : Knowledge) : Knowledge := { k with slot := k.slot + 1 }
def resolve (k : Knowledge) (b : Nat) : Knowledge :=
  { k with admitted := fun j => j = b ∨ k.admitted j }

theorem tick_monotone (k : Knowledge) : Grows k (tick k) :=
  ⟨Nat.le_succ _, fun _ h => h⟩
theorem resolve_monotone (k : Knowledge) (b : Nat) : Grows k (resolve k b) :=
  ⟨Nat.le_refl _, fun _ h => Or.inr h⟩

theorem tick_resolve (k : Knowledge) (b : Nat) :
    tick (resolve k b) = resolve (tick k) b := rfl

theorem resolve_commute (k : Knowledge) (a b : Nat) :
    resolve (resolve k a) b = resolve (resolve k b) a := by
  unfold resolve
  congr 1
  funext j
  exact propext (or_left_comm)

theorem early_answer_preserved {p : Policy} {s : State} {r : Record}
    (live : Live p s) (available : Answers p r) (included : r.id < s.revision) :
    s.history[r.id]? = some r := by
  obtain ⟨ids,_,len,_,_,_,auth⟩ := live_facts live
  have valid : r.id < s.history.length := len ▸ included
  let z := s.history[r.id]
  have mem : z ∈ s.history := List.getElem_mem valid
  have same : z.id = r.id := by
    have h := congrArg (fun l : List Nat => l[r.id]?) ids
    rw [List.getElem?_map, List.getElem?_eq_getElem valid, List.getElem?_eq_getElem
      (by simpa using included : r.id < (List.range s.revision).length)] at h
    simpa [z] using h
  rw [List.getElem?_eq_getElem valid]
  exact congrArg some (answer_unique (auth z mem) available same)

#print axioms partition_delivery
#print axioms no_second_emit
#print axioms resolve_commute
#print axioms early_answer_preserved
end PublicAgent.Delayed
