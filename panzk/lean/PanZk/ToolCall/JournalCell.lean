import PanZk.Bushel.ClassCell
import PanZk.ToolCall.Journal

/-! # `PanZk.ToolCall.JournalCell` — an agent's journal of tool calls as a cell

The journal of an agent's tool calls (`PanZk.ToolCall.Journal`, one `CallRecord` per call,
refused calls included) is the history of one cell of a class of the kit (`PanZk.Bushel.Kit`,
the shape of `PanZk.Bushel.Voice`). The state is two words: the next sequence number (`0` for a
vacant cell) and the agent the cell journals for. A turn publishes the twelve words of its call:
the operation, the sequence number, the four words of a record's digest (`CallRecord.words`),
the clause word (`0` for a witnessed call, else the code of the refusal's clause), and the five
words of the verified context (caller first).

* `open` on a vacant cell names the caller as the cell's agent and moves the number to `1`.
* `record` journals one record at the cell's number, for a call whose caller is the cell's
  agent, and moves the number on. Any other call is refused and changes nothing.

What a history says:

* `run_kept`: along a history without Joins from the vacant start, the entries the accepted
  `record` turns published are at the sequence numbers `1, 2, …, seq - 1` in order, and every one
  was made under a context whose caller is the cell's agent: **a history that reaches number
  `n + 1` published exactly `n` records, one at each number, all for one agent**.
* `entry_at`, `entry_once`: two entries of one history at one number are one entry.
* `journaled_once`: for a journal the receiver holds whose witnessed records open their contexts
  at their places of a run (`Opened`): two entries of the history whose records (`Journals`: the
  record at place `seq - 1`) carry one witnessed statement are one entry, or the run's chain
  hashes two different byte strings to one Keccak-256 (`sealed_once`). A witnessed call is in
  the cell's history once.
* `receipt_journal`: what a receipt of the cell says, through `Kit.Class.history`.

What a turn does not establish: that the agent's host made it. The context words are published;
a receiver compares them with the context it verified. That a published digest is the digest of
a record the receiver holds is the receiver's comparison (`Journals`); two different records
with one digest are a Keccak-256 collision of `CallRecord.digest`. -/

namespace PanZk.ToolCall.JournalCell

open PanZk.Bushel
open PanZk.Bushel.Kit
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound
open PanZk.Zkvm.CycleLanes (Hashed)

set_option autoImplicit false

/-! ## The step -/

/-- The state: the next sequence number (`0`: vacant) and the agent journaled for. -/
structure St where
  seq : W
  agent : W

def St.cells (s : St) : List W := [s.seq, s.agent]

def St.ofFn (g : Nat → W) : St := ⟨g 0, g 1⟩

theorem St.cells_ofFn (g : Nat → W) : (St.ofFn g).cells = (List.range 2).map g := rfl

theorem St.cells_inj {s t : St} (h : s.cells = t.cells) : s = t := by
  obtain ⟨_, _⟩ := s
  obtain ⟨_, _⟩ := t
  simp only [St.cells, List.cons.injEq, and_true] at h
  simp [h]

/-- The twelve words of a call: the operation, the sequence number, the record's digest, the
clause word, and the five words of its verified context (caller, the principal it acts for, the
first unit and the end of the grant's slice, the era), in the order `panzk_zkvm::cell::Cell::call`
lays them. -/
structure Call where
  tag : W
  seq : W
  d : D4
  clause : W
  caller : W
  actor : W
  floor : W
  ceil : W
  era : W

def Call.words (c : Call) : List W :=
  [c.tag, c.seq, c.d.a, c.d.b, c.d.c, c.d.d, c.clause, c.caller, c.actor, c.floor, c.ceil, c.era]

def Call.ofFn (g : Nat → W) : Call :=
  ⟨g 0, g 1, ⟨g 2, g 3, g 4, g 5⟩, g 6, g 7, g 8, g 9, g 10, g 11⟩

theorem Call.words_ofFn (g : Nat → W) : (Call.ofFn g).words = (List.range 12).map g := rfl

/-- Why a call is refused. The codes are the escrow's for the same reasons. -/
inductive Why where
  /-- The caller is not the agent the cell journals for. -/
  | unauthorizedCaller
  /-- The call names another sequence number than the cell's. -/
  | staleSeq
  /-- The cell is already open. -/
  | occupied
  /-- The cell has not been opened. -/
  | vacant
  /-- An opening names no agent. -/
  | badParams
  /-- The sequence number has no successor. -/
  | exhausted
  deriving DecidableEq, Repr

def Why.code : Why → W
  | .unauthorizedCaller => 1
  | .staleSeq => 7
  | .occupied => 14
  | .vacant => 15
  | .badParams => 16
  | .exhausted => 24

theorem Why.code_ne_zero (y : Why) : y.code ≠ 0 := by cases y <;> decide

/-- What a call leaves: the state after it and the code of its refusal (`0` when accepted). -/
structure Result where
  st : St
  why : W

def Result.results (r : Result) : List W := [r.why]

def Result.cells (r : Result) : List W := r.st.cells ++ r.results

def refuse (s : St) (y : Why) : Result := ⟨s, y.code⟩

abbrev Arm := Kit.Arm Call St Result Why

/-- `open`: a vacant cell takes its caller as the agent it journals for. -/
def open_ : Arm where
  checks c s := [(s.seq == 0, .occupied), (c.caller != 0, .badParams)]
  ok c _ := ⟨⟨1, c.caller⟩, 0⟩

/-- `record`: journal one record at the cell's sequence number, for the cell's agent. -/
def record : Arm where
  checks c s :=
    [(s.seq != 0, .vacant), (c.seq == s.seq, .staleSeq), (s.seq != maxW, .exhausted),
     (c.caller == s.agent, .unauthorizedCaller)]
  ok _ s := ⟨{ s with seq := s.seq + 1 }, 0⟩

def arms : List (W × Arm) := [(0, open_), (1, record)]

/-- **The journal's step.** -/
def step (c : Call) (s : St) : Option Result := Kit.step Call.tag refuse arms c s

/-- A step is one of the two operations' runs, by the call's tag. -/
theorem step_cases {c : Call} {s : St} {r : Result} (h : step c s = some r) :
    (c.tag = 0 ∧ r = open_.run refuse c s) ∨ (c.tag = 1 ∧ r = record.run refuse c s) := by
  obtain ⟨a, mem, rfl⟩ := Kit.step_some h
  simp only [arms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact .inl ⟨t, rfl⟩
  · exact .inr ⟨t, rfl⟩

/-- **A refused call changes nothing.** -/
theorem step_refused {c : Call} {s : St} {r : Result} (h : step c s = some r) (code : r.why ≠ 0) :
    r.st = s := by
  rcases step_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rcases open_.run_cases refuse c s with ⟨e, _⟩ | ⟨y, e⟩
    · rw [e] at code
      exact absurd rfl code
    · rw [e]
      rfl
  · rcases record.run_cases refuse c s with ⟨e, _⟩ | ⟨y, e⟩
    · rw [e] at code
      exact absurd rfl code
    · rw [e]
      rfl

/-- **An accepted opening** is on a vacant cell and leaves it at number `1` with the caller as
its agent. -/
theorem accepted_open {c : Call} {s : St} {r : Result} (h : step c s = some r) (code : r.why = 0)
    (tag : c.tag = 0) : s.seq = 0 ∧ r.st = ⟨1, c.caller⟩ := by
  rcases step_cases h with ⟨_, rfl⟩ | ⟨one, _⟩
  · rcases open_.run_cases refuse c s with ⟨e, all⟩ | ⟨y, e⟩
    · simp only [open_, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true, beq_iff_eq, bne_iff_ne, ne_eq] at all
      rw [e]
      exact ⟨all.1, rfl⟩
    · rw [e] at code
      exact absurd code y.code_ne_zero
  · rw [tag] at one
    exact absurd one (by decide)

/-- **An accepted record** was made on an open cell at its sequence number by its agent, and
leaves the next number and the same agent. -/
theorem accepted_record {c : Call} {s : St} {r : Result} (h : step c s = some r) (code : r.why = 0)
    (tag : c.tag = 1) :
    s.seq ≠ 0 ∧ c.seq = s.seq ∧ c.caller = s.agent ∧ r.st.seq.toNat = s.seq.toNat + 1 ∧
      r.st.agent = s.agent := by
  rcases step_cases h with ⟨zero, _⟩ | ⟨_, rfl⟩
  · rw [tag] at zero
    exact absurd zero (by decide)
  · rcases record.run_cases refuse c s with ⟨e, all⟩ | ⟨y, e⟩
    · simp only [record, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true, beq_iff_eq, bne_iff_ne, ne_eq] at all
      rw [e]
      refine ⟨all.1, all.2.1, all.2.2.2, ?_, rfl⟩
      show (s.seq + 1).toNat = _
      have hx := all.2.2.1
      unfold maxW at hx
      bv_omega
    · rw [e] at code
      exact absurd code y.code_ne_zero

/-- An accepted call is an opening or a record. -/
theorem accepted_tag {c : Call} {s : St} {r : Result} (h : step c s = some r) :
    c.tag = 0 ∨ c.tag = 1 := by
  rcases step_cases h with ⟨t, _⟩ | ⟨t, _⟩
  · exact .inl t
  · exact .inr t

/-! ## The program -/

/-- Twelve argument words, three cells: the sequence number, the agent and the refusal code. -/
def sg : ProgSig := ⟨12, 3, 8192#64⟩

/-- The environment a call starts from: its words, the state, a zero result cell, and the accept
flag. -/
def env (c : Call) (s : St) : List W := opEnv c.words (s.cells ++ [0])

/-- The journal's two sides: its refusal code lives in slot `14`. -/
def shape : Shape Call St Result Why where
  sg := sg
  why := 14
  code := Why.code
  env := env
  cells := Result.cells
  refuse := refuse
  tag := Call.tag
  tag_env := fun _ _ => rfl
  refuse_cells := fun _ _ _ => by kernel_rfl

namespace Slot

abbrev cseq : BExp := .var 1
abbrev caller : BExp := .var 7
abbrev seq : BExp := .var 12
abbrev agent : BExp := .var 13

end Slot

open Slot

def openP : PArm Why where
  tag := 0
  gs := [(G.eq seq (.lit 0), .occupied), (G.ne caller (.lit 0), .badParams)]
  body := sets [(12, .lit 1), (13, caller)]

def recordP : PArm Why where
  tag := 1
  gs := [(G.ne seq (.lit 0), .vacant), (G.eq cseq seq, .staleSeq), (G.ne seq (.const maxW), .exhausted),
    (G.eq caller agent, .unauthorizedCaller)]
  body := sets [(12, .add seq (.lit 1))]

/-- The arms, in the order of `arms`. -/
def parms : List (PArm Why) := [openP, recordP]

/-- **The journal class.** -/
def journalProg : BushelProg := dispatch shape parms

theorem open_run (c : Call) (s : St) :
    ((openP.prog shape).run sg (env c s)).1 = some (open_.run refuse c s).cells := by
  arm_link shape

theorem record_run (c : Call) (s : St) :
    ((recordP.prog shape).run sg (env c s)).1 = some (record.run refuse c s).cells := by
  arm_link shape

/-- **The program computes the step**, for every twelve argument words and every state. -/
theorem run_words (c : Call) (s : St) :
    (journalProg.run sg (env c s)).1 = (step c s).map Result.cells :=
  dispatch_run shape parms arms c s (.cons ⟨rfl, open_run c s⟩ <| .cons ⟨rfl, record_run c s⟩ .nil)

/-- The journal as the cycle registers it: two state words, no header. -/
def cls : Kit.Class Call St Result Why where
  K := shape
  k := 2
  hdr := 0
  parms := parms
  arms := arms
  words := Call.words
  ofWords := Call.ofFn
  cells := St.cells
  ofCells := St.ofFn
  results := Result.results
  after := Result.st
  words_of := Call.words_ofFn
  cells_of := St.cells_ofFn
  cells_len := fun _ => rfl
  cells_inj := fun _ _ => St.cells_inj
  env_eq := fun _ _ => rfl
  cells_eq := fun _ => rfl
  run := run_words
  ok := by decide +kernel
  ticks := by decide +kernel
  k_le := by decide
  hdr_le := by decide

/-! ## The history -/

/-- An entry of the journal: the sequence number, the record digest, the clause word and the
caller of an accepted `record` turn. -/
abbrev Entry := W × D4 × W × W

/-- The entries a history journaled, oldest first. -/
def entries : Log → List Entry
  | .leaf _ => []
  | .step p x _ =>
    if x.getD 0 0 = 1 ∧ x.getD 12 0 = 0 then
      entries p ++ [(x.getD 1 0, ⟨x.getD 2 0, x.getD 3 0, x.getD 4 0, x.getD 5 0⟩, x.getD 6 0, x.getD 7 0)]
    else entries p
  | .join l _ _ _ => entries l

theorem entries_step (p : Log) (c : Call) (r : Result) (header t : List W) (h : header.length = 0) :
    entries (.step p (c.words ++ header ++ r.results) t) =
      if c.tag = 1 ∧ r.why = 0 then entries p ++ [(c.seq, c.d, c.clause, c.caller)] else entries p := by
  obtain rfl := List.length_eq_zero_iff.mp h
  rfl

/-- The property a history of the journal keeps: the entries are at the sequence numbers
`1, 2, …, seq - 1`, in order, and each was made by the cell's agent. -/
def Kept (log : Log) (st : St) : Prop :=
  (entries log).map (fun e => e.1.toNat) = (List.range (st.seq.toNat - 1)).map (· + 1) ∧
    ∀ e ∈ entries log, e.2.2.2 = st.agent

theorem kept_step (p : Log) (c : Call) (st : St) (r : Result) (header : List W)
    (hlen : header.length = 0) (inv : Kept p st) (run : step c st = some r) :
    Kept (.step p (c.words ++ header ++ r.results) r.st.cells) r.st := by
  obtain ⟨at_, by_⟩ := inv
  unfold Kept
  rw [entries_step p c r header _ hlen]
  by_cases code : r.why = 0
  · rcases accepted_tag run with zero | one
    · obtain ⟨vac, rst⟩ := accepted_open run code zero
      have none : entries p = [] := by
        rw [vac] at at_
        exact List.map_eq_nil_iff.mp at_
      rw [ite_eq_right fun h => absurd (zero.symm.trans h.1) (by decide), rst, none]
      exact ⟨rfl, fun e he => by cases he⟩
    · obtain ⟨opened, sq, who, nx, ag⟩ := accepted_record run code one
      rw [ite_eq_left ⟨one, code⟩]
      refine ⟨?_, fun e he => ?_⟩
      · have pos : 0 < st.seq.toNat := by
          rcases Nat.eq_zero_or_pos st.seq.toNat with z | pos
          · exact absurd (BitVec.eq_of_toNat_eq z) opened
          · exact pos
        rw [List.map_append, at_, nx, show st.seq.toNat + 1 - 1 = (st.seq.toNat - 1) + 1 by omega,
          List.range_succ, List.map_append, sq]
        show _ ++ [st.seq.toNat] = _ ++ [st.seq.toNat - 1 + 1]
        rw [show st.seq.toNat - 1 + 1 = st.seq.toNat by omega]
      · rcases List.mem_append.mp he with old | new
        · rw [ag]
          exact by_ e old
        · obtain rfl : e = (c.seq, c.d, c.clause, c.caller) := by simpa using new
          rw [ag]
          exact who
  · rw [ite_eq_right fun h => code h.2, step_refused run code]
    exact ⟨at_, by_⟩

variable {start : List W → Prop} {h : List W → List W}

/-- **A history that reaches number `n + 1` published exactly `n` records, one at each number,
all for one agent.** Along a history without Joins of the journal from the vacant start, the
state reached is a journal state, the entries are at the sequence numbers `1 … seq - 1` in order,
and each was made by the cell's agent. -/
theorem run_kept (zeros : ∀ s, start s → s = List.replicate 2 0#64) {log : Log} {t : List W}
    (hr : Run (cls.Step h) (fun _ _ _ _ => False) start log t) :
    ∃ st : St, t = st.cells ∧ Kept log st :=
  cls.run_inv Kept
    (fun s hs => ⟨cls.vacant, (zeros s hs).trans cls.cells_vacant.symm, rfl, fun e he => by cases he⟩)
    (fun p c st r header hlen inv run => kept_step p c st r header hlen inv run) hr

/-- The entry at place `i` of a kept history was journaled at sequence number `i + 1`. -/
theorem entry_at {log : Log} {st : St} (k : Kept log st) (i : Nat) (e : Entry)
    (he : (entries log)[i]? = some e) : e.1.toNat = i + 1 := by
  have hm : ((entries log).map fun e => e.1.toNat)[i]? = some e.1.toNat := by
    rw [List.getElem?_map, he]
    rfl
  rw [k.1, List.getElem?_map] at hm
  cases hr : (List.range (st.seq.toNat - 1))[i]? with
  | none => rw [hr] at hm; cases hm
  | some v =>
    rw [hr] at hm
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.getElem?_eq_getElem hlt, List.getElem_range] at hr
    obtain rfl := Option.some.inj hr
    exact (Option.some.inj hm).symm

/-- **One entry per sequence number.** Two entries of a kept history at one sequence number are
one entry. -/
theorem entry_once {log : Log} {st : St} (k : Kept log st) {a b : Entry}
    (ha : a ∈ entries log) (hb : b ∈ entries log) (same : a.1.toNat = b.1.toNat) : a = b := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
  have ei := entry_at k i a hi
  have em := entry_at k m b hm
  have : i = m := by omega
  subst this
  rw [hi] at hm
  exact Option.some.inj hm

/-! ## The records -/

/-- What the journal publishes of a record: the four words of its digest and its clause word
(`0` for a witnessed call, the clause's code for a refusal). -/
def recordEntry (r : CallRecord) : D4 × W :=
  (⟨r.words.getD 0 0, r.words.getD 1 0, r.words.getD 2 0, r.words.getD 3 0⟩,
    match r.outcome with
    | .witnessed .. => 0
    | .refused c => BitVec.ofNat 64 c.code)

/-- The history published the records of journal `j`, in order. -/
def Journals (log : Log) (j : List CallRecord) : Prop :=
  (entries log).map (fun e => (e.2.1, e.2.2.1)) = j.map recordEntry

/-- The entry journaled at sequence number `n` is the record at place `n - 1` of the journal. -/
theorem entry_record {log : Log} {st : St} {j : List CallRecord} (k : Kept log st)
    (hj : Journals log j) {e : Entry} (he : e ∈ entries log) :
    ∃ r, j[e.1.toNat - 1]? = some r ∧ (e.2.1, e.2.2.1) = recordEntry r := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  have ei := entry_at k i e hi
  have hm : ((entries log).map fun e => (e.2.1, e.2.2.1))[i]? = some (e.2.1, e.2.2.1) := by
    rw [List.getElem?_map, hi]
    rfl
  rw [hj, List.getElem?_map] at hm
  cases hr : j[i]? with
  | none => rw [hr] at hm; cases hm
  | some r =>
    rw [hr] at hm
    refine ⟨r, ?_, (Option.some.inj hm).symm⟩
    rw [ei, Nat.add_sub_cancel]
    exact hr

/-- **A witnessed call is in the cell's history once.** For a history without Joins of the
journal from the vacant start, and a journal whose witnessed records open their contexts at their
places of run `id` (`Opened`): two entries of the history whose records, at their places of the
journal, carry one witnessed statement are one entry, or the run's chain hashes two different
byte strings to one Keccak-256.

Who discharges the hypotheses: `zeros` is the registration's constant start; `ho`, `hid` and `hlen`
are the receiver's check of the sealed run (`keygate_witness::verify_episode` compares each
statement's context with its place); `hr` and `hs` name the records `entry_record` gives for the
two entries under `Journals`. -/
theorem journaled_once (zeros : ∀ s, start s → s = List.replicate 2 0#64) {log : Log} {t : List W}
    (run : Run (cls.Step h) (fun _ _ _ _ => False) start log t) (id : PanZk.WitnessedCall.Bytes)
    (j : List CallRecord) (carries : List PanZk.WitnessedCall.Run.Carry)
    (hid : id.length = 32 ∧ PanZk.WitnessedCall.ByteRange id) (hlen : (runCalls j).length < 2 ^ 64)
    (ho : Opened id 0 PanZk.WitnessedCall.Run.zero32 j) {a b : Entry}
    (ha : a ∈ entries log) (hb : b ∈ entries log) (r s : CallRecord)
    (c d : PanZk.WitnessedCall.Run.CallRecord)
    (hr : j[a.1.toNat - 1]? = some r) (hs : j[b.1.toNat - 1]? = some s)
    (hrw : r.witnessedCall = some c) (hsw : s.witnessedCall = some d)
    (hst : c.inst.statement = d.inst.statement) :
    a = b ∨ PanZk.WitnessedCall.Run.Collision id (runCalls j) id (runCalls j) := by
  obtain ⟨st, _, k⟩ := run_kept zeros run
  rcases sealed_once id j carries hid hlen ho _ _ r s c d hr hs hrw hsw hst with same | col
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
    have ei := entry_at k i a hi
    have em := entry_at k m b hm
    exact .inl (entry_once k ha hb (by omega))
  · exact .inr col

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : KeyList ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **What a receipt of an agent's journal says.** Under a registration of the journal's circuit
with no Join key at the constant start of two zero words, outside the failure event: an accepted
receipt of size `n` has a history of `n` steps of the journal whose digest is the receipt's; the
state it publishes is a journal state; and the entries of that history are at the sequence
numbers `1 … seq - 1` in order, each made by the cell's agent.

Undischarged premises: `Residual` (its docstring names who discharges each field), and `zeros`,
which `CycleBase.base_constant` proves for the Base key of a registration at the constant start
of two zero words. -/
theorem receipt_journal
    (res : Residual (Hashed.Relation h cls.circuit cls.ports cls.hashPorts) (fun _ _ _ _ => False)
      L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Hashed.Relation h cls.circuit cls.ports cls.hashPorts)
      (fun _ _ _ _ => False) L H G keys play κ count coins)
    (zeros : ∀ s, e.start a s → s = List.replicate 2 0#64) :
    ∃ (log : Log) (st : St), log.size = PanZk.Zkvm.CycleCounter.value count ∧
      log.digest L H G = f.digest ∧ f.state = st.cells ∧ Kept log st := by
  obtain ⟨log, n, run, d⟩ := cls.history res accepted clean
  obtain ⟨st, eq, kept⟩ := run_kept zeros run
  exact ⟨log, st, n, d, eq, kept⟩

#assert_std_axioms step_refused accepted_open accepted_record run_words kept_step run_kept entry_at
  entry_once entry_record journaled_once receipt_journal

end PanZk.ToolCall.JournalCell
