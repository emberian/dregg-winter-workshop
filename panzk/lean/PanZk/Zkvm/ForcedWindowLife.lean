-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ClockWindowEnvelope
import PanZk.Zkvm.SlotEncryption

/-!
# The life of a sealed forced entry, from L1's queue to its end

Anybody posts an entry into L1's queue, sealed to the members' keys of the window of L1's clock that it is posted in
(`ClockWindowEnvelope`). The ledger takes the queue in without looking at what is sealed: an entry is then `pending` in
its state, and nothing behind it waits. When the window is over on L1's finalized clock, and the ledger has taken in
every entry of it, a member gives its key of the window: first into its own log, then to the others, and again for as
long as an entry waits. A later batch brings the keys, and what they open runs before anything else in it. An entry that
they show to hold nothing is void then, and one that nobody opened when its time is over.

`Act` has also what helps nobody: posts of strangers, a maker that opens what it likes, members that stop at any place
and start again with their logs, members that never give. The Rust is `forced_windows`, `core::forced` (`is_due` is the
guard of `log`, `leaves_out` that of `batch`), `core::committee` (`give_windows` is `log` and `send`) and `book`
(`opened_by`, `sealed_of`, `Draft::begin`, `after` are `batch`). Not here: a message may be in several entries; the state's
epochs, by which members forget their secrets; and that each member has its own sight of L1 and of the keys, and waits
some seconds for those of the others.

* `no_key_before_every_place_is_fixed`: a member's key of a window is in no log, and with nobody, before the finalized
  clock is past the window and the ledger has taken in all that was posted into it.
* `nobody_posts_into_a_window_with_keys`: whatever is posted after that is of another window.
* `nobody_gets_before_a_readable_entry`: a batch that has anything of its maker's choice in it, and that the members vote
  for, opens every entry that the keys which are out read, unless older ones leave it no room; and what it opens runs in it.
* `void_only_when_time_is_over`: whoever makes a batch voids no pending entry before its time, unless the keys show that
  it holds nothing.
* `the_oldest_can_be_opened`: there is a batch for the oldest entry that the keys read, whatever is behind it.
* `a_batch_takes_the_whole_queue`: whatever is pending, and whoever is silent, a batch can take in all that was posted.
* `every_pending_entry_ends`: the first batch after an entry's time ends it.
-/

namespace PanZk.Zkvm.ForcedWindowLife

set_option autoImplicit false

open PanZk.Zkvm.ClockWindowEnvelope (windowOf windowOf_eq_iff)
open PanZk.Zkvm.FractalSolanaSquared (cnt)

/-- An entry of the queue: the slot of L1 that it was posted in, the window that it names, the seats that it is sealed
to, and whether it holds anything that their keys open. -/
structure Entry where
  slot : Nat
  names : Nat
  seats : Nat → Bool
  holds : Bool

/-- What does not change: `n` seats of which `t` open, windows of `2^K` slots, the slots `D` that an entry waits to be
opened, what will be posted by number, and of which messages one batch has room. -/
structure Net where
  n : Nat
  t : Nat
  K : Nat
  D : Nat
  entry : Nat → Entry
  room : List Nat → Bool

namespace Net

variable (N : Net)

/-- The window that entry `j` was posted in. -/
def win (j : Nat) : Nat := windowOf N.K (N.entry j).slot

/-- The first slot after window `w`. -/
def over (w : Nat) : Nat := (w + 1) * 2 ^ N.K

end Net

/-- An entry was opened, and what it holds ran in that batch; or it is void. -/
inductive End where
  | opened
  | void
  deriving DecidableEq

/-- `slot` is L1's clock, `final` the finalized one, `posted` how many entries the queue has had, and `taken` how many of
them the ledger has. `pending j`: the last slot in which entry `j` may still be opened, while it is shut. `logged w i`:
the log of member `i` has its key of window `w`; `given w i`: the others have it. -/
structure State where
  slot : Nat
  final : Nat
  posted : Nat
  taken : Nat
  pending : Nat → Option Nat
  ended : Nat → Option End
  /-- The messages that have run, in their order. -/
  ran : List Nat
  logged : Nat → Nat → Bool
  given : Nat → Nat → Bool
  up : Nat → Bool

def init : State :=
  ⟨0, 0, 0, 0, fun _ => none, fun _ => none, [], fun _ _ => false, fun _ _ => false, fun _ => true⟩

inductive Act where
  | post
  | tick
  | finalize
  /-- A batch that takes in the next `k` entries, opens the entries `o`, and has something of its maker's choice in it or
  not. -/
  | batch (k : Nat) (o : List Nat) (chosen : Bool)
  | log (i w : Nat)
  | send (i w : Nat)
  | crash (i : Nat)
  | restart (i : Nat)
  deriving DecidableEq

def set2 (f : Nat → Nat → Bool) (w i : Nat) : Nat → Nat → Bool := fun v j => (v == w && j == i) || f v j

/-- Whether the keys that are out read entry `j`: what it holds, or that it holds nothing. -/
def reads (N : Net) (s : State) (j : Nat) : Bool :=
  decide (N.t ≤ cnt N.n fun i => s.given (N.win j) i && (N.entry j).seats i)

/-- The messages of the entries `o`. -/
def messages (N : Net) (o : List Nat) : List Nat := o.filter fun j => (N.entry j).holds

/-- Whether a batch can open the entries `o`: it has room for their messages. For one alone it has, or that fits none. -/
def fits (N : Net) (o : List Nat) : Bool := N.room (messages N o) || decide ((messages N o).length ≤ 1)

/-- When something can happen. An entry is posted in the slot of now. The members vote for a batch that opens pending
entries which the keys read, for which it has room. One with something of its maker's choice in it leaves such an entry
shut only if it opens none that is newer and has no room for that one as well. -/
def can (N : Net) (s : State) : Act → Prop
  | .post => (N.entry s.posted).slot = s.slot
  | .tick => True
  | .finalize => s.final < s.slot
  | .batch k o chosen => s.taken + k ≤ s.posted ∧ (∀ j ∈ o, (s.pending j).isSome = true ∧ reads N s j = true) ∧
      fits N o = true ∧
      (chosen = true → ∀ j < s.taken, (s.pending j).isSome = true ∧ reads N s j = true ∧ j ∉ o →
        (∀ i ∈ o, i < j) ∧ fits N (o ++ [j]) = false)
  | .log i w => s.up i = true ∧ N.over w ≤ s.final ∧ ∀ j < s.posted, N.win j = w → j < s.taken
  | .send i w => s.up i = true ∧ s.logged w i = true
  | .crash _ => True
  | .restart _ => True

/-- What a batch that opens the entries `o` makes of the pending entry `j`, whose time lasts up to slot `u`. -/
def judged (N : Net) (s : State) (o : List Nat) (j u : Nat) : Option End :=
  if j ∈ o then some (if (N.entry j).holds then .opened else .void) else if u < s.slot then some .void else none

def run (N : Net) (s : State) : Act → State
  | .post => { s with posted := s.posted + 1 }
  | .tick => { s with slot := s.slot + 1 }
  | .finalize => { s with final := s.final + 1 }
  | .batch k o _ => { s with
      taken := s.taken + k
      pending := fun j =>
        if s.taken ≤ j ∧ j < s.taken + k then
          if (N.entry j).names = N.win j then some (max (N.over (N.win j)) s.slot + N.D) else none
        else (s.pending j).bind fun u => if (judged N s o j u).isNone then some u else none
      ran := s.ran ++ messages N o
      ended := fun j =>
        if s.taken ≤ j ∧ j < s.taken + k then
          if (N.entry j).names = N.win j then none else some .void
        else match s.pending j with
          | some u => judged N s o j u
          | none => s.ended j }
  | .log i w => { s with logged := set2 s.logged w i }
  | .send i w => { s with given := set2 s.given w i }
  | .crash i => { s with up := fun j => j != i && s.up j }
  | .restart i => { s with up := fun j => j == i || s.up j }

inductive Reach (N : Net) : State → Prop where
  | init : Reach N init
  | step {s : State} (a : Act) : Reach N s → can N s a → Reach N (run N s a)

/-- What holds of every state: the finalized clock is behind the clock, a key that is out is in its member's log, and
where a log has a key of a window that window is over on the finalized clock and all its entries are in the ledger. -/
structure Good (N : Net) (s : State) : Prop where
  behind : s.final ≤ s.slot
  told : ∀ w i, s.given w i = true → s.logged w i = true
  fixed : ∀ w i, s.logged w i = true → N.over w ≤ s.final ∧ ∀ j < s.posted, N.win j = w → j < s.taken

theorem set2_true {f : Nat → Nat → Bool} {w i v j : Nat} (h : set2 f w i v j = true) :
    (v = w ∧ j = i) ∨ f v j = true := by
  simpa [set2] using h

theorem win_lt (N : Net) {j w : Nat} (h : N.win j = w) : (N.entry j).slot < N.over w :=
  ((windowOf_eq_iff _ _ _).mp h).2

theorem good (N : Net) {s : State} (r : Reach N s) : Good N s := by
  induction r with
  | init => exact ⟨Nat.le_refl _, fun _ _ h => by simp [init] at h, fun _ _ h => by simp [init] at h⟩
  | @step s a _ c g =>
    obtain ⟨b, t, f⟩ := g
    cases a with
    | post =>
      refine ⟨b, t, fun w i h => ⟨(f w i h).1, fun j hj e => ?_⟩⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
      · exact (f w i h).2 j lt e
      · subst eq
        have := win_lt N e
        have o := (f w i h).1
        simp only [can] at c
        omega
    | tick => exact ⟨Nat.le_succ_of_le b, t, f⟩
    | finalize => exact ⟨c, t, fun w i h => ⟨Nat.le_succ_of_le (f w i h).1, (f w i h).2⟩⟩
    | batch k o c' => exact ⟨b, t, fun w i h => ⟨(f w i h).1, fun j hj e => Nat.lt_of_lt_of_le ((f w i h).2 j hj e) (Nat.le_add_right _ _)⟩⟩
    | log i w =>
      refine ⟨b, fun v j h => ?_, fun v j h => ?_⟩
      · simp only [run, set2, t v j h, Bool.or_true]
      · rcases set2_true h with ⟨rfl, _⟩ | h
        · exact c.2
        · exact f v j h
    | send i w =>
      refine ⟨b, fun v j h => ?_, f⟩
      rcases set2_true h with ⟨rfl, rfl⟩ | h
      · exact c.2
      · exact t v j h
    | crash i => exact ⟨b, t, f⟩
    | restart i => exact ⟨b, t, f⟩

/-- **No key before every place is fixed.** Where a member's key of a window is with anybody, or in its log, the window
is over on L1's finalized clock, and the ledger has taken in everything that was posted into it. -/
theorem no_key_before_every_place_is_fixed (N : Net) {s : State} (r : Reach N s) {w i : Nat}
    (h : s.logged w i = true ∨ s.given w i = true) :
    N.over w ≤ s.final ∧ ∀ j < s.posted, N.win j = w → j < s.taken :=
  h.elim ((good N r).fixed w i) fun h => (good N r).fixed w i ((good N r).told w i h)

/-- **Nobody posts into a window with keys.** So nobody who has read an entry can still get one before it. -/
theorem nobody_posts_into_a_window_with_keys (N : Net) {s : State} (r : Reach N s) {w i : Nat}
    (h : s.logged w i = true ∨ s.given w i = true) (c : can N s .post) : N.win s.posted ≠ w := by
  intro e
  have := win_lt N e
  have o := (no_key_before_every_place_is_fixed N r h).1
  have b := (good N r).behind
  simp only [can] at c
  omega

/-- The pending entries are among those that the ledger has taken in. -/
theorem pending_taken (N : Net) {s : State} (r : Reach N s) : ∀ j u, s.pending j = some u → j < s.taken := by
  induction r with
  | init => intro j u h; simp [init] at h
  | @step s a _ _ ih =>
    cases a with
    | batch k o c' =>
      intro j u h
      simp only [run] at h ⊢
      split at h
      · omega
      · cases p : s.pending j with
        | none => simp [p] at h
        | some v => have := ih j v p; omega
    | _ => exact ih

theorem taken_posted (N : Net) {s : State} (r : Reach N s) : s.taken ≤ s.posted := by
  induction r with
  | init => exact Nat.le_refl _
  | @step s a _ c ih =>
    cases a with
    | post => exact Nat.le_succ_of_le ih
    | batch k o c' => exact c.1
    | _ => exact ih

theorem batch_judges (N : Net) {s : State} (r : Reach N s) (k : Nat) (o : List Nat) (c : Bool) {j u : Nat}
    (p : s.pending j = some u) :
    (run N s (.batch k o c)).ended j = judged N s o j u ∧
      ((run N s (.batch k o c)).pending j = if (judged N s o j u).isNone then some u else none) := by
  have := pending_taken N r j u p
  have out : ¬(s.taken ≤ j ∧ j < s.taken + k) := by omega
  simp [run, out, p]

/-- **Nobody gets before a readable entry.** Take a pending entry that the keys which are out read. A batch with something
of its maker's choice in it opens it, and then its message runs in that batch or it holds nothing. Otherwise the batch
opens older entries alone, and has no room for this one beside them. -/
theorem nobody_gets_before_a_readable_entry (N : Net) {s : State} (r : Reach N s) {k : Nat} {o : List Nat}
    (c : can N s (.batch k o true)) {j u : Nat} (p : s.pending j = some u) (h : reads N s j = true) :
    ((run N s (.batch k o true)).ended j = some (if (N.entry j).holds then .opened else .void) ∧
        ((N.entry j).holds = true → j ∈ (run N s (.batch k o true)).ran)) ∨
      ((∀ i ∈ o, i < j) ∧ fits N (o ++ [j]) = false) := by
  by_cases mem : j ∈ o
  · refine .inl ⟨?_, fun h => ?_⟩
    · rw [(batch_judges N r k o true p).1]
      simp [judged, mem]
    · simp [run, messages, mem, h]
  · exact .inr (c.2.2.2 rfl j (pending_taken N r j u p) ⟨by simp [p], h, mem⟩)

/-- **The oldest can be opened**: a batch that opens the first entry which the keys read, and nothing else, is one that can
be made, whatever that entry holds. -/
theorem the_oldest_can_be_opened (N : Net) {s : State} (r : Reach N s) {j : Nat} (p : (s.pending j).isSome = true)
    (h : reads N s j = true) : can N s (.batch 0 [j] false) := by
  refine ⟨by simpa using taken_posted N r, by simp [p, h], ?_, by simp⟩
  have : (messages N [j]).length ≤ 1 := List.length_filter_le _ _
  simp [fits, this]

/-- **Nobody's word voids an entry.** A batch that ends a pending entry as void shows by the keys that it holds nothing, or
comes after its time and leaves it shut. -/
theorem void_only_when_time_is_over (N : Net) {s : State} (r : Reach N s) {k : Nat} {o : List Nat} {c : Bool}
    (ok : can N s (.batch k o c)) {j u : Nat} (p : s.pending j = some u)
    (v : (run N s (.batch k o c)).ended j = some .void) :
    ((N.entry j).holds = false ∧ reads N s j = true) ∨ (u < s.slot ∧ j ∉ o) := by
  rw [(batch_judges N r k o c p).1, judged] at v
  split at v
  · rename_i mem
    refine .inl ⟨?_, (ok.2.1 j mem).2⟩
    cases h : (N.entry j).holds <;> simp [h] at v ⊢
  · split at v
    · exact .inr ⟨by assumption, by assumption⟩
    · simp at v

/-- **Every pending entry ends**, whatever it holds and whoever is silent: the first batch after its time ends it. -/
theorem every_pending_entry_ends (N : Net) {s : State} (r : Reach N s) (k : Nat) (o : List Nat) (c : Bool)
    {j u : Nat} (p : s.pending j = some u) (late : u < s.slot) :
    (run N s (.batch k o c)).pending j = none ∧ (run N s (.batch k o c)).ended j ≠ none := by
  rw [(batch_judges N r k o c p).1, (batch_judges N r k o c p).2, judged]
  by_cases h : j ∈ o <;> simp [h, late]

/-- **The queue waits for nobody**: a batch can take in all that was posted, and leave shut what it cannot read. -/
theorem a_batch_takes_the_whole_queue (N : Net) {s : State} (h : s.taken ≤ s.posted) :
    can N s (.batch (s.posted - s.taken) [] false) ∧
      (run N s (.batch (s.posted - s.taken) [] false)).taken = s.posted := by
  refine ⟨⟨by omega, by simp, by simp [fits, messages], by simp⟩, ?_⟩
  simp only [run]
  omega

/-! ## Four members of whom three open -/

/-- Windows of four slots. Entry 0 is a stranger's: it leaves out seat 2, which answers, and names seat 3, which is
silent. Entry 1 is honest. Entry 2 names another window, and entry 3 is noise. -/
def four : Net where
  n := 4
  t := 3
  K := 2
  D := 3
  entry := fun
    | 0 => ⟨1, 0, fun i => i != 2, true⟩
    | 1 => ⟨1, 0, fun _ => true, true⟩
    | 2 => ⟨1, 5, fun _ => true, true⟩
    | 3 => ⟨1, 0, fun _ => true, false⟩
    | j => ⟨100 + j, 0, fun _ => true, true⟩
  room := fun l => l.length < 3

instance (N : Net) (s : State) (a : Act) : Decidable (can N s a) := by
  cases a with
  | batch k o chosen => exact inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ (_ → _)))
  | _ => simp only [can]; infer_instance

/-- Do these one after another, if each can be done. -/
def does (N : Net) : State → List Act → Option State
  | s, [] => some s
  | s, a :: l => if can N s a then does N (run N s a) l else none

theorem does_reach (N : Net) : ∀ (l : List Act) {s s' : State}, Reach N s → does N s l = some s' → Reach N s'
  | [], _, _, r, h => by simp only [does, Option.some.injEq] at h; exact h ▸ r
  | a :: l, s, _, r, h => by
    simp only [does] at h
    split at h
    · exact does_reach N l (.step a r ‹_›) h
    · simp at h

/-- The window is over and finalized, and the ledger has all four entries. -/
def closed : List Act :=
  [.tick, .post, .post, .post, .post, .batch 4 [] true, .tick, .tick, .tick, .finalize, .finalize, .finalize, .finalize]

/-- Seat 3 never gives. Seat 1 stops after its log has its key and before anybody else does, and starts again. The
honest entry is opened and runs, the noise is void in the same batch, the stranger's stays shut and stops nothing, and the
one of another window was void at once. -/
theorem a_restart_between_the_log_and_the_word :
    (does four init (closed ++ [.log 0 0, .send 0 0, .log 1 0, .crash 1, .log 2 0, .send 2 0, .restart 1, .send 1 0,
        .batch 0 [1, 3] true])).map (fun s => (s.ran, (List.range 4).map s.ended, s.given 0 3))
      = some ([1], [none, some .opened, some .void, some .void], false) := by
  decide

/-- When its time is over the stranger's entry is void too. -/
theorem the_strangers_entry_ends :
    (does four init (closed ++ [.tick, .tick, .tick, .tick, .batch 0 [] true])).map
      (fun s => (s.ended 0, s.pending 0)) = some (some .void, none) := by
  decide

/-- With the keys out a batch with something of its maker's choice in it gets no votes unless it opens both, and with two
keys no entry is opened. Before the window is over on the finalized clock no member gives one. -/
theorem what_the_members_refuse :
    (does four init (closed ++ [.log 0 0, .send 0 0, .log 1 0, .send 1 0, .log 2 0, .send 2 0, .batch 0 [3] true])).isNone ∧
      (does four init (closed ++ [.log 0 0, .send 0 0, .log 1 0, .send 1 0, .batch 0 [1] false])).isNone ∧
      (does four init [.tick, .post, .batch 1 [] true, .tick, .tick, .tick, .log 0 0]).isNone := by
  decide

end PanZk.Zkvm.ForcedWindowLife
