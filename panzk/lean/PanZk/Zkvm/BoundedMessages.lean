-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# No message between nodes is as long as the ledger

A ledger's state grows for as long as the network lives. If a message that a node has to send to go on had the state in it, the network would stop by itself on the day the state no longer fits the
peers' limit. This is the protocol by which it does not (`solana-squared-node`: `again.rs`, `core/states.rs`, `core/observer.rs`), as small as it can be said.

The committee certifies batches one after another. A node has the state after some of them (`Net.has`). It asks for the next batch and makes the state after it from the one it has, by the batch
(`Msg.batch`); or it takes the state after a certain batch in parts of one size, each with a path under the root that the committee signed (`Msg.part`).

* `every_message_is_short`: in every network that is reached, a message is as long as the batch it is about, with a constant beside it, or as a part with its path. No term of the bound is the state's.
* `whoever_is_away_comes_back`: from every network that is reached, a node that is behind comes to the last state by steps that each send one such message.
* `tooth_the_state_in_a_message`: a protocol whose request has the state after the batch in it passes every limit, in a ledger to which each batch adds one byte.
* `a_part_is_of_the_state`: a part that its path shows under the root is the part of the signed state at that place, or two different inputs of the hash are named that have one digest.
* `one_history_one_state`: nodes whose states have the same digest of the past (`DeskState::made`) made the same batches, or such two inputs are named. So what a stranger says of a batch is good when the
  digest after it is the one that the committee signed.
* `whoever_jumped_comes_back`: a node takes a batch only with the stake's certificate of it, and after a long time begins at the last certificate that L1 has. It still comes to the last state, since it gets the
  certificates between from that one down.
* `tooth_no_way_back`: without that, a node which went past the certificate of its next batch never takes another batch.
* `certified_from_the_last_down`: the certificates that it gets so are the certified ones, whoever sends them and whatever the stakes were, or two statements are named that have one name.

Left out: hex and JSON, which take a constant factor; the messages that are of no batch and no state (votes, keys, statements, hand-overs), each of which has a bound of its own in the code; and time. That a
batch is itself bounded is the limit on what a sequencer takes into one, and is a premise here of nothing but the last word on a limit (`within_the_limit`).
-/

namespace PanZk.Zkvm.BoundedMessages

set_option autoImplicit false

/-! ## The network -/

/-- A ledger: what a batch does to a state, and how long each is on the wire. -/
structure Ledger where
  State : Type
  Batch : Type
  genesis : State
  run : State → Batch → State
  stateLen : State → Nat
  batchLen : Batch → Nat

variable (L : Ledger)

/-- The state after the batches `l`, the latest first. -/
def Ledger.after (L : Ledger) : List L.Batch → L.State
  | [] => L.genesis
  | b :: l => L.run (Ledger.after L l) b

/-- What nodes send. A member is asked to sign by `certify`. Everybody is told of a certified batch by `batch`. Both have the batch, and digests and signatures beside it. `part` has bytes of a state and a path. -/
inductive Msg where
  | certify (b : L.Batch)
  | batch (n : Nat) (b : L.Batch)
  | askBatch (n : Nat)
  | askPart (n i : Nat)
  | part (n i bytes path : Nat)

/-- The constants of the wire: what a message has beside a batch, how often it has the batch in it, the bytes of a part, and those of a digest. -/
structure Wire where
  beside : Nat
  times : Nat
  part : Nat
  digest : Nat
  part_pos : 0 < part

variable {L}

def Msg.len (w : Wire) : Msg L → Nat
  | .certify b | .batch _ b => w.times * L.batchLen b + w.beside
  | .askBatch _ | .askPart _ _ => w.beside
  | .part _ _ bytes path => bytes + path * w.digest + w.beside

/-- Levels over `n` parts. -/
def levels : Nat → Nat := fun n => Nat.log2 n + 1

/-- A network as far as sizes go: the certified batches, the latest first; one node, by how many of them its state has and what that state is; which parts of which state it has; and the messages of the last step. -/
structure Net (L : Ledger) where
  certified : List L.Batch
  has : Nat
  state : L.State
  taking : Option (Nat × Nat)
  sent : List (Msg L)

/-- How many parts the state after the first `n` batches has. -/
def parts (w : Wire) (c : List L.Batch) (n : Nat) : Nat := (L.stateLen (L.after (c.drop (c.length - n))) + w.part - 1) / w.part

inductive Step (w : Wire) : Net L → Net L → Prop where
  /-- The committee certifies one more. -/
  | certify (s : Net L) (b : L.Batch) : Step w s { s with certified := b :: s.certified, sent := [.certify b, .batch s.certified.length b] }
  /-- The node takes the batch after its state and runs it. -/
  | follow (s : Net L) (b : L.Batch) (next : s.certified.reverse[s.has]? = some b) :
      Step w s { s with has := s.has + 1, state := L.run s.state b, sent := [.askBatch s.has, .batch s.has b] }
  /-- It begins to take the state after the first `n`. -/
  | begin (s : Net L) (n : Nat) (ahead : s.has < n) (there : n ≤ s.certified.length) : Step w s { s with taking := some (n, 0), sent := [.askPart n 0] }
  /-- It takes a part of it, which is no longer than a part. -/
  | part (s : Net L) (n i bytes : Nat) (now : s.taking = some (n, i)) (more : i < parts w s.certified n) (short : bytes ≤ w.part) :
      Step w s { s with taking := some (n, i + 1), sent := [.askPart n i, .part n i bytes (levels (parts w s.certified n))] }
  /-- It has them all. -/
  | whole (s : Net L) (n : Nat) (now : s.taking = some (n, parts w s.certified n)) (there : n ≤ s.certified.length) :
      Step w s { s with has := n, state := L.after (s.certified.drop (s.certified.length - n)), taking := none, sent := [] }

inductive Reached (w : Wire) : Net L → Prop where
  | begun : Reached w ⟨[], 0, L.genesis, none, []⟩
  | next {s t : Net L} (r : Reached w s) (h : Step w s t) : Reached w t

/-- The steps from one network to another. -/
inductive Steps (w : Wire) : Net L → Net L → Prop where
  | none (s : Net L) : Steps w s s
  | more {s t u : Net L} (h : Step w s t) (l : Steps w t u) : Steps w s u

/-! ## Its messages are short -/

/-- What a message may be as long as: some batch that was certified, or a part with its path. -/
def Short (w : Wire) (s : Net L) (m : Msg L) : Prop :=
  (∃ b ∈ s.certified, m.len w ≤ w.times * L.batchLen b + w.beside) ∨ (∃ n ≤ s.certified.length, m.len w ≤ w.part + levels (parts w s.certified n) * w.digest + w.beside)

theorem step_short {w : Wire} {s t : Net L} (h : Step w s t) (known : ∀ n i, s.taking = some (n, i) → n ≤ s.certified.length) : ∀ m ∈ t.sent, Short w t m := by
  cases h with
  | certify b =>
    intro m mm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    rcases mm with rfl | rfl <;> exact .inl ⟨b, List.mem_cons_self, Nat.le_refl _⟩
  | follow b next =>
    have mem : b ∈ s.certified := List.mem_reverse.1 (List.mem_of_getElem? next)
    intro m mm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    rcases mm with rfl | rfl
    · exact .inl ⟨b, mem, Nat.le_add_left _ _⟩
    · exact .inl ⟨b, mem, Nat.le_refl _⟩
  | begin n ahead there =>
    intro m mm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    subst mm
    exact .inr ⟨n, there, Nat.le_add_left _ _⟩
  | part n i bytes now more short =>
    intro m mm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    refine .inr ⟨n, known n i now, ?_⟩
    rcases mm with rfl | rfl
    · exact Nat.le_add_left _ _
    · exact Nat.add_le_add_right (Nat.add_le_add_right short _) _
  | whole n now there => intro m mm; simp at mm

/-- What holds of every network that is reached: the node's state is the one after as many batches as it says, and what it is taking is there. -/
structure Good (s : Net L) : Prop where
  below : s.has ≤ s.certified.length
  state : s.state = L.after (s.certified.drop (s.certified.length - s.has))
  taking : ∀ n i, s.taking = some (n, i) → n ≤ s.certified.length

theorem drop_next {α : Type} {l : List α} {n : Nat} {b : α} (h : l.reverse[n]? = some b) : n < l.length ∧ l.drop (l.length - (n + 1)) = b :: l.drop (l.length - n) := by
  have lt : n < l.length := by simpa using (List.getElem?_eq_some_iff.1 h).1
  refine ⟨lt, ?_⟩
  rw [List.getElem?_reverse lt] at h
  obtain ⟨p, e⟩ := List.getElem?_eq_some_iff.1 h
  have a : l.length - (n + 1) = l.length - 1 - n := by omega
  rw [a, List.drop_eq_getElem_cons p, e]
  congr 2
  omega

theorem step_good {w : Wire} {s t : Net L} (g : Good s) (h : Step w s t) : Good t := by
  have grown : ∀ b n, n ≤ s.certified.length → (b :: s.certified).drop ((b :: s.certified).length - n) = s.certified.drop (s.certified.length - n) := by
    intro b n le
    have : (b :: s.certified).length - n = (s.certified.length - n) + 1 := by simp only [List.length_cons]; omega
    rw [this, List.drop_succ_cons]
  cases h with
  | certify b =>
    refine ⟨Nat.le_succ_of_le g.below, ?_, fun n i e => Nat.le_succ_of_le (g.taking n i e)⟩
    show s.state = _
    rw [grown b _ g.below, g.state]
  | follow b next =>
    obtain ⟨lt, e⟩ := drop_next next
    refine ⟨lt, ?_, g.taking⟩
    show L.run s.state b = _
    rw [e, g.state]
    rfl
  | begin n ahead there =>
    refine ⟨g.below, g.state, fun m i e => ?_⟩
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj e)
    exact there
  | part n i bytes now more short =>
    refine ⟨g.below, g.state, fun m j e => ?_⟩
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj e)
    exact g.taking _ i now
  | whole n now there => exact ⟨there, rfl, fun m i e => by simp at e⟩

theorem reached_good {w : Wire} {s : Net L} (r : Reached w s) : Good s := by
  induction r with
  | begun => exact ⟨Nat.le_refl _, rfl, fun _ _ e => by simp at e⟩
  | next _ h g => exact step_good g h

/-- **No message is as long as the ledger.** Whatever was certified so far, each message of the last step is as long as a certified batch, a fixed number of times, with a constant beside it; or as one part of a
state with its path. Of the state there is the logarithm of its length. -/
theorem every_message_is_short {w : Wire} {s : Net L} (r : Reached w s) : ∀ m ∈ s.sent, Short w s m := by
  cases r with
  | begun => intro m mm; simp at mm
  | next r h => exact step_short h (reached_good r).taking

/-- With batches of at most `most` bytes, and states that `2 ^ 64` parts are enough for, one limit is enough for every message for ever. -/
theorem within_the_limit {w : Wire} {s : Net L} (r : Reached w s) {most : Nat} (batches : ∀ b ∈ s.certified, L.batchLen b ≤ most)
    (states : ∀ n ≤ s.certified.length, parts w s.certified n < 2 ^ 64) : ∀ m ∈ s.sent, m.len w ≤ max (w.times * most) (w.part + 64 * w.digest) + w.beside := by
  intro m mm
  rcases every_message_is_short r m mm with ⟨b, mb, le⟩ | ⟨n, there, le⟩
  · refine Nat.le_trans le (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left _ (batches b mb)) (Nat.le_max_left _ _)) _)
  · refine Nat.le_trans le (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _) (Nat.le_max_right _ _)) _)
    show Nat.log2 _ + 1 ≤ 64
    by_cases z : parts w s.certified n = 0
    · rw [z]; decide
    · exact (Nat.log2_lt z).2 (states n there)

/-- **Whoever is away comes back**, by batches: from every network that is reached there are steps after which the node has the last state, and nothing more was certified for it. With
`every_message_is_short` each of them sends short messages alone. -/
theorem whoever_is_away_comes_back {w : Wire} {s : Net L} (r : Reached w s) :
    ∃ t, Steps w s t ∧ t.certified = s.certified ∧ t.has = s.certified.length ∧ t.state = L.after s.certified := by
  suffices h : ∀ k (s : Net L), Good s → s.certified.length - s.has = k → ∃ t, Steps w s t ∧ t.certified = s.certified ∧ t.has = s.certified.length ∧ t.state = L.after s.certified from
    h _ s (reached_good r) rfl
  intro k
  induction k with
  | zero =>
    intro s g e
    have all : s.has = s.certified.length := by have := g.below; omega
    exact ⟨s, .none s, rfl, all, by rw [g.state, all]; simp⟩
  | succ k ih =>
    intro s g e
    have lt : s.has < s.certified.reverse.length := by simp; omega
    have next : s.certified.reverse[s.has]? = some (s.certified.reverse[s.has]) := List.getElem?_eq_getElem lt
    have h := Step.follow (w := w) s _ next
    obtain ⟨t, l, a, b, c⟩ := ih _ (step_good g h) (by show s.certified.length - (s.has + 1) = k; omega)
    exact ⟨t, .more h l, a, b, c⟩

/-- **And by a whole state**, if one is there: a node that is behind takes the state after all that is certified, in as many steps as it has parts and two. -/
theorem a_whole_state_is_enough {w : Wire} {s : Net L} (behind : s.has < s.certified.length) :
    ∃ t, Steps w s t ∧ t.certified = s.certified ∧ t.has = s.certified.length ∧ t.state = L.after s.certified := by
  let n := s.certified.length
  have go : ∀ k i (s' : Net L), s'.certified = s.certified → s'.taking = some (n, i) → i + k = parts w s.certified n →
      ∃ t, Steps w s' t ∧ t.certified = s.certified ∧ t.has = n ∧ t.state = L.after s.certified := by
    intro k
    induction k with
    | zero =>
      intro i s' c now e
      refine ⟨_, .more (.whole s' n (by rw [now, c, ← e]; rfl) (by rw [c]; exact Nat.le_refl _)) (.none _), c, rfl, ?_⟩
      show L.after (s'.certified.drop (s'.certified.length - n)) = _
      rw [c]; simp [n]
    | succ k ih =>
      intro i s' c now e
      have h := Step.part (w := w) s' n i 0 now (by rw [c]; omega) (Nat.zero_le _)
      obtain ⟨t, l, rest⟩ := ih (i + 1) { s' with taking := some (n, i + 1), sent := [.askPart n i, .part n i 0 (levels (parts w s'.certified n))] } c rfl (by omega)
      exact ⟨t, .more h l, rest⟩
  obtain ⟨t, l, rest⟩ := go (parts w s.certified n) 0 { s with taking := some (n, 0), sent := [.askPart n 0] } rfl rfl (by omega)
  exact ⟨t, .more (.begin s n behind (Nat.le_refl _)) l, rest⟩

/-- A ledger to which each batch adds a byte. -/
def growing : Ledger := ⟨Nat, Unit, 0, fun s _ => s + 1, id, fun _ => 1⟩

/-- **A request with the state in it passes every limit**, though every batch is one byte long. The messages of the network above are shorter than one bound in the same ledger. -/
#tooth tooth_the_state_in_a_message : ∀ (w : Wire) (limit : Nat), ∃ s : Net growing, Reached w s ∧ limit < growing.stateLen (growing.after s.certified) ∧ ∀ b ∈ s.certified, growing.batchLen b ≤ 1 := by
  intro w limit
  have go : ∀ n, ∃ s : Net growing, Reached w s ∧ s.certified = List.replicate n () := by
    intro n
    induction n with
    | zero => exact ⟨_, .begun, rfl⟩
    | succ n ih =>
      obtain ⟨s, r, e⟩ := ih
      exact ⟨_, .next r (.certify s ()), by show () :: s.certified = _; rw [e]; rfl⟩
  have len : ∀ l : List growing.Batch, growing.after l = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => exact congrArg Nat.succ ih
  obtain ⟨s, r, e⟩ := go (limit + 1)
  refine ⟨s, r, ?_, fun _ _ => Nat.le_refl _⟩
  show limit < growing.after s.certified
  rw [len, e]
  exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (List.length_replicate).symm

/-! ## A part of a state under the signed root -/

section Parts

variable {Δ : Type} (node : Δ × Δ → Δ)

/-- The row over a row: the last of an odd one goes up as it is (`Parts::of`). -/
def up : List Δ → List Δ
  | a :: b :: l => node (a, b) :: up l
  | l => l

/-- The pairs that are hashed for the row over it. -/
def pairs : List Δ → List (Δ × Δ)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []

theorem up_length : ∀ l : List Δ, (up node l).length = (l.length + 1) / 2
  | [] => by simp [up]
  | [_] => by simp [up]
  | _ :: _ :: l => by simp only [up, List.length_cons, up_length l]; omega

/-- What is over a place: the hash of it and its neighbour, or itself where it is the last of an odd row. -/
theorem up_at : ∀ (l : List Δ) (i : Nat), i < l.length →
    (i % 2 = 0 ∧ i + 1 < l.length ∧ ∃ a b, l[i]? = some a ∧ (up node l)[i / 2]? = some (node (a, b)) ∧ (a, b) ∈ pairs l) ∨
    (i % 2 = 1 ∧ ∃ a b, l[i]? = some b ∧ (up node l)[i / 2]? = some (node (a, b)) ∧ (a, b) ∈ pairs l) ∨
    (i % 2 = 0 ∧ i + 1 = l.length ∧ (up node l)[i / 2]? = l[i]?)
  | [], i, h => by simp at h
  | [a], i, h => by
    have : i = 0 := by simpa using h
    subst this
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  | a :: b :: l, 0, _ => .inl ⟨rfl, by simp, a, b, rfl, rfl, List.mem_cons_self⟩
  | a :: b :: l, 1, _ => .inr (.inl ⟨rfl, a, b, rfl, rfl, List.mem_cons_self⟩)
  | a :: b :: l, i + 2, h => by
    have half : (i + 2) / 2 = i / 2 + 1 := by omega
    have odd : (i + 2) % 2 = i % 2 := by omega
    rw [half, odd]
    simp only [up, List.getElem?_cons_succ, pairs, List.length_cons]
    rcases up_at l i (by simpa using h) with ⟨e, lt, x, y, p, q, m⟩ | ⟨e, x, y, p, q, m⟩ | ⟨e, lt, q⟩
    · exact .inl ⟨e, by omega, x, y, p, q, List.mem_cons_of_mem _ m⟩
    · exact .inr (.inl ⟨e, x, y, p, q, List.mem_cons_of_mem _ m⟩)
    · exact .inr (.inr ⟨e, by omega, q⟩)

/-- The root over a row, and every pair that is hashed on the way. -/
inductive Top : List Δ → Δ → List (Δ × Δ) → Prop where
  | one (a : Δ) : Top [a] a []
  | more {l : List Δ} {r : Δ} {t : List (Δ × Δ)} (two : 2 ≤ l.length) (h : Top (up node l) r t) : Top l r (pairs l ++ t)

/-- The loop of `Whole::has`: from the digest `d` at place `i` of a row of `n` the path leads to `r`, by the pairs in the last argument. -/
inductive Shows : Nat → Nat → Δ → List Δ → Δ → List (Δ × Δ) → Prop where
  | top {n i : Nat} (d : Δ) (low : n ≤ 1) : Shows n i d [] d []
  | alone {n i : Nat} {d r : Δ} {p : List Δ} {t : List (Δ × Δ)} (two : 2 ≤ n) (even : i % 2 = 0) (last : n ≤ i + 1) (h : Shows ((n + 1) / 2) (i / 2) d p r t) : Shows n i d p r t
  | left {n i : Nat} {d o r : Δ} {p : List Δ} {t : List (Δ × Δ)} (two : 2 ≤ n) (even : i % 2 = 0) (more : i + 1 < n) (h : Shows ((n + 1) / 2) (i / 2) (node (d, o)) p r t) :
      Shows n i d (o :: p) r ((d, o) :: t)
  | right {n i : Nat} {d o r : Δ} {p : List Δ} {t : List (Δ × Δ)} (two : 2 ≤ n) (odd : i % 2 = 1) (h : Shows ((n + 1) / 2) (i / 2) (node (o, d)) p r t) :
      Shows n i d (o :: p) r ((o, d) :: t)

/-- Two different inputs with one digest, one from each list. -/
def Clash {α : Type} (H : α → Δ) (s t : List α) : Prop := ∃ x ∈ s, ∃ y ∈ t, x ≠ y ∧ H x = H y

theorem Clash.more {α : Type} {H : α → Δ} {s s' t t' : List α} (c : Clash H s t) (hs : ∀ x ∈ s, x ∈ s') (ht : ∀ x ∈ t, x ∈ t') : Clash H s' t' :=
  let ⟨x, mx, y, my, h⟩ := c
  ⟨x, hs x mx, y, ht y my, h⟩

theorem shown_is_there {n i : Nat} {d r : Δ} {p : List Δ} {t : List (Δ × Δ)} (s : Shows node n i d p r t) :
    ∀ (l : List Δ) (t' : List (Δ × Δ)), l.length = n → i < n → Top node l r t' → l[i]? = some d ∨ Clash node t t' := by
  classical
  induction s with
  | top d low =>
    intro l t' len lt h
    cases h with
    | one =>
      have zero := Nat.lt_one_iff.1 (Nat.lt_of_lt_of_le lt low)
      subst zero
      exact .inl rfl
    | more two _ => omega
  | @alone n i d r p t two even last _ ih =>
    intro l t' len lt h
    cases h with
    | one => simp at len; omega
    | @more _ _ t'' two' h =>
      rcases ih _ _ (by rw [up_length, len]) (by omega) h with e | c
      · rcases up_at node l i (by omega) with ⟨_, lt', _⟩ | ⟨o, _⟩ | ⟨_, _, q⟩
        · omega
        · omega
        · exact .inl (q ▸ e)
      · exact .inr (c.more (fun _ m => m) fun _ m => List.mem_append_right _ m)
  | @left n i d o r p t two even more _ ih =>
    intro l t' len lt h
    cases h with
    | one => simp at len; omega
    | @more _ _ t'' two' h =>
      rcases ih _ _ (by rw [up_length, len]) (by omega) h with e | c
      · rcases up_at node l i (by omega) with ⟨_, _, a, b, q, u, m⟩ | ⟨o', _⟩ | ⟨_, l', _⟩
        · rw [u] at e
          have same := Option.some.inj e
          by_cases eq : (a, b) = (d, o)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
            exact .inl q
          · exact .inr ⟨(d, o), List.mem_cons_self, (a, b), List.mem_append_left _ m, fun h => eq h.symm, same.symm⟩
        · omega
        · omega
      · exact .inr (c.more (fun _ m => List.mem_cons_of_mem _ m) fun _ m => List.mem_append_right _ m)
  | @right n i d o r p t two odd _ ih =>
    intro l t' len lt h
    cases h with
    | one => simp at len; omega
    | @more _ _ t'' two' h =>
      rcases ih _ _ (by rw [up_length, len]) (by omega) h with e | c
      · rcases up_at node l i (by omega) with ⟨e', _⟩ | ⟨_, a, b, q, u, m⟩ | ⟨e', _⟩
        · omega
        · rw [u] at e
          have same := Option.some.inj e
          by_cases eq : (a, b) = (o, d)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
            exact .inl q
          · exact .inr ⟨(o, d), List.mem_cons_self, (a, b), List.mem_append_left _ m, fun h => eq h.symm, same.symm⟩
        · omega
      · exact .inr (c.more (fun _ m => List.mem_cons_of_mem _ m) fun _ m => List.mem_append_right _ m)

/-- **A part that its path shows is the state's part at that place**, whoever sent it. `parts` are the state's, whose root `r` the committee signed: each is hashed with its number. Otherwise two different
inputs of a hash with one digest are named, one of what was sent and one of the state's own. -/
theorem a_part_is_of_the_state {Part : Type} (leaf : Nat × Part → Δ) {parts : List Part} {i : Nat} {part : Part} {p : List Δ} {r : Δ} {t t' : List (Δ × Δ)}
    (signed : Top node (parts.mapIdx fun i x => leaf (i, x)) r t') (lt : i < parts.length) (shown : Shows node parts.length i (leaf (i, part)) p r t) :
    parts[i]? = some part ∨ Clash node t t' ∨ Clash leaf [(i, part)] (parts.mapIdx fun i x => (i, x)) := by
  classical
  rcases shown_is_there node shown _ _ (by simp) lt signed with e | c
  · rw [List.getElem?_mapIdx, List.getElem?_eq_getElem lt] at e
    have same : leaf (i, parts[i]) = leaf (i, part) := Option.some.inj e
    by_cases eq : parts[i] = part
    · exact .inl (by rw [List.getElem?_eq_getElem lt, eq])
    · refine .inr (.inr ⟨(i, part), List.mem_singleton.2 rfl, (i, parts[i]), ?_, fun h => eq (Prod.mk.inj h).2.symm, same.symm⟩)
      exact List.mem_mapIdx.2 ⟨i, lt, rfl⟩
  · exact .inr (.inl c)

end Parts

/-! ## The digest of the past -/

section Past

variable {Δ β : Type} (H : Δ × β → Δ) (genesis : Δ)

/-- `DeskState::made` after the batches `l`, the latest first: each is its header with its script. -/
def made : List β → Δ
  | [] => genesis
  | b :: l => H (made l, b)

/-- What was hashed for it. -/
def past : List β → List (Δ × β)
  | [] => []
  | b :: l => (made H genesis l, b) :: past l

/-- **With one digest of the past there is one past**, and so one state: it is a function of the past (`Ledger.after`). Otherwise two different inputs with one digest are named. -/
theorem one_history_one_state : ∀ {l l' : List β}, l.length = l'.length → made H genesis l = made H genesis l' → l = l' ∨ Clash H (past H genesis l) (past H genesis l')
  | [], [], _, _ => .inl rfl
  | b :: l, b' :: l', len, e => by
    classical
    by_cases eq : (made H genesis l, b) = (made H genesis l', b')
    · obtain ⟨m, rfl⟩ := Prod.mk.inj eq
      rcases one_history_one_state (by simpa using len) m with rfl | c
      · exact .inl rfl
      · exact .inr (c.more (fun _ m => List.mem_cons_of_mem _ m) fun _ m => List.mem_cons_of_mem _ m)
    · exact .inr ⟨_, List.mem_cons_self, _, List.mem_cons_self, eq, e⟩

end Past

/-! ## The certificates of the batches -/

section Certificates

/-- A node that takes batches by their certificates: how many batches there are, how many of them its state has, and of which it has the certificate. -/
structure Late where
  total : Nat
  has : Nat
  knows : Nat → Prop

/-- What it does. `back`: whether it asks for the certificates before those that it has (`Finals::fill`). -/
inductive Catch (back : Bool) : Late → Late → Prop where
  /-- It is shown a later certificate than all it has: the next one, or the last that L1 took (`Finals::show`). -/
  | later (s : Late) (m : Nat) (there : m < s.total) (new : ∀ k, s.knows k → k < m) : Catch back s { s with knows := fun k => s.knows k ∨ k = m }
  /-- The certificate before one that it has, which that one names. -/
  | before (s : Late) (k : Nat) (asks : back = true) (next : s.knows (k + 1)) : Catch back s { s with knows := fun j => s.knows j ∨ j = k }
  /-- It takes the next batch, whose certificate it has. -/
  | follow (s : Late) (there : s.has < s.total) (certified : s.knows s.has) : Catch back s { s with has := s.has + 1 }

inductive Catches (back : Bool) : Late → Late → Prop where
  | none (s : Late) : Catches back s s
  | more {s t u : Late} (h : Catch back s t) (l : Catches back t u) : Catches back s u

theorem Catches.trans {back : Bool} {s t u : Late} (a : Catches back s t) (b : Catches back t u) : Catches back s u := by
  induction a with
  | none => exact b
  | more h _ ih => exact .more h (ih b)

/-- From a certificate at `k + d` down to the one of number `k`, with nothing lost. -/
theorem down_to (d : Nat) : ∀ (s : Late) (k : Nat), s.knows (k + d) →
    ∃ t, Catches true s t ∧ t.total = s.total ∧ t.has = s.has ∧ t.knows k ∧ ∀ j, s.knows j → t.knows j := by
  induction d with
  | zero => exact fun s k h => ⟨s, .none s, rfl, rfl, h, fun _ h => h⟩
  | succ d ih =>
    intro s k h
    obtain ⟨t, l, a, b, c, keeps⟩ := ih { s with knows := fun j => s.knows j ∨ j = k + d } k (.inr rfl)
    exact ⟨t, .more (.before s (k + d) rfl h) l, a, b, c, fun j h => keeps j (.inl h)⟩

/-- **Whoever is away comes back, also past certificates it never saw**: whatever certificates a node has and wherever its state is, there are steps after which it has the state after the last batch, each batch taken with its
certificate. -/
theorem whoever_jumped_comes_back : ∀ (s : Late), s.has ≤ s.total → ∃ t, Catches true s t ∧ t.total = s.total ∧ t.has = s.total := by
  classical
  suffices h : ∀ k (s : Late), s.has ≤ s.total → s.total - s.has = k → ∃ t, Catches true s t ∧ t.total = s.total ∧ t.has = s.total from fun s le => h _ s le rfl
  intro k
  induction k with
  | zero => exact fun s le e => ⟨s, .none s, rfl, by omega⟩
  | succ k ih =>
    intro s le e
    -- It gets the certificate of its next batch: from one that it has further on, or from the last there is.
    have gets : ∃ t, Catches true s t ∧ t.total = s.total ∧ t.has = s.has ∧ t.knows s.has := by
      by_cases far : ∃ d, s.knows (s.has + d)
      · obtain ⟨d, h⟩ := far
        obtain ⟨t, l, a, b, c, _⟩ := down_to d s s.has h
        exact ⟨t, l, a, b, c⟩
      · have new : ∀ j, s.knows j → j < s.total - 1 := fun j h => by
          have : ¬ s.has ≤ j := fun le => far ⟨j - s.has, by rwa [Nat.add_sub_cancel' le]⟩
          omega
        have last : s.total - 1 = s.has + (s.total - 1 - s.has) := by omega
        obtain ⟨t, l, a, b, c, _⟩ := down_to (s.total - 1 - s.has) { s with knows := fun j => s.knows j ∨ j = s.total - 1 } s.has (.inr last.symm)
        exact ⟨t, .more (.later s _ (by omega) new) l, a, b, c⟩
    obtain ⟨t, l, a, b, c⟩ := gets
    have step : Catch true t { t with has := t.has + 1 } := .follow t (by omega) (by rw [b]; exact c)
    obtain ⟨u, l', a', b'⟩ := ih { t with has := t.has + 1 } (by show t.has + 1 ≤ t.total; omega) (by show t.total - (t.has + 1) = k; omega)
    exact ⟨u, l.trans (.more step l'), a'.trans a, b'.trans a⟩

/-- **A node that went past the certificate of its next batch, and asks for none before those it has, stays where it is** whatever it is shown from then on. That was `solana-squared-node` until 2026-12-24. -/
#tooth tooth_no_way_back : ∀ (s t : Late), Catches false s t → ¬ s.knows s.has → (∃ m, s.has < m ∧ s.knows m) → t.has = s.has := by
  intro s t l
  induction l with
  | none => exact fun _ _ => rfl
  | more h _ ih =>
    intro lacks past
    obtain ⟨m, lt, h'⟩ := past
    cases h with
    | later n there new =>
      have := new m h'
      exact ih (fun e => e.elim lacks (fun e => by dsimp only at e; omega)) ⟨m, lt, .inl h'⟩
    | before k asks _ => cases asks
    | follow there certified => exact absurd certified lacks

/-- **What a certified statement names, and that names, and so on, is what was certified.** `true_` are the certified statements by their numbers and `given` what somebody sends, each with the name of the one before it. They end
in one that the node knows to be certified. Then they are the same down to the first, or two different statements with one name are given. Nobody's stakes are in this. -/
theorem certified_from_the_last_down {Δ St : Type} (name : St → Δ) (before : St → Δ) {true_ given : Nat → St} {last : Nat}
    (chain : ∀ k < last, before (true_ (k + 1)) = name (true_ k)) (shown : ∀ k < last, before (given (k + 1)) = name (given k)) (known : given last = true_ last) :
    (∀ k ≤ last, given k = true_ k) ∨ ∃ k < last, given k ≠ true_ k ∧ name (given k) = name (true_ k) := by
  classical
  induction last with
  | zero => exact .inl fun k le => by rw [Nat.le_zero.1 le]; exact known
  | succ n ih =>
    have named : name (given n) = name (true_ n) := by rw [← shown n (Nat.lt_succ_self n), ← chain n (Nat.lt_succ_self n), known]
    by_cases same : given n = true_ n
    · rcases ih (fun k lt => chain k (Nat.lt_succ_of_lt lt)) (fun k lt => shown k (Nat.lt_succ_of_lt lt)) same with all | ⟨k, lt, c⟩
      · refine .inl fun k le => ?_
        rcases Nat.lt_or_eq_of_le le with lt | rfl
        · exact all k (Nat.le_of_lt_succ lt)
        · exact known
      · exact .inr ⟨k, Nat.lt_succ_of_lt lt, c⟩
    · exact .inr ⟨n, Nat.lt_succ_self n, same, named⟩

end Certificates

#assert_std_axioms whoever_jumped_comes_back certified_from_the_last_down every_message_is_short within_the_limit whoever_is_away_comes_back a_whole_state_is_enough a_part_is_of_the_state one_history_one_state

end PanZk.Zkvm.BoundedMessages
