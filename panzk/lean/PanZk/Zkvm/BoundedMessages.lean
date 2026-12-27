-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Message bounds and recovery by batches or state parts

A ledger's state grows for as long as the network lives. If a message that a node has to send to go on had the state in it, the network would stop by itself on the day the state no longer fits the
peers' limit. This is the protocol by which it does not (`solana-squared-node`: `again.rs`, `core/states.rs`, `core/observer.rs`), as small as it can be said.

The committee certifies batches one after another. A node has the state after some of them (`Net.has`). It asks for the next batch and makes the state after it from the one it has, by the batch
(`Msg.batch`); or it takes the state after a certain batch in parts of one size, each with a path under the root that the committee signed (`Msg.part`).

* `every_message_is_short`: in every network that is reached, a message is as long as the batch it is about, with a constant beside it, or as a part with its path. No term of the bound is the state's.
* `whoever_is_away_comes_back`: from every network that is reached, a node that is behind comes to the last state by steps that each send one such message.
* `a_whole_state_is_enough`: given a length-preserving state codec, the indexed parts assemble and decode in exactly two steps more than the part count.
* `reached_good`: whatever a node installs along any run is the certified state, by the bytes that the parts brought alone.
* `tooth_the_state_in_a_message`: a protocol whose request has the state after the batch in it passes every limit, in a ledger to which each batch adds one byte.
* `a_part_is_of_the_state`: a part that its path shows under the root is the part of the signed state at that place, or two different inputs of the hash are named that have one digest.
* `one_history_one_state`: nodes at the same height whose states have the same digest of the past (`DeskState::made`) made the same batches, or such two inputs are named. So what a stranger says of a batch is good when the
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
  | part (n i : Nat) (bytes : List UInt8) (path : Nat)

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
  | .part _ _ bytes path => bytes.length + path * w.digest + w.beside

/-- Levels over `n` parts. -/
def levels : Nat → Nat := fun n => Nat.log2 n + 1

/-- A network as far as sizes go: the certified batches, the latest first; one node, by how many of them its state has and what that state is; which parts of which state it has; and the messages of the last step. -/
structure Net (L : Ledger) where
  certified : List L.Batch
  has : Nat
  state : L.State
  taking : Option (Nat × Nat)
  sent : List (Msg L)
  buffer : List UInt8

/-- A state encoding whose length is the one charged to the wire. -/
structure Codec (L : Ledger) where
  encode : L.State → List UInt8
  decode : List UInt8 → Option L.State
  size : ∀ x, (encode x).length = L.stateLen x
  back : ∀ x, decode (encode x) = some x

/-- How many parts the state after the first `n` batches has. -/
def parts (w : Wire) (c : List L.Batch) (n : Nat) : Nat := (L.stateLen (L.after (c.drop (c.length - n))) + w.part - 1) / w.part

inductive Step (w : Wire) (codec : Codec L) : Net L → Net L → Prop where
  /-- The committee certifies one more. -/
  | certify (s : Net L) (b : L.Batch) : Step w codec s { s with certified := b :: s.certified, sent := [.certify b, .batch s.certified.length b] }
  /-- The node takes the batch after its state and runs it. -/
  | follow (s : Net L) (b : L.Batch) (next : s.certified.reverse[s.has]? = some b) :
      Step w codec s { s with has := s.has + 1, state := L.run s.state b, sent := [.askBatch s.has, .batch s.has b] }
  /-- It begins to take the state after the first `n`. -/
  | begin (s : Net L) (n : Nat) (ahead : s.has < n) (there : n ≤ s.certified.length) : Step w codec s { s with taking := some (n, 0), sent := [.askPart n 0], buffer := [] }
  /-- Accept the indexed slice of the certified encoding, in order. -/
  | part (s : Net L) (n i : Nat) (bytes : List UInt8)
      (now : s.taking = some (n, i)) (more : i < parts w s.certified n)
      (payload : bytes = ((codec.encode (L.after (s.certified.drop (s.certified.length - n)))).drop (i * w.part)).take w.part) :
      Step w codec s { s with taking := some (n, i + 1), buffer := s.buffer ++ bytes, sent := [.askPart n i, .part n i bytes (levels (parts w s.certified n))] }
  /-- It has all the parts. It installs what the bytes it has decode to, and compares them with nothing else. -/
  | whole (s : Net L) (n : Nat) (x : L.State) (now : s.taking = some (n, parts w s.certified n))
      (read : codec.decode s.buffer = some x) :
      Step w codec s { s with has := n, state := x, taking := none, sent := [] }

/-- A zero-byte response cannot advance a transfer, even at the last index.
An empty state has no part transitions at all. -/
#tooth tooth_empty_part_refused : ∀ {w : Wire} {codec : Codec L} {s t : Net L} {n i path : Nat},
    Step w codec s t → Msg.part n i [] path ∉ t.sent := by
  intro w codec s t n i path step
  cases step with
  | part n' i' bytes now more payload =>
    have enough := (Nat.le_div_iff_mul_le w.part_pos).1 (show i' + 1 ≤ parts w s.certified n' from more)
    rw [Nat.succ_mul] at enough
    have pos := w.part_pos
    have nonempty : bytes ≠ [] := by
      intro e
      have h := congrArg List.length (e.symm.trans payload)
      rw [List.length_nil, List.length_take, List.length_drop, codec.size] at h
      omega
    simp [Ne.symm nonempty]
  | _ => simp

inductive Reached (w : Wire) (codec : Codec L) : Net L → Prop where
  | begun : Reached w codec ⟨[], 0, L.genesis, none, [], []⟩
  | next {s t : Net L} (r : Reached w codec s) (h : Step w codec s t) : Reached w codec t

/-- The steps from one network to another. -/
inductive Steps (w : Wire) (codec : Codec L) : Nat → Net L → Net L → Prop where
  | none (s : Net L) : Steps w codec 0 s s
  | more {k : Nat} {s t u : Net L} (h : Step w codec s t) (l : Steps w codec k t u) : Steps w codec (k + 1) s u

/-! ## Its messages are short -/

/-- What a message may be as long as: some batch that was certified, or a part with its path. -/
def Short (w : Wire) (s : Net L) (m : Msg L) : Prop :=
  (∃ b ∈ s.certified, m.len w ≤ w.times * L.batchLen b + w.beside) ∨ (∃ n ≤ s.certified.length, m.len w ≤ w.part + levels (parts w s.certified n) * w.digest + w.beside)

theorem step_short {w : Wire} {codec : Codec L} {s t : Net L} (h : Step w codec s t) (known : ∀ n i, s.taking = some (n, i) → n ≤ s.certified.length) : ∀ m ∈ t.sent, Short w t m := by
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
  | part n i bytes now more payload =>
    have short : bytes.length ≤ w.part := by rw [payload, List.length_take]; exact Nat.min_le_left _ _
    intro m mm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    refine .inr ⟨n, known n i now, ?_⟩
    rcases mm with rfl | rfl
    · exact Nat.le_add_left _ _
    · exact Nat.add_le_add_right (Nat.add_le_add_right short _) _
  | whole n x now read => intro m mm; simp at mm

/-- What holds of every network that is reached: the node's state is the one after as many batches as it says, and what it is taking is there. The bytes that it has are
the first parts of that state's encoding, in their order. -/
structure Good (w : Wire) (codec : Codec L) (s : Net L) : Prop where
  below : s.has ≤ s.certified.length
  state : s.state = L.after (s.certified.drop (s.certified.length - s.has))
  taking : ∀ n i, s.taking = some (n, i) → n ≤ s.certified.length
  buffer : ∀ n i, s.taking = some (n, i) → s.buffer = (codec.encode (L.after (s.certified.drop (s.certified.length - n)))).take (i * w.part)

/-- All the parts of an encoding are all of it. -/
theorem parts_cover (w : Wire) (codec : Codec L) (c : List L.Batch) (n : Nat) :
    (codec.encode (L.after (c.drop (c.length - n)))).take (parts w c n * w.part) = codec.encode (L.after (c.drop (c.length - n))) := by
  apply List.take_of_length_le
  rw [codec.size]
  have h := (Nat.div_lt_iff_lt_mul w.part_pos).1
    (Nat.lt_succ_self ((L.stateLen (L.after (c.drop (c.length - n))) + w.part - 1) / w.part))
  rw [Nat.succ_mul] at h
  unfold parts
  omega

theorem drop_next {α : Type} {l : List α} {n : Nat} {b : α} (h : l.reverse[n]? = some b) : n < l.length ∧ l.drop (l.length - (n + 1)) = b :: l.drop (l.length - n) := by
  have lt : n < l.length := by simpa using (List.getElem?_eq_some_iff.1 h).1
  refine ⟨lt, ?_⟩
  rw [List.getElem?_reverse lt] at h
  obtain ⟨p, e⟩ := List.getElem?_eq_some_iff.1 h
  have a : l.length - (n + 1) = l.length - 1 - n := by omega
  rw [a, List.drop_eq_getElem_cons p, e]
  congr 2
  omega

theorem step_good {w : Wire} {codec : Codec L} {s t : Net L} (g : Good w codec s) (h : Step w codec s t) : Good w codec t := by
  have grown : ∀ b n, n ≤ s.certified.length → (b :: s.certified).drop ((b :: s.certified).length - n) = s.certified.drop (s.certified.length - n) := by
    intro b n le
    have : (b :: s.certified).length - n = (s.certified.length - n) + 1 := by simp only [List.length_cons]; omega
    rw [this, List.drop_succ_cons]
  cases h with
  | certify b =>
    refine ⟨Nat.le_succ_of_le g.below, ?_, fun n i e => Nat.le_succ_of_le (g.taking n i e), fun n i e => ?_⟩
    · show s.state = _
      rw [grown b _ g.below, g.state]
    · show s.buffer = _
      rw [grown b n (g.taking n i e)]
      exact g.buffer n i e
  | follow b next =>
    obtain ⟨lt, e⟩ := drop_next next
    refine ⟨lt, ?_, g.taking, g.buffer⟩
    show L.run s.state b = _
    rw [e, g.state]
    rfl
  | begin n ahead there =>
    refine ⟨g.below, g.state, fun m i e => ?_, fun m i e => ?_⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj e)
      exact there
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      simp
  | part n i bytes now more payload =>
    refine ⟨g.below, g.state, fun m j e => ?_, fun m j e => ?_⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj e)
      exact g.taking _ i now
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      show s.buffer ++ bytes = _
      rw [g.buffer n i now, payload, Nat.succ_mul, List.take_add]
  | whole n x now read =>
    rw [g.buffer n _ now, parts_cover, codec.back] at read
    exact ⟨g.taking n _ now, (Option.some.inj read).symm, fun m i e => by simp at e, fun m i e => by simp at e⟩

/-- **Whatever a node installs is the certified state**: along every run, by batches and by parts in any order of the two, and with batches certified while the parts come. The step `whole` does not
compare the bytes with the state. It has them from the parts, each of which its path showed. -/
theorem reached_good {w : Wire} {codec : Codec L} {s : Net L} (r : Reached w codec s) : Good w codec s := by
  induction r with
  | begun => exact ⟨Nat.le_refl _, rfl, fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩
  | next _ h g => exact step_good g h

/-- **A bound by batch size or part size and path length.** Whatever was certified so far, each message of the last step is as long as a certified batch, a fixed number of times, with a constant beside it; or as one part of a
state with its path. Of the state there is the logarithm of its length. -/
theorem every_message_is_short {w : Wire} {codec : Codec L} {s : Net L} (r : Reached w codec s) : ∀ m ∈ s.sent, Short w s m := by
  cases r with
  | begun => intro m mm; simp at mm
  | next r h => exact step_short h (reached_good r).taking

/-- With batches of at most `most` bytes, and states that `2 ^ 64` parts are enough for, one limit is enough for every message for ever. -/
theorem within_the_limit {w : Wire} {codec : Codec L} {s : Net L} (r : Reached w codec s) {most : Nat} (batches : ∀ b ∈ s.certified, L.batchLen b ≤ most)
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
theorem whoever_is_away_comes_back {w : Wire} {codec : Codec L} {s : Net L} (r : Reached w codec s) :
    ∃ t, Steps w codec (s.certified.length - s.has) s t ∧ t.certified = s.certified ∧ t.has = s.certified.length ∧ t.state = L.after s.certified := by
  suffices h : ∀ k (s : Net L), Good w codec s → s.certified.length - s.has = k → ∃ t, Steps w codec k s t ∧ t.certified = s.certified ∧ t.has = s.certified.length ∧ t.state = L.after s.certified from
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
    have h := Step.follow (w := w) (codec := codec) s _ next
    obtain ⟨t, l, a, b, c⟩ := ih _ (step_good g h) (by show s.certified.length - (s.has + 1) = k; omega)
    exact ⟨t, .more h l, a, b, c⟩

/-- The receiver just after i parts. At zero it has only requested the state.
The message and buffer use the very same indexed slice. -/
def Net.receiving (s : Net L) (w : Wire) (data : List UInt8) (i : Nat) : Net L :=
  let n := s.certified.length
  let sent : List (Msg L) := match i with
    | 0 => [.askPart n 0]
    | j + 1 => [.askPart n j, .part n j ((data.drop (j * w.part)).take w.part) (levels (parts w s.certified n))]
  { s with taking := some (n, i), buffer := data.take (i * w.part), sent := sent }

/-- Count a sequence of consecutive transfers followed by one installation. -/
theorem Steps.through {w : Wire} {codec : Codec L} {k : Nat} {t : Net L} (stage : Nat → Net L)
    (pieces : ∀ i < k, Step w codec (stage i) (stage (i + 1))) (last : Step w codec (stage k) t) :
    Steps w codec (k + 1) (stage 0) t := by
  induction k generalizing stage with
  | zero => exact .more last (.none _)
  | succ k ih =>
    exact .more (pieces 0 (Nat.zero_lt_succ k))
      (ih (fun i => stage (i + 1)) (fun i hi => pieces (i + 1) (Nat.succ_lt_succ hi)) last)

/-- Begin, fetch each indexed slice once, then decode. The intermediate
networks expose each response, including the possibly short final part. -/
theorem a_whole_state_is_enough {w : Wire} {s : Net L} (codec : Codec L) (behind : s.has < s.certified.length) :
    let data := codec.encode (L.after s.certified)
    let count := parts w s.certified s.certified.length
    let stage := s.receiving w data
    ∃ t, Steps w codec (count + 2) s t ∧
      t.certified = s.certified ∧ t.has = s.certified.length ∧ t.state = L.after s.certified ∧
      t.buffer = data ∧ codec.decode t.buffer = some t.state ∧
      Step w codec s (stage 0) ∧ (∀ i < count, Step w codec (stage i) (stage (i + 1))) ∧
      (stage count).buffer = data ∧ Step w codec (stage count) t := by
  intro data count stage
  let n := s.certified.length
  have start : Step w codec s (stage 0) := by
    simpa [stage, Net.receiving] using Step.begin (w := w) (codec := codec) s n behind (Nat.le_refl _)
  have pieces : ∀ i < count, Step w codec (stage i) (stage (i + 1)) := by
    intro i hi
    let piece := (data.drop (i * w.part)).take w.part
    have h := Step.part (w := w) (codec := codec) (stage i) n i piece rfl hi
      (by change piece = ((codec.encode (L.after (s.certified.drop (s.certified.length - n)))).drop _).take _
          simp [n, piece, data])
    have join : data.take ((i + 1) * w.part) = data.take (i * w.part) ++ piece := by
      rw [Nat.succ_mul, List.take_add]
    simpa only [stage, Net.receiving, join, piece, n] using h
  have full : (stage count).buffer = data := by
    have h := parts_cover w codec s.certified n
    simpa [n, stage, Net.receiving, data, count] using h
  have read : codec.decode (stage count).buffer = some (L.after s.certified) := by
    rw [full]; exact codec.back _
  have finish := Step.whole (w := w) (codec := codec) (stage count) n _ rfl read
  exact ⟨_, .more start (.through stage pieces finish), rfl, rfl, rfl, full, read, start, pieces, full, finish⟩

/-- A ledger to which each batch adds a byte. -/
def growing : Ledger := ⟨Nat, Unit, 0, fun s _ => s + 1, id, fun _ => 1⟩

/-- Its state written as so many bytes. -/
def counted : Codec growing := ⟨fun n => List.replicate n 0, fun l => some l.length, fun _ => List.length_replicate, fun _ => congrArg some List.length_replicate⟩

/-- **The last step alone vouches for nothing**: a node whose buffer has a byte that no part brought installs a state that nobody certified. No run comes to such a buffer. -/
#tooth tooth_a_byte_of_nobodys : ∀ w : Wire, ∃ s t : Net growing, Step w counted s t ∧ t.certified = s.certified ∧ t.has = s.certified.length ∧
    t.state ≠ growing.after t.certified ∧ ¬ Reached w counted s := by
  intro w
  have one : parts (L := growing) w [()] 1 = 1 := by
    show (1 + w.part - 1) / w.part = 1
    rw [Nat.add_sub_cancel_left]
    exact Nat.div_self w.part_pos
  let s : Net growing := ⟨[()], 0, (0 : Nat), some (1, 1), [], [0, 0]⟩
  have now : s.taking = some (1, parts w s.certified 1) := congrArg (fun k => some (1, k)) one.symm
  have x : Step w counted s _ := .whole s 1 (2 : Nat) now rfl
  have wrong : (2 : Nat) ≠ growing.after [()] := fun e => absurd (show (2 : Nat) = 1 from e) (by decide)
  refine ⟨s, _, x, rfl, rfl, wrong, fun r => wrong ?_⟩
  exact (reached_good (.next r x)).state

/-- **A request with the state in it passes every limit**, though every batch is one byte long. The messages of the network above are shorter than one bound in the same ledger. -/
#tooth tooth_the_state_in_a_message : ∀ (w : Wire) (codec : Codec growing) (limit : Nat), ∃ s : Net growing, Reached w codec s ∧ limit < growing.stateLen (growing.after s.certified) ∧ ∀ b ∈ s.certified, growing.batchLen b ≤ 1 := by
  intro w codec limit
  have go : ∀ n, ∃ s : Net growing, Reached w codec s ∧ s.certified = List.replicate n () := by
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

/-- At a disputed leaf the signed row and the path both lead to the
same root. If the indexed digests differ, the disagreement must
already occur on a pair checked along the path. -/
theorem clash_of_disputed_row {l : List Δ} {i : Nat} {d r : Δ} {p : List Δ} {t t' : List (Δ × Δ)}
    (signed : Top node l r t') (lt : i < l.length) (shown : Shows node l.length i d p r t)
    (different : l[i]? ≠ some d) : Clash node t t' :=
  (shown_is_there node shown l t' rfl lt signed).resolve_left different

/-- **A part that its path shows is the state's part at that place**, whoever sent it. `parts` are the state's, whose root `r` the committee signed: each is hashed with its number. Otherwise two different
inputs of a hash with one digest are named, one of what was sent and one of the state's own. -/
theorem a_part_is_of_the_state {Part : Type} (leaf : Nat × Part → Δ) {parts : List Part} {i : Nat} {part : Part} {p : List Δ} {r : Δ} {t t' : List (Δ × Δ)}
    (signed : Top node (parts.mapIdx fun i x => leaf (i, x)) r t') (lt : i < parts.length) (shown : Shows node parts.length i (leaf (i, part)) p r t) :
    parts[i]? = some part ∨ Clash node t t' ∨ Clash leaf [(i, part)] (parts.mapIdx fun i x => (i, x)) := by
  classical
  let row := parts.mapIdx fun j x => leaf (j, x)
  by_cases e : row[i]? = some (leaf (i, part))
  · unfold row at e
    rw [List.getElem?_mapIdx, List.getElem?_eq_getElem lt] at e
    have same : leaf (i, parts[i]) = leaf (i, part) := Option.some.inj e
    by_cases eq : parts[i] = part
    · exact .inl (by rw [List.getElem?_eq_getElem lt, eq])
    · refine .inr (.inr ⟨(i, part), List.mem_singleton.2 rfl, (i, parts[i]), ?_, fun h => eq (Prod.mk.inj h).2.symm, same.symm⟩)
      exact List.mem_mapIdx.2 ⟨i, lt, rfl⟩
  · exact .inr (.inl (clash_of_disputed_row node (i := i) (p := p) (d := leaf (i, part)) signed (by simpa [row] using lt)
      (by simpa [row] using shown) e))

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

/-- **At equal heights one digest determines one past**, and so one state: it is a function of the past (`Ledger.after`). Otherwise two different inputs with one digest are named. -/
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

/-- Certificate acquisition and progress in the batch index. -/
theorem catches_total : ∀ (s : Late), s.has ≤ s.total → ∃ t, Catches true s t ∧ t.total = s.total ∧ t.has = s.total := by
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

/-- Certificate-only steps leave the state alone. A follow step runs the
certified batch at the current index. Histories have the latest batch first. -/
inductive Replay (hist : List L.Batch) : Late → L.State → Late → L.State → Prop where
  | done (s x) : Replay hist s x s x
  | wait {s t u x y} (step : Catch true s t) (same : t.has = s.has)
      (rest : Replay hist t x u y) : Replay hist s x u y
  | run {s t u x y b} (step : Catch true s t) (cert : s.knows s.has) (next : t.has = s.has + 1)
      (batch : hist.reverse[s.has]? = some b) (rest : Replay hist t (L.run x b) u y) : Replay hist s x u y

/-- Every replay preserves agreement with the ledger at the indicated height. -/
theorem Replay.value {s t : Late} {hist : List L.Batch} {x y : L.State}
    (r : Replay hist s x t y) (start : x = L.after (hist.drop (hist.length - s.has))) :
    y = L.after (hist.drop (hist.length - t.has)) := by
  induction r with
  | done => exact start
  | wait _ same _ ih => exact ih (by rw [same, start])
  | run _ _ next batch _ ih =>
    apply ih
    rw [next, (drop_next batch).2, Ledger.after, start]

theorem Catches.replay {s t : Late} (r : Catches true s t) (hist : List L.Batch) (len : hist.length = s.total) :
    Replay hist s (L.after (hist.drop (hist.length - s.has))) t (L.after (hist.drop (hist.length - t.has))) := by
  induction r with
  | none => exact .done _ _
  | @more s t u h _ ih =>
    cases h with
    | later m there new => exact .wait (.later _ m there new) rfl (ih len)
    | before k ask next => exact .wait (.before _ k ask next) rfl (ih len)
    | follow there cert =>
      have lt : s.has < hist.reverse.length := by rw [List.length_reverse, len]; exact there
      have next := List.getElem?_eq_getElem lt
      refine .run (.follow _ there cert) cert rfl next ?_
      have tail := ih len
      rw [show ({ s with has := s.has + 1 } : Late).has = s.has + 1 from rfl, (drop_next next).2] at tail
      exact tail

/-- From the state at the known height, certified replay reaches the actual
ledger value after all batches, including when certificates were skipped. -/
theorem whoever_jumped_comes_back (s : Late) (le : s.has ≤ s.total) (hist : List L.Batch)
    (len : hist.length = s.total) (x : L.State) (start : x = L.after (hist.drop (hist.length - s.has))) :
    ∃ t, Catches true s t ∧ t.total = s.total ∧ t.has = s.total ∧ Replay hist s x t (L.after hist) := by
  obtain ⟨t, path, total, last⟩ := catches_total s le
  have r := path.replay hist len
  rw [show hist.length - t.has = 0 by omega, List.drop_zero] at r
  exact ⟨t, path, total, last, start.symm ▸ r⟩

/-- A ledger whose batches differ in what they do. -/
def summing : Ledger := ⟨Nat, Nat, 0, fun s b => s + b, id, fun _ => 1⟩

/-- **To have counted every batch is not to have the state.** The node's count goes to the last batch by steps with certificates, which is all that `catches_total` says. Beside
that count stand any state for all it says, the first one included. A replay from the first state ends in the ledger's alone. -/
#tooth tooth_a_count_is_no_state : ∃ s t : Late, Catches true s t ∧ t.total = s.total ∧ t.has = s.total ∧
    Replay (L := summing) [(7 : Nat)] s (0 : Nat) t (7 : Nat) ∧
    ∀ y : Nat, y ≠ 7 → ¬ Replay (L := summing) [(7 : Nat)] s (0 : Nat) t y := by
  let s : Late := ⟨1, 0, fun k => k = 0⟩
  have step : Catch true s { s with has := s.has + 1 } := .follow s (Nat.zero_lt_one) rfl
  refine ⟨s, _, .more step (.none _), rfl, rfl, .run (b := (7 : Nat)) step rfl rfl rfl (.done _ _), fun y other r => other ?_⟩
  exact r.value rfl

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

#assert_std_axioms tooth_a_count_is_no_state parts_cover reached_good tooth_a_byte_of_nobodys Steps.through tooth_empty_part_refused Replay.value Catches.replay catches_total whoever_jumped_comes_back certified_from_the_last_down every_message_is_short within_the_limit whoever_is_away_comes_back a_whole_state_is_enough a_part_is_of_the_state one_history_one_state

end PanZk.Zkvm.BoundedMessages
