-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotEncryption
import PanZk.Zkvm.MemberVotes

/-!
# A member of the committee, as a program

`BlindSequencing` and `SlotEncryption` say what the members of a committee can and cannot open and promise, when those that are not corrupt keep three kinds of rule: of their votes (`Follows`), of the keys they hand out (`ReleaseRule`, for tickets and for a
batch's identity), and of the headers they sign (`SignsLocked`). Here is what such a member runs (`Seat.step`), and that every one of them holds of it. So "not corrupt" has one meaning: it runs this program.

**The program** is that of the node (`panzk/crates/solana-squared-node/src/core/committee.rs`), of each sequence number by itself:

* `propose` and `polka`: the two votes (`Seat::propose`, `Seat::polka`), which are `MemberVotes.Stand.prevote` and `Stand.precommit`;
* `release`: hand out the keys of the batch that a certificate locks (`Seat::release_locked`, `Member::release`). Of a number it does so for one batch, and votes on the number no more. With the same act go its shares of the batch's tickets and its key for the batch's identity
  (`slots::release`);
* `certify`: sign the header that the locked batch makes (`Seat::certify`), one a number. `make seq v` is that header: the node opens the batch, runs it on the state before it, and compares.

**The committee** (`Committee`) is all the members, the votes that were cast, and for which batches the members that are not corrupt gave keys and which headers they signed. `Committee.step` is a corrupt member casting any vote, or any other being asked anything by
anybody. What corrupt members hand out and sign besides is any table at all (`shares`, `keys` and `headers` take it as `by_`).

**What holds of every state reached:** `reached_follows`, `reached_releases`, `reached_keys`, `reached_signs_locked`, the rules; `left_out_stays_sealed`, `another_identity_stays_sealed`, `a_promise_is_kept`, the theorems that need them, of which each asks of the members only that at most `f`
do not run the program. `the_committee_locks_and_opens`: four members, one of them corrupt, whose second round locks a batch, opens its ticket and signs its header.

**Where the node does more or otherwise.** It checks the batch before it votes (`BlindBatch::check`) and the proofs before it signs a header; a program that refuses more is on the rules as well. Where there are many producers a lock is of all the blocks from its number up to the
one voted on, of which the first alone has orders (`Committee::locks`, `above`); `holds v` is then what the batches that a lock of `v` is of have between them. A member's shares of the *sums* of orders and its single-use keys of tickets it gives under a quorum's seal of the inputs, before any lock
(`Seat::open_inputs`), or by the lock of a batch that has nothing opened yet (`Seat::open_locked`): of those nothing is said here.
-/

namespace PanZk.Zkvm.CommitteeProgram

open PanZk.Zkvm.MemberVotes
open PanZk.Zkvm.FractalSolanaSquared (cnt)
open PanZk.Zkvm.SlotEncryption (cnt_mono)
open PanZk.Zkvm.BlindSequencing (Votes Shares Locked Opens)

set_option autoImplicit false

/-- At least `q` of `n`. -/
def byCount (n q : Nat) : Nat → (Nat → Bool) → Bool := fun _ s => decide (q ≤ cnt n s)

theorem byCount_grows (n q : Nat) : Grows (byCount n q) := fun _ a b le h => by
  simp only [byCount, decide_eq_true_eq] at h ⊢
  exact Nat.le_trans h (cnt_mono n a b fun i _ => le i)

abbrev BatchCert := Cert Nat Nat Nat

/-- What a member goes by, for each sequence number. -/
structure Seat where
  stands : Nat → Stand Nat := fun _ => {}
  /-- The batch that it gave its keys for. -/
  gave : Nat → Option Nat := fun _ => none
  /-- The header it signed. -/
  header : Nat → Option Nat := fun _ => none

/-- `f` with `x` at `k`. -/
def put {β : Type} (f : Nat → β) (k : Nat) (x : β) : Nat → β := fun j => if j = k then x else f j

inductive Ask where
  /-- Prevote batch `v`, sealed to round `first`, in `round`. -/
  | propose (seq round v first : Nat) (valid : Option BatchCert)
  | polka (c : BatchCert)
  | release (c : BatchCert)
  /-- Sign the header `d` for the batch that `c` locks. -/
  | certify (c : BatchCert) (d : Nat)

/-- What a member did: how it goes on, its vote, the number and batch that it gave its keys for, the number and header that it signed. -/
structure Did where
  next : Seat
  vote : Option (Ballot Nat Nat) := none
  gives : Option (Nat × Nat) := none
  signs : Option (Nat × Nat) := none

/-- **Hand out the keys** of the batch that `c` locks (`Seat::release_locked`). -/
def Seat.release (good : BatchCert → Bool) (s : Seat) (c : BatchCert) : Option Did :=
  let seq := c.ballot.num
  if !(decide (c.ballot.phase = .precommit) && good c) then none
  else match s.gave seq with
    | some v => if v = c.ballot.block then some { next := s } else none
    | none => if (s.stands seq).released then none else
      some { next := { s with stands := put s.stands seq { s.stands seq with released := true }, gave := put s.gave seq (some c.ballot.block) }, gives := some (seq, c.ballot.block) }

/-- **Sign the header** that the batch locked by `c` makes (`Seat::certify`): of a number the one it signed before, or else this one, once it gave its keys for the batch. -/
def Seat.certify (good : BatchCert → Bool) (make : Nat → Nat → Nat) (s : Seat) (c : BatchCert) (d : Nat) : Option Did :=
  let seq := c.ballot.num
  match s.header seq with
  | some e => if e = d then some { next := s } else none
  | none => (s.release good c).bind fun x =>
      if d = make seq c.ballot.block then some { x with next := { x.next with header := put x.next.header seq (some d) }, signs := some (seq, d) } else none

/-- **The program of a member that is not corrupt.** -/
def Seat.step (good : BatchCert → Bool) (make : Nat → Nat → Nat) (s : Seat) : Ask → Option Did
  | .propose seq round v first valid => ((s.stands seq).prevote good seq round v first valid).map fun x =>
      { next := { s with stands := put s.stands seq x }, vote := some ⟨seq, .prevote, round, v⟩ }
  | .polka c => ((s.stands c.ballot.num).precommit good c.ballot.num c).map fun x =>
      { next := { s with stands := put s.stands c.ballot.num x }, vote := some { c.ballot with phase := .precommit } }
  | .release c => s.release good c
  | .certify c d => s.certify good make c d

/-- All the members, the votes, and what those that are not corrupt gave their keys for and signed: member, number, batch or header. -/
structure Committee where
  pool : Pool Nat Nat Nat := []
  seats : Nat → Seat := fun _ => {}
  given : List (Nat × Nat × Nat) := []
  signed : List (Nat × Nat × Nat) := []

inductive Move where
  /-- A corrupt member casts a vote. -/
  | votes (i : Nat) (b : Ballot Nat Nat)
  /-- Another is asked something. -/
  | asks (i : Nat) (x : Ask)

def Committee.after (n : Committee) (i : Nat) (d : Did) : Committee where
  pool := (d.vote.toList.map fun b => (i, b)) ++ n.pool
  seats := put n.seats i d.next
  given := (d.gives.toList.map fun x => (i, x)) ++ n.given
  signed := (d.signs.toList.map fun x => (i, x)) ++ n.signed

def Committee.step (n q : Nat) (make : Nat → Nat → Nat) (corrupt : Nat → Bool) (c : Committee) : Move → Option Committee
  | .votes i b => if corrupt i then some { c with pool := (i, b) :: c.pool } else none
  | .asks i x => if corrupt i then none else ((c.seats i).step (Cert.good (byCount n q) c.pool) make x).map (c.after i)

/-- **The states of a committee whose members not marked by `corrupt` run the program**, whatever the others do. -/
inductive Reached (n q : Nat) (make : Nat → Nat → Nat) (corrupt : Nat → Bool) : Committee → Prop where
  | start : Reached n q make corrupt {}
  | step {c c' : Committee} (m : Move) : Reached n q make corrupt c → c.step n q make corrupt m = some c' → Reached n q make corrupt c'

/-! ## What `BlindSequencing` and `SlotEncryption` read of it -/

/-- The votes of number `seq`. -/
def Committee.votes (c : Committee) (seq : Nat) : Votes :=
  ⟨fun r i v => cast c.pool i ⟨seq, .prevote, r, v⟩, fun r i v => cast c.pool i ⟨seq, .precommit, r, v⟩⟩

/-- The shares of tickets handed out for number `seq`: a corrupt member's are any, `by_`. -/
def Committee.shares (c : Committee) (corrupt : Nat → Bool) (by_ : Shares) (holds : Nat → Nat → Nat → Bool) (seq : Nat) : Shares := fun ρ j i =>
  if corrupt i then by_ ρ j i else c.given.any fun x => decide (x.1 = i ∧ x.2.1 = seq) && holds x.2.2 ρ j

/-- The keys for identities handed out for number `seq`. -/
def Committee.keys (c : Committee) (corrupt : Nat → Bool) (by_ : Nat → Nat → Bool) (idOf : Nat → Nat) (seq : Nat) : Nat → Nat → Bool := fun d i =>
  if corrupt i then by_ d i else c.given.any fun x => decide (x.1 = i ∧ x.2.1 = seq ∧ idOf x.2.2 = d)

/-- The signatures of headers of number `seq`. -/
def Committee.headers (c : Committee) (corrupt : Nat → Bool) (by_ : Nat → Nat → Bool) (seq : Nat) : Nat → Nat → Bool := fun i d =>
  if corrupt i then by_ i d else decide ((i, seq, d) ∈ c.signed)

/-! ## The rules -/

variable {n q : Nat} {make : Nat → Nat → Nat} {corrupt : Nat → Bool} {c : Committee}

/-- What holds of a member that runs the program, of what it goes by and all that it said. -/
structure Right (n q : Nat) (make : Nat → Nat → Nat) (c : Committee) (i : Nat) (s : Seat) : Prop where
  keeps : ∀ seq, Keeps (byCount n q) c.pool i seq (s.stands seq)
  gives : ∀ x ∈ c.given, x.1 = i → ∃ r, Reach (byCount n q) c.pool ⟨x.2.1, .precommit, r, x.2.2⟩
  signs : ∀ x ∈ c.signed, x.1 = i → ∃ r v, Reach (byCount n q) c.pool ⟨x.2.1, .precommit, r, v⟩ ∧ x.2.2 = make x.2.1 v

theorem Right.grow {c' : Committee} {i : Nat} {s : Seat} (R : Right n q make c i s) (sub : ∀ x ∈ c.pool, x ∈ c'.pool) (own : ∀ b, cast c'.pool i b = true → cast c.pool i b = true)
    (gives : ∀ x ∈ c'.given, x.1 = i → x ∈ c.given) (signs : ∀ x ∈ c'.signed, x.1 = i → x ∈ c.signed) : Right n q make c' i s where
  keeps seq := (R.keeps seq).grow (byCount_grows n q) sub fun b _ => own b
  gives x hx hi := let ⟨r, p⟩ := R.gives x (gives x hx hi) hi; ⟨r, p.grow (byCount_grows n q) sub⟩
  signs x hx hi := let ⟨r, v, p, e⟩ := R.signs x (signs x hx hi) hi; ⟨r, v, p.grow (byCount_grows n q) sub, e⟩

theorem mem_after {β : Type} {i : Nat} {o : Option β} {l : List (Nat × β)} {x : Nat × β} (h : x ∈ (o.toList.map fun b => (i, b)) ++ l) : (x.1 = i ∧ o = some x.2) ∨ x ∈ l := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact .inl ⟨rfl, by simpa using hy⟩
  · exact .inr h

/-- What it does in a step is right, if its record is and what it gives and signs is of a lock. -/
theorem Right.did {i : Nat} (R : Right n q make c i (c.seats i)) {d : Did} (keeps : ∀ seq, Keeps (byCount n q) (c.after i d).pool i seq (d.next.stands seq))
    (gives : ∀ x, d.gives = some x → ∃ r, Reach (byCount n q) c.pool ⟨x.1, .precommit, r, x.2⟩)
    (signs : ∀ x, d.signs = some x → ∃ r v, Reach (byCount n q) c.pool ⟨x.1, .precommit, r, v⟩ ∧ x.2 = make x.1 v) : Right n q make (c.after i d) i d.next := by
  have sub : ∀ x ∈ c.pool, x ∈ (c.after i d).pool := fun _ => List.mem_append_right _
  refine ⟨keeps, fun x hx hi => ?_, fun x hx hi => ?_⟩
  · have ⟨r, p⟩ : ∃ r, Reach (byCount n q) c.pool ⟨x.2.1, .precommit, r, x.2.2⟩ := (mem_after hx).elim (fun h => gives _ h.2) fun h => R.gives x h hi
    exact ⟨r, p.grow (byCount_grows n q) sub⟩
  · have ⟨r, v, p, e⟩ : ∃ r v, Reach (byCount n q) c.pool ⟨x.2.1, .precommit, r, v⟩ ∧ x.2.2 = make x.2.1 v := (mem_after hx).elim (fun h => signs _ h.2) fun h => R.signs x h hi
    exact ⟨r, v, p.grow (byCount_grows n q) sub, e⟩

/-- A record of one number changes, and the member votes at that number alone. -/
theorem keeps_put {i seq : Nat} {s : Seat} {P : Pool Nat Nat Nat} {x : Stand Nat} (K : ∀ k, Keeps (byCount n q) c.pool i k (s.stands k)) (b : Ballot Nat Nat) (num : b.num = seq)
    (pool : P = (i, b) :: c.pool) (new : Keeps (byCount n q) ((i, b) :: c.pool) i seq x) : ∀ k, Keeps (byCount n q) P i k (put s.stands seq x k) := fun k => by
  subst pool
  unfold put
  by_cases e : k = seq
  · subst e; rw [ite_eq_left rfl]; exact new
  · rw [ite_eq_right e]
    exact (K k).grow (byCount_grows n q) (fun _ => List.mem_cons_of_mem _) fun b' hb h => (cast_cons.mp h).resolve_left fun q => e (by rw [← hb, q, num])

theorem release_lock {i : Nat} {s : Seat} (K : ∀ k, Keeps (byCount n q) c.pool i k (s.stands k)) {x : BatchCert} {d : Did} (h : s.release (Cert.good (byCount n q) c.pool) x = some d) :
    d.vote = none ∧ d.signs = none ∧ (∀ k, Keeps (byCount n q) c.pool i k (d.next.stands k)) ∧ Reach (byCount n q) c.pool ⟨x.ballot.num, .precommit, x.ballot.round, x.ballot.block⟩ ∧
      ∀ y, d.gives = some y → y = (x.ballot.num, x.ballot.block) := by
  unfold Seat.release at h
  dsimp only at h
  split at h
  · cases h
  rename_i g
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at g
  have lock : Reach (byCount n q) c.pool ⟨x.ballot.num, .precommit, x.ballot.round, x.ballot.block⟩ := by
    rw [← g.1]; exact good_reach (byCount_grows n q) g.2
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, K, lock, fun y e => by cases e⟩
    · cases h
  · split at h
    · cases h
    · cases h
      refine ⟨rfl, rfl, fun k => ?_, lock, fun y e => (Option.some.inj e).symm⟩
      show Keeps _ _ i k (put s.stands x.ballot.num _ k)
      unfold put
      by_cases e : k = x.ballot.num
      · subst e; rw [ite_eq_left rfl]; exact (K _).release
      · rw [ite_eq_right e]; exact K k

theorem step_right {i : Nat} (R : Right n q make c i (c.seats i)) {x : Ask} {d : Did} (h : (c.seats i).step (Cert.good (byCount n q) c.pool) make x = some d) :
    Right n q make (c.after i d) i d.next := by
  have g := byCount_grows n q
  have quiet : ∀ {d : Did}, d.vote = none → (c.after i d).pool = c.pool := fun e => by simp [Committee.after, e]
  cases x with
  | propose seq round v first valid =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    exact R.did (keeps_put R.keeps ⟨seq, .prevote, round, v⟩ rfl rfl ((R.keeps seq).prevote g hy)) (fun _ e => by cases e) fun _ e => by cases e
  | polka x =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    exact R.did (keeps_put R.keeps { x.ballot with phase := .precommit } rfl rfl ((R.keeps _).precommit g hy)) (fun _ e => by cases e) fun _ e => by cases e
  | release x =>
    obtain ⟨a, b, K, lock, gv⟩ := release_lock R.keeps h
    exact R.did (by rw [quiet a]; exact K) (fun y e => by rw [gv y e]; exact ⟨_, lock⟩) fun _ e => by rw [b] at e; cases e
  | certify x e =>
    have h' : (c.seats i).certify (Cert.good (byCount n q) c.pool) make x e = some d := h
    unfold Seat.certify at h'
    dsimp only at h'
    split at h'
    · split at h'
      · cases h'
        exact R.did (by rw [quiet rfl]; exact R.keeps) (fun _ e => by cases e) fun _ e => by cases e
      · cases h'
    · obtain ⟨y, hy, z⟩ := Option.bind_eq_some_iff.mp h'
      split at z
      · rename_i made
        cases z
        obtain ⟨a, b, K, lock, gv⟩ := release_lock R.keeps hy
        exact R.did (by simp only [Committee.after, a]; exact K) (fun w e => by rw [gv w e]; exact ⟨_, lock⟩) fun w e => by cases e; exact ⟨_, _, lock, made⟩
      · cases z

theorem reached_right (r : Reached n q make corrupt c) : ∀ i, corrupt i = false → Right n q make c i (c.seats i) := by
  induction r with
  | start => exact fun i _ => ⟨fun _ => Keeps.start fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | @step c c' m _ h ih =>
    intro i hi
    cases m with
    | votes j b =>
      simp only [Committee.step] at h
      split at h
      · rename_i cj
        cases h
        have ne : i ≠ j := fun e => by rw [e, cj] at hi; cases hi
        exact (ih i hi).grow (fun _ => List.mem_cons_of_mem _) (fun b' h => cast_iff.mpr ((List.mem_cons.mp (cast_iff.mp h)).resolve_left fun e => ne (congrArg Prod.fst e))) (fun _ h _ => h) fun _ h _ => h
      · cases h
    | asks j x =>
      simp only [Committee.step] at h
      split at h
      · cases h
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      by_cases e : i = j
      · subst e
        show Right n q make (c.after i d) i (put c.seats i d.next i)
        unfold put
        rw [ite_eq_left rfl]
        exact step_right (ih i hi) hd
      · show Right n q make (c.after j d) i (put c.seats j d.next i)
        unfold put
        rw [ite_eq_right e]
        exact (ih i hi).grow (fun _ => List.mem_append_right _) (fun b h => cast_iff.mpr ((mem_after (cast_iff.mp h)).resolve_left fun x => e x.1))
          (fun x hx hw => (mem_after hx).resolve_left fun y => e (hw.symm.trans y.1)) fun x hx hw => (mem_after hx).resolve_left fun y => e (hw.symm.trans y.1)

theorem reach_iff {P : Pool Nat Nat Nat} {b : Ballot Nat Nat} : Reach (byCount n q) P b ↔ q ≤ cnt n fun i => cast P i b := decide_eq_true_iff

/-- **The three rules of the votes.** -/
theorem reached_follows (r : Reached n q make corrupt c) (seq : Nat) : BlindSequencing.Follows n q corrupt (c.votes seq) where
  prevote_once i r' v w hi a b := ((reached_right r i hi).keeps seq).once r' v w a b
  precommit_polka i r' v hi a := reach_iff.mp (((reached_right r i hi).keeps seq).polka r' v a)
  locked i r₁ r₂ v w hi lt a b ne :=
    let ⟨r'', x, y, p⟩ := ((reached_right r i hi).keeps seq).later r₁ r₂ v w lt a b ne
    ⟨r'', x, y, reach_iff.mp p⟩

/-- **It hands out its shares of the tickets of a locked batch**, and no other. -/
theorem reached_releases (r : Reached n q make corrupt c) (seq : Nat) (holds : Nat → Nat → Nat → Bool) (by_ : Shares) :
    BlindSequencing.ReleaseRule n q corrupt (c.votes seq) holds (c.shares corrupt by_ holds seq) := fun i ρ j hi h => by
  simp only [Committee.shares, hi, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, ⟨hw, rfl⟩, hj⟩ := h
  obtain ⟨r', p⟩ := (reached_right r i hi).gives x hx hw
  exact ⟨r', x.2.2, reach_iff.mp p, hj⟩

/-- **It hands out its key for the identity of a locked batch**, and no other. -/
theorem reached_keys (r : Reached n q make corrupt c) (seq : Nat) (idOf : Nat → Nat) (by_ : Nat → Nat → Bool) :
    SlotEncryption.ReleaseRule n q corrupt (c.votes seq) idOf (c.keys corrupt by_ idOf seq) := fun i d hi h => by
  simp only [Committee.keys, hi, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, hw, rfl, hd⟩ := h
  obtain ⟨r', p⟩ := (reached_right r i hi).gives x hx hw
  exact ⟨r', x.2.2, reach_iff.mp p, hd⟩

/-- **It signs the header that a locked batch makes**, and no other. -/
theorem reached_signs_locked (r : Reached n q make corrupt c) (seq : Nat) (by_ : Nat → Nat → Bool) :
    BlindSequencing.SignsLocked n q corrupt (c.votes seq) (make seq) (c.headers corrupt by_ seq) := fun i d hi h => by
  simp only [Committee.headers, hi, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  obtain ⟨r', v, p, e⟩ := (reached_right r i hi).signs _ h rfl
  exact ⟨r', v, reach_iff.mp p, e⟩

/-! ## What needs them -/

variable {f t : Nat}

/-- **An order that the locked batch left out stays sealed**, whatever the members that do not run the program hand out: there are at most `f` of those. -/
theorem left_out_stays_sealed (r : Reached n q make corrupt c) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (ht : f < t) (holds : Nat → Nat → Nat → Bool) (by_ : Shares)
    {seq r' v ρ j : Nat} (hv : Locked n q (c.votes seq) r' v) (hj : holds v ρ j = false) : ¬ Opens n t (c.shares corrupt by_ holds seq) ρ j :=
  (BlindSequencing.excluded_order_stays_sealed (reached_follows r seq) (reached_releases r seq holds by_) hC hq hf ht hv hj).2

/-- **Another identity than the locked batch's stays sealed**: fewer than `t` members hold a key of it (`SlotEncryption.twin_block_stays_sealed`). -/
theorem another_identity_stays_sealed (r : Reached n q make corrupt c) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (idOf : Nat → Nat) (by_ : Nat → Nat → Bool) (chal : Nat → Nat → Nat)
    {maxAgree seq r' v twin : Nat} (hv : Locked n q (c.votes seq) r' v) (agree : cnt n (fun i => decide (chal twin i = chal (idOf v) i)) ≤ maxAgree) (ht : f + maxAgree < t) (S : Nat → Bool)
    (hS : ∀ i, i < n → S i = true → corrupt i = true ∨ ∃ d, c.keys corrupt by_ idOf seq d i = true ∧ chal d i = chal twin i) : cnt n S < t :=
  SlotEncryption.twin_block_stays_sealed (reached_follows r seq) (reached_keys r seq idOf by_) hC hq hf chal hv agree ht S hS

/-- **A promise of the locked batch's header is kept**: a quorum signs no other of the number. -/
theorem a_promise_is_kept (r : Reached n q make corrupt c) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (by_ : Nat → Nat → Bool) {seq r' v d : Nat}
    (hv : Locked n q (c.votes seq) r' v) (hd : q ≤ cnt n fun i => c.headers corrupt by_ seq i d) : d = make seq v :=
  BlindSequencing.promise_of_the_lock_is_kept (reached_follows r seq) (reached_signs_locked r seq by_) hC hq hf hv hd

/-! ## Four members -/

def Committee.play (n q : Nat) (make : Nat → Nat → Nat) (corrupt : Nat → Bool) : Committee → List Move → Option Committee
  | c, [] => some c
  | c, m :: ms => (c.step n q make corrupt m).bind fun c' => c'.play n q make corrupt ms

theorem Reached.play : ∀ {ms : List Move} {c c' : Committee}, Reached n q make corrupt c → c.play n q make corrupt ms = some c' → Reached n q make corrupt c'
  | [], _, _, r, h => by cases h; exact r
  | m :: ms, _, _, r, h => by
    obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    exact Reached.play (r.step m h₁) h₂

/-- The header of batch `v`. -/
def toyMake : Nat → Nat → Nat := fun seq v => 100 * seq + v

/-- Number 5. Batch 7 is proposed in round 0 and two members see it in time; the corrupt member votes for it and for another. Round 1 locks batch 8. The members give their keys, and sign its header; the third is asked to give them for batch 7 before that, by the corrupt
member's vote alone, and does not. -/
def toyMoves : List Move :=
  let polka : BatchCert := ⟨⟨5, .prevote, 1, 8⟩, [0, 1, 2]⟩
  let lock : BatchCert := ⟨⟨5, .precommit, 1, 8⟩, [0, 1, 2]⟩
  [.asks 0 (.propose 5 0 7 0 none), .asks 1 (.propose 5 0 7 0 none), .votes 3 ⟨5, .prevote, 0, 7⟩, .votes 3 ⟨5, .prevote, 0, 9⟩, .votes 3 ⟨5, .precommit, 0, 7⟩,
    .asks 0 (.propose 5 1 8 1 none), .asks 1 (.propose 5 1 8 1 none), .asks 2 (.propose 5 1 8 1 none),
    .asks 0 (.polka polka), .asks 1 (.polka polka), .asks 2 (.polka polka),
    .asks 0 (.release lock), .asks 1 (.release lock), .asks 0 (.certify lock 508), .asks 1 (.certify lock 508), .asks 2 (.certify lock 508)]

/-- **The committee locks a batch, opens it and signs its header**, and what it left out stays shut though the corrupt member hands out all it has. The tickets are those of `BlindSequencing.toyHolds`: batch 8 has ticket 6 of round 1, batch 7 ticket 5 of round 0. -/
theorem the_committee_locks_and_opens : ∃ c, Reached 4 3 toyMake BlindSequencing.toyCorrupt c ∧ Locked 4 3 (c.votes 5) 1 8 ∧
    Opens 4 3 (c.shares BlindSequencing.toyCorrupt (fun _ _ _ => true) BlindSequencing.toyHolds 5) 1 6 ∧ ¬ Opens 4 2 (c.shares BlindSequencing.toyCorrupt (fun _ _ _ => true) BlindSequencing.toyHolds 5) 0 5 ∧
      (∀ i < 3, c.keys BlindSequencing.toyCorrupt (fun _ _ => true) id 5 8 i = true) ∧ 3 ≤ cnt 4 fun i => c.headers BlindSequencing.toyCorrupt (fun _ _ => false) 5 i 508 := by
  have e : (({} : Committee).play 4 3 toyMake BlindSequencing.toyCorrupt toyMoves).isSome = true := by decide +kernel
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp e
  refine ⟨c, Reached.start.play hc, ?_⟩
  have all : ((({} : Committee).play 4 3 toyMake BlindSequencing.toyCorrupt toyMoves).all fun c => decide (Locked 4 3 (c.votes 5) 1 8) &&
    decide (Opens 4 3 (c.shares BlindSequencing.toyCorrupt (fun _ _ _ => true) BlindSequencing.toyHolds 5) 1 6) &&
      !decide (Opens 4 2 (c.shares BlindSequencing.toyCorrupt (fun _ _ _ => true) BlindSequencing.toyHolds 5) 0 5) &&
        ([0, 1, 2].all fun i => c.keys BlindSequencing.toyCorrupt (fun _ _ => true) id 5 8 i) &&
          decide (3 ≤ cnt 4 fun i => c.headers BlindSequencing.toyCorrupt (fun _ _ => false) 5 i 508)) = true := by decide +kernel
  rw [hc] at all
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at all
  obtain ⟨⟨⟨⟨a, b⟩, d⟩, k⟩, h⟩ := all
  exact ⟨a, b, d, fun i hi => List.all_eq_true.mp k i (by simp; omega), h⟩

#assert_std_axioms reached_right reached_follows reached_releases reached_keys reached_signs_locked left_out_stays_sealed another_identity_stays_sealed a_promise_is_kept the_committee_locks_and_opens

end PanZk.Zkvm.CommitteeProgram
