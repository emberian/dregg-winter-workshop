-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CommitteeHandover

/-!
# A committee's seat goes to whom its holder names

The ledger's state has the roster of every epoch. The holder of a seat signs a `Gift`: from the epoch `term` on the seat is that of another key, reached at another address. A batch brings it, and it is
taken two epochs ahead or not at all (`gives`; Rust `book::Seats::give`): the holder it goes by is the one of the epoch before `term`, and nobody has given the seat for `term` yet. The new holder has signed that it takes one, so
a seat goes to no key that nobody has, and no key sits twice.

* `the_next_roster_stands`: what batches of an epoch bring changes neither its roster nor the one after it. So members register their keys of the coming epoch under a roster that does not move.
* `a_seat_goes_by_its_holders_word`: where the rosters of two epochs that follow each other differ in a seat, its holder in the first signed that it goes to the holder in the second, who took it.
* `a_seat_stays`: so who signs no gift keeps the seat, whatever the operator and the other members do.
* `nobody_sits_twice`, `as_many_seats`: the committee's numbers stay those that the vault was opened with.
* `a_walk_names_each_roster`: whoever walks the entries from the first one, which is all that a wallet does, has for each epoch the root of the roster that the state has for it, as long as no roster has more corrupt
  members than it says. A list of keys with that root is that roster, or `root` has a collision that is shown (`the_roster_or_a_collision`).
-/

namespace PanZk.Zkvm.CommitteeSeats

open PanZk.Zkvm.FractalSolanaSquared PanZk.Zkvm.CommitteeHandover

set_option autoImplicit false

/-- Who has a seat: a key, and where its node is. -/
structure Holder where
  key : Nat
  at_ : Nat
  deriving DecidableEq

/-- "From the epoch `term` on the seat is `to`'s." -/
structure Gift where
  term : Nat
  seat : Nat
  to : Holder
  deriving DecidableEq

/-- The rosters by epoch. That of an epoch which nothing was said of is that of the epoch before. -/
abbrev Rosters := Nat → List Holder

/-- `signed k g`: there is a good signature of `g` by the key `k`. -/
abbrev Signed := Nat → Gift → Bool

/-- `took q`: `q.key` signed that it takes a seat at the address `q.at_`, whichever is given to it. -/
abbrev Took := Holder → Bool

variable (signed : Signed) (took : Took)

/-- Whether a batch of the epoch `now` takes the gift `g`. -/
def gives (now : Nat) (h : Rosters) (g : Gift) : Bool :=
  match (h (now + 1))[g.seat]?, (h (now + 2))[g.seat]? with
  | some a, some b =>
    decide (g.term = now + 2) && decide (a = b) && signed a.key g && took g.to && (decide (g.to.key = a.key) || decide (g.to.key ∉ (h (now + 2)).map Holder.key))
  | _, _ => false

/-- The rosters after it. -/
def take (now : Nat) (h : Rosters) (g : Gift) : Rosters := fun e => if gives signed took now h g ∧ now + 2 ≤ e then (h (now + 2)).set g.seat g.to else h e

/-- The rosters that batches lead to from the first one, `a`, each with the epoch of the last batch. -/
inductive Reached (a : List Holder) : Nat → Rosters → Prop where
  | opened : Reached a 0 fun _ => a
  | later {n m : Nat} {h : Rosters} : Reached a n h → n ≤ m → Reached a m h
  | gift {n : Nat} {h : Rosters} (g : Gift) : Reached a n h → Reached a n (take signed took n h g)

variable {signed} {took} {a : List Holder} {n : Nat} {h : Rosters}

/-- What a gift that is taken says. -/
theorem given {g : Gift} (t : gives signed took n h g = true) :
    ∃ p, (h (n + 1))[g.seat]? = some p ∧ (h (n + 2))[g.seat]? = some p ∧ g.term = n + 2 ∧ signed p.key g = true ∧ took g.to = true ∧
      (g.to.key = p.key ∨ g.to.key ∉ (h (n + 2)).map Holder.key) := by
  unfold gives at t
  split at t
  · rename_i p q hp hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
    obtain ⟨⟨⟨⟨t, rfl⟩, s⟩, s'⟩, k⟩ := t
    exact ⟨p, hp, hq, t, s, s', k⟩
  · cases t

/-- **What an epoch's batches bring leaves its roster and the next one as they are.** -/
theorem the_next_roster_stands (g : Gift) {e : Nat} (le : e ≤ n + 1) : take signed took n h g e = h e := by
  unfold take
  rw [ite_eq_right]
  rintro ⟨_, l⟩
  omega

/-- Nothing is said of the epochs after the next but one. -/
theorem flat (r : Reached signed took a n h) : ∀ e, n + 2 ≤ e → h e = h (n + 2) := by
  induction r with
  | opened => intro _ _; rfl
  | @later n m h _ le ih => intro e l; exact (ih e (by omega)).trans (ih (m + 2) (by omega)).symm
  | @gift n h g _ ih =>
    intro e l
    unfold take
    by_cases t : gives signed took n h g = true
    · rw [ite_eq_left ⟨t, l⟩, ite_eq_left ⟨t, Nat.le_refl _⟩]
    · rw [ite_eq_right (fun c => t c.1), ite_eq_right (fun c => t c.1), ih e l]

/-- **A seat goes by its holder's word**, and to somebody who took it. -/
theorem a_seat_goes_by_its_holders_word (r : Reached signed took a n h) : ∀ e i, (h (e + 1))[i]? ≠ (h e)[i]? →
    ∃ p q, (h e)[i]? = some p ∧ (h (e + 1))[i]? = some q ∧ signed p.key ⟨e + 1, i, q⟩ = true ∧ took q = true := by
  induction r with
  | opened => intro _ _ ne; exact absurd rfl ne
  | later _ _ ih => exact ih
  | @gift n h g r ih =>
    intro e i ne
    by_cases t : gives signed took n h g = true
    · obtain ⟨p, h₁, h₂, term, sp, sq, _⟩ := given t
      have low : ∀ x, x ≤ n + 1 → take signed took n h g x = h x := fun x l => the_next_roster_stands g l
      have high : ∀ x, n + 2 ≤ x → take signed took n h g x = (h (n + 2)).set g.seat g.to := fun x l => ite_eq_left ⟨t, l⟩
      rcases Nat.lt_trichotomy e (n + 1) with l | rfl | l
      · rw [low _ (by omega), low _ (by omega)] at ne ⊢
        exact ih e i ne
      · rw [low _ (Nat.le_refl _), high _ (Nat.le_refl _)] at ne ⊢
        by_cases s : g.seat = i
        · subst s
          have lt : g.seat < (h (n + 2)).length := (List.getElem?_eq_some_iff.1 h₂).1
          refine ⟨p, g.to, h₁, by rw [List.getElem?_set_self lt], ?_, ?_⟩
          · rw [show (⟨n + 1 + 1, g.seat, g.to⟩ : Gift) = g by cases g; simp_all]; exact sp
          · exact sq
        · rw [List.getElem?_set_ne s] at ne ⊢
          exact ih (n + 1) i ne
      · rw [high _ (by omega), high _ (by omega)] at ne
        exact absurd rfl ne
    · have same : take signed took n h g = h := funext fun x => ite_eq_right fun c => t c.1
      rw [same] at ne ⊢
      exact ih e i ne

/-- **Who gives nothing keeps the seat**, with the key and the address it has. -/
theorem a_seat_stays (r : Reached signed took a n h) {e i : Nat} {p : Holder} (sits : (h e)[i]? = some p) (mute : ∀ g, signed p.key g = false) : ∀ d, (h (e + d))[i]? = some p := by
  intro d
  induction d with
  | zero => exact sits
  | succ d ih =>
    by_cases ne : (h (e + d + 1))[i]? = (h (e + d))[i]?
    · exact ne.trans ih
    · obtain ⟨p', _, s, _, w, _⟩ := a_seat_goes_by_its_holders_word r _ _ ne
      rw [ih, Option.some.injEq] at s
      subst s
      rw [mute] at w
      cases w

/-- **There are as many seats in every epoch.** -/
theorem as_many_seats (r : Reached signed took a n h) : ∀ e, (h e).length = a.length := by
  induction r with
  | opened => intro _; rfl
  | later _ _ ih => exact ih
  | gift g _ ih =>
    intro e
    unfold take
    split
    · rw [List.length_set]; exact ih _
    · exact ih e

/-- A list without repetitions keeps none when a new element is put in. -/
theorem nodup_set {l : List Nat} (nd : l.Nodup) {i x : Nat} (new : x ∉ l) : (l.set i x).Nodup := by
  induction l generalizing i with
  | nil => exact nd
  | cons y l ih =>
    rw [List.nodup_cons] at nd
    rw [List.mem_cons, not_or] at new
    cases i with
    | zero => exact List.nodup_cons.2 ⟨new.2, nd.2⟩
    | succ i =>
      refine List.nodup_cons.2 ⟨fun m => ?_, ih nd.2 new.2⟩
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      · exact nd.1 m
      · exact new.1 rfl

/-- **No key has two seats of one epoch**: a quorum of seats is one of as many keys, as L1 counts them. -/
theorem nobody_sits_twice (once : (a.map Holder.key).Nodup) (r : Reached signed took a n h) : ∀ e, ((h e).map Holder.key).Nodup := by
  induction r with
  | opened => intro _; exact once
  | later _ _ ih => exact ih
  | @gift n h g _ ih =>
    intro e
    unfold take
    split
    · rename_i c
      obtain ⟨p, _, h₂, _, _, _, k⟩ := given c.1
      rw [List.map_set]
      rcases k with k | k
      · have lt : g.seat < (h (n + 2)).length := (List.getElem?_eq_some_iff.1 h₂).1
        have sits : ((h (n + 2)).map Holder.key)[g.seat]? = some g.to.key := by rw [List.getElem?_map, h₂, k]; rfl
        have : ((h (n + 2)).map Holder.key).set g.seat g.to.key = (h (n + 2)).map Holder.key := by
          apply List.ext_getElem?
          intro j
          by_cases s : g.seat = j
          · subst s
            rw [List.getElem?_set_self (by rw [List.length_map]; exact lt), sits]
          · rw [List.getElem?_set_ne s]
        rw [this]
        exact ih _
      · exact nodup_set (ih _) k
    · exact ih e

/-! ## Who walks the entries -/

/-- What an honest member signs of the next entry: the root of the roster that the state has for the epoch, and of an epoch that comes at once (Rust `terms::next_entry`, `Common::next_root`). -/
def SignsTheRoster (sig : SigView) (corrupt : CorruptView) (root : List Nat → Nat) (h : Rosters) : Prop :=
  ∀ e i e', i < e.committeeSize → corrupt e i = false → sig e i e' = true → e'.membersRoot = root ((h e'.epoch).map Holder.key)

/-- **A walk names each roster**: every entry of a walk from the first one has the root of the roster that the state has for its epoch. -/
theorem a_walk_names_each_roster {H : List Nat → Nat} {sig : SigView} {corrupt : CorruptView} {root : List Nat → Nat} (honest : SignsTheRoster sig corrupt root h) :
    ∀ {w : List HandoffEntry} {b : HandoffEntry}, Walk H sig b w → b.NumbersSound → RosterOk corrupt b → (∀ e ∈ w, RosterOk corrupt e) →
      ∀ e ∈ w, e.membersRoot = root ((h e.epoch).map Holder.key)
  | [], _, _, _, _, _ => fun _ m => nomatch m
  | x :: _, b, .cons f c rest, sound, ok, oks => by
    intro e m
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨i, lt, s, k⟩ := honest_in sound ok c
      exact honest b i _ lt k s
    · exact a_walk_names_each_roster honest rest f.2.2.2 (oks x List.mem_cons_self) (fun e m => oks e (List.mem_cons_of_mem _ m)) e m

/-- **The keys that a certificate comes with are the roster's**, or they and the roster are two lists of one root. -/
theorem the_roster_or_a_collision {root : List Nat → Nat} {e : HandoffEntry} {keys : List Nat} (named : e.membersRoot = root ((h e.epoch).map Holder.key)) (shown : root keys = e.membersRoot) :
    keys = (h e.epoch).map Holder.key ∨ (keys ≠ (h e.epoch).map Holder.key ∧ root keys = root ((h e.epoch).map Holder.key)) :=
  if q : keys = (h e.epoch).map Holder.key then .inl q else .inr ⟨q, shown.trans named⟩

/-! ## It happens -/

/-- **A seat can go, come back and go again**: of four seats the third goes in the first epoch's batches, and is the new holder's from the third epoch on. The second gift of it in that time says nothing. -/
theorem a_seat_goes : ∃ (signed : Signed) (took : Took) (h : Rosters),
    let a : List Holder := [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩]
    Reached signed took a 1 h ∧ h 0 = a ∧ h 1 = a ∧ h 2 = [⟨1, 0⟩, ⟨2, 0⟩, ⟨9, 5⟩, ⟨4, 0⟩] ∧ h 3 = a := by
  let a : List Holder := [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩]
  let yes : Signed := fun _ _ => true
  let some_ : Took := fun _ => true
  let one := take yes some_ 0 (fun _ => a) ⟨2, 2, ⟨9, 5⟩⟩
  let two := take yes some_ 0 one ⟨2, 2, ⟨8, 5⟩⟩
  let three := take yes some_ 1 two ⟨3, 2, ⟨3, 0⟩⟩
  exact ⟨yes, some_, three, .gift _ (.later (.gift _ (.gift _ .opened)) (by decide)), by decide, by decide, by decide, by decide⟩

#assert_std_axioms the_next_roster_stands a_seat_goes_by_its_holders_word a_seat_stays as_many_seats nobody_sits_twice a_walk_names_each_roster the_roster_or_a_collision a_seat_goes

end PanZk.Zkvm.CommitteeSeats
