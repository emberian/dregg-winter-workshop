-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CommitteeSeats
import PanZk.Zkvm.SignsOnce

/-!
# How a member hands its committee over, as a program

At the end of an epoch the members that leave sign the next entry. `CommitteeSeats.a_walk_names_each_roster` asks of those that are not corrupt that the entry has the root of the roster that the ledger has for its epoch (`SignsTheRoster`), and
`FractalSolanaSquared.handoff_chain_from_anchor_unique` that each signs one entry after its own (`HonestOnce`). Here is what such a member runs, and that both hold of it.

**The program** (`Handover.close`) is that of the node, `panzk/crates/solana-squared-node/src/core/committee.rs`, `Seat::close`: once the ledger is as far as the epoch that ends, so that the roster of the next one does not move any more (`core.rs`, `Common::roster_of`), the
next entry is a function of what L1 and the ledger have (`dueEntry`; `terms.rs`, `Terms::due`, `next_entry`). The member writes that entry down for its instance and epoch, and then signs it; where it has written another it signs none (`handover.rs`, `Closed::close`).

**The states** (`Handover.Reached`): the rosters go on by gifts and by epochs as `CommitteeSeats.Reached` has it, and any member that is not corrupt is asked at any time, with anything for what L1 has.

* `reached_signs_the_roster`: `SignsTheRoster` of the rosters at any later time too, for a gift changes none of an epoch that has begun or comes next.
* `reached_signs_one_entry`: `HonestOnce` of signatures of which none is forged: each that verifies for a member that is not corrupt, of an entry that follows its own, that member made.
* `tooth_a_key_of_two_epochs`: of two entries that do not follow the same one a member does sign both, when it has a seat in two epochs. A rule that asked for one entry of all would be broken by every member that stays.
* `the_members_hand_over`: four members, one of them corrupt, of whom one gave its seat away in the first epoch; three sign the entry of the next epoch, by whose roster its seat is another's.

**What is not this program.** `solana_squared_node`'s command that closes an epoch while the node is down (`handover.rs`, `close`) signs the entry that its operator hands it, when it follows and L1 is done with the epoch. It writes it down first, so `HonestOnce` holds of it too. Its
members' root is whatever the operator says: a member whose operator runs it with another roster's root does not keep `SignsTheRoster`.
-/

namespace PanZk.Zkvm.CommitteeHandoverProgram

open PanZk.Zkvm.FractalSolanaSquared
open PanZk.Zkvm.CommitteeSeats (Holder Gift Rosters Took SignsTheRoster)
open PanZk.Zkvm.SignsOnce (Record One said write)

set_option autoImplicit false

/-- **The entry after `now`** (`terms.rs`, `next_entry`), when `trail` is what L1 has for its last settled batch and the ledger has the rosters `h`. -/
def dueEntry (H root : List Nat → Nat) (h : Rosters) (now : HandoffEntry) (trail : Nat) : HandoffEntry :=
  { now with epoch := now.epoch + 1, prevEntryDigest := H now.signedBytes, prevClosingBatchDigest := trail, membersRoot := root ((h (now.epoch + 1)).map Holder.key) }

/-- The ledger's epoch and rosters, what the members wrote down (each for its seat, and for the instance and the epoch that ends), and what they signed: the entry whose roster the member is of, its seat, and the entry it signed. -/
structure Handover where
  epoch : Nat
  rosters : Rosters
  closed : Record (Nat × Nat × Nat) HandoffEntry
  signed : List (HandoffEntry × Nat × HandoffEntry)

/-- Where the entry `next` is written down by the member in seat `i`: under the epoch that it ends. -/
def place (x : Nat × HandoffEntry) : Nat × Nat × Nat := (x.1, x.2.instanceId, x.2.epoch)

/-- **Sign what comes after `now`** (`Seat::close`): nothing while the ledger may still change that roster, nor where another entry is written down. -/
def Handover.close (H root : List Nat → Nat) (s : Handover) (i : Nat) (now : HandoffEntry) (trail : Nat) : Option Handover :=
  let next := dueEntry H root s.rosters now trail
  if s.epoch < now.epoch then none
  else match said s.closed (place (i, next)) with
    | none => some { s with closed := (place (i, next), next) :: s.closed, signed := (now, i, next) :: s.signed }
    | some was => if was = next then some { s with signed := (now, i, next) :: s.signed } else none

/-- **The states of a ledger and its members**, of whom those that are not corrupt sign by `close` alone. `a` is the first roster. -/
inductive Handover.Reached (H root : List Nat → Nat) (signed : CommitteeSeats.Signed) (took : Took) (a : List Holder) : Handover → Prop where
  | start : Reached H root signed took a ⟨0, fun _ => a, [], []⟩
  | later {s : Handover} (m : Nat) : Reached H root signed took a s → s.epoch ≤ m → Reached H root signed took a { s with epoch := m }
  | gift {s : Handover} (g : Gift) : Reached H root signed took a s → Reached H root signed took a { s with rosters := CommitteeSeats.take signed took s.epoch s.rosters g }
  | close {s s' : Handover} (i : Nat) (now : HandoffEntry) (trail : Nat) : Reached H root signed took a s → s.close H root i now trail = some s' → Reached H root signed took a s'

/-- Who is seen to have signed what: a corrupt member anything, `by_`. -/
def Handover.view (s : Handover) (corrupt : CorruptView) (by_ : SigView) : SigView := fun e i e' => if corrupt e i then by_ e i e' else decide ((e, i, e') ∈ s.signed)

variable {H root : List Nat → Nat} {signed : CommitteeSeats.Signed} {took : Took} {a : List Holder} {s : Handover} {corrupt : CorruptView}

/-- The ledger of a state is one of `CommitteeSeats`. -/
theorem reached_seats (r : s.Reached H root signed took a) : CommitteeSeats.Reached signed took a s.epoch s.rosters := by
  induction r with
  | start => exact .opened
  | later m _ le ih => exact .later ih le
  | gift g _ ih => exact .gift g ih
  | close i now trail _ h ih =>
    unfold Handover.close at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h; exact ih
    · split at h
      · cases h; exact ih
      · cases h

/-- What holds of the record and of all that was signed. -/
structure Right (H root : List Nat → Nat) (s : Handover) : Prop where
  one : One s.closed
  /-- Each signature is of an entry that was written down, of an epoch that the ledger's rosters are settled for, with that roster's root. -/
  each : ∀ x ∈ s.signed, (place x.2, x.2.2) ∈ s.closed ∧ x.2.2.epoch ≤ s.epoch + 1 ∧ x.2.2.membersRoot = root ((s.rosters x.2.2.epoch).map Holder.key)

theorem reached_right (r : s.Reached H root signed took a) : Right H root s := by
  induction r with
  | start => exact ⟨SignsOnce.one_nil, fun _ h => absurd h List.not_mem_nil⟩
  | later m _ le ih => exact ⟨ih.one, fun x hx => let ⟨p, q, t⟩ := ih.each x hx; ⟨p, by show _ ≤ m + 1; omega, t⟩⟩
  | gift g _ ih =>
    refine ⟨ih.one, fun x hx => ?_⟩
    obtain ⟨p, q, t⟩ := ih.each x hx
    exact ⟨p, q, by rw [t]; show _ = root ((CommitteeSeats.take _ _ _ _ g _).map _); rw [CommitteeSeats.the_next_roster_stands g q]⟩
  | @close s s' i now trail _ h ih =>
    unfold Handover.close at h
    dsimp only at h
    split at h
    · cases h
    rename_i begun
    have new : (dueEntry H root s.rosters now trail).epoch ≤ s.epoch + 1 := by show now.epoch + 1 ≤ _; omega
    split at h
    · rename_i fresh
      cases h
      refine ⟨SignsOnce.one_cons ih.one fresh _, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨List.mem_cons_self, new, rfl⟩
      · obtain ⟨p, q⟩ := ih.each x hx
        exact ⟨List.mem_cons_of_mem _ p, q⟩
    · rename_i was wrote
      split at h
      · rename_i same
        cases h
        refine ⟨ih.one, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨by rw [same] at wrote; exact SignsOnce.said_some wrote, new, rfl⟩
        · exact ih.each x hx
      · cases h

/-- **A member that runs the program signs the roster that the ledger has**, whatever the corrupt ones sign. -/
theorem reached_signs_the_roster (r : s.Reached H root signed took a) (by_ : SigView) : SignsTheRoster (s.view corrupt by_) corrupt root s.rosters := fun e i e' _ hc h => by
  simp only [Handover.view, hc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  exact ((reached_right r).each _ h).2.2

/-- **A member that runs the program signs one entry after its own**, of signatures that it made: `made` says that each one shown that verifies as a member's that is not corrupt, of an entry that follows its own, is one that the member gave. -/
theorem reached_signs_one_entry (r : s.Reached H root signed took a) {Sig : Type} {verify : SigCheck Sig} {shown : List Sig}
    (made : ∀ e i e' σ, σ ∈ shown → corrupt e i = false → Follows H e e' → verify e i e' σ = true → (e, i, e') ∈ s.signed) : HonestOnce H verify corrupt shown :=
  fun e i e₁ e₂ σ₁ σ₂ m₁ m₂ _ hc f₁ f₂ v₁ v₂ => by
    have R := reached_right r
    have a₁ := (R.each _ (made e i e₁ σ₁ m₁ hc f₁ v₁)).1
    have a₂ := (R.each _ (made e i e₂ σ₂ m₂ hc f₂ v₂)).1
    have same : place (i, e₁) = place (i, e₂) := by simp only [place, f₁.1, f₂.1, f₁.2.1, f₂.2.1]
    exact R.one _ _ _ a₁ (same ▸ a₂)

/-- **Every walk from an anchor names the ledger's rosters**, when the members that do not run the program are no more in any roster than it says. -/
theorem a_walk_has_the_ledgers_rosters (r : s.Reached H root signed took a) (by_ : SigView) {w : List HandoffEntry} {b : HandoffEntry} (walk : Walk H (s.view corrupt by_) b w) (sound : b.NumbersSound)
    (ok : RosterOk corrupt b) (oks : ∀ e ∈ w, RosterOk corrupt e) : ∀ e ∈ w, e.membersRoot = root ((s.rosters e.epoch).map Holder.key) :=
  CommitteeSeats.a_walk_names_each_roster (reached_signs_the_roster r by_) walk sound ok oks

/-! ## Four members -/

/-- A hash for the example: the first word that tells its entries apart, and one. -/
def toyHash : List Nat → Nat := fun l => l.foldl (fun x y => 10 * x + y) 1

def toySeats : List Holder := [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩]

/-- The anchor: epoch 0, four members, one of whom may be corrupt. -/
def toyAnchor : HandoffEntry := ⟨7, 0, 0, 0, toyHash [1, 2, 3, 4], 4, 1, 3⟩

/-- The fourth member of every roster is corrupt. -/
def toyCorrupt : CorruptView := fun _ i => decide (i = 3)

/-- The third seat goes to key 9 from epoch 2 on. -/
def toyGift : Gift := ⟨2, 2, ⟨9, 5⟩⟩

/-- The rosters after the gift. -/
def toyRosters : Rosters := CommitteeSeats.take (fun _ _ => true) (fun _ => true) 0 (fun _ => toySeats) toyGift

/-- The entries of epochs 1 and 2. -/
def toyFirst : HandoffEntry := dueEntry toyHash toyHash toyRosters toyAnchor 5
def toySecond : HandoffEntry := dueEntry toyHash toyHash toyRosters toyFirst 6

/-- After the gift three members sign the entry of epoch 1, and in epoch 1 the same three seats that of epoch 2. Asked again by who says that L1 has another last batch, the first signs nothing. -/
def toyClosed : Option Handover := do
  let s : Handover := ⟨0, toyRosters, [], []⟩
  let s ← s.close toyHash toyHash 0 toyAnchor 5
  let s ← s.close toyHash toyHash 1 toyAnchor 5
  let s ← s.close toyHash toyHash 2 toyAnchor 5
  let s := { s with epoch := 1 }
  let s ← s.close toyHash toyHash 0 toyFirst 6
  let s ← s.close toyHash toyHash 1 toyFirst 6
  s.close toyHash toyHash 2 toyFirst 6

/-- **The members hand over twice**: the entries of epochs 1 and 2 are a walk from the anchor that three of four signed each step of, the roster of epoch 2 has the new key in the third seat, and whoever asks the first member to end epoch 0 with another batch gets nothing. -/
theorem the_members_hand_over : ∃ s : Handover, s.Reached toyHash toyHash (fun _ _ => true) (fun _ => true) toySeats ∧
    Walk toyHash (s.view toyCorrupt fun _ _ _ => false) toyAnchor [toyFirst, toySecond] ∧ toySecond.membersRoot = toyHash [1, 2, 9, 4] ∧
      s.close toyHash toyHash 0 toyAnchor 8 = none := by
  have e : toyClosed.isSome = true := by decide +kernel
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp e
  have all : (toyClosed.all fun s => decide (Certified (s.view toyCorrupt fun _ _ _ => false) toyAnchor toyFirst) && decide (Certified (s.view toyCorrupt fun _ _ _ => false) toyFirst toySecond) &&
      (s.close toyHash toyHash 0 toyAnchor 8).isNone) = true := by decide +kernel
  rw [hs] at all
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at all
  refine ⟨s, ?_, .cons ⟨rfl, rfl, rfl, by decide⟩ all.1.1 (.cons ⟨rfl, rfl, rfl, by decide⟩ all.1.2 (.nil _)), by decide +kernel, all.2⟩
  unfold toyClosed at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨s₁, h₁, s₂, h₂, s₃, h₃, s₄, h₄, s₅, h₅, h₆⟩ := hs
  exact .close _ _ _ (.close _ _ _ (.close _ _ _ (.later 1 (.close _ _ _ (.close _ _ _ (.close _ _ _ (.gift toyGift .start) h₁) h₂) h₃) (by
    have : s₃.epoch = 0 := by
      have k : ∀ {s s' : Handover} {i : Nat} {now : HandoffEntry} {trail : Nat}, s.close toyHash toyHash i now trail = some s' → s'.epoch = s.epoch := fun h => by
        unfold Handover.close at h
        dsimp only at h
        split at h
        · cases h
        split at h
        · cases h; rfl
        · split at h
          · cases h; rfl
          · cases h
      rw [k h₃, k h₂, k h₁]
    omega)) h₄) h₅) h₆

/-- **A member with a seat in two epochs signs two entries**, that of each epoch after its own, and one key verifies both: the check here is of the key, as Ed25519's is, and the first member's is the same in both rosters. So of all the signatures shown it is not so that a member's are of one entry; of
those of entries that follow the one whose roster it is of, it is. -/
theorem tooth_a_key_of_two_epochs :
    let verify : SigCheck (Nat × HandoffEntry) := fun _ i e' σ => decide (σ = (i, e'))
    let shown := [(0, toyFirst), (0, toySecond)]
    HonestOnce toyHash verify toyCorrupt shown ∧
      ¬ (∀ e i e₁ e₂ σ₁ σ₂, σ₁ ∈ shown → σ₂ ∈ shown → i < e.committeeSize → toyCorrupt e i = false → verify e i e₁ σ₁ = true → verify e i e₂ σ₂ = true → e₁ = e₂) := by
  refine ⟨fun e i e₁ e₂ σ₁ σ₂ m₁ m₂ _ _ f₁ f₂ v₁ v₂ => ?_, fun all => ?_⟩
  · have epochs : e₁.epoch = e₂.epoch := f₁.2.1.trans f₂.2.1.symm
    simp only [decide_eq_true_eq] at v₁ v₂
    subst v₁ v₂
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m₁ m₂
    rcases m₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases m₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact absurd epochs (by decide)
    · exact absurd epochs (by decide)
    · rfl
  · have := all toyAnchor 0 toyFirst toySecond (0, toyFirst) (0, toySecond) (by simp) (by simp) (by decide) (by decide) (by simp) (by simp)
    exact absurd (congrArg HandoffEntry.epoch this) (by decide)

#assert_std_axioms reached_seats reached_right reached_signs_the_roster reached_signs_one_entry a_walk_has_the_ledgers_rosters the_members_hand_over tooth_a_key_of_two_epochs

end PanZk.Zkvm.CommitteeHandoverProgram
