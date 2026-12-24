-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FractalSolanaSquared

/-!
# A committee hands its vault over to the next

A member has keys for the numbers of one epoch. The epochs share out the batches' numbers beforehand (`Shares`), so everybody knows which number is an epoch's last, and nobody chooses it.

L1 holds one entry, the committee's (`Vault.entry`). It settles a batch whose header is of that entry's epoch and signed by a quorum of its roster, and it takes for the next entry one that
follows this one, names the last settled batch as the one that closed the epoch, and has a quorum of the roster that leaves (`bridge.rs` `settle`, `hand_off`). It knows nothing of the shares.
The members do, and an honest one keeps three rules (`Keeps`):

* it signs the header of a number of its own epoch, and one a number;
* it signs a next entry that names a batch of the epoch's last number, and none before.

Then, in every vault that instructions lead to from an opened one, while no roster has more corrupt members than it says:

* `settled_by_its_own_roster`: each settled batch was signed by a quorum of the entry that L1 held then, and that entry is the one whose share the batch's number is in;
* `handed_over_at_the_end`: L1 holds the entry of an epoch from that epoch's first number on, and not before;
* `no_batch_is_left_behind`: a batch that a quorum signed is settled before its roster is gone. Whoever goes by the committee's word does not lose a batch to a hand-over;
* `entries_walk`: the entries are a walk from the first one, and `handoff_chain_from_anchor_unique` says there is one such walk.

`a_quorum_hands_over`: at the end of an epoch the next entry is a function of L1 and of the next roster, so the members need not agree on it, and a quorum of them is enough: a member that is away
stops nobody. `tooth_a_member_that_closes_early` is what goes wrong without the third rule: a certified batch that no roster can settle any more.
-/

namespace PanZk.Zkvm.CommitteeHandover

open PanZk.Zkvm.FractalSolanaSquared

set_option autoImplicit false

/-! ## The shares -/

/-- The numbers of the epochs: `first` for the first one, `each` for every later one. -/
structure Shares where
  first : Nat
  each : Nat
  first_pos : 0 < first
  each_pos : 0 < each

namespace Shares

/-- The first number of an epoch. -/
def start (t : Shares) : Nat → Nat
  | 0 => 0
  | e + 1 => t.first + e * t.each

/-- The epoch of a number (Rust `NetworkManifest::epoch_of`). -/
def epochOf (t : Shares) (n : Nat) : Nat := if n < t.first then 0 else (n - t.first) / t.each + 1

theorem start_lt (t : Shares) : ∀ e, t.start e < t.start (e + 1)
  | 0 => by simpa [start] using t.first_pos
  | e + 1 => by have := t.each_pos; simp only [start, Nat.succ_mul]; omega

theorem start_mono (t : Shares) {d e : Nat} (h : d ≤ e) : t.start d ≤ t.start e := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (t.start_lt _))

/-- A number is in the share of its epoch, and in no other's. -/
theorem epochOf_iff (t : Shares) {n e : Nat} : t.epochOf n = e ↔ t.start e ≤ n ∧ n < t.start (e + 1) := by
  have own : t.start (t.epochOf n) ≤ n ∧ n < t.start (t.epochOf n + 1) := by
    unfold epochOf
    split
    · rename_i h; simpa [start] using h
    · rename_i h
      have a := Nat.div_mul_le_self (n - t.first) t.each
      have b := Nat.lt_div_mul_add (a := n - t.first) t.each_pos
      simp only [start, Nat.succ_mul]
      omega
  refine ⟨fun h => h ▸ own, fun ⟨lo, hi⟩ => ?_⟩
  rcases Nat.lt_trichotomy (t.epochOf n) e with h | h | h
  · have : t.start (t.epochOf n + 1) ≤ t.start e := t.start_mono h
    omega
  · exact h
  · have : t.start (e + 1) ≤ t.start (t.epochOf n) := t.start_mono h
    omega

end Shares

/-! ## The vault -/

/-- What L1 settles of a batch, as far as it is told apart here: the epoch, the number, and all the rest. -/
structure Header where
  epoch : Nat
  seq : Nat
  rest : Nat
  deriving DecidableEq

/-- `hsig e i h`: member `i` of the roster of `e` is shown signing the header `h`. Like `SigView`, it
is a view of the signatures the vault was shown, not of every signature that would verify, so
`Keeps` is said of those. -/
abbrev HeaderSigs := HandoffEntry → Nat → Header → Bool

abbrev Signed (hsig : HeaderSigs) (e : HandoffEntry) (h : Header) : Prop := e.quorum ≤ cnt e.committeeSize (hsig e · h)

/-- What the vault holds: the committee, how many batches are settled, the last of them; and beside it, for the statements here, every settled batch with the entry it was settled under, and
every entry it held, the latest first. -/
structure Vault where
  entry : HandoffEntry
  seq : Nat
  settled : List (HandoffEntry × Header)
  entries : List HandoffEntry

/-- The digest the vault has of its last batch: zero before the first. -/
def Vault.last (D : Header → Nat) (v : Vault) : Nat := v.settled.head?.elim 0 fun x => D x.2

variable (H : List Nat → Nat) (D : Header → Nat) (sig : SigView) (hsig : HeaderSigs) (seen : Header → Prop)

/-- The two instructions. `seen` are the headers somebody hashed. -/
inductive Step : Vault → Vault → Prop where
  | settle (v : Vault) (h : Header) (hashed : seen h) (epoch : h.epoch = v.entry.epoch) (next : h.seq = v.seq) (signed : Signed hsig v.entry h) :
      Step v { v with seq := v.seq + 1, settled := (v.entry, h) :: v.settled }
  | handOff (v : Vault) (e : HandoffEntry) (follows : Follows H v.entry e) (closing : e.prevClosingBatchDigest = v.last D) (signed : Certified sig v.entry e) :
      Step v { v with entry := e, entries := e :: v.entries }

/-- The vaults that instructions lead to from one opened with the entry `a`, which is of epoch 0. -/
inductive Reached (a : HandoffEntry) : Vault → Prop where
  | opened : Reached a ⟨a, 0, [], [a]⟩
  | next {v w : Vault} (r : Reached a v) (s : Step H D sig hsig seen v w) : Reached a w

/-- Two of the headers that were hashed have one digest, or one has the digest of none. -/
def Mixed (D : Header → Nat) (seen : Header → Prop) : Prop := (∃ h h', seen h ∧ seen h' ∧ h ≠ h' ∧ D h = D h') ∨ ∃ h, seen h ∧ D h = 0

/-- What an honest member of a roster signs. -/
structure Keeps (t : Shares) (corrupt : CorruptView) : Prop where
  own : ∀ e i h, i < e.committeeSize → corrupt e i = false → hsig e i h = true → t.epochOf h.seq = e.epoch
  once : ∀ e i h h', i < e.committeeSize → corrupt e i = false → hsig e i h = true → hsig e i h' = true → h.seq = h'.seq → h = h'
  closes : ∀ e i e', i < e.committeeSize → corrupt e i = false → sig e i e' = true →
    ∃ h, seen h ∧ e'.prevClosingBatchDigest = D h ∧ h.seq + 1 = t.start (e.epoch + 1)

variable {H D sig hsig seen}

/-- A quorum has an honest member. -/
theorem honest_in {e : HandoffEntry} {corrupt : CorruptView} (sound : e.NumbersSound) (ok : RosterOk corrupt e) {s : Nat → Bool} (q : e.quorum ≤ cnt e.committeeSize s) :
    ∃ i, i < e.committeeSize ∧ s i = true ∧ corrupt e i = false := by
  obtain ⟨i, lt, a, _, c⟩ := quorum_honest_overlap e.committeeSize e.quorum e.faultBound s s (corrupt e) q q ok sound.2
  exact ⟨i, lt, a, c⟩

/-- What holds of every vault that is reached. -/
structure Good (t : Shares) (hsig : HeaderSigs) (v : Vault) : Prop where
  held : v.entries.head? = some v.entry
  sound : ∀ e ∈ v.entries, e.NumbersSound
  below : ∀ e ∈ v.entries, e.epoch ≤ v.entry.epoch
  one : ∀ e ∈ v.entries, ∀ e' ∈ v.entries, e.epoch = e'.epoch → e = e'
  began : t.start v.entry.epoch ≤ v.seq
  batch : ∀ x ∈ v.settled, x.1 ∈ v.entries ∧ x.2.epoch = x.1.epoch ∧ t.epochOf x.2.seq = x.1.epoch ∧ Signed hsig x.1 x.2 ∧ x.2.seq < v.seq
  every : ∀ n < v.seq, ∃ x ∈ v.settled, x.2.seq = n
  last : ∀ x, v.settled.head? = some x → seen x.2 ∧ x.2.seq + 1 = v.seq

theorem reached_good {t : Shares} {corrupt : CorruptView} (nb : ¬ Mixed D seen) (keeps : Keeps D sig hsig seen t corrupt) {a : HandoffEntry} (zero : a.epoch = 0) (sound : a.NumbersSound)
    {v : Vault} (r : Reached H D sig hsig seen a v) (ok : ∀ e ∈ v.entries, RosterOk corrupt e) : Good (seen := seen) t hsig v := by
  induction r with
  | opened =>
    refine ⟨rfl, ?_, ?_, ?_, by simp [zero, Shares.start], by simp, by simp, by simp⟩
    · simpa using sound
    · simp
    · simp
  | @next v w r s ih =>
    cases s with
    | settle h hashed epoch next signed =>
      have g := ih ok
      have here : v.entry ∈ v.entries := List.mem_of_mem_head? g.held
      obtain ⟨i, lt, si, ci⟩ := honest_in (g.sound _ here) (ok _ here) signed
      have share := keeps.own _ i h lt ci si
      refine ⟨g.held, g.sound, g.below, g.one, Nat.le_succ_of_le g.began, ?_, fun n hn => ?_, ?_⟩
      · intro x m
        rcases List.mem_cons.1 m with rfl | m
        · exact ⟨here, epoch, share, signed, by show h.seq < v.seq + 1; omega⟩
        · obtain ⟨p, q, u, s, l⟩ := g.batch x m
          exact ⟨p, q, u, s, Nat.lt_succ_of_lt l⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with l | rfl
        · obtain ⟨x, m, e⟩ := g.every n l
          exact ⟨x, List.mem_cons_of_mem _ m, e⟩
        · exact ⟨_, List.mem_cons_self, next⟩
      · intro x e
        simp only [List.head?_cons, Option.some.injEq] at e
        subst e
        exact ⟨hashed, by show h.seq + 1 = v.seq + 1; omega⟩
    | handOff e follows closing signed =>
      have g := ih fun e' m => ok e' (List.mem_cons_of_mem _ m)
      have here : v.entry ∈ v.entries := List.mem_of_mem_head? g.held
      obtain ⟨i, lt, si, ci⟩ := honest_in (g.sound _ here) (ok _ (List.mem_cons_of_mem _ here)) signed
      obtain ⟨h, sh, dh, eh⟩ := keeps.closes _ i e lt ci si
      -- The batch that the honest member saw is the vault's last.
      have ended : v.seq = t.start (v.entry.epoch + 1) := by
        rw [closing] at dh
        unfold Vault.last at dh
        cases q : v.settled.head? with
        | none => rw [q] at dh; exact absurd (.inr ⟨h, sh, dh.symm⟩) nb
        | some x =>
          rw [q] at dh
          obtain ⟨sx, ex⟩ := g.last x q
          by_cases same : x.2 = h
          · rw [← ex, same, eh]
          · exact absurd (.inl ⟨_, _, sx, sh, same, dh⟩) nb
      have up : e.epoch = v.entry.epoch + 1 := follows.2.1
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, g.every, g.last⟩
      · intro x m
        rcases List.mem_cons.1 m with rfl | m
        · exact follows.2.2.2
        · exact g.sound x m
      · intro x m
        show x.epoch ≤ e.epoch
        rcases List.mem_cons.1 m with rfl | m
        · exact Nat.le_refl _
        · have := g.below x m; omega
      · intro x mx y my q
        rcases List.mem_cons.1 mx with ex | mx' <;> rcases List.mem_cons.1 my with ey | my'
        · rw [ex, ey]
        · have := g.below y my'; rw [ex] at q; omega
        · have := g.below x mx'; rw [ey] at q; omega
        · exact g.one x mx' y my' q
      · show t.start e.epoch ≤ v.seq
        rw [up, ended]; exact Nat.le_refl _
      · intro x m
        obtain ⟨p, q⟩ := g.batch x m
        exact ⟨List.mem_cons_of_mem _ p, q⟩

/-! ## What it comes to -/

section
variable {t : Shares} {corrupt : CorruptView} {a : HandoffEntry} {v : Vault}

/-- **A batch settles under the roster that L1 holds, and that is its number's.** -/
theorem settled_by_its_own_roster (nb : ¬ Mixed D seen) (keeps : Keeps D sig hsig seen t corrupt) (zero : a.epoch = 0) (sound : a.NumbersSound)
    (r : Reached H D sig hsig seen a v) (ok : ∀ e ∈ v.entries, RosterOk corrupt e) {e : HandoffEntry} {h : Header} (m : (e, h) ∈ v.settled) :
    e ∈ v.entries ∧ Signed hsig e h ∧ h.epoch = e.epoch ∧ t.epochOf h.seq = e.epoch := by
  obtain ⟨p, q, u, s, _⟩ := (reached_good nb keeps zero sound r ok).batch _ m
  exact ⟨p, s, q, u⟩

/-- **L1 holds an epoch's entry from its first number on.** All the numbers before are settled then. -/
theorem handed_over_at_the_end (nb : ¬ Mixed D seen) (keeps : Keeps D sig hsig seen t corrupt) (zero : a.epoch = 0) (sound : a.NumbersSound)
    (r : Reached H D sig hsig seen a v) (ok : ∀ e ∈ v.entries, RosterOk corrupt e) :
    t.start v.entry.epoch ≤ v.seq ∧ ∀ n < v.seq, ∃ x ∈ v.settled, x.2.seq = n :=
  let g := reached_good nb keeps zero sound r ok
  ⟨g.began, g.every⟩

/-- **No batch is left behind.** A quorum of the roster of `e` signed the header `h`, and L1 holds a later entry. Then `h` is settled, and under `e`. -/
theorem no_batch_is_left_behind (nb : ¬ Mixed D seen) (keeps : Keeps D sig hsig seen t corrupt) (zero : a.epoch = 0) (sound : a.NumbersSound)
    (r : Reached H D sig hsig seen a v) (ok : ∀ e ∈ v.entries, RosterOk corrupt e) {e : HandoffEntry} (was : e ∈ v.entries) (gone : e.epoch < v.entry.epoch)
    {h : Header} (signed : Signed hsig e h) : (e, h) ∈ v.settled := by
  have g := reached_good nb keeps zero sound r ok
  obtain ⟨i, lt, si, ci⟩ := honest_in (g.sound _ was) (ok _ was) signed
  have share := keeps.own _ i h lt ci si
  have before : h.seq < v.seq :=
    Nat.lt_of_lt_of_le (t.epochOf_iff.1 share).2 (Nat.le_trans (t.start_mono gone) g.began)
  obtain ⟨⟨e', h'⟩, m, eq⟩ := g.every _ before
  obtain ⟨p, _, u, s, _⟩ := g.batch _ m
  have eq : h'.seq = h.seq := eq
  have same : e' = e := g.one _ p _ was (by rw [← u, eq, share])
  subst same
  obtain ⟨j, lj, s₁, s₂, cj⟩ := quorum_honest_overlap _ _ _ _ _ (corrupt e') signed s (ok _ was) (g.sound _ was).2
  rw [keeps.once _ j h h' lj cj s₁ s₂ eq.symm]
  exact m

/-- The entries of a vault, from the first one, are a walk: each follows the one before and has a quorum of its roster. -/
theorem entries_walk (r : Reached H D sig hsig seen a v) : ∃ later, v.entries.reverse = a :: later ∧ Walk H sig a later := by
  have snoc : ∀ {l : List HandoffEntry} {b e : HandoffEntry}, Walk H sig b l → Follows H ((b :: l).getLast (by simp)) e →
      Certified sig ((b :: l).getLast (by simp)) e → Walk H sig b (l ++ [e]) := by
    intro l
    induction l with
    | nil => intro b e _ f c; exact .cons f c (.nil _)
    | cons x l ih =>
      intro b e w f c
      cases w with
      | cons f₀ c₀ w => exact .cons f₀ c₀ (ih w (by simpa using f) (by simpa using c))
  suffices h : v.entries.head? = some v.entry ∧ ∃ later, v.entries.reverse = a :: later ∧ Walk H sig a later from h.2
  induction r with
  | opened => exact ⟨rfl, [], rfl, .nil _⟩
  | @next v w r s ih =>
    cases s with
    | settle => exact ih
    | handOff e follows closing signed =>
      obtain ⟨hd, l, el, wl⟩ := ih
      have top : (a :: l).getLast (by simp) = v.entry := by
        have : v.entries.reverse.getLast? = some v.entry := by rw [List.getLast?_reverse, hd]
        rw [el, List.getLast?_eq_some_getLast (by simp)] at this
        exact Option.some.inj this
      exact ⟨rfl, l ++ [e], by simp [el], snoc wl (by rw [top]; exact follows) (by rw [top]; exact signed)⟩

/-- The next entry, of L1's vault and the next roster: `root`, `n`, `f`, `q` are its members and numbers. -/
def nextEntry (H : List Nat → Nat) (D : Header → Nat) (v : Vault) (root n f q : Nat) : HandoffEntry :=
  ⟨v.entry.instanceId, v.entry.epoch + 1, H v.entry.signedBytes, v.last D, root, n, f, q⟩

/-- **A quorum hands over, whoever is away**, and the first batch of the next epoch settles under the next roster. -/
theorem a_quorum_hands_over {root n f q : Nat} (numbers : q ≤ n ∧ n + f + 1 ≤ 2 * q) (signed : Certified sig v.entry (nextEntry H D v root n f q)) :
    ∃ w, Step H D sig hsig seen v w ∧ w.entry = nextEntry H D v root n f q ∧ w.seq = v.seq ∧ w.settled = v.settled ∧
      ∀ h : Header, seen h → h.epoch = v.entry.epoch + 1 → h.seq = v.seq → Signed hsig w.entry h → ∃ u, Step H D sig hsig seen w u ∧ u.seq = v.seq + 1 :=
  ⟨_, .handOff v (nextEntry H D v root n f q) ⟨rfl, rfl, rfl, numbers⟩ rfl signed, rfl, rfl, rfl, fun h s e n c => ⟨_, .settle _ h s e n c, rfl⟩⟩

end

/-! ## A member that closes early -/

/-- Four members, three of whom are a quorum, and the shares of two numbers an epoch. -/
def anchor : HandoffEntry := ⟨7, 0, 0, 0, 0, 4, 1, 3⟩

/-- **Without the third rule a certified batch is lost.** Nobody is corrupt, each member signs one header a number, and all numbers are of their epochs. The members sign the next entry after the first
batch of two. The second batch has all their signatures already, and is settled in no vault that is reached from here: L1 takes headers of the next epoch alone. -/
#tooth tooth_a_member_that_closes_early : ∀ (H : List Nat → Nat) (D : Header → Nat),
    let one : Header := ⟨0, 0, 5⟩
    let two : Header := ⟨0, 1, 6⟩
    let v : Vault := ⟨anchor, 1, [(anchor, one)], [anchor]⟩
    let next := nextEntry H D v 1 4 1 3
    let hsig : HeaderSigs := fun e _ h => decide (e = anchor ∧ (h = one ∨ h = two))
    let sig : SigView := fun e _ e' => decide (e = anchor ∧ e' = next)
    let w : Vault := { v with entry := next, entries := [next, anchor] }
    Reached H D sig hsig (fun _ => True) anchor v ∧ Step H D sig hsig (fun _ => True) v w ∧ Signed hsig anchor two ∧
      ∀ x, ¬ Step H D sig hsig (fun _ => True) w { w with seq := 2, settled := (x, two) :: w.settled } := by
  intro H D one two v next hsig sig w
  have all : ∀ e' : HandoffEntry, e' = next → Certified sig anchor e' := by
    rintro _ rfl
    simp [Certified, sig, anchor, cnt]
  have both : ∀ h, h = one ∨ h = two → Signed hsig anchor h := by
    intro h c
    simp only [Signed, hsig, anchor, true_and, c, decide_true, cnt, ite_true]
    decide
  refine ⟨.next .opened (.settle _ one trivial rfl rfl (both _ (.inl rfl))), .handOff v next ⟨rfl, rfl, rfl, show 3 ≤ 4 ∧ 4 + 1 + 1 ≤ 2 * 3 by decide⟩ rfl (all _ rfl), both _ (.inr rfl), fun x s => ?_⟩
  generalize q : ({ w with seq := 2, settled := (x, two) :: w.settled } : Vault) = u at s
  cases s with
  | settle h hashed epoch next' signed =>
    have : (w.entry, h) = (x, two) := (List.cons.inj (congrArg Vault.settled q)).1.symm
    obtain ⟨_, rfl⟩ := Prod.mk.inj this
    exact absurd epoch (by show ¬ (0 = 0 + 1); decide)
  | handOff e follows closing signed => exact absurd (congrArg Vault.seq q) (by show ¬ (2 = 1); decide)

/-- **The rules can all be kept, and a vault goes on.** Four honest members settle the two batches of their epoch, hand over to themselves and settle the first batch of the next: no two of the headers
have one digest, everybody keeps the rules, and L1 holds the second entry with three batches settled. -/
theorem a_vault_goes_on : ∃ (H : List Nat → Nat) (D : Header → Nat) (sig : SigView) (hsig : HeaderSigs) (seen : Header → Prop) (t : Shares) (v : Vault),
    ¬ Mixed D seen ∧ Keeps D sig hsig seen t (fun _ _ => false) ∧ (∀ e, RosterOk (fun _ _ => false) e) ∧ Reached H D sig hsig seen anchor v ∧ v.entry.epoch = 1 ∧ v.seq = 3 := by
  let one : Header := ⟨0, 0, 5⟩
  let two : Header := ⟨0, 1, 6⟩
  let three : Header := ⟨1, 2, 7⟩
  let H : List Nat → Nat := fun _ => 9
  let D : Header → Nat := fun h => h.seq + 1
  let next : HandoffEntry := ⟨7, 1, 9, 2, 0, 4, 1, 3⟩
  let sig : SigView := fun e _ e' => decide (e = anchor ∧ e' = next)
  let hsig : HeaderSigs := fun e _ h => decide ((e = anchor ∧ (h = one ∨ h = two)) ∨ (e = next ∧ h = three))
  let seen : Header → Prop := fun h => h = one ∨ h = two ∨ h = three
  let t : Shares := ⟨2, 2, by decide, by decide⟩
  have none_ : ∀ n, cnt n (fun _ => false) = 0 := by intro n; induction n with | zero => rfl | succ n ih => simp [cnt, ih]
  refine ⟨H, D, sig, hsig, seen, t, ⟨next, 3, [(next, three), (anchor, two), (anchor, one)], [next, anchor]⟩, ?_, ⟨?_, ?_, ?_⟩, fun e => by simp [RosterOk, none_], ?_, rfl, rfl⟩
  · rintro (⟨h, h', s, s', ne, e⟩ | ⟨h, _, e⟩)
    · rcases s with rfl | rfl | rfl <;> rcases s' with rfl | rfl | rfl <;> first | exact ne rfl | exact absurd e (by decide)
    · exact absurd e (Nat.succ_ne_zero _)
  · intro e i h _ _ s
    rcases of_decide_eq_true s with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro e i h h' _ _ s s' q
    rcases of_decide_eq_true s with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> rcases of_decide_eq_true s' with ⟨r, rfl | rfl⟩ | ⟨r, rfl⟩ <;>
      first | rfl | exact absurd q (by decide) | exact absurd r (by decide)
  · intro e i e' _ _ s
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true s
    exact ⟨two, .inr (.inl rfl), rfl, rfl⟩
  · have v₁ : Reached H D sig hsig seen anchor ⟨anchor, 1, [(anchor, one)], [anchor]⟩ := .next .opened (.settle _ one (.inl rfl) rfl rfl (by decide))
    have v₂ : Reached H D sig hsig seen anchor ⟨anchor, 2, [(anchor, two), (anchor, one)], [anchor]⟩ := .next v₁ (.settle _ two (.inr (.inl rfl)) rfl rfl (by decide))
    have v₃ : Reached H D sig hsig seen anchor ⟨next, 2, [(anchor, two), (anchor, one)], [next, anchor]⟩ :=
      .next v₂ (.handOff _ next ⟨rfl, rfl, rfl, by decide⟩ rfl (by decide))
    exact .next v₃ (.settle _ three (.inr (.inr rfl)) rfl rfl (by decide))

#assert_std_axioms Shares.epochOf_iff reached_good settled_by_its_own_roster handed_over_at_the_end no_batch_is_left_behind entries_walk a_quorum_hands_over a_vault_goes_on

end PanZk.Zkvm.CommitteeHandover
