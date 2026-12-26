-- SPDX-License-Identifier: AGPL-3.0-or-later
import DarkLadder
import Coordination.Reserve
import PanZk.Zkvm.Rights

/-!
# The research's markets keep their terms against everybody

Each is a `Component` of `PanZk.Zkvm.Rights`, and its own statement of being funded is the invariant by which it `Honors`
its terms.

* `Ladder.ladder_honors`: a ladder of offers (`DarkLadder`). An owner's position is one claim. What the owner sees of it is
  its own lots and how many are sold. Its terms are that the lots stay its lots, while how many are sold goes up and down
  as anybody trades: it can be given up at any time for the unsold lots and the prices of the sold ones. `Backed` is the invariant. Anybody trades and anybody lets time pass; an owner
  alone taps out. `Ladder.lots_kept`: whatever others do, an owner's lots are the lots it placed. `Ladder.tap_out_paid`:
  after anything, an owner that taps out is paid its payout.
* `Dated.dated_honors`: claims that are due on dates against cash in hand (`Coordination.Reserve`, a book without credits).
  A kind is a date, and a unit can be given up for one from that date on. A holder gives a claim up or passes any part of it
  on, and nobody else does either. `Dated.due_is_paid`: from its date on a holder is paid all it has, whoever else was paid
  first and however the claims were divided. A credit that is to come is not in the invariant: until it has come it is a
  claim on somebody else, and a desk that counts it is funded only if it holds that claim.
* `Series.issuer_honors`: one series of claims that are an asset of the ledger (`claim`), due at `T`, sold one for one
  against another asset (`cash`) and redeemed one for one. The issuer names no holder and knows only how many claims are
  out: a claim is handed in by whoever has it, and who that is, how it came by it and how it is divided are the ledger's,
  as for any asset, and no statement here. `Series.claim_is_paid`, `Series.example_paid`. The same series with the
  pockets its claims are in is `PanZk.Zkvm.Rights.BearerSeries`.
-/

namespace Coordination.Rights

open PanZk.Zkvm.Rights

set_option autoImplicit false

/-! ## A ladder of offers -/

namespace Ladder

open DarkLadder

/-- A position on a ladder: the owner's lots, and how many of them are sold. Base is `false`. -/
def terms : Terms Bool where
  View := List Lot × Nat
  exit v := some fun a => if a then cost (v.1.take v.2) else v.1.length - v.2
  drift v w := w.1 = v.1 ∧ w.2 ≤ w.1.length
  hand _ := 0
  pushed _ := false
  due := 0

/-- A ladder and the time. -/
abbrev State := Vault × Nat

def sold (i : Nat) (v : Vault) : Nat := (owned i (v.book.take v.k)).length

def holds (v : Vault) (a : Bool) : Nat := if a then v.y.toNat else v.x.toNat

/-- One position of an owner that has lots in the book. -/
def own (book : List Lot) (h i : Nat) : Nat := if h = i ∧ owned i book ≠ [] then 1 else 0

theorem own_pos {book : List Lot} {h i : Nat} (p : 0 < own book h i) : h = i ∧ owned i book ≠ [] := by
  unfold own at p
  split at p
  · assumption
  · omega

theorem own_one {book : List Lot} {i : Nat} (a : owned i book ≠ []) : own book i i = 1 := by
  unfold own
  split
  · rfl
  · rename_i n; exact absurd ⟨rfl, a⟩ n

theorem own_zero {book : List Lot} {h i : Nat} (n : ¬ (h = i ∧ owned i book ≠ [])) : own book h i = 0 := by
  unfold own
  split
  · rename_i c; exact absurd c n
  · rfl

theorem own_congr {b b' : List Lot} {h i : Nat} (e : owned i b' = owned i b) : own b' h i = own b h i := by
  unfold own; rw [e]

theorem own_le {book : List Lot} {h i : Nat} : own book h i ≤ 1 := by
  unfold own; split <;> omega

/-- What a trade moves. -/
def moved (v w : Vault) : Act Nat Bool := ⟨none, none, fun a => holds v a - holds w a, fun a => holds w a - holds v a,
  fun _ _ => 0⟩

/-- Time passes, anybody trades, or an owner taps out. -/
inductive Move : State → Act Nat Bool → State → Prop
  | wait (s : State) (u : Nat) (later : s.2 ≤ u) : Move s ⟨none, none, fun _ => 0, fun _ => 0, fun _ _ => 0⟩ (s.1, u)
  | trade (s : State) (k : Nat) (ok : k ≤ s.1.book.length) : Move s (moved s.1 (move s.1 k)) (move s.1 k, s.2)
  | exit (s : State) (i : Nat) (active : owned i s.1.book ≠ []) :
      Move s ⟨some i, some i, fun a => if a then (payout i s.1.book s.1.k).2 else (payout i s.1.book s.1.k).1, fun _ => 0,
        fun _ _ => 0⟩
        (leave s.1 i, s.2)

def ladder : Component State Bool Nat Nat where
  terms _ := terms
  view i s := (owned i s.1.book, sold i s.1)
  has s h i := own s.1.book h i
  held s a := holds s.1 a
  now s := s.2
  step := Move

theorem owned_remove (xs : List Lot) {i j : Nat} (hne : j ≠ i) : owned j (remove i xs) = owned j xs := by
  unfold owned remove
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : x.owner = j
  · simp [h, hne]
  · simp [h]

theorem owned_split (i : Nat) (xs : List Lot) (k : Nat) : owned i xs = owned i (xs.take k) ++ owned i (xs.drop k) := by
  unfold owned
  rw [← List.filter_append, List.take_append_drop]

theorem sold_le (i : Nat) (xs : List Lot) (k : Nat) : (owned i (xs.take k)).length ≤ (owned i xs).length := by
  have e := congrArg List.length (owned_split i xs k)
  rw [List.length_append] at e
  omega

/-- **What a position can be given up for is its payout.** -/
theorem exit_is_payout (i : Nat) (xs : List Lot) (k : Nat) (a : Bool) :
    (if a then cost ((owned i xs).take (owned i (xs.take k)).length) else (owned i xs).length - (owned i (xs.take k)).length) =
      if a then (payout i xs k).2 else (payout i xs k).1 := by
  cases a
  · have e := congrArg List.length (owned_split i xs k)
    rw [List.length_append] at e
    simp only [Bool.false_eq_true, ite_false, payout]
    omega
  · simp only [ite_true, payout]
    rw [owner_prefix]

theorem take_remove (i : Nat) (xs : List Lot) (k : Nat) :
    (remove i xs).take (remove i (xs.take k)).length = remove i (xs.take k) := by
  have eq : remove i xs = remove i (xs.take k) ++ remove i (xs.drop k) := by
    unfold remove
    rw [← List.filter_append, List.take_append_drop]
  rw [eq, List.take_left]

theorem sold_leave (v : Vault) (i : Nat) {j : Nat} (ne : j ≠ i) : sold j (leave v i) = sold j v := by
  show (owned j ((remove i v.book).take (remove i (v.book.take v.k)).length)).length = _
  rw [take_remove, owned_remove _ ne]
  rfl

theorem leave_held {v : Vault} (h : Backed v) (i : Nat) (a : Bool) :
    holds (leave v i) a + (if a then (payout i v.book v.k).2 else (payout i v.book v.k).1) = holds v a := by
  obtain ⟨_, _, hx, hy⟩ := h
  have hp := tap_conserves v.book v.k i
  dsimp only at hp
  cases a <;> simp only [holds, leave, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- **A ladder keeps its terms against everybody.** -/
theorem ladder_honors : Honors ladder fun s => Backed s.1 where
  keeps := by
    intro s t x h m
    cases m with
    | wait u later => exact h
    | trade k ok => exact funded_step h (Step.trade k ok)
    | exit i active => exact funded_step h (Step.exit i active)
  clock := by
    intro s t x _ m
    cases m with
    | wait u later => exact later
    | trade k ok => exact Nat.le_refl _
    | exit i active => exact Nat.le_refl _
  balance := by
    intro s t x h m a
    cases m with
    | wait u later => rfl
    | trade k ok =>
      show holds (move s.1 k) a + (holds s.1 a - holds (move s.1 k) a) = holds s.1 a + (holds (move s.1 k) a - holds s.1 a)
      omega
    | exit i active => exact leave_held h i a
  drifts := by
    intro s t x k _ m _ ot
    cases m with
    | wait u later => exact .inr ⟨rfl, sold_le k _ _⟩
    | trade j ok => exact .inr ⟨rfl, sold_le k _ _⟩
    | exit i active =>
      obtain ⟨h', p⟩ := ot
      have act := (own_pos p).2
      have ne : k ≠ i := fun e => act (e ▸ cannot_exit_again s.1 i)
      exact .inr ⟨owned_remove s.1.book ne, sold_le k _ _⟩
  stays _ _ _ _ _ := rfl
  consent := by
    intro s t x h k _ m lt
    cases m with
    | wait u later => exact absurd lt (Nat.lt_irrefl _)
    | trade j ok => exact absurd lt (Nat.lt_irrefl _)
    | exit j active =>
      by_cases e : k = j
      · have hk := (own_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)).1
        exact .inl ⟨congrArg some (hk.trans e).symm, fun ks _ a => Nat.le_of_eq (tenderedBy_eq_zero_of_no_hand _ a (fun _ => rfl) ks)⟩
      · have same : ladder.has (leave s.1 j, s.2) h k = ladder.has s h k := own_congr (owned_remove s.1.book e)
        rw [same] at lt
        exact absurd lt (Nat.lt_irrefl _)
  collects := by
    intro s h k p n i can pos has
    obtain ⟨hk, active⟩ := own_pos (Nat.lt_of_lt_of_le pos has)
    have le1 : ladder.has s h k ≤ 1 := own_le
    have one : n = 1 := by omega
    subst one
    have pe : p = fun a => if a then cost ((owned k s.1.book).take (sold k s.1)) else (owned k s.1.book).length - sold k s.1 :=
      (Option.some.inj can).symm
    refine ⟨_, _, Move.exit s k active, congrArg some hk.symm, congrArg some hk.symm, fun a => ?_, fun _ => rfl, ?_,
      fun h' k' ne => ?_, rfl, fun j oj => ?_⟩
    · rw [pe, Nat.one_mul]; exact (exit_is_payout k s.1.book s.1.k a).symm
    · rw [hk]
      show own (leave s.1 k).book k k + 1 = own s.1.book k k
      rw [own_zero (fun c => c.2 (cannot_exit_again s.1 k)), own_one active]
    · show own (leave s.1 k).book h' k' = own s.1.book h' k'
      by_cases e : k' = k
      · rw [e]
        have nh : h' ≠ k := fun c => (ne.resolve_right fun c => c e) (c.trans hk.symm)
        rw [own_zero (fun c => nh c.1), own_zero (fun c => nh c.1)]
      · exact own_congr (owned_remove s.1.book e)
    · obtain ⟨h', pj⟩ := oj
      have aj := (own_pos pj).2
      have ne : j ≠ k := fun e => aj (e ▸ cannot_exit_again s.1 k)
      show (owned j (leave s.1 k).book, sold j (leave s.1 k)) = (owned j s.1.book, sold j s.1)
      rw [sold_leave s.1 k ne]
      exact congrArg (fun l => (l, sold j s.1)) (owned_remove s.1.book ne)
  ticks := by
    intro s u _ later
    exact ⟨_, _, Move.wait s u later, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl⟩
  opens _ _ _ _ := ⟨_, .refl, rfl⟩

/-- A ladder that begins with its lots backed. -/
theorem backed_start {book : List Lot} (ord : Ordered book) {k : Nat} (hk : k ≤ book.length) :
    Backed ⟨book, k, (book.drop k).length, cost (book.take k)⟩ := ⟨ord, hk, rfl, rfl⟩

theorem drifts_lots {v w : terms.View} (d : terms.Drifts v w) : (w : List Lot × Nat).1 = (v : List Lot × Nat).1 := by
  induction d with
  | refl => rfl
  | @tail w x _ step ih =>
    have st : (x : List Lot × Nat).1 = (w : List Lot × Nat).1 ∧ _ := step
    exact st.1.trans ih

/-- **Whatever others do, an owner's lots are the lots it placed.** -/
theorem lots_kept {s w : State} {i : Nat} (h : Backed s.1) (r : Others ladder i s w) (active : owned i s.1.book ≠ []) :
    owned i w.1.book = owned i s.1.book :=
  drifts_lots (ladder_honors.kept (fun _ _ => rfl) h r i (Nat.lt_of_lt_of_eq Nat.one_pos (own_one active).symm)).2

/-- **Whoever traded and whoever else left, an owner that taps out is paid in full**: its unsold lots, and the prices of
its sold ones. -/
theorem tap_out_paid {s w : State} (h : Backed s.1) (r : Reach ladder s w) (i : Nat) (active : owned i w.1.book ≠ []) :
    ∃ x u, Move w x u ∧ x.who = some i ∧ x.to = some i ∧
      (∀ a, x.out a = if a then (payout i w.1.book w.1.k).2 else (payout i w.1.book w.1.k).1) ∧ (∀ a, x.put a = 0) ∧
      ladder.has u i i = 0 := by
  have has : 1 ≤ ladder.has w i i := Nat.le_of_eq (own_one active).symm
  obtain ⟨x, u, wu, who, to, out, put, hk, _⟩ :=
    ladder_honors.collects i i 1 (Honors.reach ladder_honors h r) rfl Nat.one_pos has
  have one : ladder.has w i i = 1 := own_one active
  exact ⟨x, u, wu, who, to, fun a => by rw [out a, Nat.one_mul]; exact exit_is_payout i w.1.book w.1.k a,
    fun a => by rw [put a]; rfl, by omega⟩

end Ladder

/-! ## Claims that are due on dates -/

namespace Dated

open Coordination.Reserve

/-- A claim due at `d`: from then on one unit can be given up for one. A date that has come does not go again. -/
def terms (d : Nat) : Terms Unit where
  View := Bool
  exit due := if due then some fun _ => 1 else none
  drift v w := v = true → w = true
  hand _ := 0
  pushed _ := false
  due := d

/-- What `h` has of the claims due at `d`. -/
def out (h d : Nat) : List Lot → Nat
  | [] => 0
  | x :: xs => (if x.owner = h ∧ x.due = d then x.amount else 0) + out h d xs

/-- The claims that are not `h`'s due at `d`. -/
def keep (h d : Nat) (x : Lot) : Bool := decide (¬ (x.owner = h ∧ x.due = d))

theorem keep_false {h d : Nat} {x : Lot} (c : x.owner = h ∧ x.due = d) : keep h d x = false :=
  decide_eq_false fun n => n c

theorem keep_true {h d : Nat} {x : Lot} (c : ¬ (x.owner = h ∧ x.due = d)) : keep h d x = true := decide_eq_true c

theorem out_rest (h d g e : Nat) : ∀ xs : List Lot,
    out g e (xs.filter (keep h d)) = if g = h ∧ e = d then 0 else out g e xs
  | [] => by simp [out]
  | x :: xs => by
    have ih := out_rest h d g e xs
    by_cases c : x.owner = h ∧ x.due = d
    · have drop : (x :: xs).filter (keep h d) = xs.filter (keep h d) := by simp [keep_false c]
      rw [drop, ih]
      by_cases q : g = h ∧ e = d
      · simp [q]
      · have q' : ¬ (x.owner = g ∧ x.due = e) := fun r => q ⟨r.1.symm.trans c.1, r.2.symm.trans c.2⟩
        simp [out, q, q']
    · have kept : (x :: xs).filter (keep h d) = x :: xs.filter (keep h d) := by simp [keep_true c]
      rw [kept]
      simp only [out, ih]
      by_cases q : g = h ∧ e = d
      · have q' : ¬ (x.owner = g ∧ x.due = e) := fun r => c ⟨r.1.trans q.1, r.2.trans q.2⟩
        rw [ite_eq_right q']
        simp [q]
      · simp [q]

theorem through_rest (h d u : Nat) : ∀ xs : List Lot,
    through u xs = (if d ≤ u then out h d xs else 0) + through u (xs.filter (keep h d))
  | [] => by simp [through, out]
  | x :: xs => by
    have ih := through_rest h d u xs
    by_cases c : x.owner = h ∧ x.due = d
    · have drop : (x :: xs).filter (keep h d) = xs.filter (keep h d) := by simp [keep_false c]
      rw [drop]
      simp only [through, out, c.1, c.2, eq_self, and_self, ite_true]
      by_cases q : d ≤ u <;> simp only [q, ↓reduceIte] at ih ⊢ <;> omega
    · have kept : (x :: xs).filter (keep h d) = x :: xs.filter (keep h d) := by simp [keep_true c]
      rw [kept]
      simp only [through, out]
      rw [ite_eq_right c]
      by_cases q : d ≤ u <;> simp only [q, ↓reduceIte, Nat.zero_add] at ih ⊢ <;> omega

/-- The claims after `h` is paid `n` of those due at `d`: what `h` has left of them is one claim. -/
def paid (h d n : Nat) (xs : List Lot) : List Lot := ⟨d, out h d xs - n, h⟩ :: xs.filter (keep h d)

/-- The claims after `h` passes `n` of those due at `d` on to `h'`. -/
def given (h h' d n : Nat) (xs : List Lot) : List Lot :=
  ⟨d, out h d xs - n, h⟩ :: ⟨d, n, h'⟩ :: xs.filter (keep h d)

theorem paid_out (h d n g e : Nat) (xs : List Lot) (le : n ≤ out h d xs) :
    out g e (paid h d n xs) + (if g = h ∧ e = d then n else 0) = out g e xs := by
  simp only [paid, out, out_rest]
  by_cases q : g = h ∧ e = d
  · rw [q.1, q.2]
    simp only [and_self, ite_true]
    omega
  · have q' : ¬ (h = g ∧ d = e) := fun r => q ⟨r.1.symm, r.2.symm⟩
    simp only [q, q', ite_false]
    omega

theorem paid_through (h d n u : Nat) (xs : List Lot) (le : n ≤ out h d xs) :
    through u (paid h d n xs) + (if d ≤ u then n else 0) = through u xs := by
  rw [through_rest h d u xs]
  simp only [paid, through]
  split <;> omega

theorem given_out (h h' d n g e : Nat) (xs : List Lot) (le : n ≤ out h d xs) :
    out g e (given h h' d n xs) + (if g = h ∧ e = d then n else 0) = out g e xs + if g = h' ∧ e = d then n else 0 := by
  simp only [given, out, out_rest]
  by_cases q : g = h ∧ e = d
  · rw [q.1, q.2]
    by_cases r : h' = h
    · rw [r]
      simp only [and_self, ite_true]
      omega
    · have r' : ¬ h = h' := fun x => r x.symm
      simp only [r, r', and_self, false_and, ite_true, ite_false]
      omega
  · have q' : ¬ (h = g ∧ d = e) := fun r => q ⟨r.1.symm, r.2.symm⟩
    simp only [q, q', ite_false]
    by_cases q2 : g = h' ∧ e = d
    · rw [q2.1, q2.2]
      simp only [and_self, ite_true]
      omega
    · have q2' : ¬ (h' = g ∧ d = e) := fun r => q2 ⟨r.1.symm, r.2.symm⟩
      simp only [q2, q2', ite_false]
      omega

theorem given_through (h h' d n u : Nat) (xs : List Lot) (le : n ≤ out h d xs) :
    through u (given h h' d n xs) = through u xs := by
  rw [through_rest h d u xs]
  simp only [given, through]
  split <;> omega

/-- A desk that pays claims: the time, the claims that are out, and what it has paid. -/
structure Desk where
  t : Nat
  xs : List Lot
  spent : Nat

/-- Time passes; a holder is paid `n` units of its claims due at `d`; or a holder passes `n` units on to another. The claims
after a step are a function of the claims before and of what the step says, so whoever saw the steps knows the desk. -/
inductive Move : Desk → Act Nat Unit → Desk → Prop
  | wait (s : Desk) (u : Nat) (later : s.t ≤ u) : Move s ⟨none, none, fun _ => 0, fun _ => 0, fun _ _ => 0⟩ ⟨u, s.xs, s.spent⟩
  | pay (s : Desk) (h d n : Nat) (due : d ≤ s.t) (pos : 0 < n) (has : n ≤ out h d s.xs) :
      Move s ⟨some h, some h, fun _ => n, fun _ => 0, fun _ _ => 0⟩ ⟨s.t, paid h d n s.xs, s.spent + n⟩
  | give (s : Desk) (h h' d n : Nat) (pos : 0 < n) (has : n ≤ out h d s.xs) :
      Move s ⟨some h, none, fun _ => 0, fun _ => 0, fun _ _ => 0⟩ ⟨s.t, given h h' d n s.xs, s.spent⟩

/-- The desk with `cash` in hand: it holds the cash less what it paid. -/
def desk (cash : Nat) : Component Desk Unit Nat Nat where
  terms := terms
  view d s := decide (d ≤ s.t)
  has s h d := out h d s.xs
  held s _ := cash - s.spent
  now s := s.t
  step := Move

/-- The desk is where requests have brought the book, the book counts no credit, and the cash is what it requires. -/
def Sound (b : Book) (cash : Nat) (s : Desk) : Prop := Tender b s.t s.xs s.spent ∧ required b ≤ cash ∧ b.credits = []

theorem Sound.pay {b : Book} {cash : Nat} {s : Desk} (h : Sound b cash s) {g d n : Nat} (due : d ≤ s.t)
    (has : n ≤ out g d s.xs) : Sound b cash ⟨s.t, paid g d n s.xs, s.spent + n⟩ ∧ s.spent + n ≤ cash := by
  have t : Tender b s.t (paid g d n s.xs) (s.spent + n) :=
    Tender.take (x := ⟨d, n, 0⟩)
      (Tender.reshape h.1 fun u => by have := paid_through g d n u s.xs has; simp only [through]; omega) due
  have fits := (solvency b cash).mpr h.2.1 _ _ _ t
  have none : b.income s.t = 0 := by simp [Book.income, h.2.2, through]
  exact ⟨⟨t, h.2⟩, by omega⟩

theorem open_iff {cash : Nat} {s : Desk} {d : Nat} : (desk cash).Open s d ↔ d ≤ s.t := by
  show ((if decide (d ≤ s.t) = true then some (fun _ : Unit => 1) else none).isSome = true) ↔ _
  by_cases q : d ≤ s.t <;> simp [q]

/-- **A desk whose cash is what its book requires keeps its terms against everybody.** -/
theorem dated_honors (b : Book) (cash : Nat) : Honors (desk cash) (Sound b cash) where
  keeps := by
    intro s t x h m
    cases m with
    | wait u later => exact ⟨Tender.wait h.1 later, h.2⟩
    | pay g d n due pos has => exact (h.pay due has).1
    | give g g' d n pos has => exact ⟨Tender.reshape h.1 fun u => (given_through g g' d n u s.xs has).symm, h.2⟩
  clock := by
    intro s t x _ m
    cases m with
    | wait u later => exact later
    | pay g d n due pos has => exact Nat.le_refl _
    | give g g' d n pos has => exact Nat.le_refl _
  balance := by
    intro s t x h m a
    cases m with
    | wait u later => rfl
    | pay g d n due pos has =>
      have := (h.pay due has).2
      show cash - (s.spent + n) + n = cash - s.spent + 0
      omega
    | give g g' d n pos has => rfl
  drifts := by
    intro s t x k _ m _ _
    refine .inr fun was => ?_
    cases m with
    | wait u later =>
      have w : k ≤ s.t := of_decide_eq_true was
      exact decide_eq_true (Nat.le_trans w later)
    | pay g d n due pos has => exact was
    | give g g' d n pos has => exact was
  stays := by
    intro s t x k _ m op _
    cases m with
    | wait u later => exact open_iff.mpr (Nat.le_trans (open_iff.mp op) later)
    | pay g d n due pos has => exact open_iff.mpr (open_iff.mp op)
    | give g g' d n pos has => exact open_iff.mpr (open_iff.mp op)
  consent := by
    intro s t x h k _ m lt
    cases m with
    | wait u later => exact absurd lt (Nat.lt_irrefl _)
    | pay g d n due pos has =>
      have lt' : out h k (paid g d n s.xs) < out h k s.xs := lt
      by_cases c : h = g ∧ k = d
      · exact .inl ⟨congrArg some c.1.symm, fun ks _ a => Nat.le_of_eq (tenderedBy_eq_zero_of_no_hand _ a (fun _ => rfl) ks)⟩
      · have := paid_out g d n h k s.xs has
        rw [ite_eq_right c] at this
        omega
    | give g g' d n pos has =>
      have lt' : out h k (given g g' d n s.xs) < out h k s.xs := lt
      by_cases c : h = g ∧ k = d
      · exact .inl ⟨congrArg some c.1.symm, fun ks _ a => Nat.le_of_eq (tenderedBy_eq_zero_of_no_hand _ a (fun _ => rfl) ks)⟩
      · have := given_out g g' d n h k s.xs has
        rw [ite_eq_right c] at this
        omega
  collects := by
    intro s h d p n i can pos has
    have due : d ≤ s.t := by
      rcases Nat.lt_or_ge s.t d with late | ok
      · have c : (if decide (d ≤ s.t) = true then some (fun _ : Unit => 1) else none) = some p := can
        simp only [decide_eq_false (Nat.not_le_of_gt late), Bool.false_eq_true, ite_false] at c
        cases c
      · exact ok
    have hp : p = fun _ => 1 := by
      have c : (if decide (d ≤ s.t) = true then some (fun _ : Unit => 1) else none) = some p := can
      simp only [decide_eq_true due, ite_true] at c
      exact (Option.some.inj c).symm
    have has' : n ≤ out h d s.xs := has
    refine ⟨_, _, Move.pay s h d n due pos has', rfl, rfl, fun _ => ?_, fun _ => rfl, ?_, fun h' k' ne => ?_, rfl,
      fun _ _ => rfl⟩
    · rw [hp, Nat.mul_one]
    · have := paid_out h d n h d s.xs has'
      simp only [and_self, ite_true] at this
      exact this
    · have := paid_out h d n h' k' s.xs has'
      have q : ¬ (h' = h ∧ k' = d) := fun r => ne.elim (fun a => a r.1) (fun b => b r.2)
      rw [ite_eq_right q] at this
      show out h' k' (paid h d n s.xs) = out h' k' s.xs
      omega
  ticks := by
    intro s u _ later
    exact ⟨_, _, Move.wait s u later, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl⟩
  opens := by
    intro s d _ due _
    exact ⟨_, .refl, open_iff.mpr due⟩

/-- A desk that begins with the book's claims and the cash it requires. -/
theorem sound_start (b : Book) {cash : Nat} (t : Nat) (h : required b ≤ cash) (none : b.credits = []) :
    Sound b cash ⟨t, b.claims, 0⟩ :=
  ⟨Tender.start t, h, none⟩

/-- **From its date on a holder is paid all it has**, by steps that need nobody else, after any payments and gifts of
anybody. -/
theorem due_is_paid {b : Book} {cash : Nat} {s₀ s : Desk} (h₀ : Sound b cash s₀) (before : Reach (desk cash) s₀ s)
    (who d : Nat) (pos : 0 < out who d s.xs) (u : Nat) (due : d ≤ u) (later : s.t ≤ u) :
    ∃ t x v, Reach (desk cash) s t ∧ t.t = u ∧ Move t x v ∧ x.who = some who ∧ x.to = some who ∧
      x.out () = out who d s.xs ∧ out who d v.xs = 0 := by
  have h : Sound b cash s := Honors.reach (dated_honors b cash) h₀ before
  obtain ⟨_, t, x, v, p, _, r, nt, _, hp, tv, w, to, paid, _, _, gone, _⟩ := (dated_honors b cash).due_paid h who d pos u due later
  have nt' : t.t = u := nt
  have c : (if decide (d ≤ t.t) = true then some (fun _ : Unit => 1) else none) = some p := hp
  rw [nt'] at c
  simp only [decide_eq_true due, ite_true] at c
  have pe : p = fun _ => 1 := (Option.some.inj c).symm
  exact ⟨t, x, v, r, nt', tv, w, to, by rw [paid (), pe, Nat.mul_one]; rfl, gone⟩

end Dated

/-! ## One series of claims that are assets -/

namespace Series

/-- An asset of the ledger, by its number. -/
abbrev Asset := BitVec 64

/-- A claim due at `T` that is the asset `claim`: whoever hands one in from then on is paid one of `cash`. -/
def terms (cash claim : Asset) (T : Nat) : Terms Asset where
  View := Bool
  exit due := if due then some fun a => if a = cash then 1 else 0 else none
  drift v w := v = true → w = true
  hand a := if a = claim then 1 else 0
  pushed _ := false
  due := T

/-- The time, how many claims are out, and the cash. -/
structure Till where
  t : Nat
  out : Nat
  cash : Nat

/-- Time passes; anybody pays `n` and is given `n` claims; or whoever has `n` claims hands them in, from `T` on, for `n`. -/
inductive Move (cash claim : Asset) (T cap : Nat) : Till → Act Unit Asset → Till → Prop
  | wait (s : Till) (u : Nat) (later : s.t ≤ u) :
      Move cash claim T cap s ⟨none, none, fun _ => 0, fun _ => 0, fun _ _ => 0⟩ ⟨u, s.out, s.cash⟩
  | issue (s : Till) (n : Nat) (room : s.out + n ≤ cap) :
      Move cash claim T cap s
        ⟨none, none, fun a => if a = claim then n else 0, fun a => if a = cash then n else 0, fun _ _ => 0⟩
        ⟨s.t, s.out + n, s.cash + n⟩
  | redeem (s : Till) (n : Nat) (due : T ≤ s.t) (has : n ≤ s.out) :
      Move cash claim T cap s
        ⟨some (), some (), fun a => if a = cash then n else 0, fun a => if a = claim then n else 0, fun _ _ => 0⟩
        ⟨s.t, s.out - n, s.cash - n⟩

/-- The issuer: of `cap` claims it holds those that are not out, and it holds the cash. Nobody is named: the claims are
an asset of the ledger, and whoever has them has what `has` counts. On the ledger the account that issues the asset owes
what is out of it (`PanZk.Zkvm.Rights.Ledger.Stands`, with `cap` for the asset's credit). -/
def issuer (cash claim : Asset) (T cap : Nat) : Component Till Asset Unit Unit where
  terms _ := terms cash claim T
  view _ s := decide (T ≤ s.t)
  has s _ _ := s.out
  held s a := if a = cash then s.cash else if a = claim then cap - s.out else 0
  now s := s.t
  step := Move cash claim T cap

def Sound (cap : Nat) (s : Till) : Prop := s.out ≤ s.cash ∧ s.out ≤ cap

theorem open_iff {cash claim : Asset} {T cap : Nat} {s : Till} : (issuer cash claim T cap).Open s () ↔ T ≤ s.t := by
  show ((if decide (T ≤ s.t) = true then some (fun a : Asset => if a = cash then 1 else 0) else none).isSome = true) ↔ _
  by_cases q : T ≤ s.t <;> simp [q]

theorem exit_some {cash claim : Asset} {T cap : Nat} {s : Till} {p : Asset → Nat}
    (can : ((issuer cash claim T cap).terms ()).exit ((issuer cash claim T cap).view () s) = some p) :
    T ≤ s.t ∧ p = fun a => if a = cash then 1 else 0 := by
  have c : (if decide (T ≤ s.t) = true then some (fun a : Asset => if a = cash then 1 else 0) else none) = some p := can
  by_cases d : T ≤ s.t
  · rw [ite_eq_left (decide_eq_true d)] at c
    exact ⟨d, (Option.some.inj c).symm⟩
  · rw [ite_eq_right fun q => d (of_decide_eq_true q)] at c
    cases c

/-- **An issuer that holds a unit of cash for every claim that is out keeps its terms against everybody.** The claim is
another asset than the cash. -/
theorem issuer_honors {cash claim : Asset} (ne : claim ≠ cash) (T cap : Nat) :
    Honors (issuer cash claim T cap) (Sound cap) where
  keeps := by
    intro s t x h m
    cases m with
    | wait u later => exact h
    | issue n room => exact ⟨Nat.add_le_add_right h.1 n, room⟩
    | redeem n due has => exact ⟨Nat.sub_le_sub_right h.1 n, Nat.le_trans (Nat.sub_le _ _) h.2⟩
  clock := by
    intro s t x _ m
    cases m with
    | wait u later => exact later
    | issue n room => exact Nat.le_refl _
    | redeem n due has => exact Nat.le_refl _
  balance := by
    intro s t x h m a
    obtain ⟨h1, h2⟩ := h
    cases m with
    | wait u later => rfl
    | issue n room =>
      show (if a = cash then s.cash + n else if a = claim then cap - (s.out + n) else 0) + (if a = claim then n else 0) =
        (if a = cash then s.cash else if a = claim then cap - s.out else 0) + (if a = cash then n else 0)
      by_cases e₁ : a = cash
      · have e₂ : ¬ a = claim := fun q => ne (q.symm.trans e₁)
        simp only [ite_eq_left e₁, ite_eq_right e₂] <;> omega
      · by_cases e₂ : a = claim
        · simp only [ite_eq_right e₁, ite_eq_left e₂] <;> omega
        · simp only [ite_eq_right e₁, ite_eq_right e₂] <;> omega
    | redeem n due has =>
      show (if a = cash then s.cash - n else if a = claim then cap - (s.out - n) else 0) + (if a = cash then n else 0) =
        (if a = cash then s.cash else if a = claim then cap - s.out else 0) + (if a = claim then n else 0)
      by_cases e₁ : a = cash
      · have e₂ : ¬ a = claim := fun q => ne (q.symm.trans e₁)
        simp only [ite_eq_left e₁, ite_eq_right e₂] <;> omega
      · by_cases e₂ : a = claim
        · simp only [ite_eq_right e₁, ite_eq_left e₂] <;> omega
        · simp only [ite_eq_right e₁, ite_eq_right e₂] <;> omega
  drifts := by
    intro s t x k _ m _ _
    refine .inr fun was => ?_
    cases m with
    | wait u later =>
      have w : T ≤ s.t := of_decide_eq_true was
      exact decide_eq_true (Nat.le_trans w later)
    | issue n room => exact was
    | redeem n due has => exact was
  stays := by
    intro s t x k _ m op _
    cases m with
    | wait u later => exact open_iff.mpr (Nat.le_trans (open_iff.mp op) later)
    | issue n room => exact open_iff.mpr (open_iff.mp op)
    | redeem n due has => exact open_iff.mpr (open_iff.mp op)
  consent := by
    intro s t x h k _ m lt
    cases m with
    | wait u later => exact absurd lt (Nat.lt_irrefl _)
    | issue n room =>
      have lt' : s.out + n < s.out := lt
      omega
    | redeem n due has =>
      refine .inl ⟨rfl, tenderedBy_le_of_single_kind _ (k₀ := ()) (fun _ _ => rfl) fun a => ?_⟩
      show (s.out - (s.out - n)) * (if a = claim then 1 else 0) ≤ if a = claim then n else 0
      exact BearerSeries.tender_bound claim _ n a
  collects := by
    intro s h k p n i can pos has
    obtain ⟨due, hp⟩ := exit_some can
    have has' : n ≤ s.out := has
    refine ⟨_, _, Move.redeem s n due has', rfl, rfl, fun a => ?_, fun a => ?_, ?_, fun h' k' ne => ?_, rfl, fun _ _ => rfl⟩
    · rw [hp]
      show (if a = cash then n else 0) = n * (if a = cash then 1 else 0)
      by_cases q : a = cash
      · simp only [ite_eq_left q] <;> omega
      · simp only [ite_eq_right q] <;> omega
    · show (if a = claim then n else 0) = n * ((if a = claim then 1 else 0) + 0)
      by_cases q : a = claim
      · simp only [ite_eq_left q] <;> omega
      · simp only [ite_eq_right q] <;> omega
    · show s.out - n + n = s.out
      omega
    · exact ne.elim (fun a => absurd rfl a) (fun b => absurd rfl b)
  ticks := by
    intro s u _ later
    exact ⟨_, _, Move.wait s u later, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl⟩
  opens := by
    intro s k _ due _
    exact ⟨_, .refl, open_iff.mpr due⟩

/-- An issuer that begins with nothing out. -/
theorem sound_start (cap t : Nat) : Sound cap ⟨t, 0, 0⟩ := ⟨Nat.le_refl 0, Nat.zero_le cap⟩

/-- **Whoever has claims hands them in from `T` on and is paid one for one**, whatever anybody did before: bought, redeemed
or waited. How the claims came to whoever has them is not the issuer's business. -/
theorem claim_is_paid {cash claim : Asset} (ne : claim ≠ cash) {T cap : Nat} {s w : Till} (h : Sound cap s)
    (r : Reach (issuer cash claim T cap) s w) (due : T ≤ w.t) (n : Nat) (pos : 0 < n) (has : n ≤ w.out) :
    ∃ x u, Move cash claim T cap w x u ∧ x.out cash = n ∧ x.put claim = n ∧ x.put cash = 0 ∧ u.out + n = w.out := by
  have can : ((issuer cash claim T cap).terms ()).exit ((issuer cash claim T cap).view () w) =
      some fun a => if a = cash then 1 else 0 := by
    show (if decide (T ≤ w.t) = true then some (fun a : Asset => if a = cash then 1 else 0) else none) = _
    rw [ite_eq_left (decide_eq_true due)]
  obtain ⟨x, u, wu, _, _, out, put, hk, _, _, _⟩ :=
    (issuer_honors ne T cap).collects () () n (Honors.reach (issuer_honors ne T cap) h r) can pos has
  refine ⟨x, u, wu, ?_, ?_, ?_, hk⟩
  · rw [out cash]
    show n * (if cash = cash then 1 else 0) = n
    rw [ite_eq_left rfl, Nat.mul_one]
  · rw [put claim]
    show n * ((if claim = claim then 1 else 0) + 0) = n
    rw [ite_eq_left rfl]; omega
  · rw [put cash]
    show n * ((if cash = claim then 1 else 0) + 0) = 0
    rw [ite_eq_right (Ne.symm ne)]; omega

/-- A series of 100 claims on asset 7 against asset 1, due at slot 10: three are bought, and from slot 10 they are paid. -/
theorem example_paid :
    ∃ x u, Move (1#64) (7#64) 10 100 ⟨10, 3, 3⟩ x u ∧ x.out (1#64) = 3 ∧ x.put (7#64) = 3 ∧ x.put (1#64) = 0 ∧ u.out + 3 = 3 :=
  claim_is_paid (cash := 1#64) (claim := 7#64) (by decide) (s := ⟨10, 3, 3⟩) ⟨Nat.le_refl 3, by decide⟩ .refl
    (Nat.le_refl 10) 3 (by decide) (Nat.le_refl 3)

end Series

#assert_std_axioms Ladder.ladder_honors Ladder.lots_kept Ladder.tap_out_paid Dated.dated_honors Dated.due_is_paid
  Series.issuer_honors Series.claim_is_paid Series.example_paid

end Coordination.Rights
