-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.Zkvm.DirectoryQuorumCert1024.Algebra

/-!
# How a locked batch of compact orders ends

The seats of a locked batch each give one row: for every cell (a coefficient of an order's opening) the
value, at the seat's point, of a polynomial with at most `threshold` coefficients (the key's share times
the ciphertext, plus the seat's pad). The rows of any threshold of seats combine to the constant
coefficients, so every opener finds the same orders and the same ending (`one_ending`), and no clock, round
or logged choice of rows is needed:

* `answered`: whatever a member was asked before, by whichever openers, it answers an opener that shows a
  threshold of verified rows with its signature under that one ending.
* `any_opener_finishes`: the rows of the honest seats are a threshold, and the honest seats' answers a quorum.
* `one_receipt`: two receipts are for one ending. This needs the members' logs alone, and no premise about rows.

One seat is one unit of stake. `Sound` is what the row proof has to give: a row that passes has the
committed polynomials' values. It is a premise here, and so is that an honest seat holds its row
(`complete`): a member votes for the lock only while it holds its checked share and pads. That messages
arrive in the end is in the shape of `any_opener_finishes`: it speaks of the answers to an opener that was
heard. With more than `faults` seats away nothing here ends a batch, and no lock is made either.
-/
namespace PanZk.Pool.CompactBatchEnding

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing PanZk.Zkvm.QuorumCert

/-! ## What the orders come to -/

structure Order where
  index : Nat
  nullifiers : List Nat
  deposit : Nat
  deriving DecidableEq, Repr

inductive Disposition where
  | valid (index terms : Nat)
  | malformed (index charge : Nat)
  deriving DecidableEq, Repr

/-- `closed`: the orders open and do not clear (no price, or a sum too large). Nobody pays and nobody is paid. -/
inductive Ending where
  | closed
  | settled (entries : List Disposition) (payments : List (Nat × Nat))
  deriving DecidableEq, Repr

variable {R ι : Type} [LawfulCommRing R] [DecidableEq R]

structure Batch (R ι : Type) where
  orders : List Order
  spoilerFee : Nat
  seats : List Nat
  faults : Nat
  distinct : seats.Nodup
  bound : 3 * faults < seats.length
  point : Nat → R
  inv : R → R
  /-- The polynomial of each cell, constant coefficient first. -/
  poly : ι → List R
  check : Nat → (ι → R) → Bool
  /-- The terms of an order in the opened cells, or that there are none. -/
  read : Order → (ι → R) → Option Nat
  clear : List (Nat × Nat) → Option (List (Nat × Nat))

namespace Batch

def threshold (b : Batch R ι) : Nat := b.seats.length - b.faults

abbrev Rows (R ι : Type) := List (Nat × (ι → R))

def value (b : Batch R ι) (i : Nat) : ι → R := fun c => horner (b.poly c) (b.point i)
def opened (b : Batch R ι) : ι → R := fun c => (b.poly c).headD zero

/-- The combination of the rows at zero: it reads rows, and knows no polynomial. -/
def combine (b : Batch R ι) (xs : Rows R ι) : ι → R := fun c =>
  lsum (xs.map fun x => mul (lagAt b.inv (xs.map fun y => b.point y.1) zero (b.point x.1)) (x.2 c))

def classify (b : Batch R ι) (open_ : ι → R) (o : Order) : Disposition :=
  match b.read o open_ with
  | some terms => .valid o.index terms
  | none => .malformed o.index (min b.spoilerFee o.deposit)

def traders (ds : List Disposition) : List (Nat × Nat) :=
  ds.filterMap fun
    | .valid j t => some (j, t)
    | .malformed .. => none

def ending (b : Batch R ι) (open_ : ι → R) : Ending :=
  let ds := b.orders.map (b.classify open_)
  match b.clear (traders ds) with
  | some payments => .settled ds payments
  | none => .closed

/-- What a member checks of the rows it is shown. -/
def shows (b : Batch R ι) (xs : Rows R ι) : Bool :=
  decide (b.threshold ≤ xs.length) && decide (xs.map Prod.fst).Nodup &&
    xs.all fun x => decide (x.1 ∈ b.seats) && b.check x.1 x.2

/-- The premises on the dealt key and pads, the seats' points and the row proof. -/
structure Sound (b : Batch R ι) : Prop where
  points : PointsOk b.inv (b.seats.map b.point)
  degree : ∀ c, (b.poly c).length ≤ b.threshold
  row : ∀ i ∈ b.seats, ∀ r, b.check i r = true → r = b.value i

/-! ## Any threshold of rows opens the same values -/

omit [DecidableEq R] in
theorem points_of_some {inv : R → R} {point : Nat → R} {seats : List Nat}
    (h : PointsOk inv (seats.map point)) :
    ∀ {is : List Nat}, is.Nodup → (∀ i ∈ is, i ∈ seats) → PointsOk inv (is.map point) := by
  have inj : ∀ {l : List Nat}, (l.map point).Nodup → ∀ i ∈ l, ∀ j ∈ l, point i = point j → i = j := by
    intro l
    induction l with
    | nil => intro _ i hi; cases hi
    | cons a l ih =>
      intro nd i hi j hj e
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hi with hi | hi <;> rcases List.mem_cons.mp hj with hj | hj
      · rw [hi, hj]
      · exact (ha (List.mem_map.mpr ⟨j, hj, by rw [← e, hi]⟩)).elim
      · exact (ha (List.mem_map.mpr ⟨i, hi, by rw [e, hj]⟩)).elim
      · exact ih hl i hi j hj e
  intro is nd sub
  refine ⟨?_, ?_⟩
  · induction is with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_, ih hl fun i hi => sub i (List.mem_cons_of_mem a hi)⟩
      intro hm
      obtain ⟨j, hj, e⟩ := List.mem_map.mp hm
      have := inj h.1 j (sub j (List.mem_cons_of_mem a hj)) a (sub a List.mem_cons_self) e
      exact ha (this ▸ hj)
  · intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact h.2 _ (List.mem_map_of_mem (sub i hi)) _ (List.mem_map_of_mem (sub j hj)) hne

omit [LawfulCommRing R] [DecidableEq R] in
theorem shows_iff (b : Batch R ι) (xs : Rows R ι) :
    b.shows xs = true ↔ b.threshold ≤ xs.length ∧ (xs.map Prod.fst).Nodup ∧
      ∀ x ∈ xs, x.1 ∈ b.seats ∧ b.check x.1 x.2 = true := by
  simp [shows, List.all_eq_true, and_assoc]

theorem combine_shown (b : Batch R ι) (s : b.Sound) (xs : Rows R ι) (h : b.shows xs = true) :
    b.combine xs = b.opened := by
  obtain ⟨enough, nd, each⟩ := (b.shows_iff xs).mp h
  have seats : ∀ i ∈ xs.map Prod.fst, i ∈ b.seats := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact (each x hx).1
  have pts := points_of_some s.points nd seats
  rw [List.map_map] at pts
  funext c
  have len : (b.poly c).length ≤ (xs.map (b.point ∘ Prod.fst)).length := by
    rw [List.length_map]
    exact Nat.le_trans (s.degree c) enough
  have l0 := lagrange_zero b.inv pts (b.poly c) len
  rw [lsum_map_map] at l0
  refine Eq.trans ?_ l0
  refine lsum_map_congr fun x hx => ?_
  have hv := s.row x.1 (each x hx).1 x.2 (each x hx).2
  show mul _ (x.2 c) = mul _ (horner (b.poly c) (b.point x.1))
  rw [hv]
  rfl

/-- **One ending.** Whoever opens, and with whichever rows. -/
theorem one_ending (b : Batch R ι) (s : b.Sound) (xs ys : Rows R ι)
    (hx : b.shows xs = true) (hy : b.shows ys = true) :
    b.ending (b.combine xs) = b.ending (b.combine ys) := by
  rw [b.combine_shown s xs hx, b.combine_shown s ys hy]

omit [LawfulCommRing R] [DecidableEq R] in
/-- An order that does not open pays alone, and is no part of what the others clear. -/
theorem malformed_is_local (b : Batch R ι) (v : ι → R) (o : Order) (bad : b.read o v = none)
    (rest : List Disposition) :
    b.classify v o = .malformed o.index (min b.spoilerFee o.deposit) ∧
      traders (b.classify v o :: rest) = traders rest := by
  simp [classify, bad, traders]

/-! ## The members' logs -/

/-- A member's log has one vote for the batch, and outlives a restart. An opener that shows too little, or
other than what the log has, gets nothing and changes nothing. -/
def ask (b : Batch R ι) (log : Option Ending) (xs : Rows R ι) : Option Ending :=
  if b.shows xs then log.or (some (b.ending (b.combine xs))) else log

/-- What it answers: its vote, when that is for the ending that the rows shown come to. -/
def answer (b : Batch R ι) (log : Option Ending) (xs : Rows R ι) : Option Ending :=
  if b.shows xs then (b.ask log xs).filter (· = b.ending (b.combine xs)) else none

def after (b : Batch R ι) (asked : List (Rows R ι)) : Option Ending := asked.foldl b.ask none

theorem ask_keeps (b : Batch R ι) (log : Option Ending) (xs : Rows R ι) (e : Ending)
    (h : log = some e) : b.ask log xs = some e := by
  simp only [ask]; split <;> simp [h]

theorem log_is_the_ending (b : Batch R ι) (s : b.Sound) (asked : List (Rows R ι)) :
    b.after asked = none ∨ b.after asked = some (b.ending b.opened) := by
  have : ∀ log, log = none ∨ log = some (b.ending b.opened) →
      asked.foldl b.ask log = none ∨ asked.foldl b.ask log = some (b.ending b.opened) := by
    induction asked with
    | nil => exact fun _ h => h
    | cons xs l ih =>
      intro log h
      refine ih _ ?_
      cases hs : b.shows xs with
      | false => simpa [ask, hs] using h
      | true =>
        right
        rcases h with rfl | rfl <;> simp [ask, hs, b.combine_shown s xs hs]
  exact this none (.inl rfl)

/-- **No split.** After any openers whatever, honest or not, restarted or beside each other, a member
answers the next one that shows a threshold of verified rows, and with the one ending. -/
theorem answered (b : Batch R ι) (s : b.Sound) (asked : List (Rows R ι)) (xs : Rows R ι)
    (h : b.shows xs = true) : b.answer (b.after asked) xs = some (b.ending b.opened) := by
  rcases b.log_is_the_ending s asked with e | e <;>
    simp [answer, ask, h, e, b.combine_shown s xs h]

/-! ## Quorums -/

private theorem overlap_bound (roster : List Nat) (a c bad : Nat → Bool)
    (h : ∀ i ∈ roster, a i → c i → bad i) :
    (roster.filter a).length + (roster.filter c).length ≤
      roster.length + (roster.filter bad).length := by
  induction roster with
  | nil => simp
  | cons i is ih =>
    have tail := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h i (by simp)
    cases ha : a i <;> cases hb : c i <;> cases hc : bad i <;>
      simp [ha, hb, hc] at hi ⊢ <;> omega

omit [LawfulCommRing R] [DecidableEq R] in
theorem honest_intersection (b : Batch R ι) (a c bad : Nat → Bool)
    (qa : b.threshold ≤ (b.seats.filter a).length)
    (qc : b.threshold ≤ (b.seats.filter c).length)
    (few : (b.seats.filter bad).length ≤ b.faults) :
    ∃ i ∈ b.seats, a i = true ∧ c i = true ∧ bad i = false := by
  apply Classical.byContradiction
  intro no
  have bound := overlap_bound b.seats a c bad (by
    intro i hi ha hc
    cases he : bad i
    · exact False.elim (no ⟨i, hi, ha, hc, he⟩)
    · rfl)
  have hb := b.bound
  unfold threshold at qa qc
  omega

/-- A receipt: a threshold of seats whose signatures under `e` verify. -/
def receipt (b : Batch R ι) (signs : Nat → Ending → Bool) (e : Ending) : Prop :=
  b.threshold ≤ (b.seats.filter fun i => signs i e).length

/-- **One receipt.** An honest seat signs what its log has. -/
theorem one_receipt (b : Batch R ι) (bad : Nat → Bool) (signs : Nat → Ending → Bool)
    (log : Nat → Option Ending) (few : (b.seats.filter bad).length ≤ b.faults)
    (once : ∀ i ∈ b.seats, bad i = false → ∀ e, signs i e = true → log i = some e)
    (x y : Ending) (hx : b.receipt signs x) (hy : b.receipt signs y) : x = y := by
  obtain ⟨i, hi, ha, hc, hb⟩ := b.honest_intersection _ _ bad hx hy few
  exact Option.some.inj ((once i hi hb x ha).symm.trans (once i hi hb y hc))

omit [LawfulCommRing R] [DecidableEq R] in
theorem honest_are_enough (b : Batch R ι) (bad : Nat → Bool)
    (few : (b.seats.filter bad).length ≤ b.faults) :
    b.threshold ≤ (b.seats.filter fun i => !bad i).length := by
  have : ∀ l : List Nat, l.length = (l.filter bad).length + (l.filter fun i => !bad i).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => cases h : bad a <;> simp [h] <;> omega
  have := this b.seats
  unfold threshold
  omega

/-- **Any opener finishes.** The honest seats' own rows are shown, whatever each seat was asked before
(`asked`), and their answers to them are a receipt for the one ending. -/
theorem any_opener_finishes (b : Batch R ι) (s : b.Sound) (bad : Nat → Bool)
    (few : (b.seats.filter bad).length ≤ b.faults)
    (complete : ∀ i ∈ b.seats, bad i = false → b.check i (b.value i) = true)
    (asked : Nat → List (Rows R ι)) :
    let xs := (b.seats.filter fun i => !bad i).map fun i => (i, b.value i)
    b.shows xs = true ∧
      b.receipt (fun i e => !bad i && decide (b.answer (b.after (asked i)) xs = some e))
        (b.ending b.opened) := by
  intro xs
  have shown : b.shows xs = true := by
    refine (b.shows_iff xs).mpr ⟨?_, ?_, ?_⟩
    · rw [List.length_map]; exact b.honest_are_enough bad few
    · have : xs.map Prod.fst = b.seats.filter fun i => !bad i := by
        simp [xs, List.map_map, Function.comp_def]
      rw [this]; exact b.distinct.sublist List.filter_sublist
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hs, hb⟩ := List.mem_filter.mp hi
      exact ⟨hs, complete i hs (by simpa using hb)⟩
  refine ⟨shown, ?_⟩
  have same : (b.seats.filter fun i => !bad i &&
      decide (b.answer (b.after (asked i)) xs = some (b.ending b.opened))) =
      b.seats.filter fun i => !bad i :=
    List.filter_congr fun i _ => by simp [b.answered s (asked i) xs shown]
  show b.threshold ≤ _
  rw [same]
  exact b.honest_are_enough bad few

/-! ## Notes that were opened and not spent -/

/-- What the ledger keeps of a batch's orders: every nullifier that is not spent, and all of them when the
batch's payments are rolled back. -/
def remember (b : Batch R ι) (old spent : List Nat) (rollback : Bool) : List Nat :=
  (b.orders.flatMap Order.nullifiers ++ old).filter fun n => rollback || !spent.contains n

def admits (opened inputs : List Nat) : Bool := !inputs.any fun n => opened.contains n

omit [LawfulCommRing R] [DecidableEq R] in
theorem renew_before_reorder (b : Batch R ι) (old spent inputs : List Nat) (rollback : Bool)
    (j : Order) (hj : j ∈ b.orders) (n : Nat) (hn : n ∈ j.nullifiers) (again : n ∈ inputs)
    (live : rollback = true ∨ n ∉ spent) : admits (b.remember old spent rollback) inputs = false := by
  have hm : n ∈ b.remember old spent rollback := by
    refine List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, hj, hn⟩), ?_⟩
    rcases live with h | h <;> simp [h]
  have : (inputs.any fun n => (b.remember old spent rollback).contains n) = true :=
    List.any_eq_true.mpr ⟨n, again, List.contains_iff_mem.mpr hm⟩
  simp only [admits, this, Bool.not_true]

end Batch

/-! ## Four seats, one of them bad -/

section Demo
open Batch

private def f (n : Nat) : Fp61 := Fp61.ofNat n

/-- The inverses of 1, 2, 3 and of their negatives: all that four points need. -/
private def small (d : Fp61) : Fp61 :=
  let of (n : Nat) := if n = 1 then f 1 else f ((p61 + 1) / n)
  if d.val ≤ 3 then of d.val else Fp61.neg (of (p61 - d.val))

/-- Order 0 is junk (its cell opens to 0), order 1 has the terms 5. -/
private def demo : Batch Fp61 (Fin 2) where
  orders := [⟨0, [2], 3⟩, ⟨1, [3], 4⟩]
  spoilerFee := 2
  seats := [0, 1, 2, 3]
  faults := 1
  distinct := by decide
  bound := by decide
  point i := f (i + 1)
  inv := small
  poly c := if c = 0 then [f 0, f 7, f 11] else [f 5, f 13, f 17]
  check i r := decide (i ∈ [0, 1, 2, 3]) &&
    [0, 1].all fun c : Fin 2 =>
      decide (r c = horner (if c = 0 then [f 0, f 7, f 11] else [f 5, f 13, f 17]) (f (i + 1)))
  read o v := let x := v (if o.index = 0 then 0 else 1); if x = f 0 then none else some x.val
  clear xs := some xs

private def rowsOf (is : List Nat) : Rows Fp61 (Fin 2) := is.map fun i => (i, demo.value i)
/-- A signed row of seat 0 that its key and pads do not give. -/
private def lie : Nat × (Fin 2 → Fp61) := (0, fun _ => f 1)

theorem demo_sound : demo.Sound where
  points := by decide +kernel
  degree := by decide +kernel
  row := by
    intro i _ r h
    funext c
    simp only [demo, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2 c (by revert c; decide)

#tooth every_threshold_gives_the_same_ending :
    ([[0, 1, 2], [3, 1, 0], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]].map fun is =>
        (demo.shows (rowsOf is), demo.ending (demo.combine (rowsOf is)))) =
      List.replicate 5 (true, .settled [.malformed 0 2, .valid 1 5] [(1, 5)]) := by decide +kernel

#tooth a_false_row_and_a_repeated_one_count_for_nothing :
    [lie :: rowsOf [1, 2], rowsOf [1, 2], rowsOf [1, 2, 2], []].map demo.shows =
      [false, false, false, false] := by decide +kernel

/-- Three members sign for a first opener, who then stops. The next has other rows. -/
#tooth a_vote_for_one_opener_answers_the_next :
    demo.answer (demo.after [[], lie :: rowsOf [1, 2], rowsOf [0, 1, 2]]) (rowsOf [1, 2, 3]) =
      some (.settled [.malformed 0 2, .valid 1 5] [(1, 5)]) := by decide +kernel

#tooth junk_still_needs_renewal : admits (demo.remember [] [3] false) [2] = false := by decide
#tooth rollback_restores_both : demo.remember [] [2, 3] true = [2, 3] := by decide

end Demo
end PanZk.Pool.CompactBatchEnding

#assert_std_axioms
  PanZk.Pool.CompactBatchEnding.Batch.combine_shown
  PanZk.Pool.CompactBatchEnding.Batch.one_ending
  PanZk.Pool.CompactBatchEnding.Batch.malformed_is_local
  PanZk.Pool.CompactBatchEnding.Batch.log_is_the_ending
  PanZk.Pool.CompactBatchEnding.Batch.answered
  PanZk.Pool.CompactBatchEnding.Batch.one_receipt
  PanZk.Pool.CompactBatchEnding.Batch.any_opener_finishes
  PanZk.Pool.CompactBatchEnding.Batch.renew_before_reorder
  PanZk.Pool.CompactBatchEnding.demo_sound
  PanZk.Pool.CompactBatchEnding.every_threshold_gives_the_same_ending
  PanZk.Pool.CompactBatchEnding.a_false_row_and_a_repeated_one_count_for_nothing
  PanZk.Pool.CompactBatchEnding.a_vote_for_one_opener_answers_the_next
  PanZk.Pool.CompactBatchEnding.junk_still_needs_renewal
  PanZk.Pool.CompactBatchEnding.rollback_restores_both
