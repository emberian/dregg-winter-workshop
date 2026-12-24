-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DispatchCircuit
import PanZk.Zkvm.CredentialGate

/-!
# Providers that meet a demand together, each telling nobody its plant

The account `solana_squared::shielded_dispatch`. A cell asks for energy, or for hours of machines, on `B` buses over `T` periods; its shape and how many of
how many custodians clear it are in its key. Providers come in by a credential, each with one plant whose steps and costs are behind a seal. The cell is cleared
by prices, a proof of each provider (`planCircuit`), and of each piece of the providers' values a proof of any one custodian who holds it (`sumCircuit`).

* `accepted_dispatch`: what the receiver takes is a dispatch (`Dispatched`), of plants that are those sealed, and each provider has a note of what its plan is
  paid at the prices. Otherwise a seal has one digest for the two openings that the proofs themselves have of one named piece (`PiecesBreak`).
* `any_t_custodians_clear`: any `t` custodians that do their part are enough for such an acceptance, whatever the other `N - t` send.
* `escrow_is_credits`, `cell_has_an_exit`: the cell holds just what it owes, whoever took what before; at its deadline an ask that was not
  answered goes back.
* `one_plant_a_credential`, `no_more_plants_than_enrolled`: a credential has one plant in a cell.

What custodians and everybody else see is in `DispatchShares`.
-/

namespace PanZk.Zkvm.SolanaSquared.ShieldedDispatch

open PanZk.Bushel.UnimodularClearing (sumGoods sumGoods_congr sumGoods_add sumGoods_zero sumGoods_mul_left sumGoods_nonneg sumGoods_le)
open PanZk.Pool.Pool5Spend (note5Commit)

set_option autoImplicit false

/-! ## What the receiver has checked -/

/-- What a clearing is of: the key's part, and the prices. -/
structure Ask where
  shape : Shape
  epoch : List Word
  demand : Nat → Nat → Nat
  price : List Word
  /-- How far from the least cost the dispatch may be. -/
  epsilon : Nat
  asset : List Word

structure Ask.WF (a : Ask) : Prop where
  some_ : 0 < a.shape.T
  short : a.shape.T ≤ 64
  epoch2 : a.epoch.length = 2
  demand12 : ∀ t < a.shape.T, ∀ b < a.shape.B, a.demand t b < 4096
  prices : a.price.length = a.shape.T * a.shape.B
  asset4 : a.asset.length = 4

def Ask.prices (a : Ask) : Nat → Nat → Nat := priceOf a.shape a.price

/-- The epoch, and a provider's place. -/
def Ask.head (a : Ask) (i : Nat) : List Word := a.epoch ++ [BitVec.ofNat 64 i]

/-- The digests of piece `a`, of a provider's. -/
def ofPiece (C : Nat) (digests : List Word) (a : Nat) : List Word := (List.range (7 * C)).map fun j => digests.getD (7 * (a * C) + j) 0#64

theorem ofPiece_at (C : Nat) (digests : List Word) (a : Nat) {c : Nat} (hc : c < C) : digestAt (ofPiece C digests a) c = digestAt digests (a * C + c) :=
  List.map_congr_left fun j hj => by
    have := List.mem_range.1 hj
    have lt : 7 * c + j < 7 * C := by omega
    simp only [ofPiece, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some]
    congr 2; omega

/-- What a provider sends: its note's commitment, and the digests of its pieces. -/
structure Sent where
  cm : List Word
  pieces : List Word

/-- What a custodian answers for piece `a`: the sum, for which its proof holds. `m` is how many providers its circuit has room for. -/
def Takes (a : Ask) (n m : Nat) (sent : Nat → Sent) (p : Nat) (total : List Word) : Prop :=
  ∃ w, (sumCircuit a.shape.seals m).Sat (sumPub a.shape.seals m (fun i => decide (i < n))
    (fun i => if i < n then ofPiece a.shape.seals (sent i).pieces p else List.replicate (7 * a.shape.seals) 0#64) total) w

/-- What satisfies the circuits of one clearing by `P` pieces, and what the receiver adds up. It laid the statements itself. -/
structure Accepted (a : Ask) (P n m : Nat) (plants : Nat → List Word) where
  ask : a.WF
  few : n ≤ most
  room : n ≤ m
  sent : Nat → Sent
  lens : ∀ i < n, (plants i).length = 7 ∧ (sent i).cm.length = 4
  trace : Nat → Nat → Word
  plans : ∀ i < n, (planCircuit a.shape P).Sat (a.head i ++ (a.price ++ (plants i ++ (a.asset ++ ((sent i).cm ++ (sent i).pieces))))) (trace i)
  total : Nat → List Word
  sums : ∀ p < P, Takes a n m sent p (total p)
  /-- The sums of the pieces add up to the demand. -/
  served : ∀ t < a.shape.T, ∀ g < a.shape.groups,
    sumW P (fun p => (total p).getD (t * a.shape.groups + g) 0#64) = BitVec.ofNat 64 (wanted a.shape a.demand t g)
  /-- And to no more than `epsilon`. -/
  near : (sumW P fun p => (total p).getD (a.shape.T * a.shape.groups) 0#64).toNat ≤ a.epsilon

section
variable {a : Ask} {P n m : Nat} {plants : Nat → List Word}

/-- What provider `i`'s proof has. -/
noncomputable def Accepted.has (A : Accepted a P n m plants) (i : Nat) (hi : i < n) :
    Plan a.shape P (a.head i) a.price (plants i) a.asset (A.sent i).cm (A.sent i).pieces :=
  Classical.choice (planCircuit_sound A.ask.some_ A.ask.short (by simp [Ask.head, A.ask.epoch2]) A.ask.prices (A.lens i hi).1 A.ask.asset4 (A.lens i hi).2 (A.plans i hi))

theorem Accepted.opened (A : Accepted a P n m plants) {p : Nat} (hp : p < P) : ∃ (r : Nat → Nat → Word) (salts : Nat → Nat → List Word),
    (∀ i < m, SumAt a.shape.seals (decide (i < n)) (if i < n then ofPiece a.shape.seals (A.sent i).pieces p else List.replicate (7 * a.shape.seals) 0#64) (r i) (salts i)) ∧
      ∀ k < 11 * a.shape.seals, (A.total p).getD k 0#64 = sumW m fun i => r i k :=
  sumCircuit_sound (fun i _ => by split <;> simp [ofPiece]) (Classical.choose_spec (A.sums p hp))

/-- What the proof for piece `p` has of provider `i`'s, and the salts. -/
noncomputable def Accepted.piece (A : Accepted a P n m plants) (p : Nat) (hp : p < P) : Nat → Nat → Word := Classical.choose (A.opened hp)
noncomputable def Accepted.salt (A : Accepted a P n m plants) (p : Nat) (hp : p < P) : Nat → Nat → List Word := Classical.choose (Classical.choose_spec (A.opened hp))

/-- **Where the seal would have failed**: at a piece of which the provider's proof has one opening and the custodian's another, of one digest. -/
def Accepted.PiecesBreak (A : Accepted a P n m plants) : Prop :=
  ∃ (i : Nat) (hi : i < n) (p : Nat) (hp : p < P) (c : Nat), c < a.shape.seals ∧ (∃ j < 11, (A.has i hi).r p (11 * c + j) ≠ A.piece p hp i (11 * c + j)) ∧
    pieceSeal ((A.has i hi).r p) c ((A.has i hi).salts p c) = pieceSeal (A.piece p hp i) c (A.salt p hp i c)

/-- The plant and the plan of provider `i`. -/
noncomputable def Accepted.plant (A : Accepted a P n m plants) (i : Nat) : Plant := if hi : i < n then (A.has i hi).v else ⟨0, 0, 0#64, 0#64, 0#64, 0#64⟩
noncomputable def Accepted.plan (A : Accepted a P n m plants) (i : Nat) : Nat → Nat := if hi : i < n then (A.has i hi).q else fun _ => 0

theorem sumW_first {f : Nat → Word} {n : Nat} : ∀ {m : Nat}, n ≤ m → (∀ i < m, n ≤ i → f i = 0#64) → sumW m f = sumW n f
  | 0, h, _ => by obtain rfl : n = 0 := by omega
                  rfl
  | m + 1, h, z => by
    by_cases e : n = m + 1
    · subst e; rfl
    · simp only [sumW]
      rw [z m (by omega) (by omega), BitVec.add_zero, sumW_first (m := m) (by omega) fun i hi => z i (by omega)]

/-- **A cell whose proofs were taken is dispatched**, by plants that are the ones sealed when the providers came in, and each provider has a note of just what
its plan is paid. -/
theorem accepted_dispatch (A : Accepted a P n m plants) : A.PiecesBreak ∨
    (Dispatched a.shape a.demand a.prices a.epsilon n A.plant A.plan ∧ ∀ i < n, (∃ salt, plants i = plantSeal (a.head i) (A.plant i) salt) ∧
      ∃ amount owner salt, (amount.toNat : Int) = credit a.shape (A.plant i) a.prices (A.plan i) ∧
        (A.sent i).cm = note5Commit a.asset amount owner (List.replicate 4 0#64) salt) := by
  refine Classical.or_iff_not_imp_left.2 fun whole => ?_
  let S := a.shape
  have hv : ∀ i (hi : i < n), A.plant i = (A.has i hi).v := fun i hi => dite_eq_left hi
  have hq : ∀ i (hi : i < n), A.plan i = (A.has i hi).q := fun i hi => dite_eq_left hi
  have sums := fun p (hp : p < P) => Classical.choose_spec (Classical.choose_spec (A.opened hp))
  -- Both proofs have the same pieces.
  have same : ∀ i (hi : i < n) p (hp : p < P), ∀ k < 11 * S.seals, (A.has i hi).r p k = A.piece p hp i k := fun i hi p hp k hk => by
    have hc : k / 11 < a.shape.seals := (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.mul_comm]; exact hk)
    refine Classical.byContradiction fun ne => whole ⟨i, hi, p, hp, k / 11, hc, ⟨k % 11, Nat.mod_lt _ (by decide), ?_⟩, ?_⟩
    · rwa [Nat.div_add_mod]
    · have h₁ := (A.has i hi).seals p hp (k / 11) hc
      have h₂ := ((sums p hp).1 i (Nat.lt_of_lt_of_le hi A.room)).1 (by simpa using hi) (k / 11) hc
      rw [ite_eq_left hi, ofPiece_at _ _ _ hc] at h₂
      exact h₁.symm.trans h₂
  let over (i : Nat) : Nat := if hi : i < n then (A.has i hi).over else 0
  have hover : ∀ i (hi : i < n), over i = (A.has i hi).over := fun i hi => dite_eq_left hi
  -- So what the receiver adds up are the sums of the providers' values.
  have adds : ∀ k < 11 * S.seals, sumW P (fun p => (A.total p).getD k 0#64) = sumW n fun i => valueOf S (A.plant i) (A.plan i) (over i) k := fun k hk => by
    have h₁ : sumW n (fun i => valueOf S (A.plant i) (A.plan i) (over i) k) = sumW n fun i => sumW P fun p => if hi : i < n then (A.has i hi).r p k else 0#64 :=
      sumW_congr fun i hi => by
        rw [hv i hi, hq i hi, hover i hi, ← (A.has i hi).adds k hk]
        exact sumW_congr fun p _ => by rw [dite_eq_left hi]
    rw [h₁, sumW_swap]
    refine sumW_congr fun p hp => ?_
    rw [(sums p hp).2 k hk, sumW_first A.room fun i hi out => ((sums p hp).1 i hi).2 (by simpa using out) k hk]
    exact sumW_congr fun i hi => by rw [dite_eq_left hi]; exact (same i hi p hp k hk).symm
  have fit := S.values_fit
  have parts : ∀ i < n, Part S a.prices (A.plant i) (A.plan i) (if hi : i < n then (A.has i hi).low else 0) (over i) := fun i hi => by
    rw [hv i hi, hq i hi, hover i hi, dite_eq_left hi]; exact (A.has i hi).part
  have few := A.few
  have serves : Serves S n A.plant A.plan a.demand := by
    refine serves_of_words A.few A.ask.demand12 (fun i hi => (parts i hi).bus) (fun i hi t ht => ((parts i hi).runs t ht).1) fun t ht g hg => ?_
    have low : t * S.groups + g < S.T * S.groups := by
      have : (t + 1) * S.groups ≤ S.T * S.groups := Nat.mul_le_mul_right _ ht
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h := adds (t * S.groups + g) (by unfold Shape.values at fit; omega)
    rw [A.served t ht g hg] at h
    have dg : (t * S.groups + g) / S.groups = t := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, Nat.add_zero]
    have mg : (t * S.groups + g) % S.groups = g := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    have val : ∀ i < n, (valueOf S (A.plant i) (A.plan i) (over i) (t * S.groups + g)).toNat = lane (A.plant i) (A.plan i) t g := fun i hi => by
      have small := lane_small (v := A.plant i) (((parts i hi).runs t ht).1) g
      unfold valueOf
      rw [ite_eq_left low, dg, mg, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))
    have t₁ := sumW_toNat (n := n) (f := fun i => valueOf S (A.plant i) (A.plan i) (over i) (t * S.groups + g)) (c := 4 * 4096 ^ 4)
      (fun i hi => by rw [val i hi]; exact lane_small (((parts i hi).runs t ht).1) g)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ few) (by decide))
    rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wanted_small A.ask.demand12 ht g)] at t₁
    rw [t₁]; exact (sumGoods_congr fun i hi => by rw [val i hi]).symm
  refine ⟨parts_dispatch parts serves ?_, fun i hi => ?_⟩
  · have h := adds (S.T * S.groups) (by unfold Shape.values at fit; omega)
    have val : ∀ i < n, over i ≤ 2 ^ 24 ∧ (valueOf S (A.plant i) (A.plan i) (over i) (S.T * S.groups)).toNat = over i := fun i hi => by
      have small : over i ≤ 2 ^ 24 := by
        rw [hover i hi]
        exact Nat.le_trans (A.has i hi).small (Nat.le_trans (Nat.mul_le_mul_right _ A.ask.short) (by decide))
      refine ⟨small, ?_⟩
      unfold valueOf
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))
    have t₁ := sumW_toNat (n := n) (f := fun i => valueOf S (A.plant i) (A.plan i) (over i) (S.T * S.groups)) (c := 2 ^ 24)
      (fun i hi => by rw [(val i hi).2]; exact (val i hi).1) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ few) (by decide))
    rw [← h, sumGoods_congr fun i hi => by rw [(val i hi).2]] at t₁
    rw [← t₁]
    exact Int.ofNat_le.2 A.near
  · rw [hv i hi, hq i hi]
    exact ⟨⟨_, (A.has i hi).sealed⟩, _, _, _, (A.has i hi).worth, (A.has i hi).note⟩
where
  wanted_small {S : Shape} {demand : Nat → Nat → Nat} (small : ∀ t < S.T, ∀ b < S.B, demand t b < 4096) {t : Nat} (ht : t < S.T) (g : Nat) :
      wanted S demand t g < 2 ^ 64 := by
    have d : ∀ j, (if 5 * g + j < S.B then demand t (5 * g + j) else 0) < 4096 := fun j => by
      split
      · rename_i h; exact small t ht _ h
      · decide
    have := d 0; have := d 1; have := d 2; have := d 3; have := d 4
    simp only [wanted, Nat.reducePow] at *
    omega

/-- **Any `t` custodians clear a cell**, for every `t` and `N`. `who` are custodians that have the pieces they hold and answer for each with a proof of its sum;
the other ones answer what they like, or nothing. There is an answer that the receiver takes for every piece: it finds them by checking, and `accepted_dispatch` is
true of whichever it took. -/
theorem any_t_custodians_clear (C : Committee) {who : List Nat} (nd : who.Nodup) (enough : C.t ≤ who.length) {sent : Nat → Sent} {answers : Nat → Nat → Option (List Word)}
    (work : ∀ j ∈ who, ∀ p, C.Holds j p → ∃ total, answers j p = some total ∧ Takes a n m sent p total) :
    ∃ total : Nat → List Word, ∀ p < C.pieces.length, (∃ j, answers j p = some (total p)) ∧ Takes a n m sent p (total p) := by
  have each := cleared_by_any_t C nd enough work
  let total (p : Nat) : List Word := if hp : p < C.pieces.length then Classical.choose (Classical.choose_spec (each p hp)) else []
  refine ⟨total, fun p hp => ?_⟩
  have e : total p = Classical.choose (Classical.choose_spec (each p hp)) := dite_eq_left hp
  have h := Classical.choose_spec (Classical.choose_spec (each p hp))
  rw [e]
  exact ⟨⟨_, h.1⟩, h.2⟩

end

/-! ## The cell -/

open CredentialGate (Book CredentialPolicy Act enrolledCount SybilBreak sybil_bound_by_enrolled_humans)

/-- What a cell is under. Its prices are not below zero and not over `cap`. -/
structure Cell where
  shape : Shape
  /-- Who holds the providers' pieces, and how many of them are enough. -/
  custodians : Committee
  epoch : List Word
  demand : Nat → Nat → Nat
  epsilon : Nat
  cap : Nat
  /-- Whose credentials it takes, and the name under which each acts once. -/
  policy : CredentialPolicy
  scope : List (BitVec 64)
  /-- Providers come in before this slot. -/
  freezes : Nat
  /-- From this one on it is not cleared any more. -/
  deadline : Nat
  /-- Of its notes. -/
  asset : List Word

def Cell.ask (C : Cell) (price : List Word) : Ask := ⟨C.shape, C.epoch, C.demand, price, C.epsilon, C.asset⟩

/-- What the asker pays in: the demand at the highest price. -/
def Cell.budget (C : Cell) : Int := revenue C.shape C.demand fun _ _ => C.cap

/-- A provider in the cell: its credential's tag for the cell, and its sealed plant. -/
structure Entry where
  tag : List (BitVec 64)
  plant : List Word

inductive Phase where
  | open_
  /-- Cleared: the providers' notes, and what goes back to the asker. -/
  | cleared (credits : List Int) (back : Int)
  | dead (back : Int)

structure State where
  book : Book
  entries : List Entry
  escrow : Int
  phase : Phase

/-- An ask that was paid in. -/
def State.asked (C : Cell) : State := ⟨.empty, [], C.budget, .open_⟩

/-- What the cell owes. -/
def Phase.owes (C : Cell) : Phase → Int
  | .open_ => C.budget
  | .cleared credits back => sumGoods credits.length (fun i => credits.getD i 0) + back
  | .dead back => back

/-- One act on a cell at slot `now`. -/
inductive Step (C : Cell) (now : Nat) : State → State → Prop
  /-- A presentation the gate admitted (`CredentialGate.Admits`) brings a sealed plant. -/
  | enroll (s : State) (e : Entry) (b : Book) (early : now < C.freezes) (waits : s.phase = .open_) (once : s.book.act C.scope e.tag = some b) :
      Step C now s ⟨b, s.entries ++ [e], s.escrow, .open_⟩
  /-- Prices and proofs, of all who came in. -/
  | clear (s : State) (price : Nat → Nat → Nat) (v : Nat → Plant) (q : Nat → Nat → Nat) (late : C.freezes ≤ now) (intime : now < C.deadline)
      (waits : s.phase = .open_) (prices : ∀ t < C.shape.T, ∀ b < C.shape.B, price t b ≤ C.cap)
      (done : Dispatched C.shape C.demand price C.epsilon s.entries.length v q) :
      Step C now s ⟨s.book, s.entries, s.escrow,
        .cleared ((List.range s.entries.length).map fun i => credit C.shape (v i) price (q i)) (C.budget - revenue C.shape C.demand price)⟩
  /-- The note of provider `i` leaves the cell. -/
  | leave (s : State) (credits : List Int) (back : Int) (i : Nat) (hi : i < credits.length) (done : s.phase = .cleared credits back) :
      Step C now s ⟨s.book, s.entries, s.escrow - credits.getD i 0, .cleared (credits.set i 0) back⟩
  /-- The asker takes what it did not spend. -/
  | refund (s : State) (credits : List Int) (back : Int) (done : s.phase = .cleared credits back) :
      Step C now s ⟨s.book, s.entries, s.escrow - back, .cleared credits 0⟩
  | expire (s : State) (late : C.deadline ≤ now) (waits : s.phase = .open_) : Step C now s ⟨s.book, s.entries, s.escrow, .dead C.budget⟩
  | reclaim (s : State) (back : Int) (over : s.phase = .dead back) : Step C now s ⟨s.book, s.entries, s.escrow - back, .dead 0⟩

inductive Runs (C : Cell) : State → State → Prop
  | refl (s : State) : Runs C s s
  | step {s t u : State} (now : Nat) (h : Step C now s t) (r : Runs C t u) : Runs C s u

theorem sum_first (f : Nat → Int) : ∀ n : Nat, sumGoods (n + 1) f = f 0 + sumGoods n fun i => f (i + 1)
  | 0 => by simp [sumGoods]
  | n + 1 => by rw [sumGoods, sum_first f n]; simp only [sumGoods]; omega

theorem sum_set : ∀ (l : List Int) (i : Nat), i < l.length → sumGoods (l.set i 0).length (fun j => (l.set i 0).getD j 0) =
    sumGoods l.length (fun j => l.getD j 0) - l.getD i 0
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: l, 0, _ => by simp only [List.set, List.length_cons, sum_first, List.getD_cons_zero, List.getD_cons_succ]; omega
  | x :: l, i + 1, h => by
    have := sum_set l i (by simpa using h)
    simp only [List.set, List.length_cons, sum_first, List.getD_cons_zero, List.getD_cons_succ] at this ⊢
    rw [this]; omega

/-- What nobody is owed less than. -/
def Phase.Fair : Phase → Prop
  | .open_ => True
  | .cleared credits back => (∀ x ∈ credits, 0 ≤ x) ∧ 0 ≤ back
  | .dead back => 0 ≤ back

/-- What holds of a cell after any run. -/
structure Sound (C : Cell) (s : State) : Prop where
  covered : s.escrow = s.phase.owes C
  fair : s.phase.Fair
  tags : ∃ l : List (List (BitVec 64)), Book.actAll C.scope .empty l = some s.book ∧ l = s.entries.map (·.tag)

theorem actAll_snoc {scope : List (BitVec 64)} {t : List (BitVec 64)} {c : Book} : ∀ {l : List (List (BitVec 64))} {a b : Book},
    Book.actAll scope a l = some b → b.act scope t = some c → Book.actAll scope a (l ++ [t]) = some c
  | [], a, b, h, h' => by
    simp only [Book.actAll, Option.some.injEq] at h
    subst h; simp [Book.actAll, h']
  | x :: l, a, b, h, h' => by
    simp only [Book.actAll, List.cons_append] at h ⊢
    cases e : a.act scope x with
    | none => rw [e] at h; cases h
    | some y => rw [e] at h; exact actAll_snoc (l := l) h h'

theorem Step.sound {C : Cell} {now : Nat} {s t : State} (h : Step C now s t) (g : Sound C s) : Sound C t := by
  have hc := g.covered
  have hf := g.fair
  cases h with
  | enroll e b _ waits once =>
    obtain ⟨l, hl, rfl⟩ := g.tags
    rw [waits] at hc
    exact ⟨hc, trivial, _, actAll_snoc hl once, by simp⟩
  | clear price v q _ _ waits prices done =>
    rw [waits] at hc
    refine ⟨?_, ⟨fun x hx => ?_, ?_⟩, g.tags⟩
    · have := done.conserves
      show s.escrow = sumGoods _ _ + _
      rw [List.length_map, List.length_range, sumGoods_congr (g := fun i => credit C.shape (v i) price (q i)) fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl]
      rw [this, hc]
      show C.budget = _; omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact credit_nonneg _ _ _ _
    · have := revenue_mono (demand := C.demand) (r := fun _ _ => C.cap) prices
      show 0 ≤ C.budget - revenue C.shape C.demand price
      unfold Cell.budget; omega
  | leave credits back i hi done =>
    rw [done] at hc hf
    refine ⟨?_, ⟨fun x hx => ?_, hf.2⟩, g.tags⟩
    · have := sum_set credits i hi
      show s.escrow - credits.getD i 0 = sumGoods _ _ + back
      rw [this, hc]; simp only [Phase.owes]; omega
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hf.1 x hx
      · exact Int.le_refl 0
  | refund credits back done =>
    rw [done] at hc hf
    refine ⟨?_, ⟨hf.1, Int.le_refl 0⟩, g.tags⟩
    show s.escrow - back = sumGoods _ _ + 0
    rw [hc]; simp only [Phase.owes]; omega
  | expire _ waits =>
    rw [waits] at hc
    exact ⟨hc, revenue_nonneg _ _ _, g.tags⟩
  | reclaim back over =>
    rw [over] at hc
    refine ⟨?_, Int.le_refl 0, g.tags⟩
    show s.escrow - back = 0
    rw [hc]; simp only [Phase.owes]; omega

theorem Runs.sound {C : Cell} {s t : State} (h : Runs C s t) (g : Sound C s) : Sound C t := by
  induction h with
  | refl => exact g
  | step now h _ ih => exact ih (h.sound g)

theorem asked_sound (C : Cell) : Sound C (.asked C) := ⟨rfl, trivial, [], rfl, rfl⟩

/-- **The escrow is what the cell owes**, after any run. -/
theorem escrow_is_credits {C : Cell} {s : State} (h : Runs C (.asked C) s) : s.escrow = s.phase.owes C := (h.sound (asked_sound C)).covered

/-- **Every credit is there**, whoever was paid before. -/
theorem credit_is_paid {C : Cell} {s : State} (h : Runs C (.asked C) s) {credits : List Int} {back : Int} (done : s.phase = .cleared credits back)
    {i : Nat} (hi : i < credits.length) (now : Nat) :
    0 ≤ credits.getD i 0 ∧ credits.getD i 0 ≤ s.escrow ∧
      Step C now s ⟨s.book, s.entries, s.escrow - credits.getD i 0, .cleared (credits.set i 0) back⟩ := by
  have g := h.sound (asked_sound C)
  have hc := g.covered
  have hf := g.fair
  rw [done] at hc hf
  have each : ∀ j < credits.length, 0 ≤ credits.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hf.1 _ (List.getElem_mem hj)
  have := one_le_sum each hi
  simp only [Phase.owes] at hc
  have := hf.2
  exact ⟨each i hi, by omega, .leave s credits back i hi done⟩

/-- **An ask that nobody answers comes back**: from the deadline on by two acts that wait for nobody. -/
theorem cell_has_an_exit {C : Cell} {s : State} (h : Runs C (.asked C) s) (waits : s.phase = .open_) {now : Nat} (late : C.deadline ≤ now) :
    ∃ t u, Step C now s t ∧ Step C now t u ∧ s.escrow - u.escrow = C.budget ∧ u.escrow = 0 := by
  have hc := escrow_is_credits h
  rw [waits] at hc
  refine ⟨_, _, .expire s late waits, .reclaim _ C.budget rfl, ?_, ?_⟩
  · show s.escrow - (s.escrow - C.budget) = _; omega
  · show s.escrow - C.budget = 0; rw [hc]; simp only [Phase.owes]; omega

/-- **A credential has one plant in a cell.** -/
theorem one_plant_a_credential {C : Cell} {s : State} (h : Runs C (.asked C) s) : (s.entries.map (·.tag)).Nodup := by
  obtain ⟨l, hl, rfl⟩ := (h.sound (asked_sound C)).tags
  exact (Book.actAll_nodup C.scope _ _ _ hl).1

/-- **There are no more plants than credentials that were given out**: `acts` is what the gate's proofs show of whoever brought the entries
(`CredentialGate.admitted_holds_credential`). Otherwise the credentials' hash failed at calls the acts name. -/
theorem no_more_plants_than_enrolled {C : Cell} {s : State} (h : Runs C (.asked C) s) (issuer : C.policy.issuerPkDigest.length = 4)
    (enrolled : PanZk.Pool.PoolSpend.Pool) (acts : List (Act C.policy enrolled C.scope)) (who : acts.map (·.tag) = s.entries.map (·.tag)) :
    s.entries.length ≤ enrolledCount C.policy.dCred enrolled ∨ SybilBreak C.policy enrolled C.scope acts := by
  obtain ⟨l, hl, rfl⟩ := (h.sound (asked_sound C)).tags
  have same : acts.length = s.entries.length := by simpa using congrArg List.length who
  rw [← same]
  exact sybil_bound_by_enrolled_humans C.policy issuer enrolled C.scope acts .empty s.book (by rw [who]; exact hl)

#assert_std_axioms accepted_dispatch any_t_custodians_clear Step.sound escrow_is_credits credit_is_paid cell_has_an_exit one_plant_a_credential
  no_more_plants_than_enrolled

end PanZk.Zkvm.SolanaSquared.ShieldedDispatch
