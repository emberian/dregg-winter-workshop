-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionMarket
import PanZk.Zkvm.BasketStores

/-!
# Programs over the claims of several markets

`solana_squared::portfolio`. A `Prog` is what somebody wants to be paid: claims on legs of markets, their sums, differences and multiples. It has a payoff at every
outcome of all the markets together (`Prog.worth`), and that may be below nothing. It is held as notes alone: for each market so many whole sets that no leg of
it is short (`cover`), and of each leg what is left (`held`).

* `worth_by_leg`: a program is its coefficients. `held_worth`: the notes are worth the program's payoff and what the sets under it cost, at every outcome; so nobody owes
  anything, and what a spread can lose is there from the start (`never_below`).
* `portfolio_settles`: the notes of all markets are redeemed at one slot, each market by itself (`markets_apart`), for that much together; and every market covers whoever is
  left.
* `opened_at_cost`: sets are bought in every market at once and the legs that the program does not hold are sold.
* `hoards_meet_batches`: the books resolve at the slot of the splits. Each owner's new claims, less returned goods, equal that owner's allocations.
  When those allocations fill a program, its owner receives every leg and the claims have the program's covered value at every outcome.
* `row_of_joint`, `conditional_leg_pays`: a leg of one market on condition of another is a cell of their joint market (`Rule.joint`); it pays all when both do, by the numbers that
  the two markets themselves come to (`joint_agrees_with_parts`), and never one without the other.
-/

namespace PanZk.Zkvm.SolanaSquared.Portfolio

open PanZk.Zkvm.SolanaSquared.PartitionMarket
open PanZk.Zkvm.SolanaSquared.MarketRule (Rule Seen View Part cellOf cellOf_lt joint_cell)
open PanZk.Bushel.UnimodularClearing (UnimodularOrder WalrasianCert CertValid sumGoods sumGoods_congr sumGoods_add sumGoods_mul_left sumGoods_nonneg)

set_option autoImplicit false

/-! ## Programs -/

/-- What somebody wants to be paid. -/
inductive Prog where
  /-- One claim on leg `leg` of market `market`. -/
  | claim (market leg : Nat)
  | both (a b : Prog)
  | less (a b : Prog)
  | times (n : Nat) (a : Prog)
  deriving DecidableEq, Repr

/-- What it pays, where claims pay `pay market leg`. -/
def Prog.worth (pay : Nat → Nat → Nat) : Prog → Int
  | .claim m i => pay m i
  | .both a b => a.worth pay + b.worth pay
  | .less a b => a.worth pay - b.worth pay
  | .times n a => n * a.worth pay

/-- How many of a claim there are in it. -/
def Prog.coef : Prog → Nat → Nat → Int
  | .claim m i, m', i' => if m' = m ∧ i' = i then 1 else 0
  | .both a b, m, i => a.coef m i + b.coef m i
  | .less a b, m, i => a.coef m i - b.coef m i
  | .times n a, m, i => n * a.coef m i

/-- Its claims are of the first `N` markets, and of legs that these have. -/
def Prog.In (N : Nat) (K : Nat → Nat) : Prog → Prop
  | .claim m i => m < N ∧ i < K m
  | .both a b | .less a b => a.In N K ∧ b.In N K
  | .times _ a => a.In N K

theorem sumGoods_sub (n : Nat) (f g : Nat → Int) : sumGoods n (fun i => f i - g i) = sumGoods n f - sumGoods n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumGoods, ih]; omega

theorem sumGoods_one {f : Nat → Int} {l : Nat} : ∀ {K : Nat}, l < K → (∀ i < K, i ≠ l → f i = 0) → sumGoods K f = f l :=
  fun hl h => BasketMarket.sumGoods_single hl h

theorem sumGoods_none {f : Nat → Int} : ∀ {K : Nat}, (∀ i < K, f i = 0) → sumGoods K f = 0
  | 0, _ => rfl
  | K + 1, h => by simp only [sumGoods, sumGoods_none (K := K) fun i hi => h i (by omega), h K (by omega)]; rfl

/-- Over all legs of all markets. -/
def sumAll (N : Nat) (K : Nat → Nat) (f : Nat → Nat → Int) : Int := sumGoods N fun m => sumGoods (K m) (f m)

/-- **A program is its coefficients**: what it pays is what so many of each claim do. -/
theorem worth_by_leg {N : Nat} {K : Nat → Nat} (pay : Nat → Nat → Nat) : ∀ {p : Prog}, p.In N K →
    p.worth pay = sumAll N K fun m i => p.coef m i * pay m i
  | .claim m i, ⟨hm, hi⟩ => by
    simp only [Prog.worth, sumAll, Prog.coef]
    rw [sumGoods_one hm fun m' _ ne => sumGoods_none fun i' _ => by simp [ne], sumGoods_one hi fun i' _ ne => by simp [ne]]
    simp
  | .both a b, ⟨ha, hb⟩ => by
    simp only [Prog.worth, worth_by_leg pay ha, worth_by_leg pay hb, sumAll, Prog.coef, Int.add_mul, sumGoods_add]
  | .less a b, ⟨ha, hb⟩ => by
    simp only [Prog.worth, worth_by_leg pay ha, worth_by_leg pay hb, sumAll, Prog.coef, Int.sub_mul, sumGoods_sub]
  | .times n a, ha => by
    simp only [Prog.worth, worth_by_leg pay (show a.In N K from ha), sumAll, Prog.coef, Int.mul_assoc, sumGoods_mul_left]

/-! ## Notes for it -/

/-- The most that any of the first `n` is below nothing. -/
def short (c : Nat → Int) : Nat → Nat
  | 0 => 0
  | n + 1 => max (short c n) (-(c n)).toNat

theorem short_covers (c : Nat → Int) : ∀ {n i : Nat}, i < n → 0 ≤ c i + short c n
  | n + 1, i, h => by
    simp only [short]
    by_cases e : i = n
    · subst e; omega
    · have := short_covers c (n := n) (i := i) (by omega); omega

/-- The whole sets of market `m` under the program: just as many as its shortest leg needs. -/
def cover (K : Nat → Nat) (p : Prog) (m : Nat) : Nat := short (p.coef m) (K m)

/-- The notes of leg `i` of market `m` that the program is held as. -/
def held (K : Nat → Nat) (p : Prog) (m i : Nat) : Nat := (p.coef m i + cover K p m).toNat

theorem held_eq {K : Nat → Nat} {p : Prog} {m i : Nat} (hi : i < K m) : (held K p m i : Int) = p.coef m i + cover K p m :=
  Int.toNat_of_nonneg (short_covers _ hi)

/-- **The notes are worth the payoff and the sets under it**, at whatever each market pays, when it pays `Q m` a set. -/
theorem held_worth {N : Nat} {K Q : Nat → Nat} {pay : Nat → Nat → Nat} (unity : ∀ m < N, total (K m) (pay m) = Q m) {p : Prog} (h : p.In N K) :
    sumAll N K (fun m i => held K p m i * pay m i) = p.worth pay + sumGoods N fun m => cover K p m * Q m := by
  rw [worth_by_leg pay h, sumAll, sumAll, ← sumGoods_add]
  refine sumGoods_congr fun m hm => ?_
  rw [← unity m hm, total_cast, ← sumGoods_mul_left, ← sumGoods_add]
  exact sumGoods_congr fun i hi => by rw [held_eq hi, Int.add_mul]

/-- **What a program can lose is what lies under it**, and no more: at no outcome is anything owed. -/
theorem never_below {N : Nat} {K Q : Nat → Nat} {pay : Nat → Nat → Nat} (unity : ∀ m < N, total (K m) (pay m) = Q m) {p : Prog} (h : p.In N K) :
    0 ≤ p.worth pay + sumGoods N fun m => cover K p m * Q m := by
  rw [← held_worth unity h]
  exact sumGoods_nonneg fun m _ => sumGoods_nonneg fun i _ => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-! ## Settled together -/

section
variable {Ω : Type} {R : Seen} {Ms : Nat → Market Ω}

/-- One act on each of the first `N` markets at one slot, as the legs of one transaction are. -/
def Together (R : Seen) (Ms : Nat → Market Ω) (now N : Nat) (s t : Nat → State Ω) : Prop :=
  (∀ m < N, Step R (Ms m) now (s m) (t m)) ∧ ∀ m, N ≤ m → t m = s m

/-- What the hoards of the first `N` markets have more. -/
def gain (N : Nat) (s t : Nat → State Ω) : Int := sumGoods N fun m => (t m).hoard - (s m).hoard

/-- Redeem exactly these notes, in order, with one common slot. -/
inductive Redeems (R : Seen) (M : Market Ω) (now : Nat) : List Note → State Ω → State Ω → Prop
  | refl (s) : Redeems R M now [] s s
  | head (s : State Ω) (n : Note) (rest : List Note) (ω : Outcome Ω)
      (there : s.notes = n :: rest) (known : s.outcome = some ω) {ns : List Note} {t : State Ω}
      (step : Step R M now s ⟨rest, s.sets, s.hoard - n.amount * M.pays.pay ω n.leg, s.outcome⟩)
      (tail : Redeems R M now ns ⟨rest, s.sets, s.hoard - n.amount * M.pays.pay ω n.leg, s.outcome⟩ t) :
      Redeems R M now (n :: ns) s t

theorem Redeems.runs {M : Market Ω} {now : Nat} {l : List Note} {s t : State Ω}
    (h : Redeems R M now l s t) : Runs R M s t := by
  induction h with
  | refl => exact .refl _
  | head _ _ _ _ _ _ step _ ih => exact .step now step ih

/-- A proposed trace cannot start with a different note, even if the owner holds it later in the list. -/
#tooth tooth_wrong_redeem_head : ∀ (M : Market Ω) (now : Nat) (s t : State Ω) (n : Note) (ns : List Note),
    s.notes.head? ≠ some n → ¬ Redeems R M now (n :: ns) s t := by
  intro M now s t n ns wrong trace
  cases trace
  apply wrong
  simp [*]

/-- Notes redeemed one after another at one slot. -/
theorem redeem_at {M : Market Ω} (now : Nat) {ω : Outcome Ω} : ∀ (l : List Note) (s : State Ω) (rest : List Note), s.notes = l ++ rest → s.outcome = some ω →
    Redeems R M now l s ⟨rest, s.sets, s.hoard - claims M ω l, s.outcome⟩
  | [], s, rest, there, _ => by
    obtain ⟨notes, sets, hoard, outcome⟩ := s
    simp only [List.nil_append] at there
    subst there
    simp only [claims, Int.natCast_zero, Int.sub_zero]
    exact .refl _
  | n :: l, s, rest, there, known => by
    refine .head s n (l ++ rest) ω there known (.redeem s [] (l ++ rest) n ω there known) ?_
    have r := redeem_at (M := M) now l ⟨l ++ rest, s.sets, s.hoard - n.amount * M.pays.pay ω n.leg, s.outcome⟩ rest rfl known
    have e : s.hoard - n.amount * M.pays.pay ω n.leg - claims M ω l = s.hoard - claims M ω (n :: l) := by simp only [claims]; omega
    rw [e] at r; exact r

/-- Forget the trace for vault proofs that compose ordinary market runs. -/
theorem redeem_all {M : Market Ω} (now : Nat) {ω : Outcome Ω} (l : List Note) (s : State Ω) (rest : List Note)
    (there : s.notes = l ++ rest) (known : s.outcome = some ω) :
    Runs R M s ⟨rest, s.sets, s.hoard - claims M ω l, s.outcome⟩ :=
  (redeem_at (R := R) (M := M) now l s rest there known).runs

/-- The notes of market `m` that a program is held as. -/
def notesOf (K : Nat → Nat) (p : Prog) (m : Nat) : List Note := (List.range (K m)).map fun i => ⟨i, held K p m i⟩

theorem claims_of_legs (M : Market Ω) (ω : Outcome Ω) (h : Nat → Nat) : ∀ n : Nat,
    (claims M ω ((List.range n).map fun i => ⟨i, h i⟩) : Int) = sumGoods n fun i => h i * M.pays.pay ω i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, claims_append, Int.natCast_add, claims_of_legs M ω h n]
    simp only [List.map_cons, List.map_nil, claims, sumGoods, Nat.add_zero, Int.natCast_mul]

/-- **A program settles.** When all its markets have outcomes its notes are redeemed at one slot. What the hoards pay together is its payoff there and what lay under
it; and each market still has just what everybody else's notes are paid. -/
theorem portfolio_settles (now N : Nat) {s : Nat → State Ω} (runs : ∀ m < N, Runs R (Ms m) .empty (s m)) {ω : Nat → Outcome Ω}
    (known : ∀ m < N, (s m).outcome = some (ω m)) {p : Prog} (h : p.In N fun m => (Ms m).K) {rest : Nat → List Note}
    (there : ∀ m < N, (s m).notes = notesOf (fun m => (Ms m).K) p m ++ rest m) :
    ∃ t : Nat → State Ω, (∀ m < N, Redeems R (Ms m) now (notesOf (fun k => (Ms k).K) p m) (s m) (t m) ∧ (t m).notes = rest m ∧ (t m).hoard = claims (Ms m) (ω m) (rest m)) ∧
      (∀ m, N ≤ m → t m = s m) ∧
      -gain N s t = p.worth (fun m => (Ms m).pays.pay (ω m)) + sumGoods N fun m => cover (fun m => (Ms m).K) p m * (Ms m).Q := by
  let t : Nat → State Ω := fun m => if m < N then
    ⟨rest m, (s m).sets, (s m).hoard - claims (Ms m) (ω m) (notesOf (fun m => (Ms m).K) p m), (s m).outcome⟩ else s m
  refine ⟨t, fun m hm => ?_, fun m hm => by simp only [t, Nat.not_lt.2 hm, ite_false], ?_⟩
  · unfold t
    rw [ite_eq_left hm]
    refine ⟨redeem_at now _ _ _ (there m hm) (known m hm), rfl, ?_⟩
    have := hoard_is_claims (runs m hm) (ω m) (.inr (known m hm))
    rw [there m hm, claims_append] at this
    show (s m).hoard - _ = _
    omega
  · rw [← held_worth (Q := fun m => (Ms m).Q) (fun m _ => (Ms m).pays.unity (ω m)) h, gain, ← Int.neg_one_mul, ← sumGoods_mul_left]
    refine sumGoods_congr fun m hm => ?_
    have := claims_of_legs (Ms m) (ω m) (held (fun m => (Ms m).K) p m) (Ms m).K
    simp only [t, hm, ite_true, notesOf]
    rw [this]; omega

/-- **It is opened in one act.** Before any outcome so many sets are made in each market at one slot; what the hoards take is their cost. -/
theorem opened_at_cost (now N : Nat) (s : Nat → State Ω) (early : ∀ m < N, (s m).outcome = none) (sets : Nat → Nat) :
    ∃ t : Nat → State Ω, Together R Ms now N s t ∧ (∀ m < N, (t m).notes = (s m).notes ++ oneOfEach (Ms m).K (sets m)) ∧
      gain N s t = sumGoods N fun m => sets m * (Ms m).Q := by
  let t : Nat → State Ω := fun m => if m < N then ⟨(s m).notes ++ oneOfEach (Ms m).K (sets m), (s m).sets + sets m, (s m).hoard + sets m * (Ms m).Q, (s m).outcome⟩ else s m
  refine ⟨t, ⟨fun m hm => ?_, fun m hm => ?_⟩, fun m hm => ?_, ?_⟩
  · simp only [t, hm, ite_true]; exact .split _ _ (early m hm)
  · simp only [t, Nat.not_lt.2 hm, ite_false]
  · simp only [t, hm, ite_true]
  · exact sumGoods_congr fun m hm => by simp only [t, hm, ite_true]; omega

/-- The split balances every certified batch's money port, market by market and in aggregate. -/
theorem hoard_balance (now N : Nat) (s : Nat → State Ω) (early : ∀ m < N, (s m).outcome = none) (B : ∀ m, Batches (Ms m))
    {orders : Nat → List UnimodularOrder} {c : Nat → WalrasianCert} (spare : Nat → Nat → Nat) (y : Nat → Nat)
    (cleared : ∀ m < N, 0 < (B m).book.lot ∧ CertValid (B m).book.K (orders m) (fun _ => 0) (B m).book.facility (c m) ∧ (B m).Roomy (orders m) (c m).alloc ∧
      (c m).venueSets = y m) :
    ∃ t : Nat → State Ω, Together R Ms now N s t ∧
      (∀ m < N, (t m).notes = (s m).notes ++ oneOfEach (Ms m).K ((B m).book.lot * y m) ∧
        BasketMarket.cross (B m).book (c m) (spare m) (B m).book.money + ((t m).hoard - (s m).hoard) = 0) ∧
      sumGoods N (fun m => BasketMarket.cross (B m).book (c m) (spare m) (B m).book.money) + gain N s t = 0 := by
  let t : Nat → State Ω := fun m => if m < N then ⟨(s m).notes ++ oneOfEach (Ms m).K ((B m).book.lot * y m), (s m).sets + (B m).book.lot * y m,
    (s m).hoard + ((B m).book.lot * y m : Nat) * (Ms m).Q, (s m).outcome⟩ else s m
  have each : ∀ m < N, BasketMarket.cross (B m).book (c m) (spare m) (B m).book.money + ((t m).hoard - (s m).hoard) = 0 := fun m hm => by
    obtain ⟨lot, v, roomy, made⟩ := cleared m hm
    have crosses := (batch_settles_against_hoard (B m) lot v roomy (spare m)).1
    simp only [t, hm, ite_true, crosses, made, Int.natCast_mul]; omega
  refine ⟨t, ⟨fun m hm => ?_, fun m hm => ?_⟩, fun m hm => ⟨by simp only [t, hm, ite_true], each m hm⟩, ?_⟩
  · simp only [t, hm, ite_true]; exact .split _ _ (early m hm)
  · simp only [t, Nat.not_lt.2 hm, ite_false]
  · rw [gain, ← sumGoods_add]; exact sumGoods_none each

/-! ### Who receives a program -/

/-- Read the allocation vector against the *input* queue. Every waiting order of the batch consumes
one position, even an order of another owner. Extra and missing positions are rejected. -/
def ownerAllocation (M : BasketMarket.Market) (b who i : Nat) : List BasketMarket.Entry → List Nat → Option Int
  | [], [] => some 0
  | [], _ :: _ => none
  | .waiting d :: es, zs =>
    if d.batch = b then
      match zs with
      | [] => none
      | x :: xs => (ownerAllocation M b who i es xs).map fun n =>
          (if d.owner = who then (M.lot : Int) * (x * d.order.basket.indicator M.K i) else 0) + n
    else ownerAllocation M b who i es zs
  | .passed _ :: es, zs | .filled _ _ _ _ :: es, zs => ownerAllocation M b who i es zs

/-- What this owner's filled orders can withdraw in leg `i`, net of the unsold goods returned to sellers.
Taking the change across the resolution also excludes any old filled orders. -/
def ownerReceipt (M : BasketMarket.Market) (who i : Nat) : List BasketMarket.Entry → Int
  | [] => 0
  | .filled d x p g :: es =>
    (if d.owner = who then BasketMarket.owed M d.order x p g (M.goods i) - (M.lot : Int) * g i else 0) +
      ownerReceipt M who i es
  | _ :: es => ownerReceipt M who i es

theorem owed_leg (M : BasketMarket.Market) (o : BasketMarket.Order) (x : Nat) (p : Nat → Int) (g : Nat → Nat)
    {i : Nat} (hi : i < M.K) :
    BasketMarket.owed M o x p g (M.goods i) = (M.lot : Int) * (x * o.basket.indicator M.K i) + (M.lot : Int) * g i := by
  simp only [BasketMarket.owed, BasketMarket.Market.worth]
  rw [ite_eq_right (M.apart i hi), Int.zero_add, BasketMarket.sumGoods_single hi fun j hj ne =>
    ite_eq_right fun e => ne (M.distinct j hj i hi e), ite_eq_left rfl, Int.mul_add]

/-- Output claims, computed independently of the allocation vector, agree for each individual owner. -/
theorem allocation_eq_receipt {M : BasketMarket.Market} {b : Nat} {p : Nat → Int} {l m : List BasketMarket.Entry}
    {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat} (h : BasketMarket.FillsAll M b p l m os zs gs)
    (who i : Nat) (hi : i < M.K) :
    ownerAllocation M b who i l zs = some (ownerReceipt M who i m - ownerReceipt M who i l) := by
  induction h with
  | nil => rfl
  | keep e other _ ih =>
    cases e with
    | waiting d =>
      have ne : d.batch ≠ b := other
      simp only [ownerAllocation, ne, ite_false, ownerReceipt, ih]
    | passed => exact ih
    | filled d x p g =>
      simp only [ownerAllocation, ownerReceipt, ih, Option.some.injEq]
      omega
  | fill d x g batch _ _ _ ih =>
    simp only [ownerAllocation, batch, ite_true, ownerReceipt, ih, Option.map_some, Option.some.injEq, owed_leg M _ _ _ _ hi]
    by_cases h : d.owner = who <;> simp only [h, ite_true, ite_false] <;> omega

/-- **One slot for all the splits and resolutions.** If the certified allocations to one owner fill
the program, the owner's new withdrawable claims in these very books cover every leg. In particular
their value is the program's payoff plus its cover, at any choice of outcomes. -/
theorem hoards_meet_batches (now N : Nat) (s : Nat → State Ω) (early : ∀ m < N, (s m).outcome = none) (B : ∀ m, Batches (Ms m))
    {orders : Nat → List UnimodularOrder} {c : Nat → WalrasianCert} (spare : Nat → Nat → Nat) (y : Nat → Nat)
    (cleared : ∀ m < N, 0 < (B m).book.lot ∧ CertValid (B m).book.K (orders m) (fun _ => 0) (B m).book.facility (c m) ∧
      (B m).Roomy (orders m) (c m).alloc ∧ (c m).venueSets = y m)
    (book : Nat → BasketMarket.State) (b : Nat → Nat) (after : Nat → List BasketMarket.Entry)
    (ready : ∀ m < N, (B m).book.closes (b m) ≤ now ∧ now < (B m).book.deadline (b m) ∧
      BasketMarket.FillsAll (B m).book (b m) (c m).prices (book m).entries (after m) (orders m) (c m).alloc (spare m) ∧
      ∀ i < (B m).book.K, spare m i = (c m).disposal i - (c m).venueSets.toNat)
    (who : Nat) {p : Prog} (inRange : p.In N fun m => (Ms m).K)
    (filled : ∀ m < N, ∀ i < (Ms m).K,
      ownerAllocation (B m).book (b m) who i (book m).entries (c m).alloc = some (held (fun k => (Ms k).K) p m i : Int)) :
    ∃ (t : Nat → State Ω) (u : Nat → BasketMarket.State), Together R Ms now N s t ∧
      (∀ m, N ≤ m → u m = book m) ∧
      (∀ m < N, (t m).notes = (s m).notes ++ oneOfEach (Ms m).K ((B m).book.lot * y m) ∧
        BasketMarket.OpenStep (B m).book now (book m) (u m) ∧ (u m).entries = after m ∧
        (∀ a, (u m).port a = (book m).port a + BasketMarket.cross (B m).book (c m) (spare m) a) ∧
        ((u m).port (B m).book.money - (book m).port (B m).book.money) + ((t m).hoard - (s m).hoard) = 0 ∧
        ∀ i < (Ms m).K, ownerReceipt (B m).book who i (u m).entries - ownerReceipt (B m).book who i (book m).entries =
          held (fun k => (Ms k).K) p m i) ∧
      sumGoods N (fun m => BasketMarket.cross (B m).book (c m) (spare m) (B m).book.money) + gain N s t = 0 ∧
      ∀ ω : Nat → Outcome Ω, sumAll N (fun k => (Ms k).K) (fun m i =>
        (ownerReceipt (B m).book who i (u m).entries - ownerReceipt (B m).book who i (book m).entries) * (Ms m).pays.pay (ω m) i) =
        p.worth (fun m => (Ms m).pays.pay (ω m)) + sumGoods N fun m => cover (fun k => (Ms k).K) p m * (Ms m).Q := by
  obtain ⟨t, together, each, balance⟩ := hoard_balance (R := R) now N s early B spare y cleared
  let u : Nat → BasketMarket.State := fun m => if m < N then
    ⟨after m, fun a => (book m).port a + BasketMarket.cross (B m).book (c m) (spare m) a⟩ else book m
  have delivered : ∀ m < N, ∀ i < (Ms m).K,
      ownerReceipt (B m).book who i (u m).entries - ownerReceipt (B m).book who i (book m).entries =
        held (fun k => (Ms k).K) p m i := by
    intro m hm i hi
    simp only [u, hm, ite_true]
    have eq := allocation_eq_receipt (ready m hm).2.2.1 who i (by rw [(B m).legs]; exact hi)
    exact Option.some.inj (eq.symm.trans (filled m hm i hi))
  refine ⟨t, u, together, fun m hm => by simp only [u, Nat.not_lt.2 hm, ite_false], ?_, balance, ?_⟩
  · intro m hm
    obtain ⟨closed, intime, fills, left⟩ := ready m hm
    refine ⟨(each m hm).1, ?_, ?_, ?_, ?_, delivered m hm⟩ <;> unfold u <;> rw [ite_eq_left hm]
    · exact .resolve _ _ _ _ _ _ closed intime fills (cleared m hm).2.1 left
    · exact fun _ => rfl
    · have := (each m hm).2
      dsimp only
      omega
  · intro ω
    rw [← held_worth (Q := fun m => (Ms m).Q) (fun m _ => (Ms m).pays.unity (ω m)) inRange, sumAll, sumAll]
    exact sumGoods_congr fun m hm => sumGoods_congr fun i hi => by rw [delivered m hm i hi]

open BasketMarket in
/-- Changing the payee preserves every aggregate claim but destroys this owner's receipt. -/
#tooth tooth_redirected_fill :
    let good : List Entry := [.filled both 2 twoGoodsCert.prices (fun _ => 0)]
    let bad : List Entry := [.filled {both with owner := 99} 2 twoGoodsCert.prices (fun _ => 0)]
    (∀ a, BasketMarket.claims twoGoods good a = BasketMarket.claims twoGoods bad a) ∧
    ownerReceipt twoGoods both.owner 0 good = 10 ∧ ownerReceipt twoGoods both.owner 0 bad = 0 ∧
    FillsAll twoGoods 0 twoGoodsCert.prices [.waiting both] good [both.order.book] [2] (fun _ => 0) ∧
    ¬ FillsAll twoGoods 0 twoGoodsCert.prices [.waiting both] bad [both.order.book] [2] (fun _ => 0) := by
  refine ⟨fun _ => rfl, by decide, by decide, .fill both 2 (fun _ => 0) rfl (by decide) (fun k => sold_nonneg _ _ _ k) .nil, ?_⟩
  intro h
  have eq := allocation_eq_receipt h both.owner 0 (by decide)
  exact absurd eq (by decide)

end

/-! ## Legs on condition -/

/-- The market of the cells of two rules together. -/
def jointCells (Q : Nat) (pos : 0 < Q) (a : Rule) (cuts : List Nat) (b : Rule) (cuts' : List Nat) (opens deadline : Nat) :
    Market (Fin ((cuts.length + 1) * (cuts'.length + 1))) where
  K := (cuts.length + 1) * (cuts'.length + 1)
  Q := Q
  worth := pos
  basis := categorical Q (fun ω => ω.val) fun ω => ω.isLt
  fail := even Q (Nat.mul_pos (by omega) (by omega))
  rule := .joint a cuts b cuts'
  decode n := ⟨n % ((cuts.length + 1) * (cuts'.length + 1)), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
  opens := opens
  deadline := deadline

section
variable {V : View} {a b : Rule} {cuts cuts' : List Nat} {Q : Nat} {pos : 0 < Q} {o d : Nat}

/-- **The joint market says of each part what a market on that part alone does**, for all are functions of one history. -/
theorem joint_agrees_with_parts {x y z : Nat} (ha : a.eval V = some x) (hb : b.eval V = some y) (hz : (Rule.joint a cuts b cuts').eval V = some z) :
    z / (cuts'.length + 1) = cellOf cuts x ∧ z % (cuts'.length + 1) = cellOf cuts' y := by
  obtain ⟨x', y', hx, hy, e, e', _⟩ := joint_cell hz
  rw [ha] at hx; rw [hb] at hy
  cases hx; cases hy
  exact ⟨e, e'⟩

/-- **A leg of the second on condition of a row of the first pays all when both do, and else nothing.** -/
theorem conditional_leg_pays {x y z i j : Nat} (hj : j < cuts'.length + 1) (ha : a.eval V = some x) (hb : b.eval V = some y)
    (hz : (Rule.joint a cuts b cuts').eval V = some z) :
    (jointCells Q pos a cuts b cuts' o d).pays.pay (.valid ((jointCells Q pos a cuts b cuts' o d).decode z)) (i * (cuts'.length + 1) + j) =
      if cellOf cuts x = i ∧ cellOf cuts' y = j then Q else 0 := by
  obtain ⟨e, e'⟩ := joint_agrees_with_parts ha hb hz
  obtain ⟨_, _, _, _, _, _, lt⟩ := joint_cell hz
  have back := Nat.div_add_mod z (cuts'.length + 1)
  rw [Nat.mul_comm] at back
  show (if i * (cuts'.length + 1) + j = z % ((cuts.length + 1) * (cuts'.length + 1)) then Q else 0) = _
  rw [Nat.mod_eq_of_lt lt]
  by_cases c : cellOf cuts x = i ∧ cellOf cuts' y = j
  · obtain ⟨rfl, rfl⟩ := c
    rw [ite_eq_left (by rw [← e, ← e', back]), ite_eq_left ⟨rfl, rfl⟩]
  · refine (ite_eq_right fun q => c ?_).trans (ite_eq_right c).symm
    rw [← e, ← e', ← q]
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- What a row of cells pays together. -/
theorem row_of_joint {x y z i : Nat} (ha : a.eval V = some x) (hb : b.eval V = some y) (hz : (Rule.joint a cuts b cuts').eval V = some z) :
    total (cuts'.length + 1) (fun j => (jointCells Q pos a cuts b cuts' o d).pays.pay (.valid ((jointCells Q pos a cuts b cuts' o d).decode z)) (i * (cuts'.length + 1) + j)) =
      if cellOf cuts x = i then Q else 0 := by
  rw [total_congr fun j hj => conditional_leg_pays hj ha hb hz]
  by_cases c : cellOf cuts x = i
  · simp only [c, true_and, ite_true]
    rw [total_single (l := cellOf cuts' y) (cellOf_lt _ _) fun j _ ne => ite_eq_right fun e => ne e.symm, ite_eq_left rfl]
  · simp only [c, false_and, ite_false]; exact total_zero _

end

/-! ## An example -/

/-- A spread: the second leg of market 0 for the first of market 1, twice. It needs two sets of market 1 under it, whose other leg it then holds. -/
def spread : Prog := .times 2 (.less (.claim 0 1) (.claim 1 0))

theorem spread_table : (List.range 2).map (cover (fun _ => 2) spread) = [0, 2] ∧
    (List.range 2).map (fun m => (List.range 2).map (held (fun _ => 2) spread m)) = [[0, 2], [0, 2]] := by decide

/-- At `Q = 10` it pays 20, 0 or -20, and its notes 40, 20 or 0. -/
theorem spread_pays : [((0, 10), (0, 10)), ((0, 10), (10, 0)), ((10, 0), (10, 0))].map (fun o =>
    let pay := fun m i => ([o.1, o.2].map fun l => [l.1, l.2]).getD m [] |>.getD i 0
    (spread.worth pay, sumAll 2 (fun _ => 2) fun m i => held (fun _ => 2) spread m i * pay m i)) = [(20, 40), (0, 20), (-20, 0)] := by decide

private def demoMarket : Market Unit :=
  ⟨2, 2, by decide, even 2 (by decide), even 2 (by decide), .path (MarketRule.overPool .last), fun _ => (), 0, 200⟩

private def demoVenue : Batches demoMarket :=
  ⟨{BasketMarket.twoGoods with facility := some ⟨10, 10⟩}, rfl, 10, rfl⟩

private def demoCertificate : WalrasianCert := ⟨fun _ => 5, [2], [0], 2, fun _ => 0⟩

private def demoBook : BasketMarket.State := ⟨[.waiting BasketMarket.both], BasketMarket.own BasketMarket.both⟩

private def demoOrders := [BasketMarket.both.order.book]

private def demoProgram : Prog :=
  .times 10 (.both (.both (.claim 0 0) (.claim 0 1)) (.both (.claim 1 0) (.claim 1 1)))

/-- Two actual clears. One buyer obtains ten of each leg on both books in the slot that puts
twenty units of collateral into each hoard. -/
#tooth tooth_two_book_fill : ∀ R : Seen, ∃ (t : Nat → State Unit) (u : Nat → BasketMarket.State),
    Together R (fun _ => demoMarket) 100 2 (fun _ => .empty) t ∧
    ∀ m < 2, BasketMarket.OpenStep demoVenue.book 100 demoBook (u m) ∧ (t m).hoard = 20 ∧
      ∀ i < 2, ownerReceipt demoVenue.book BasketMarket.both.owner i (u m).entries = 10 := by
  intro R
  let after : List BasketMarket.Entry := [.filled BasketMarket.both 2 demoCertificate.prices (fun _ => 0)]
  have valid : CertValid demoVenue.book.K demoOrders (fun _ => 0) demoVenue.book.facility demoCertificate := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, by decide⟩
    · show PanZk.Bushel.UnimodularClearing.VenueCertOk _ _ _ _
      unfold PanZk.Bushel.UnimodularClearing.VenueCertOk
      decide
    · exact ⟨by decide, by decide, by decide, by decide, trivial⟩
  have roomy : demoVenue.Roomy demoOrders demoCertificate.alloc := by
    unfold Batches.Roomy
    decide
  have all : BasketMarket.FillsAll demoVenue.book 0 demoCertificate.prices demoBook.entries after demoOrders demoCertificate.alloc (fun _ => 0) :=
    .fill BasketMarket.both 2 (fun _ => 0) rfl (by decide) (fun k => BasketMarket.sold_nonneg _ _ _ k) .nil
  have hp : demoProgram.In 2 (fun _ => demoMarket.K) := by
    simp [Prog.In, demoProgram, demoMarket]
  have filled : ∀ m < 2, ∀ i < demoMarket.K, ownerAllocation demoVenue.book 0 BasketMarket.both.owner i demoBook.entries demoCertificate.alloc =
      some (held (fun _ => demoMarket.K) demoProgram m i : Int) := by decide
  obtain ⟨t, u, together, _, each, _, _⟩ :=
    hoards_meet_batches (R := R) (Ms := fun _ => demoMarket) (orders := fun _ => demoOrders) (c := fun _ => demoCertificate)
      100 2 (fun _ => .empty) (fun _ _ => rfl) (fun _ => demoVenue) (fun _ _ => 0) (fun _ => 2)
      (fun _ _ => ⟨by decide, valid, roomy, rfl⟩) (fun _ => demoBook) (fun _ => 0) (fun _ => after)
      (fun _ _ => ⟨by decide, by decide, all, fun _ _ => rfl⟩) BasketMarket.both.owner hp filled
  refine ⟨t, u, together, fun m hm => ?_⟩
  obtain ⟨_, step, _, port, paid, delivered⟩ := each m hm
  refine ⟨step, ?_, fun i hi => ?_⟩
  · rw [port] at paid
    change (20 + (-20) - 20 : Int) + ((t m).hoard - 0) = 0 at paid
    omega
  · have ten : ∀ m < 2, ∀ i < 2, held (fun _ => demoMarket.K) demoProgram m i = 10 := by decide
    have eq := delivered i hi
    rw [ten m hm i hi] at eq
    change ownerReceipt demoVenue.book BasketMarket.both.owner i (u m).entries - 0 = (10 : Nat) at eq
    omega

#assert_std_axioms tooth_two_book_fill hoard_balance owed_leg allocation_eq_receipt tooth_redirected_fill
#assert_std_axioms sumGoods_sub sumGoods_one sumGoods_none short_covers held_eq Redeems.runs tooth_wrong_redeem_head redeem_at redeem_all claims_of_legs
#assert_std_axioms worth_by_leg held_worth never_below portfolio_settles opened_at_cost hoards_meet_batches joint_agrees_with_parts conditional_leg_pays row_of_joint
  spread_table spread_pays

end PanZk.Zkvm.SolanaSquared.Portfolio
