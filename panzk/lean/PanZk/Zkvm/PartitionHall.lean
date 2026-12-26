-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionMarket

/-!
# A market of claims that is the venue of its own hall

The account `solana_squared::partition_hall`: a market whose claims add up (`PartitionMarket`), and in the same account a hall where orders on
runs of its legs meet at one price a leg (`BasketMarket`). The hall's venue is the market. Whoever sells a leg spends its shielded notes into a
deposit; whoever bought one takes it out as a note that says nothing of its owner; and where the orders want more sets than there are, or fewer, the
batch makes or takes back sets for what they cost. All of that is one leg of one account, so nothing has to cross to another and nobody signs for a venue.

* `port_is_everybodys`: along any run the account has, to the lamport and at every outcome it can still have, what its notes are paid, what the legs in
  its hall are, what the legs it kept are, and the money of its hall's deposits.
* `prices_add_up`: the legs' prices of a batch add up to what a lot of sets costs. So they are a distribution over the legs, whoever traded.
* `every_deposit_leaves`: a deposit that is filled, passed over or late leaves, whoever else does what; its legs leave as notes.
* `stranded_residual_burned`, `no_founder_sweep_option`: zero-price free-disposal legs that nobody took (`stranded`) are permanently burned as
  `StrandResidual` (`Step.burnStranded`) rather than swept to a founder address, eliminating the founder free-option while keeping `port_is_everybodys` exact.
-/

namespace PanZk.Zkvm.SolanaSquared.PartitionHall

open PanZk.Bushel.UnimodularClearing (UnimodularOrder WalrasianCert CertValid VenueCertOk sumGoods sumGoods_congr sumGoods_zero)
open PartitionMarket (Note Outcome Batches supply supply_append claims claims_append oneOfEach supply_oneOfEach total total_congr total_add)

set_option autoImplicit false

variable {Ω : Type}

/-- `u i` of each leg `i`. -/
def units (K : Nat) (u : Nat → Nat) : List Note := (List.range K).map fun i => ⟨i, u i⟩

structure State (Ω : Type) where
  /-- The shielded notes. -/
  notes : List Note
  /-- Of each leg, zero-price free-disposal residual stranded when sets were minted (`StrandResidual`). -/
  stranded : Nat → Nat
  /-- Cumulative lamports permanently retired by burning `StrandResidual` legs (`0` paid to any founder). -/
  burned : Nat
  sets : Nat
  hoard : Int
  outcome : Option (Outcome Ω)
  hall : BasketMarket.State

def State.empty : State Ω := ⟨[], fun _ => 0, 0, 0, 0, none, .empty⟩

section
variable {M : PartitionMarket.Market Ω} (B : Batches M)

/-- Of each leg, what the hall's deposits may take out. -/
def State.inHall (s : State Ω) (i : Nat) : Nat := (s.hall.port (B.book.goods i)).toNat

/-- The market's own account of it: every leg is somewhere. -/
def State.market (s : State Ω) : PartitionMarket.State Ω :=
  ⟨s.notes ++ units M.K fun i => s.inHall B i + s.stranded i, s.sets, s.hoard, s.outcome⟩

/-- Live redeemable obligations (excluding permanently retired `StrandResidual` burn reserve). -/
def State.livePort (s : State Ω) : Int := s.hoard + s.hall.port B.book.money

/-- The account's required locked lamport balance (`Rights.Component.held`), including permanently retired `burned` `StrandResidual`
so retired lamports can never become uncounted surplus slack in `VkAccount.port`. -/
def State.port (s : State Ω) : Int := s.hoard + (s.burned : Int) + s.hall.port B.book.money

/-- The lamports that leave the account between `s` and `t`, to whoever receives them: by how much what it must hold falls. -/
def State.paidOut (s t : State Ω) : Int := s.port B - t.port B

/-- What the account must hold is what can still be redeemed and what was burned. -/
theorem State.port_eq_live_add_burned (s : State Ω) : s.port B = s.livePort B + (s.burned : Int) := by
  simp only [State.port, State.livePort]; omega

/-- One act of a leg of the account at slot `now`. -/
inductive Step (R : MarketRule.Seen) (now : Nat) : State Ω → State Ω → Prop
  /-- What the market does without its hall. -/
  | own (s : State Ω) (t : PartitionMarket.State Ω) (h : PartitionMarket.Step R M now ⟨s.notes, s.sets, s.hoard, s.outcome⟩ t) :
      Step R now s ⟨t.notes, s.stranded, s.burned, t.sets, t.hoard, t.outcome, s.hall⟩
  /-- A deposit in the hall: its money comes in, and its legs come of notes that are spent. -/
  | payIn (s : State Ω) (d : BasketMarket.Deposit) (after : List Note) (early : now < B.book.closes d.batch) (open_ : s.outcome = none)
      (legs : ∀ n ∈ after, n.leg < M.K) (burnt : ∀ i < M.K, (supply after i : Int) + BasketMarket.own d (B.book.goods i) = supply s.notes i) :
      Step R now s ⟨after, s.stranded, s.burned, s.sets, s.hoard, s.outcome,
        ⟨s.hall.entries ++ [.waiting d], fun a => s.hall.port a + BasketMarket.own d a⟩⟩
  /-- One that waits makes room for one with more (`BasketMarket.room_for_more`). It has what it paid in, and leaves when its owner likes. -/
  | makeRoom (s : State Ω) (l r : List BasketMarket.Entry) (d : BasketMarket.Deposit) (there : s.hall.entries = l ++ .waiting d :: r) :
      Step R now s ⟨s.notes, s.stranded, s.burned, s.sets, s.hoard, s.outcome, ⟨l ++ .passed d :: r, s.hall.port⟩⟩
  /-- A batch is resolved, with `c.venueSets` lots of sets made, or taken back when below zero. -/
  | resolve (s : State Ω) (b : Nat) (c : WalrasianCert) (after : List BasketMarket.Entry) (os : List UnimodularOrder) (spare : Nat → Nat)
      (closed : B.book.closes b ≤ now) (intime : now < B.book.deadline b) (open_ : s.outcome = none)
      (fills : BasketMarket.Fills B.book b c.prices s.hall.entries after os c.alloc spare)
      (valid : CertValid B.book.K os (fun _ => 0) B.book.facility c) (left : ∀ k < B.book.K, spare k ≤ c.disposal k)
      (inside : -(B.max : Int) < c.venueSets ∧ c.venueSets < B.max) :
      Step R now s ⟨s.notes, fun i => s.stranded i + B.book.lot * (c.disposal i - spare i), s.burned,
        (s.sets + B.book.lot * c.venueSets).toNat,
        s.hoard + B.book.lot * c.venueSets * M.Q, s.outcome, ⟨after, fun a => s.hall.port a + BasketMarket.cross B.book c spare a⟩⟩
  /-- A deposit leaves the hall: its money goes out, and its legs become notes. -/
  | leave (s : State Ω) (l r : List BasketMarket.Entry) (e : BasketMarket.Entry) (after : List Note) (there : s.hall.entries = l ++ e :: r)
      (may : BasketMarket.Step B.book now s.hall ⟨l ++ r, fun a => s.hall.port a - e.claim B.book a⟩) (legs : ∀ n ∈ after, n.leg < M.K)
      (made : ∀ i < M.K, (supply after i : Int) = supply s.notes i + e.claim B.book (B.book.goods i)) :
      Step R now s ⟨after, s.stranded, s.burned, s.sets, s.hoard, s.outcome, ⟨l ++ r, fun a => s.hall.port a - e.claim B.book a⟩⟩
  /-- `StrandResidual` burn: zero-price free-disposal residual of leg `i` is permanently burned upon resolution (`0` founder payout). -/
  | burnStranded (s : State Ω) (i : Nat) (ω : Outcome Ω) (hi : i < M.K) (known : s.outcome = some ω) :
      Step R now s ⟨s.notes, fun j => if j = i then 0 else s.stranded j, s.burned + s.stranded i * M.pays.pay ω i,
        s.sets, s.hoard - s.stranded i * M.pays.pay ω i, s.outcome, s.hall⟩

inductive Runs (R : MarketRule.Seen) : State Ω → State Ω → Prop
  | refl (s : State Ω) : Runs R s s
  | step {s t u : State Ω} (now : Nat) (h : Step B R now s t) (r : Runs R t u) : Runs R s u

end

/-! ## Legs -/

theorem supply_units (u : Nat → Nat) (i : Nat) : ∀ K : Nat, supply (units K u) i = if i < K then u i else 0
  | 0 => rfl
  | K + 1 => by
    have : units (K + 1) u = units K u ++ [⟨K, u K⟩] := by simp [units, List.range_succ]
    rw [this, supply_append, supply_units u i K]
    simp only [supply]
    by_cases e : K = i
    · subst e; simp
    · by_cases h : i < K
      · simp [h, e, Nat.lt_succ_of_lt h]
      · have : ¬ i < K + 1 := by omega
        simp [h, e, this]

theorem units_legs {K : Nat} {u : Nat → Nat} : ∀ n ∈ units K u, n.leg < K := fun n hn => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
  exact List.mem_range.1 hi

theorem claims_units (M : PartitionMarket.Market Ω) (ω : Outcome Ω) (u : Nat → Nat) : ∀ K : Nat,
    claims M ω (units K u) = total K fun i => u i * M.pays.pay ω i
  | 0 => rfl
  | K + 1 => by
    have : units (K + 1) u = units K u ++ [⟨K, u K⟩] := by simp [units, List.range_succ]
    rw [this, claims_append, claims_units M ω u K]; simp [claims, total]

theorem legs_append {K : Nat} {l m : List Note} (hl : ∀ n ∈ l, n.leg < K) (hm : ∀ n ∈ m, n.leg < K) : ∀ n ∈ l ++ m, n.leg < K := fun n hn =>
  (List.mem_append.1 hn).elim (hl n) (hm n)

/-! ## Runs -/

section
variable {M : PartitionMarket.Market Ω} {B : Batches M} {R : MarketRule.Seen}

/-- As many of each leg, whoever has them, are as good. -/
theorem regroup {l l' : List Note} {sets : Nat} {hoard : Int} {o : Option (Outcome Ω)} (g : PartitionMarket.Sound M ⟨l, sets, hoard, o⟩)
    (legs : ∀ n ∈ l', n.leg < M.K) (same : ∀ i < M.K, supply l' i = supply l i) : PartitionMarket.Sound M ⟨l', sets, hoard, o⟩ :=
  (PartitionMarket.Step.move (R := ⟨fun _ _ => none⟩) (now := 0) ⟨l, sets, hoard, o⟩ l' legs same).sound g

/-- What the market does with some of the legs it does beside the others. -/
theorem beside {now : Nat} {s t : PartitionMarket.State Ω} (h : PartitionMarket.Step R M now s t) {m : List Note} (hm : ∀ n ∈ m, n.leg < M.K)
    (g : PartitionMarket.Sound M ⟨s.notes ++ m, s.sets, s.hoard, s.outcome⟩) :
    PartitionMarket.Sound M ⟨t.notes ++ m, t.sets, t.hoard, t.outcome⟩ := by
  have mine : ∀ n ∈ s.notes, n.leg < M.K := fun n hn => g.legs n (List.mem_append_left _ hn)
  cases h with
  | split k early =>
    have := (PartitionMarket.Step.split (R := R) (now := now) ⟨s.notes ++ m, s.sets, s.hoard, s.outcome⟩ k early).sound g
    refine regroup this (legs_append (legs_append mine fun n hn => ?_) hm) fun i _ => by simp only [supply_append]; omega
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact List.mem_range.1 hi
  | merge k after legs burnt =>
    exact (PartitionMarket.Step.merge (R := R) (now := now) ⟨s.notes ++ m, s.sets, s.hoard, s.outcome⟩ k (after ++ m) (legs_append legs hm)
      fun i hi => by have := burnt i hi; simp only [supply_append]; omega).sound g
  | move after legs same =>
    exact regroup g (legs_append legs hm) fun i hi => by have := same i hi; simp only [supply_append]; omega
  | resolve x first open_ intime says =>
    exact (PartitionMarket.Step.resolve (R := R) (now := now) ⟨s.notes ++ m, s.sets, s.hoard, s.outcome⟩ x first open_ intime says).sound g
  | unwind first late =>
    exact (PartitionMarket.Step.unwind (R := R) (now := now) ⟨s.notes ++ m, s.sets, s.hoard, s.outcome⟩ first late).sound g
  | redeem l r n ω there known =>
    have := (PartitionMarket.Step.redeem (R := R) (now := now) ⟨s.notes ++ m, s.sets, s.hoard, s.outcome⟩ l (r ++ m) n ω
      (by show s.notes ++ m = _; rw [there]; simp) known).sound g
    refine regroup this (fun x hx => this.legs x (by simpa using hx)) fun i _ => by simp only [supply_append]; omega

structure Sound (B : Batches M) (s : State Ω) : Prop where
  hall : BasketMarket.Sound B.book s.hall
  market : PartitionMarket.Sound M (s.market B)

theorem hall_nonneg {h : BasketMarket.State} (g : BasketMarket.Sound B.book h) (a : Nat) : 0 ≤ h.port a := by
  rw [g.covered]; exact BasketMarket.claims_nonneg a g.good

theorem empty_sound : Sound B (.empty : State Ω) := by
  refine ⟨BasketMarket.empty_sound _, ?_⟩
  refine regroup (l := []) PartitionMarket.empty_sound (legs_append nofun units_legs) fun i hi => ?_
  rw [supply_append, supply_units, ite_eq_left hi]
  rfl

/-- **The legs' prices add up**, in every batch that neither makes nor takes back as many sets as may be: to what a lot of sets costs. -/
theorem prices_add_up {os : List UnimodularOrder} {c : WalrasianCert} (v : CertValid B.book.K os (fun _ => 0) B.book.facility c)
    (inside : -(B.max : Int) < c.venueSets ∧ c.venueSets < B.max) : sumGoods B.book.K c.prices = (B.book.lot : Int) * M.Q := by
  have ok := v.facilityOk
  simp only [B.venue, VenueCertOk] at ok
  obtain ⟨_, _, _, upper, lower⟩ := ok
  exact Int.le_antisymm (upper inside.2) (lower inside.1)

theorem cross_leg {c : WalrasianCert} {spare : Nat → Nat} {k : Nat} (hk : k < B.book.K) :
    BasketMarket.cross B.book c spare (B.book.goods k) = (B.book.lot : Int) * (c.venueSets - ((c.disposal k : Int) - spare k)) := by
  simp only [BasketMarket.cross, BasketMarket.Market.worth]
  rw [ite_eq_right (B.book.apart k hk), Int.zero_add, BasketMarket.sumGoods_single hk fun j hj ne =>
    ite_eq_right fun e => ne (B.book.distinct j hj k hk e), ite_eq_left rfl]

theorem cross_money {c : WalrasianCert} {spare : Nat → Nat} :
    BasketMarket.cross B.book c spare B.book.money = -(c.venueSets * sumGoods B.book.K c.prices) := by
  simp only [BasketMarket.cross, BasketMarket.Market.worth, ite_true]
  rw [sumGoods_congr (g := fun _ => 0) fun k hk => ite_eq_right (B.book.apart k hk), sumGoods_zero, Int.add_zero]

theorem Step.sound {now : Nat} {s t : State Ω} (h : Step B R now s t) (g : Sound B s) : Sound B t := by
  have pos := hall_nonneg g.hall
  have mine : ∀ n ∈ s.notes, n.leg < M.K := fun n hn => g.market.legs n (List.mem_append_left _ hn)
  cases h with
  | own t h => exact ⟨g.hall, beside h units_legs g.market⟩
  | payIn d after early open_ legs burnt =>
    have hall := (BasketMarket.Step.payIn (M := B.book) s.hall d early).sound g.hall
    refine ⟨hall, regroup g.market (legs_append legs units_legs) fun i hi => ?_⟩
    have h₁ := burnt i hi
    have h₂ := pos (B.book.goods i)
    have h₃ := hall_nonneg hall (B.book.goods i)
    simp only [supply_append, supply_units, ite_eq_left hi, State.inHall] at h₃ ⊢
    omega
  | makeRoom l r d there => exact ⟨(BasketMarket.Step.makeRoom (M := B.book) (now := now) s.hall l r d there).sound g.hall, g.market⟩
  | resolve b c after os spare closed intime open_ fills valid left inside =>
    have hall := (BasketMarket.Step.resolve (M := B.book) s.hall b c after os spare closed intime fills valid left).sound g.hall
    refine ⟨hall, ?_⟩
    have legs : ∀ (u : Nat → Nat), ∀ n ∈ s.notes ++ units M.K u, n.leg < M.K := fun u => legs_append mine units_legs
    have now_ : ∀ i < M.K, ((s.hall.port (B.book.goods i) + BasketMarket.cross B.book c spare (B.book.goods i)).toNat : Int) + (B.book.lot * (c.disposal i - spare i) : Nat) =
        (s.hall.port (B.book.goods i)).toNat + (B.book.lot : Int) * c.venueSets := fun i hi => by
      have hk : i < B.book.K := by rw [B.legs]; exact hi
      have h₁ := hall_nonneg hall (B.book.goods i)
      have h₂ := pos (B.book.goods i)
      have h₃ := left i hk
      have h₄ : ((B.book.lot * (c.disposal i - spare i) : Nat) : Int) = (B.book.lot : Int) * ((c.disposal i : Int) - spare i) := by
        rw [Int.natCast_mul, Int.ofNat_sub h₃]
      simp only at h₁
      rw [cross_leg hk, Int.mul_sub] at h₁ ⊢
      omega
    by_cases y : 0 ≤ c.venueSets
    · -- Sets are made.
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.mul_nonneg (Int.natCast_nonneg B.book.lot) y)
      have made := (PartitionMarket.Step.split (R := R) (now := now) (s.market B) m open_).sound g.market
      have e₁ : (s.sets + B.book.lot * c.venueSets).toNat = s.sets + m := by omega
      have e₂ : s.hoard + B.book.lot * c.venueSets * M.Q = s.hoard + m * M.Q := by rw [hm]
      show PartitionMarket.Sound M ⟨_, (s.sets + B.book.lot * c.venueSets).toNat, s.hoard + B.book.lot * c.venueSets * M.Q, s.outcome⟩
      rw [e₁, e₂]
      refine regroup made (legs _) fun i hi => ?_
      have := now_ i hi
      simp only [State.market, supply_append, supply_units, supply_oneOfEach, ite_eq_left hi, State.inHall]
      omega
    · -- Sets are taken back.
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := -((B.book.lot : Int) * c.venueSets)) (by
        rw [← Int.mul_neg]; exact Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
      have e₁ : (s.sets + B.book.lot * c.venueSets).toNat = s.sets - m := by omega
      have e₂ : s.hoard + B.book.lot * c.venueSets * M.Q = s.hoard - m * M.Q := by
        have : (B.book.lot : Int) * c.venueSets = -m := by omega
        rw [this, Int.neg_mul]; omega
      show PartitionMarket.Sound M ⟨_, (s.sets + B.book.lot * c.venueSets).toNat, s.hoard + B.book.lot * c.venueSets * M.Q, s.outcome⟩
      rw [e₁, e₂]
      refine (PartitionMarket.Step.merge (R := R) (now := now) (s.market B) m _ (legs _) fun i hi => ?_).sound g.market
      have := now_ i hi
      simp only [State.market, supply_append, supply_units, ite_eq_left hi, State.inHall]
      omega
  | leave l r e after there may legs made =>
    have hall := may.sound g.hall
    refine ⟨hall, regroup g.market (legs_append legs units_legs) fun i hi => ?_⟩
    have h₁ := made i hi
    have h₂ := pos (B.book.goods i)
    have h₃ := hall_nonneg hall (B.book.goods i)
    simp only [supply_append, supply_units, ite_eq_left hi, State.inHall] at h₃ ⊢
    omega
  | burnStranded i ω hi known =>
    refine ⟨g.hall, ?_⟩
    let rest : Nat → Nat := fun j => s.inHall B j + if j = i then 0 else s.stranded j
    have apart : PartitionMarket.Sound M ⟨(s.notes ++ units M.K rest) ++ ⟨i, s.stranded i⟩ :: [], s.sets, s.hoard, s.outcome⟩ :=
      regroup g.market (legs_append (legs_append mine units_legs) fun n hn => by rw [List.mem_singleton.1 hn]; exact hi) fun j hj => by
        simp only [supply_append, supply_units, ite_eq_left hj, supply, rest]
        by_cases e : j = i
        · subst e; simp; omega
        · simp [e, Ne.symm e]
    have := (PartitionMarket.Step.redeem (R := R) (now := now) _ (s.notes ++ units M.K rest) [] ⟨i, s.stranded i⟩ ω rfl known).sound apart
    rw [List.append_nil] at this
    exact this

theorem Runs.sound {s t : State Ω} (h : Runs B R s t) (g : Sound B s) : Sound B t := by
  induction h with
  | refl => exact g
  | step now h _ ih => exact ih (h.sound g)

/-- **The account has what everybody may have of it, plus permanently locked `burned` residual, and nothing else**, at every outcome it can still have:
its notes, the legs in the hall, its unburned stranded residual, its permanently retired `burned` reserve, and the money of the hall's deposits. -/
theorem port_is_everybodys {s : State Ω} (h : Runs B R .empty s) (ω : Outcome Ω) (can : s.outcome = none ∨ s.outcome = some ω) :
    s.port B = claims M ω s.notes + total M.K (fun i => s.inHall B i * M.pays.pay ω i) + total M.K (fun i => s.stranded i * M.pays.pay ω i) +
      s.burned + BasketMarket.claims B.book s.hall.entries B.book.money := by
  have g := h.sound empty_sound
  have c : s.hoard = claims M ω (s.market B).notes := g.market.covered ω can
  simp only [State.market, claims_append, claims_units, Nat.add_mul, total_add] at c
  simp only [State.port, g.hall.covered B.book.money, c]
  omega

/-- **Whoever is in the hall can leave**: with an order that was filled, or passed over, or whose batch is late, and nobody else has to do anything. What it
has of the legs is then in notes, and its money is there. -/
theorem every_deposit_leaves {now : Nat} {s : State Ω} (h : Runs B R .empty s) {e : BasketMarket.Entry} (he : e ∈ s.hall.entries)
    (late : ∀ d, e = .waiting d → B.book.deadline d.batch ≤ now) :
    ∃ t l r, Step B R now s t ∧ s.hall.entries = l ++ e :: r ∧ t.hall.entries = l ++ r ∧
      (∀ i < M.K, (supply t.notes i : Int) = supply s.notes i + e.claim B.book (B.book.goods i)) ∧
      (∀ a, t.hall.port a = s.hall.port a - e.claim B.book a) ∧
      t.port B = s.port B - e.claim B.book B.book.money ∧ 0 ≤ t.hoard ∧ 0 ≤ t.hall.port B.book.money := by
  have g := h.sound empty_sound
  obtain ⟨l, r, there, may⟩ := BasketMarket.every_deposit_has_an_exit he late
  let has : Nat → Nat := fun i => (e.claim B.book (B.book.goods i)).toNat
  have mine : ∀ n ∈ s.notes, n.leg < M.K := fun n hn => g.market.legs n (List.mem_append_left _ hn)
  have made : ∀ i < M.K, (supply (s.notes ++ units M.K has) i : Int) = supply s.notes i + e.claim B.book (B.book.goods i) := fun i hi => by
    have := BasketMarket.claim_nonneg (g.hall.good e he) (B.book.goods i)
    rw [supply_append, supply_units, ite_eq_left hi]
    simp only [has]; omega
  have step : Step B R now s _ := .leave s l r e (s.notes ++ units M.K has) there may (legs_append mine units_legs) made
  have g' := step.sound g
  refine ⟨_, l, r, step, there, rfl, made, fun _ => rfl, by simp only [State.port]; omega, ?_, hall_nonneg g'.hall _⟩
  have some_ : ∃ ω, s.outcome = none ∨ s.outcome = some ω := by
    cases e : s.outcome with
    | none => exact ⟨.failure, .inl rfl⟩
    | some ω => exact ⟨ω, .inr rfl⟩
  obtain ⟨ω, can⟩ := some_
  have := g.market.covered ω can
  show 0 ≤ s.hoard
  have e : (s.market B).hoard = s.hoard := rfl
  rw [← e, this]; omega

/-- **`StrandResidual` burn**: zero-price free-disposal legs that nobody took are burned permanently at outcome `ω`,
increasing `burned` by their exact payoff, reducing `livePort` while keeping `t.port B = s.port B` permanently locked (zero slack in `VkAccount.port`,
`0` founder free-option claim): nothing leaves the account (`s.paidOut B t = 0`), and `0 ≤ t.hoard`. -/
theorem stranded_residual_burned {s : State Ω} (h : Runs B R .empty s) {i : Nat} (hi : i < M.K) {ω : Outcome Ω} (known : s.outcome = some ω) (now : Nat) :
    ∃ t, Step B R now s t ∧ t.stranded i = 0 ∧
      t.burned = s.burned + s.stranded i * M.pays.pay ω i ∧
      t.livePort B = s.livePort B - s.stranded i * M.pays.pay ω i ∧
      t.port B = s.port B ∧ s.paidOut B t = 0 ∧ 0 ≤ t.hoard := by
  have step : Step B R now s _ := .burnStranded s i ω hi known
  have g := step.sound (h.sound empty_sound)
  refine ⟨_, step, by simp, rfl, by simp only [State.livePort]; omega, by simp only [State.port]; omega,
    by simp only [State.paidOut, State.port]; omega, ?_⟩
  exact Int.le_trans (Int.natCast_nonneg _) (Int.le_of_eq (g.market.covered ω (.inr known)).symm)

/-- **A burn pays nobody.** `burned` never falls, and a step in which it rises is the burn of one leg's stranded residual at the outcome that is
known. In that step no lamport leaves the account (`s.paidOut B t = 0`): what can still be redeemed falls by exactly what `burned` rises
(`t.livePort B + t.burned = s.livePort B + s.burned`), what the account must hold is the same (`t.port B = s.port B`), and nobody's claim
grows, since the notes, the sets and the hall's deposits are as they were. So there is no recipient of the residual, a founder or another. -/
theorem no_founder_sweep_option {now : Nat} {s t : State Ω} (st : Step B R now s t) :
    s.burned ≤ t.burned ∧ (s.burned < t.burned →
      s.paidOut B t = 0 ∧ t.livePort B + (t.burned : Int) = s.livePort B + (s.burned : Int) ∧ t.port B = s.port B ∧
      t.notes = s.notes ∧ t.sets = s.sets ∧ t.hall = s.hall ∧
      ∃ i ω, i < M.K ∧ s.outcome = some ω ∧ t.burned = s.burned + s.stranded i * M.pays.pay ω i) := by
  cases st with
  | burnStranded i ω hi known =>
    refine ⟨Nat.le_add_right s.burned (s.stranded i * M.pays.pay ω i), fun _ => ?_⟩
    have hp : State.port B (⟨s.notes, fun j => if j = i then 0 else s.stranded j, s.burned + s.stranded i * M.pays.pay ω i,
        s.sets, s.hoard - s.stranded i * M.pays.pay ω i, s.outcome, s.hall⟩ : State Ω) = s.port B := by
      simp only [State.port]; omega
    exact ⟨by simp only [State.paidOut, State.port]; omega,
      (State.port_eq_live_add_burned B _).symm.trans (hp.trans (State.port_eq_live_add_burned B s)), hp, rfl, rfl, rfl,
      i, ω, hi, known, rfl⟩
  | _ => exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩

end

#assert_std_axioms State.port_eq_live_add_burned supply_units units_legs claims_units legs_append regroup beside hall_nonneg empty_sound
  cross_leg cross_money Runs.sound
#assert_std_axioms prices_add_up Step.sound port_is_everybodys every_deposit_leaves stranded_residual_burned no_founder_sweep_option

end PanZk.Zkvm.SolanaSquared.PartitionHall
