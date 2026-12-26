-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.UnimodularClearing
import Dsig.Tooth

/-!
# An account that clears baskets of many goods at one price a good

The account `solana_squared::basket_market` of a step ledger, definition by definition. It holds deposits. A deposit is made for a
batch and carries one order: up to `lots` lots of a basket (one good, a run of consecutive goods, or all of them) at no more than
`limit` a lot, or, of a seller, at no less: its deposit has the lots of every good of the basket, and its fill is what it keeps. A batch is
resolved once, by a certificate that the receiver checks (`CertValid`): prices, a fill for each order listed, the complete sets a venue mints or
merges, and what is left over. Every deposit listed must hold what its order may cost (`Market.collateral`). Then each owner takes out what its order
came to (`owed`), and whoever was not listed takes back its own deposit. So does whoever still waits when the batch's deadline is over.

**What is left over.** Whoever sells two goods together sells both or none, so one of them can find no buyer. Its price is then zero, and its sellers
have it back beside the price of the bundle (`Fills.fill`). `leftovers_find_their_sellers`: they brought at least as much of it as is left when a venue
has kept the sets it minted, so there is always somebody to give it to.

* `port_is_claims`: along any run the port has of every asset exactly what the deposits in it may take out. No committee is a
  hypothesis: the receiver checks the certificate.
* `claim_is_paid`: so any one of them can be paid, whatever the others did before.
* `filled_within_limit`: a filled order never pays over its limit, never sells under it, and no other quantity were better for it.
* `cross_is_a_fair_trade`: what crosses the port when a batch is resolved is the venue's sets at the certificate's own prices.
* `no_venue_no_cross`: without a venue nothing crosses it, whatever was left over.
* `every_deposit_has_an_exit`: past the deadline of its batch, whatever anybody did.
* `bundle_run`: two goods sold together to a buyer of one of them.
* `tooth_dust_listed`: were a deposit listed without its collateral, the port would owe more than it has.
-/

namespace PanZk.Zkvm.SolanaSquared.BasketMarket

open PanZk.Bushel.UnimodularClearing (BasketShape UnimodularOrder VenueFacility WalrasianCert CertValid OrdersCertOk sumGoods
  sumGoods_congr sumGoods_add sumGoods_zero sumGoods_mul_left sumGoods_nonneg basketPrice aggAlloc aggSellSupply effectiveSupply
  totalOrderPayment certValid_payment_at primalUtility indirectUtility tiersLots)

set_option autoImplicit false

/-! ## The account -/

/-- What the account is under. `goods k` is the asset of good `k < K`; `lot` how many atoms of it are a lot. -/
structure Market where
  money : Nat
  K : Nat
  goods : Nat → Nat
  lot : Nat
  facility : Option VenueFacility
  /-- Deposits for a batch are made before this slot, and it is resolved from it on. -/
  closes : Nat → Nat
  /-- A batch not resolved before this slot is dead. -/
  deadline : Nat → Nat
  distinct : ∀ i < K, ∀ j < K, goods i = goods j → i = j
  apart : ∀ k < K, goods k ≠ money

/-- An order: at most `limit` of money a lot, or, of a seller, at least. -/
structure Order where
  basket : BasketShape
  sell : Bool
  limit : Nat
  lots : Nat
  deriving DecidableEq, Repr

/-- The order as the certificate reads it. -/
def Order.book (o : Order) : UnimodularOrder := ⟨o.basket, if o.sell then .sell else .buy, [⟨o.limit, o.lots⟩]⟩

/-- `n` of each good from `l` to `r`. -/
def Market.run (M : Market) (l r n : Nat) : List (Nat × Nat) :=
  ((List.range M.K).filter fun k => decide (l ≤ k ∧ k ≤ r)).map fun k => (M.goods k, n)

/-- What an order needs at its worst, as assets and amounts: a buyer all its lots at its limit, a seller the lots of each good of its basket. -/
def Market.collateral (M : Market) (o : Order) : Option (List (Nat × Nat)) :=
  match o.basket.span M.K with
  | none => none
  | some (l, r) => some (if o.sell then M.run l r (M.lot * o.lots) else [(M.money, o.limit * o.lots)])

structure Deposit where
  batch : Nat
  /-- Assets and amounts. -/
  held : List (Nat × Nat)
  order : Order
  owner : Nat
  deriving DecidableEq, Repr

/-- What a deposit brings of its asset, or of each of its goods. -/
def Deposit.each (d : Deposit) : Nat := (d.held.head?.map (·.2)).getD 0

/-- A deposit in the account: as it was paid in; not listed when its batch was resolved, or gone from its batch for one with more; or with the lots its order was filled by, the prices, and
the lots of each good that it sold and nobody took. -/
inductive Entry where
  | waiting (d : Deposit)
  | passed (d : Deposit)
  | filled (d : Deposit) (x : Nat) (p : Nat → Int) (g : Nat → Nat)

/-- The lots a seller brought. -/
def Order.brought (o : Order) : Nat := if o.sell then o.lots else 0

/-- Lots an order gained: a seller's are fewer than it brought. -/
def Order.gained (o : Order) (x : Nat) : Int := (x : Int) - o.brought

/-- `n k` lots of each good, and `m` of money, as amounts of an asset. -/
def Market.worth (M : Market) (m : Int) (n : Nat → Int) (a : Nat) : Int :=
  (if a = M.money then m else 0) + sumGoods M.K fun k => if M.goods k = a then (M.lot : Int) * n k else 0

/-- How much of `a` a list of assets and amounts has. -/
def amount : List (Nat × Nat) → Nat → Int
  | [], _ => 0
  | x :: l, a => (if x.1 = a then (x.2 : Int) else 0) + amount l a

/-- What a deposit paid in. -/
def own (d : Deposit) (a : Nat) : Int := amount d.held a

/-- What an order takes out when `x` lots of it are filled at prices `p` and `g` lots of the goods it sold come back: the lots it has then, and the
money it did not spend, or was paid. -/
def owed (M : Market) (o : Order) (x : Nat) (p : Nat → Int) (g : Nat → Nat) : Nat → Int :=
  M.worth ((if o.sell then 0 else ((o.limit * o.lots : Nat) : Int)) - basketPrice M.K p o.basket * o.gained x)
    fun k => (x : Int) * o.basket.indicator M.K k + g k

def Entry.claim (M : Market) : Entry → Nat → Int
  | .waiting d => own d
  | .passed d => own d
  | .filled d x p g => owed M d.order x p g

def claims (M : Market) : List Entry → Nat → Int
  | [], _ => 0
  | e :: l, a => e.claim M a + claims M l a

structure State where
  entries : List Entry
  port : Nat → Int

def State.empty : State := ⟨[], fun _ => 0⟩

/-- It waits for batch `b`. -/
def Entry.waitsFor (b : Nat) : Entry → Prop
  | .waiting d => d.batch = b
  | _ => False

/-- The lots of good `k` that an order sold when `x` of it are filled: none, of a buyer. -/
def Order.sold (o : Order) (K x k : Nat) : Int := ((o.brought - x : Nat) : Int) * o.basket.indicator K k

/-- `Fills M b p l m os zs spare`: `m` is `l` with batch `b`'s deposits filled at `p`, those listed, with orders `os`, by `zs` lots, or passed
over. Each listed one holds its collateral. Of what they sold, sellers have `spare` lots of each good back, nobody more than it sold. -/
inductive Fills (M : Market) (b : Nat) (p : Nat → Int) : List Entry → List Entry → List UnimodularOrder → List Nat → (Nat → Nat) → Prop
  | nil : Fills M b p [] [] [] [] fun _ => 0
  | keep {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat} (e : Entry) (other : ¬ e.waitsFor b)
      (t : Fills M b p l m os zs gs) : Fills M b p (e :: l) (e :: m) os zs gs
  | pass {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat} (d : Deposit) (batch : d.batch = b)
      (t : Fills M b p l m os zs gs) : Fills M b p (.waiting d :: l) (.passed d :: m) os zs gs
  | fill {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat} (d : Deposit) (x : Nat) (g : Nat → Nat) (batch : d.batch = b)
      (backed : M.collateral d.order = some d.held) (back : ∀ k, (g k : Int) ≤ d.order.sold M.K x k) (t : Fills M b p l m os zs gs) :
      Fills M b p (.waiting d :: l) (.filled d x p g :: m) (d.order.book :: os) (x :: zs) fun k => g k + gs k

/-- What comes into the port when a batch is resolved: the venue's sets less what nobody took and no seller had back, and out goes their price. -/
def cross (M : Market) (c : WalrasianCert) (spare : Nat → Nat) : Nat → Int :=
  M.worth (-(c.venueSets * sumGoods M.K c.prices)) fun k => c.venueSets - ((c.disposal k : Int) - spare k)

/-- One act of a leg of the account at slot `now`. -/
inductive Step (M : Market) (now : Nat) : State → State → Prop
  | payIn (s : State) (d : Deposit) (early : now < M.closes d.batch) :
      Step M now s ⟨s.entries ++ [.waiting d], fun a => s.port a + own d a⟩
  /-- One that waits leaves its batch, and is its owner's to take out at once. For whom a receiver lets it is `OpenStep.makeRoom`. -/
  | makeRoom (s : State) (l r : List Entry) (d : Deposit) (there : s.entries = l ++ .waiting d :: r) : Step M now s ⟨l ++ .passed d :: r, s.port⟩
  /-- The open market performs `makeRoom` and `payIn` together, so it can never stop between them. -/
  | replace (s : State) (l r : List Entry) (o d : Deposit) (there : s.entries = l ++ .waiting o :: r) (early : now < M.closes d.batch)
      (backed : M.collateral d.order = some d.held) (same : o.batch = d.batch ∧ o.order.sell = d.order.sell) (more : o.each < d.each) :
      Step M now s ⟨(l ++ .passed o :: r) ++ [.waiting d], fun a => s.port a + own d a⟩
  | resolve (s : State) (b : Nat) (c : WalrasianCert) (after : List Entry) (os : List UnimodularOrder) (spare : Nat → Nat)
      (closed : M.closes b ≤ now) (intime : now < M.deadline b) (fills : Fills M b c.prices s.entries after os c.alloc spare)
      (valid : CertValid M.K os (fun _ => 0) M.facility c) (left : ∀ k < M.K, spare k ≤ c.disposal k) :
      Step M now s ⟨after, fun a => s.port a + cross M c spare a⟩
  | settle (s : State) (l r : List Entry) (d : Deposit) (x : Nat) (p : Nat → Int) (g : Nat → Nat) (there : s.entries = l ++ .filled d x p g :: r) :
      Step M now s ⟨l ++ r, fun a => s.port a - owed M d.order x p g a⟩
  | refund (s : State) (l r : List Entry) (e : Entry) (d : Deposit) (there : s.entries = l ++ e :: r)
      (over : e = .passed d ∨ (e = .waiting d ∧ M.deadline d.batch ≤ now)) :
      Step M now s ⟨l ++ r, fun a => s.port a - own d a⟩

inductive Runs (M : Market) : State → State → Prop
  | refl (s : State) : Runs M s s
  | step {s t u : State} (now : Nat) (h : Step M now s t) (r : Runs M t u) : Runs M s u

/-! ## Amounts -/

theorem worth_add (M : Market) (m m' : Int) (n n' : Nat → Int) (a : Nat) :
    M.worth m n a + M.worth m' n' a = M.worth (m + m') (fun k => n k + n' k) a := by
  have : sumGoods M.K (fun k => if M.goods k = a then (M.lot : Int) * (n k + n' k) else 0) =
      sumGoods M.K (fun k => if M.goods k = a then (M.lot : Int) * n k else 0) +
        sumGoods M.K (fun k => if M.goods k = a then (M.lot : Int) * n' k else 0) := by
    rw [← sumGoods_add]
    refine sumGoods_congr fun k _ => ?_
    split
    · rw [Int.mul_add]
    · rfl
  simp only [Market.worth, this]
  split <;> omega

theorem worth_congr (M : Market) {m m' : Int} {n n' : Nat → Int} (hm : m = m') (hn : ∀ k < M.K, n k = n' k) (a : Nat) :
    M.worth m n a = M.worth m' n' a := by
  subst hm
  simp only [Market.worth]
  rw [sumGoods_congr fun k hk => by rw [hn k hk]]

theorem worth_zero (M : Market) (a : Nat) : M.worth 0 (fun _ => 0) a = 0 := by
  simp [Market.worth, sumGoods_zero]

theorem worth_nonneg (M : Market) {m : Int} {n : Nat → Int} (hm : 0 ≤ m) (hn : ∀ k < M.K, 0 ≤ n k) (a : Nat) : 0 ≤ M.worth m n a := by
  have : 0 ≤ sumGoods M.K (fun k => if M.goods k = a then (M.lot : Int) * n k else 0) := sumGoods_nonneg fun k hk => by
    split
    · exact Int.mul_nonneg (by omega) (hn k hk)
    · exact Int.le_refl 0
  simp only [Market.worth]; split <;> omega

/-- A sum with one term. -/
theorem sumGoods_single {f : Nat → Int} {l : Nat} : ∀ {K : Nat}, l < K → (∀ k < K, k ≠ l → f k = 0) → sumGoods K f = f l
  | K + 1, hl, h => by
    simp only [sumGoods]
    by_cases e : l = K
    · subst e
      rw [sumGoods_congr (g := fun _ => 0) fun k hk => h k (by omega) (by omega), sumGoods_zero]; omega
    · rw [sumGoods_single (K := K) (by omega) fun k hk => h k (by omega), h K (by omega) (by omega)]; omega

theorem indicator_nonneg (K : Nat) (b : BasketShape) (k : Nat) : 0 ≤ b.indicator K k := by
  simp only [BasketShape.indicator]; repeat' split
  all_goals omega

theorem amount_append (a : Nat) : ∀ l m : List (Nat × Nat), amount (l ++ m) a = amount l a + amount m a
  | [], m => by simp [amount]
  | x :: l, m => by simp only [List.cons_append, amount, amount_append a l m]; omega

theorem amount_nonneg (a : Nat) : ∀ l : List (Nat × Nat), 0 ≤ amount l a
  | [] => Int.le_refl 0
  | x :: l => by have := amount_nonneg a l; simp only [amount]; split <;> omega

/-- A run of goods, good by good. -/
theorem amount_run (goods : Nat → Nat) (l r n a : Nat) : ∀ K : Nat,
    amount (((List.range K).filter fun k => decide (l ≤ k ∧ k ≤ r)).map fun k => (goods k, n)) a =
      sumGoods K fun k => if goods k = a then (n : Int) * (if l ≤ k ∧ k ≤ r then 1 else 0) else 0
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, amount_append, amount_run goods l r n a K]
    simp only [sumGoods]
    congr 1
    by_cases h : l ≤ K ∧ K ≤ r
    · simp only [List.filter_cons, h, and_self, decide_true, ite_true, List.filter_nil, List.map_cons, List.map_nil, amount, Int.mul_one, Int.add_zero]
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false, List.filter_nil, List.map_nil, amount, Int.mul_zero, ite_self]

/-- A deposit with its order's collateral, as money and lots. -/
theorem own_eq_worth {M : Market} {d : Deposit} (h : M.collateral d.order = some d.held) (a : Nat) :
    own d a = M.worth (if d.order.sell then 0 else ((d.order.limit * d.order.lots : Nat) : Int))
      (fun k => (d.order.brought : Int) * d.order.basket.indicator M.K k) a := by
  obtain ⟨b, held, ⟨basket, sell, limit, lots⟩, owner⟩ := d
  simp only [Market.collateral] at h
  split at h
  · cases h
  rename_i l r sp
  cases sell with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    simp only [own, amount, Market.worth, Order.brought, Bool.false_eq_true, ite_false, Int.ofNat_zero, Int.zero_mul, Int.mul_zero, ite_self,
      sumGoods_zero, Int.add_zero, eq_comm (a := a)]
  | true =>
    simp only [ite_true, Option.some.injEq] at h
    subst h
    simp only [own, Market.run, amount_run, Market.worth, Order.brought, ite_true, ite_self, Int.zero_add, BasketShape.indicator, sp]
    refine sumGoods_congr fun k _ => ?_
    split
    · rw [Int.natCast_mul, Int.mul_assoc]
    · rfl

/-- What filling an order changes: it gains lots, spends their price, and has back what nobody took. -/
theorem owed_sub_own {M : Market} {d : Deposit} (h : M.collateral d.order = some d.held) (x : Nat) (p : Nat → Int) (g : Nat → Nat)
    (a : Nat) : owed M d.order x p g a = own d a +
      M.worth (-(basketPrice M.K p d.order.basket * d.order.gained x)) (fun k => d.order.gained x * d.order.basket.indicator M.K k + g k) a := by
  rw [own_eq_worth h, worth_add]
  refine worth_congr M (by omega) (fun k _ => ?_) a
  simp only [Order.gained, Int.sub_mul]; omega

/-! ## Resolving -/

/-- What sellers brought, at prices `p`. -/
def broughtAt (K : Nat) (p : Nat → Int) : List UnimodularOrder → Int
  | [] => 0
  | o :: os => (if o.side = .sell then (o.totalLots : Int) * basketPrice K p o.basket else 0) + broughtAt K p os

theorem broughtAt_eq (K : Nat) (p : Nat → Int) : ∀ os : List UnimodularOrder,
    broughtAt K p os = sumGoods K fun k => p k * aggSellSupply K os k
  | [] => by simp [broughtAt, aggSellSupply, sumGoods_zero]
  | o :: os => by
    simp only [broughtAt, aggSellSupply, broughtAt_eq K p os, basketPrice]
    split
    · rw [← sumGoods_mul_left, ← sumGoods_add]
      refine sumGoods_congr fun k _ => ?_
      rw [Int.mul_add, Int.mul_left_comm]
    · rw [Int.zero_add]
      exact sumGoods_congr fun k _ => by rw [Int.zero_add]

theorem book_brought (o : Order) (v : Int) :
    (if o.book.side = .sell then (o.book.totalLots : Int) * v else 0) = (o.brought : Int) * v := by
  obtain ⟨b, sell, limit, lots⟩ := o
  cases sell <;> simp [Order.book, Order.brought, UnimodularOrder.totalLots, tiersLots]

/-- Filling moves the claims by the orders' trades and by what sellers have back. -/
theorem fills_claims {M : Market} {b : Nat} {p : Nat → Int} {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat}
    (h : Fills M b p l m os zs gs) (a : Nat) : claims M m a = claims M l a +
      M.worth (-(totalOrderPayment M.K p os zs - broughtAt M.K p os)) (fun k => aggAlloc M.K os zs k - aggSellSupply M.K os k + gs k) a := by
  induction h with
  | nil => simp [claims, totalOrderPayment, broughtAt, aggAlloc, aggSellSupply, worth_zero]
  | keep e _ _ ih => simp only [claims, ih]; omega
  | pass d _ _ ih => simp only [claims, Entry.claim, ih]; omega
  | @fill l m os zs gs d x g _ backed _ _ ih =>
    have join := worth_add M (-(basketPrice M.K p d.order.basket * d.order.gained x)) (-(totalOrderPayment M.K p os zs - broughtAt M.K p os))
      (fun k => d.order.gained x * d.order.basket.indicator M.K k + g k) (fun k => aggAlloc M.K os zs k - aggSellSupply M.K os k + gs k) a
    have same : M.worth (-(basketPrice M.K p d.order.basket * d.order.gained x) + -(totalOrderPayment M.K p os zs - broughtAt M.K p os))
        (fun k => d.order.gained x * d.order.basket.indicator M.K k + g k + (aggAlloc M.K os zs k - aggSellSupply M.K os k + gs k)) a =
        M.worth (-(totalOrderPayment M.K p (d.order.book :: os) (x :: zs) - broughtAt M.K p (d.order.book :: os)))
          (fun k => aggAlloc M.K (d.order.book :: os) (x :: zs) k - aggSellSupply M.K (d.order.book :: os) k + ((g k + gs k : Nat) : Int)) a := by
      refine worth_congr M ?_ (fun k _ => ?_) a
      · simp only [totalOrderPayment, broughtAt, book_brought, Order.gained, Int.mul_sub]
        have e : d.order.book.basket = d.order.basket := rfl
        rw [e, Int.mul_comm (basketPrice _ _ _) (x : Int), Int.mul_comm (basketPrice _ _ _) (d.order.brought : Int)]
        omega
      · simp only [aggAlloc, aggSellSupply, book_brought, Order.gained, Int.sub_mul]
        have e : d.order.book.basket = d.order.basket := rfl
        rw [e]; omega
    simp only [claims, Entry.claim, ih, owed_sub_own backed]
    rw [← same, ← join]; omega

/-- **What crosses the port when a batch is resolved is a trade at the certificate's prices**: what the orders gained together is the
venue's sets less what nobody took, and what they paid is the sets' price. Nothing that is left over has a price. -/
theorem cross_is_a_fair_trade {M : Market} {os : List UnimodularOrder} {c : WalrasianCert}
    (v : CertValid M.K os (fun _ => 0) M.facility c) (spare : Nat → Nat) (a : Nat) :
    M.worth (-(totalOrderPayment M.K c.prices os c.alloc - broughtAt M.K c.prices os))
      (fun k => aggAlloc M.K os c.alloc k - aggSellSupply M.K os k + spare k) a = cross M c spare a := by
  refine worth_congr M ?_ (fun k hk => ?_) a
  · have pay := certValid_payment_at v c.prices
    have none : sumGoods M.K (fun k => c.prices k * (c.disposal k : Int)) = 0 := by
      rw [sumGoods_congr (g := fun _ => 0) fun k hk => ?_, sumGoods_zero]
      by_cases z : c.disposal k = 0
      · simp [z]
      · rw [v.compSlack k hk (by omega)]; simp
    have sup : sumGoods M.K (fun k => c.prices k * effectiveSupply M.K os (fun _ => 0) 0 k) = broughtAt M.K c.prices os := by
      rw [broughtAt_eq]
      exact sumGoods_congr fun k _ => by simp only [effectiveSupply]; congr 1; omega
    omega
  · have := (v.marketClears k hk).2
    simp only [effectiveSupply] at this
    omega

/-- **Without a venue nothing crosses the port**, when sellers have back all that was left over. -/
theorem no_venue_no_cross {M : Market} {os : List UnimodularOrder} {c : WalrasianCert} (v : CertValid M.K os (fun _ => 0) M.facility c)
    (alone : M.facility = none) {spare : Nat → Nat} (all : ∀ k < M.K, spare k = c.disposal k) (a : Nat) : cross M c spare a = 0 := by
  have none : c.venueSets = 0 := by have := v.facilityOk; rw [alone] at this; exact this
  rw [← worth_zero M a]
  exact worth_congr M (by rw [none]; simp) (fun k hk => by rw [none, all k hk]; omega) a

/-- The lots of good `k` that listed orders sold. -/
def soldOf (K : Nat) : List UnimodularOrder → List Nat → Nat → Int
  | o :: os, z :: zs, k => (if o.side = .sell then ((o.totalLots - z : Nat) : Int) * o.basket.indicator K k else 0) + soldOf K os zs k
  | _, _, _ => 0

theorem book_sold (o : Order) (K x k : Nat) :
    (if o.book.side = .sell then ((o.book.totalLots - x : Nat) : Int) * o.book.basket.indicator K k else 0) = o.sold K x k := by
  obtain ⟨b, sell, limit, lots⟩ := o
  cases sell <;> simp [Order.book, Order.sold, Order.brought, UnimodularOrder.totalLots, tiersLots]

theorem sold_nonneg (o : Order) (K x k : Nat) : 0 ≤ o.sold K x k := Int.mul_nonneg (by omega) (indicator_nonneg _ _ _)

theorem fills_sold {M : Market} {b : Nat} {p : Nat → Int} {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} {gs : Nat → Nat}
    (h : Fills M b p l m os zs gs) (k : Nat) : 0 ≤ soldOf M.K os zs k ∧ (gs k : Int) ≤ soldOf M.K os zs k ∧
      aggSellSupply M.K os k - aggAlloc M.K os zs k ≤ soldOf M.K os zs k := by
  induction h with
  | nil => simp [soldOf, aggSellSupply, aggAlloc]
  | keep _ _ _ ih => exact ih
  | pass _ _ _ ih => exact ih
  | fill d x g _ _ back _ ih =>
    have h₁ := back k
    have h₂ := sold_nonneg d.order M.K x k
    have h₃ : (d.order.brought : Int) * d.order.basket.indicator M.K k - x * d.order.basket.indicator M.K k ≤ d.order.sold M.K x k := by
      rw [← Int.sub_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (indicator_nonneg _ _ _)
    simp only [soldOf, aggSellSupply, aggAlloc, book_sold, book_brought]
    have e : d.order.book.basket = d.order.basket := rfl
    rw [e]; omega

/-- **What is left over was sold by somebody**: of each good, no more than the listed sellers sold, once a venue has kept the sets it minted. -/
theorem leftovers_find_their_sellers {M : Market} {b : Nat} {l m : List Entry} {os : List UnimodularOrder} {c : WalrasianCert} {gs : Nat → Nat}
    (h : Fills M b c.prices l m os c.alloc gs) (v : CertValid M.K os (fun _ => 0) M.facility c) {k : Nat} (hk : k < M.K) :
    ((c.disposal k - c.venueSets.toNat : Nat) : Int) ≤ soldOf M.K os c.alloc k := by
  have clears := (v.marketClears k hk).2
  have := fills_sold h k
  simp only [effectiveSupply] at clears
  omega

/-! ## Entries stay good -/

/-- A filled order holds its collateral, its fill is what it wants at the prices, and it has back no more than it sold. -/
structure Good (M : Market) (d : Deposit) (x : Nat) (p : Nat → Int) (g : Nat → Nat) : Prop where
  backed : M.collateral d.order = some d.held
  le : x ≤ d.order.lots
  priced : 0 ≤ basketPrice M.K p d.order.basket
  all : basketPrice M.K p d.order.basket < d.order.limit → x = d.order.lots
  none : (d.order.limit : Int) < basketPrice M.K p d.order.basket → x = 0
  back : ∀ k, (g k : Int) ≤ d.order.sold M.K x k

def Entry.Good (M : Market) : Entry → Prop
  | .filled d x p g => BasketMarket.Good M d x p g
  | _ => True

/-- One order's line of a certificate, read. -/
theorem fill_of_cert {L bp : Int} {q z : Nat} (le : z ≤ q)
    (tight : primalUtility [⟨L, q⟩] z - (z : Int) * bp = indirectUtility [⟨L, q⟩] bp) : (bp < L → z = q) ∧ (L < bp → z = 0) := by
  simp only [primalUtility, indirectUtility, Nat.min_eq_left le, Int.add_zero] at tight
  rw [← Int.mul_sub] at tight
  constructor
  · intro h
    rw [Int.max_eq_right (by omega)] at tight
    have := Int.eq_of_mul_eq_mul_right (by omega) tight
    omega
  · intro h
    rw [Int.max_eq_left (by omega), Int.mul_zero] at tight
    rcases Int.mul_eq_zero.1 tight with e | e <;> omega

theorem basketPrice_nonneg {K : Nat} {p : Nat → Int} (h : ∀ k < K, 0 ≤ p k) (b : BasketShape) : 0 ≤ basketPrice K p b :=
  sumGoods_nonneg fun k hk => Int.mul_nonneg (h k hk) (indicator_nonneg K b k)

theorem fills_good {M : Market} {b : Nat} {p : Nat → Int} (pos : ∀ k < M.K, 0 ≤ p k) {l m : List Entry} {os : List UnimodularOrder}
    {zs : List Nat} {gs : Nat → Nat} (h : Fills M b p l m os zs gs) : ∀ {fs : List Int}, OrdersCertOk M.K p os zs fs → (∀ e ∈ l, e.Good M) →
      ∀ e ∈ m, e.Good M := by
  induction h with
  | nil => intro _ _ g; exact g
  | pass d _ _ ih =>
    intro fs ok g e' he
    rcases List.mem_cons.1 he with rfl | he
    · trivial
    · exact ih ok (fun x hx => g x (List.mem_cons_of_mem _ hx)) e' he
  | keep e _ _ ih =>
    intro fs ok g e' he
    rcases List.mem_cons.1 he with rfl | he
    · exact g _ List.mem_cons_self
    · exact ih ok (fun x hx => g x (List.mem_cons_of_mem _ hx)) e' he
  | fill d x _ _ backed back _ ih =>
    intro fs ok g e' he
    cases fs with
    | nil => cases ok
    | cons f fs =>
      obtain ⟨_, le, hf, tight, rest⟩ := ok
      rcases List.mem_cons.1 he with rfl | he
      · have le : x ≤ d.order.lots := by simpa [Order.book, UnimodularOrder.totalLots, tiersLots] using le
        have := fill_of_cert (L := d.order.limit) (bp := basketPrice M.K p d.order.basket) le (tight.trans hf)
        exact ⟨backed, le, basketPrice_nonneg pos _, this.1, this.2, back⟩
      · exact ih rest (fun x hx => g x (List.mem_cons_of_mem _ hx)) e' he

theorem owed_nonneg {M : Market} {d : Deposit} {x : Nat} {p : Nat → Int} {y : Nat → Nat} (g : Good M d x p y) (a : Nat) :
    0 ≤ owed M d.order x p y a := by
    obtain ⟨_, le, priced, _, none, _⟩ := g
    refine worth_nonneg M ?_ (fun k _ => Int.add_nonneg (Int.mul_nonneg (by omega) (indicator_nonneg _ _ _)) (by omega)) a
    obtain ⟨_, _, ⟨basket, sell, limit, lots⟩, _⟩ := d
    simp only at le priced none
    cases sell with
    | true =>
      have : 0 ≤ basketPrice M.K p basket * ((lots : Int) - x) := Int.mul_nonneg priced (by omega)
      simp only [Order.gained, Order.brought, ite_true]
      rw [Int.mul_sub] at this ⊢; omega
    | false =>
      simp only [Order.gained, Order.brought, Bool.false_eq_true, ite_false, Int.ofNat_zero, Int.sub_zero]
      by_cases z : x = 0
      · subst z; simp; exact Int.mul_nonneg (by omega) (by omega)
      · have le' : basketPrice M.K p basket ≤ limit := Classical.byContradiction fun h => z (none (by omega))
        have h₁ : basketPrice M.K p basket * x ≤ limit * x := Int.mul_le_mul_of_nonneg_right le' (by omega)
        have h₂ : (limit : Int) * x ≤ limit * lots := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.natCast_mul]; omega

theorem claim_nonneg {M : Market} {e : Entry} (g : e.Good M) (a : Nat) : 0 ≤ e.claim M a := by
  cases e with
  | waiting d => exact amount_nonneg a _
  | passed d => exact amount_nonneg a _
  | filled d x p y => exact owed_nonneg g a

/-! ## Runs -/

theorem claims_append (M : Market) (a : Nat) : ∀ l m : List Entry, claims M (l ++ m) a = claims M l a + claims M m a
  | [], m => by simp [claims]
  | e :: l, m => by simp only [List.cons_append, claims, claims_append M a l m]; omega

theorem claims_nonneg {M : Market} (a : Nat) : ∀ {l : List Entry}, (∀ e ∈ l, e.Good M) → 0 ≤ claims M l a
  | [], _ => Int.le_refl 0
  | e :: l, g => by
    have := claim_nonneg (g e List.mem_cons_self) a
    have := claims_nonneg a fun x hx => g x (List.mem_cons_of_mem e hx)
    simp only [claims]; omega

/-- What holds of the account after any run. -/
structure Sound (M : Market) (s : State) : Prop where
  good : ∀ e ∈ s.entries, e.Good M
  covered : ∀ a, s.port a = claims M s.entries a

theorem Step.sound {M : Market} {now : Nat} {s t : State} (h : Step M now s t) (g : Sound M s) : Sound M t := by
  have cut : ∀ {l r : List Entry} {e : Entry}, s.entries = l ++ e :: r →
      (∀ x ∈ l ++ r, x.Good M) ∧ ∀ a, claims M (l ++ r) a = s.port a - e.claim M a := fun {l r e} there => by
    refine ⟨fun x hx => g.good x ?_, fun a => ?_⟩
    · rw [there]
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    · rw [g.covered, there, claims_append, claims_append]; simp only [claims]; omega
  cases h with
  | payIn d _ =>
    refine ⟨fun e he => ?_, fun a => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact g.good e he
      · rw [List.mem_singleton.1 he]; trivial
    · simp only [claims_append, claims, Entry.claim, g.covered]; omega
  | makeRoom l r d there =>
    refine ⟨fun e he => ?_, fun a => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact g.good e (there ▸ List.mem_append_left _ he)
      · rcases List.mem_cons.1 he with rfl | he
        · trivial
        · exact g.good e (there ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he))
    · have := g.covered a
      rw [there] at this
      simpa only [claims_append, claims, Entry.claim] using this
  | replace l r o d there _ _ _ _ =>
    refine ⟨fun e he => ?_, fun a => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · exact g.good e (there ▸ List.mem_append_left _ he)
        · rcases List.mem_cons.1 he with rfl | he
          · trivial
          · exact g.good e (there ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he))
      · rw [List.mem_singleton.1 he]; trivial
    · simp only [claims_append, claims, Entry.claim, g.covered, there]; omega
  | resolve b c after os spare _ _ fills valid _ =>
    exact ⟨fills_good valid.pricesNonNeg fills valid.ordersOk g.good, fun a => by
      rw [fills_claims fills, cross_is_a_fair_trade valid]; exact congrArg (· + _) (g.covered a)⟩
  | settle l r d x p y there => exact ⟨(cut there).1, fun a => ((cut there).2 a).symm⟩
  | refund l r e d there over =>
    refine ⟨(cut there).1, fun a => ?_⟩
    have := (cut there).2 a
    rcases over with rfl | ⟨rfl, _⟩ <;> exact this.symm

theorem Runs.sound {M : Market} {s t : State} (h : Runs M s t) (g : Sound M s) : Sound M t := by
  induction h with
  | refl => exact g
  | step now h _ ih => exact ih (h.sound g)

theorem empty_sound (M : Market) : Sound M .empty := ⟨nofun, fun _ => rfl⟩

/-- **The port is the claims.** Along any run, of every asset. -/
theorem port_is_claims {M : Market} {s : State} (h : Runs M .empty s) (a : Nat) : s.port a = claims M s.entries a :=
  (h.sound (empty_sound M)).covered a

/-- **Whoever has a claim can be paid**, before or after anybody else. -/
theorem claim_is_paid {M : Market} {s : State} (h : Runs M .empty s) {e : Entry} (he : e ∈ s.entries) (a : Nat) :
    0 ≤ e.claim M a ∧ e.claim M a ≤ s.port a := by
  have g := h.sound (empty_sound M)
  obtain ⟨l, r, there⟩ := List.append_of_mem he
  have hl := claims_nonneg (M := M) (l := l) a fun x hx => g.good x (there ▸ List.mem_append_left _ hx)
  have hr := claims_nonneg (M := M) (l := r) a fun x hx => g.good x (there ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have c := g.covered a
  rw [there, claims_append] at c
  simp only [claims] at c
  exact ⟨claim_nonneg (g.good e he) a, by omega⟩

/-- **A filled order is within its limit**: it holds its collateral; it holds lots at no more than its limit and lacks some at no less;
and at the prices no other quantity it could have had were worth more to it. A seller of a bundle is paid for all of it, whatever it has back. -/
theorem filled_within_limit {M : Market} {s : State} (h : Runs M .empty s) {d : Deposit} {x : Nat} {p : Nat → Int} {g : Nat → Nat}
    (he : Entry.filled d x p g ∈ s.entries) :
    M.collateral d.order = some d.held ∧ x ≤ d.order.lots ∧
      (0 < x → basketPrice M.K p d.order.basket ≤ d.order.limit) ∧ (x < d.order.lots → d.order.limit ≤ basketPrice M.K p d.order.basket) ∧
      ∀ y ≤ d.order.lots, ((d.order.limit : Int) - basketPrice M.K p d.order.basket) * y ≤
        ((d.order.limit : Int) - basketPrice M.K p d.order.basket) * x := by
  obtain ⟨backed, le, _, all, none, _⟩ : BasketMarket.Good M d x p g := (h.sound (empty_sound M)).good _ he
  refine ⟨backed, le, fun hx => Classical.byContradiction fun hn => ?_, fun hx => Classical.byContradiction fun hn => ?_, fun y hy => ?_⟩
  · have := none (by omega); omega
  · have := all (by omega); omega
  · generalize basketPrice M.K p d.order.basket = v at all none ⊢
    by_cases h₁ : v < d.order.limit
    · exact Int.mul_le_mul_of_nonneg_left (by have := all h₁; omega) (by omega)
    · by_cases h₂ : (d.order.limit : Int) < v
      · rw [none h₂, Int.ofNat_zero, Int.mul_zero]
        exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      · rw [show (d.order.limit : Int) - v = 0 by omega]; simp

/-- **Nobody is locked in.** From the deadline of its batch on, a deposit has an exit that waits for nobody else. -/
theorem every_deposit_has_an_exit {M : Market} {now : Nat} {s : State} {e : Entry} (he : e ∈ s.entries)
    (late : ∀ d, e = .waiting d → M.deadline d.batch ≤ now) :
    ∃ l r, s.entries = l ++ e :: r ∧ Step M now s ⟨l ++ r, fun a => s.port a - e.claim M a⟩ := by
  obtain ⟨l, r, there⟩ := List.append_of_mem he
  refine ⟨l, r, there, ?_⟩
  cases e with
  | filled d x p g => exact .settle s l r d x p g there
  | waiting d => exact .refund s l r _ d there (.inr ⟨rfl, late d rfl⟩)
  | passed d => exact .refund s l r _ d there (.inl rfl)

/-! ## A run -/

/-- Two goods, `20` and `21`, for money `10`. -/
def twoGoods : Market where
  money := 10
  K := 2
  goods := fun k => 20 + k
  lot := 5
  facility := some ⟨9, 1⟩
  closes := fun _ => 100
  deadline := fun _ => 200
  distinct := fun i _ j _ h => by omega
  apart := fun k _ => by omega

/-- Both goods together, two lots at up to `10`. -/
def both : Deposit := ⟨0, [(10, 20)], ⟨.completeSet, false, 10, 2⟩, 1⟩
/-- One lot of the first good for `3` or more, and one of the second for `4` or more. -/
def first : Deposit := ⟨0, [(20, 5)], ⟨.singleGood 0, true, 3, 1⟩, 2⟩
def second : Deposit := ⟨0, [(21, 5)], ⟨.singleGood 1, true, 4, 1⟩, 3⟩
/-- One atom behind an order for a thousand lots. -/
def dust : Deposit := ⟨0, [(10, 1)], ⟨.singleGood 0, false, 50, 1000⟩, 4⟩

/-- Prices `3` and `6`, the least prefix sums that clear; the buyer has both its lots, one from the sellers and one from a set the venue mints for `9`. -/
def twoGoodsCert : WalrasianCert := ⟨fun k => if k = 0 then 3 else 6, [2, 0, 0], [2, 0, 0], 1, fun _ => 0⟩

/-- **A batch of two goods is cleared**: three deposits and a fourth of dust, which is not listed; the venue mints one set. The buyer is owed
two lots of each good and two of its twenty back, the sellers the prices, and the dust its atom; and the port has just that. -/
theorem two_goods_run : ∃ s, Runs twoGoods .empty s ∧ (s.port 10, s.port 20, s.port 21) = (12, 10, 10) ∧
    s.entries.map (fun e => (e.claim twoGoods 10, e.claim twoGoods 20, e.claim twoGoods 21)) =
      [(2, 10, 10), (3, 0, 0), (6, 0, 0), (1, 0, 0)] := by
  have back : ∀ (o : Order) (x k : Nat), ((0 : Nat) : Int) ≤ o.sold twoGoods.K x k := fun o x k => sold_nonneg o _ x k
  have fills : Fills twoGoods 0 twoGoodsCert.prices [.waiting both, .waiting first, .waiting second, .waiting dust]
      [.filled both 2 twoGoodsCert.prices (fun _ => 0), .filled first 0 twoGoodsCert.prices (fun _ => 0), .filled second 0 twoGoodsCert.prices (fun _ => 0), .passed dust]
      [both.order.book, first.order.book, second.order.book] twoGoodsCert.alloc fun _ => 0 + (0 + (0 + 0)) :=
    .fill both 2 (fun _ => 0) rfl (by decide) (back _ _) (.fill first 0 (fun _ => 0) rfl (by decide) (back _ _) (.fill second 0 (fun _ => 0) rfl (by decide) (back _ _) (.pass _ rfl .nil)))
  have valid : CertValid twoGoods.K [both.order.book, first.order.book, second.order.book] (fun _ => 0) twoGoods.facility
      twoGoodsCert := by
    refine ⟨by decide, by decide, by decide, ?_, ?_, by decide⟩
    · show PanZk.Bushel.UnimodularClearing.VenueCertOk _ _ _ _
      unfold PanZk.Bushel.UnimodularClearing.VenueCertOk; decide
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      exact ⟨by decide, by decide, by decide, by decide, trivial⟩
  exact ⟨_, .step 1 (.payIn .empty both (by decide)) <| .step 1 (.payIn _ first (by decide)) <|
    .step 1 (.payIn _ second (by decide)) <| .step 1 (.payIn _ dust (by decide)) <|
    .step 100 (.resolve _ 0 twoGoodsCert _ _ _ (by decide) (by decide) fills valid fun _ _ => Nat.zero_le _) <| .refl _, by decide, by decide⟩

/-- **Why a listed deposit must hold its collateral.** The dust's order, filled at the price `3`, would take a thousand lots and `47,000` of
money out of an account that has one atom. -/
#tooth tooth_dust_listed : twoGoods.collateral dust.order ≠ some dust.held ∧
    own dust 10 = 1 ∧ owed twoGoods dust.order 1000 twoGoodsCert.prices (fun _ => 0) 10 = 47000 ∧
      owed twoGoods dust.order 1000 twoGoodsCert.prices (fun _ => 0) 20 = 5000 := by
  decide

/-- The same goods without a venue. -/
def noVenue : Market := { twoGoods with facility := none }
/-- Two lots of both goods, together, for `7` or more each. -/
def pair : Deposit := ⟨0, [(20, 10), (21, 10)], ⟨.completeSet, true, 7, 2⟩, 5⟩
/-- One lot of the first good for up to `9`. -/
def single : Deposit := ⟨0, [(10, 9)], ⟨.singleGood 0, false, 9, 1⟩, 6⟩
/-- The first good has the whole price, and one lot of the second is left over. -/
def pairCert : WalrasianCert := ⟨fun k => if k = 0 then 7 else 0, [1, 1], [0, 2], 0, fun k => if k = 1 then 1 else 0⟩

/-- **A bundle meets a buyer of a part of it.** One of the two pairs is sold at the seller's limit; the buyer has its good, and `2` of its `9` back. The
seller has the price, the pair it kept, and the lot of the second good that nobody took: `7`, `5` and `10` atoms. The port has just that, and nothing left it. -/
theorem bundle_run : ∃ s, Runs noVenue .empty s ∧ (s.port 10, s.port 20, s.port 21) = (9, 10, 10) ∧
    s.entries.map (fun e => (e.claim noVenue 10, e.claim noVenue 20, e.claim noVenue 21)) = [(7, 5, 10), (2, 5, 0)] := by
  let g : Nat → Nat := fun k => if k = 1 then 1 else 0
  have back : ∀ k, (g k : Int) ≤ pair.order.sold noVenue.K 1 k := fun k => by
    by_cases h : k = 1
    · subst h; decide
    · simp only [g, h, ite_false]; exact sold_nonneg _ _ _ _
  have fills : Fills noVenue 0 pairCert.prices [.waiting pair, .waiting single] [.filled pair 1 pairCert.prices g, .filled single 1 pairCert.prices fun _ => 0]
      [pair.order.book, single.order.book] pairCert.alloc fun k => g k + (0 + 0) :=
    .fill _ _ g rfl (by decide) back (.fill _ _ (fun _ => 0) rfl (by decide) (fun k => sold_nonneg _ _ _ k) .nil)
  have valid : CertValid noVenue.K [pair.order.book, single.order.book] (fun _ => 0) noVenue.facility pairCert := by
    refine ⟨by decide, by decide, by decide, rfl, ?_, by decide⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
  exact ⟨_, .step 1 (.payIn .empty pair (by decide)) <| .step 1 (.payIn _ single (by decide)) <|
    .step 100 (.resolve _ 0 pairCert _ _ _ (by decide) (by decide) fills valid (by decide)) <| .refl _, by decide, by decide⟩

#assert_std_axioms fills_claims cross_is_a_fair_trade no_venue_no_cross leftovers_find_their_sellers Step.sound port_is_claims claim_is_paid
  filled_within_limit every_deposit_has_an_exit two_goods_run tooth_dust_listed bundle_run

end PanZk.Zkvm.SolanaSquared.BasketMarket
