-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.UnimodularClearing
import Dsig.Tooth

/-!
# An account that clears baskets of many goods at one price a good

The account `solana_squared::basket_market` of a step ledger, definition by definition. It holds deposits. A deposit is made for a
batch and carries one order: up to `lots` lots of a basket (one good, a run of consecutive goods, or all of them) at no more than
`limit` a lot; a seller's basket is one good, and its fill is what it keeps. A batch is resolved once, by a certificate that the
receiver checks (`CertValid`): prices, a fill for each order listed, the complete sets a venue mints or merges, and what is left over.
Every deposit listed must hold what its order may cost (`Market.collateral`). Then each owner takes out what its order came to (`owed`), and
whoever was not listed takes back its own deposit. So does whoever still waits when the batch's deadline is over.

* `port_is_claims`: along any run the port has of every asset exactly what the deposits in it may take out. No committee is a
  hypothesis: the receiver checks the certificate.
* `claim_is_paid`: so any one of them can be paid, whatever the others did before.
* `filled_within_limit`: a filled order never pays over its limit, never sells under it, and no other quantity were better for it.
* `cross_is_a_fair_trade`: what crosses the port when a batch is resolved is the venue's sets at the certificate's own prices.
* `every_deposit_has_an_exit`: past the deadline of its batch, whatever anybody did.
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

/-- The asset and the amount an order needs at its worst: a buyer all its lots at its limit, a seller the lots. -/
def Market.collateral (M : Market) (o : Order) : Option (Nat × Nat) :=
  match o.basket.span M.K with
  | none => none
  | some (l, r) => if o.sell then (if l = r then some (M.goods l, M.lot * o.lots) else none) else some (M.money, o.limit * o.lots)

structure Deposit where
  batch : Nat
  asset : Nat
  amount : Nat
  order : Order
  owner : Nat
  deriving DecidableEq, Repr

/-- A deposit in the account: as it was paid in; not listed when its batch was resolved; or with the lots its order was filled by
and the prices. -/
inductive Entry where
  | waiting (d : Deposit)
  | passed (d : Deposit)
  | filled (d : Deposit) (x : Nat) (p : Nat → Int)

/-- The lots a seller brought. -/
def Order.brought (o : Order) : Nat := if o.sell then o.lots else 0

/-- Lots an order gained: a seller's are fewer than it brought. -/
def Order.gained (o : Order) (x : Nat) : Int := (x : Int) - o.brought

/-- `n k` lots of each good, and `m` of money, as amounts of an asset. -/
def Market.worth (M : Market) (m : Int) (n : Nat → Int) (a : Nat) : Int :=
  (if a = M.money then m else 0) + sumGoods M.K fun k => if M.goods k = a then (M.lot : Int) * n k else 0

/-- What a deposit paid in. -/
def own (d : Deposit) (a : Nat) : Int := if d.asset = a then d.amount else 0

/-- What an order takes out when `x` lots of it are filled at prices `p`: the lots it has then, and the money it did not spend, or was
paid. -/
def owed (M : Market) (o : Order) (x : Nat) (p : Nat → Int) : Nat → Int :=
  M.worth ((if o.sell then 0 else ((o.limit * o.lots : Nat) : Int)) - basketPrice M.K p o.basket * o.gained x)
    fun k => (x : Int) * o.basket.indicator M.K k

def Entry.claim (M : Market) : Entry → Nat → Int
  | .waiting d => own d
  | .passed d => own d
  | .filled d x p => owed M d.order x p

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

/-- `Fills M b p l m os zs`: `m` is `l` with batch `b`'s deposits filled at `p`, those listed, with orders `os`, by `zs` lots, or passed
over. Each listed one holds its collateral. -/
inductive Fills (M : Market) (b : Nat) (p : Nat → Int) : List Entry → List Entry → List UnimodularOrder → List Nat → Prop
  | nil : Fills M b p [] [] [] []
  | keep {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} (e : Entry) (other : ¬ e.waitsFor b) (t : Fills M b p l m os zs) :
      Fills M b p (e :: l) (e :: m) os zs
  | pass {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} (d : Deposit) (batch : d.batch = b) (t : Fills M b p l m os zs) :
      Fills M b p (.waiting d :: l) (.passed d :: m) os zs
  | fill {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat} (d : Deposit) (x : Nat) (batch : d.batch = b)
      (backed : M.collateral d.order = some (d.asset, d.amount)) (t : Fills M b p l m os zs) :
      Fills M b p (.waiting d :: l) (.filled d x p :: m) (d.order.book :: os) (x :: zs)

/-- What comes into the port when a batch is resolved: the venue's sets less what nobody took, and out goes their price. -/
def cross (M : Market) (c : WalrasianCert) : Nat → Int :=
  M.worth (-(c.venueSets * sumGoods M.K c.prices)) fun k => c.venueSets - (c.disposal k : Int)

/-- One act of a leg of the account at slot `now`. -/
inductive Step (M : Market) (now : Nat) : State → State → Prop
  | payIn (s : State) (d : Deposit) (early : now < M.closes d.batch) :
      Step M now s ⟨s.entries ++ [.waiting d], fun a => s.port a + own d a⟩
  | resolve (s : State) (b : Nat) (c : WalrasianCert) (after : List Entry) (os : List UnimodularOrder)
      (closed : M.closes b ≤ now) (intime : now < M.deadline b) (fills : Fills M b c.prices s.entries after os c.alloc)
      (valid : CertValid M.K os (fun _ => 0) M.facility c) :
      Step M now s ⟨after, fun a => s.port a + cross M c a⟩
  | settle (s : State) (l r : List Entry) (d : Deposit) (x : Nat) (p : Nat → Int) (there : s.entries = l ++ .filled d x p :: r) :
      Step M now s ⟨l ++ r, fun a => s.port a - owed M d.order x p a⟩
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

/-- A deposit with its order's collateral, as money and lots. -/
theorem own_eq_worth {M : Market} {d : Deposit} (h : M.collateral d.order = some (d.asset, d.amount)) (a : Nat) :
    own d a = M.worth (if d.order.sell then 0 else ((d.order.limit * d.order.lots : Nat) : Int))
      (fun k => (d.order.brought : Int) * d.order.basket.indicator M.K k) a := by
  obtain ⟨b, asset, amount, ⟨basket, sell, limit, lots⟩, owner⟩ := d
  simp only [Market.collateral] at h
  split at h
  · cases h
  rename_i l r sp
  cases sell with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [own, Market.worth, Order.brought, Bool.false_eq_true, ite_false, Int.ofNat_zero, Int.zero_mul, Int.mul_zero, ite_self,
      sumGoods_zero, Int.add_zero, eq_comm (a := a)]
  | true =>
    simp only [ite_true] at h
    split at h
    · rename_i e
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst e
      have lt : l < M.K := by
        cases basket <;> simp only [BasketShape.span] at sp <;> split at sp <;> simp at sp <;> omega
      have ind : ∀ k, BasketShape.indicator M.K basket k = if k = l then 1 else 0 := fun k => by
        simp only [BasketShape.indicator, sp]
        by_cases e : k = l
        · subst e; simp
        · rw [ite_eq_right e, ite_eq_right (by omega)]
      simp only [own, Market.worth, Order.brought, ite_true, ite_self, Int.zero_add]
      rw [sumGoods_single lt fun k hk ne => by rw [ind, ite_eq_right ne]; simp]
      rw [ind, ite_eq_left rfl]
      simp
    · cases h

/-- What filling an order changes: it gains lots, and spends their price. -/
theorem owed_sub_own {M : Market} {d : Deposit} (h : M.collateral d.order = some (d.asset, d.amount)) (x : Nat) (p : Nat → Int)
    (a : Nat) : owed M d.order x p a = own d a +
      M.worth (-(basketPrice M.K p d.order.basket * d.order.gained x)) (fun k => d.order.gained x * d.order.basket.indicator M.K k) a := by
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

/-- Filling moves the claims by the orders' trades. -/
theorem fills_claims {M : Market} {b : Nat} {p : Nat → Int} {l m : List Entry} {os : List UnimodularOrder} {zs : List Nat}
    (h : Fills M b p l m os zs) (a : Nat) : claims M m a = claims M l a +
      M.worth (-(totalOrderPayment M.K p os zs - broughtAt M.K p os)) (fun k => aggAlloc M.K os zs k - aggSellSupply M.K os k) a := by
  induction h with
  | nil => simp [claims, totalOrderPayment, broughtAt, aggAlloc, aggSellSupply, worth_zero]
  | keep e _ _ ih => simp only [claims, ih]; omega
  | pass d _ _ ih => simp only [claims, Entry.claim, ih]; omega
  | @fill l m os zs d x _ backed _ ih =>
    have join := worth_add M (-(basketPrice M.K p d.order.basket * d.order.gained x)) (-(totalOrderPayment M.K p os zs - broughtAt M.K p os))
      (fun k => d.order.gained x * d.order.basket.indicator M.K k) (fun k => aggAlloc M.K os zs k - aggSellSupply M.K os k) a
    have same : M.worth (-(basketPrice M.K p d.order.basket * d.order.gained x) + -(totalOrderPayment M.K p os zs - broughtAt M.K p os))
        (fun k => d.order.gained x * d.order.basket.indicator M.K k + (aggAlloc M.K os zs k - aggSellSupply M.K os k)) a =
        M.worth (-(totalOrderPayment M.K p (d.order.book :: os) (x :: zs) - broughtAt M.K p (d.order.book :: os)))
          (fun k => aggAlloc M.K (d.order.book :: os) (x :: zs) k - aggSellSupply M.K (d.order.book :: os) k) a := by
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
    (v : CertValid M.K os (fun _ => 0) M.facility c) (a : Nat) :
    M.worth (-(totalOrderPayment M.K c.prices os c.alloc - broughtAt M.K c.prices os))
      (fun k => aggAlloc M.K os c.alloc k - aggSellSupply M.K os k) a = cross M c a := by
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

/-! ## Entries stay good -/

/-- A filled order holds its collateral, and its fill is what it wants at the prices. -/
structure Good (M : Market) (d : Deposit) (x : Nat) (p : Nat → Int) : Prop where
  backed : M.collateral d.order = some (d.asset, d.amount)
  le : x ≤ d.order.lots
  priced : 0 ≤ basketPrice M.K p d.order.basket
  all : basketPrice M.K p d.order.basket < d.order.limit → x = d.order.lots
  none : (d.order.limit : Int) < basketPrice M.K p d.order.basket → x = 0

def Entry.Good (M : Market) : Entry → Prop
  | .filled d x p => BasketMarket.Good M d x p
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
    {zs : List Nat} (h : Fills M b p l m os zs) : ∀ {fs : List Int}, OrdersCertOk M.K p os zs fs → (∀ e ∈ l, e.Good M) →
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
  | fill d x _ backed _ ih =>
    intro fs ok g e' he
    cases fs with
    | nil => cases ok
    | cons f fs =>
      obtain ⟨_, le, hf, tight, rest⟩ := ok
      rcases List.mem_cons.1 he with rfl | he
      · have le : x ≤ d.order.lots := by simpa [Order.book, UnimodularOrder.totalLots, tiersLots] using le
        have := fill_of_cert (L := d.order.limit) (bp := basketPrice M.K p d.order.basket) le (tight.trans hf)
        exact ⟨backed, le, basketPrice_nonneg pos _, this.1, this.2⟩
      · exact ih rest (fun x hx => g x (List.mem_cons_of_mem _ hx)) e' he

theorem owed_nonneg {M : Market} {d : Deposit} {x : Nat} {p : Nat → Int} (g : Good M d x p) (a : Nat) : 0 ≤ owed M d.order x p a := by
    obtain ⟨_, le, priced, _, none⟩ := g
    refine worth_nonneg M ?_ (fun k _ => Int.mul_nonneg (by omega) (indicator_nonneg _ _ _)) a
    obtain ⟨_, _, _, ⟨basket, sell, limit, lots⟩, _⟩ := d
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
  | waiting d => simp only [Entry.claim, own]; split <;> omega
  | passed d => simp only [Entry.claim, own]; split <;> omega
  | filled d x p => exact owed_nonneg g a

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
  | resolve b c after os _ _ fills valid =>
    exact ⟨fills_good valid.pricesNonNeg fills valid.ordersOk g.good, fun a => by
      rw [fills_claims fills, cross_is_a_fair_trade valid]; exact congrArg (· + _) (g.covered a)⟩
  | settle l r d x p there => exact ⟨(cut there).1, fun a => ((cut there).2 a).symm⟩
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
and at the prices no other quantity it could have had were worth more to it. -/
theorem filled_within_limit {M : Market} {s : State} (h : Runs M .empty s) {d : Deposit} {x : Nat} {p : Nat → Int}
    (he : Entry.filled d x p ∈ s.entries) :
    M.collateral d.order = some (d.asset, d.amount) ∧ x ≤ d.order.lots ∧
      (0 < x → basketPrice M.K p d.order.basket ≤ d.order.limit) ∧ (x < d.order.lots → d.order.limit ≤ basketPrice M.K p d.order.basket) ∧
      ∀ y ≤ d.order.lots, ((d.order.limit : Int) - basketPrice M.K p d.order.basket) * y ≤
        ((d.order.limit : Int) - basketPrice M.K p d.order.basket) * x := by
  obtain ⟨backed, le, _, all, none⟩ : BasketMarket.Good M d x p := (h.sound (empty_sound M)).good _ he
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
  | filled d x p => exact .settle s l r d x p there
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
def both : Deposit := ⟨0, 10, 20, ⟨.completeSet, false, 10, 2⟩, 1⟩
/-- One lot of the first good for `3` or more, and one of the second for `4` or more. -/
def first : Deposit := ⟨0, 20, 5, ⟨.singleGood 0, true, 3, 1⟩, 2⟩
def second : Deposit := ⟨0, 21, 5, ⟨.singleGood 1, true, 4, 1⟩, 3⟩
/-- One atom behind an order for a thousand lots. -/
def dust : Deposit := ⟨0, 10, 1, ⟨.singleGood 0, false, 50, 1000⟩, 4⟩

/-- Prices `3` and `6`, the least prefix sums that clear; the buyer has both its lots, one from the sellers and one from a set the venue mints for `9`. -/
def twoGoodsCert : WalrasianCert := ⟨fun k => if k = 0 then 3 else 6, [2, 0, 0], [2, 0, 0], 1, fun _ => 0⟩

/-- **A batch of two goods is cleared**: three deposits and a fourth of dust, which is not listed; the venue mints one set. The buyer is owed
two lots of each good and two of its twenty back, the sellers the prices, and the dust its atom; and the port has just that. -/
theorem two_goods_run : ∃ s, Runs twoGoods .empty s ∧ (s.port 10, s.port 20, s.port 21) = (12, 10, 10) ∧
    s.entries.map (fun e => (e.claim twoGoods 10, e.claim twoGoods 20, e.claim twoGoods 21)) =
      [(2, 10, 10), (3, 0, 0), (6, 0, 0), (1, 0, 0)] := by
  have fills : Fills twoGoods 0 twoGoodsCert.prices [.waiting both, .waiting first, .waiting second, .waiting dust]
      [.filled both 2 twoGoodsCert.prices, .filled first 0 twoGoodsCert.prices, .filled second 0 twoGoodsCert.prices, .passed dust]
      [both.order.book, first.order.book, second.order.book] twoGoodsCert.alloc :=
    .fill _ _ rfl rfl (.fill _ _ rfl rfl (.fill _ _ rfl rfl (.pass _ rfl .nil)))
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
    .step 100 (.resolve _ 0 twoGoodsCert _ _ (by decide) (by decide) fills valid) <| .refl _, by decide, by decide⟩

/-- **Why a listed deposit must hold its collateral.** The dust's order, filled at the price `3`, would take a thousand lots and `47,000` of
money out of an account that has one atom. -/
#tooth tooth_dust_listed : twoGoods.collateral dust.order ≠ some (dust.asset, dust.amount) ∧
    own dust 10 = 1 ∧ owed twoGoods dust.order 1000 twoGoodsCert.prices 10 = 47000 ∧ owed twoGoods dust.order 1000 twoGoodsCert.prices 20 = 5000 := by
  decide

#assert_std_axioms fills_claims cross_is_a_fair_trade Step.sound port_is_claims claim_is_paid filled_within_limit every_deposit_has_an_exit
  two_goods_run tooth_dust_listed

end PanZk.Zkvm.SolanaSquared.BasketMarket
