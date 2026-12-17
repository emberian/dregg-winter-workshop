import Coordination.Advance

/-!
An explicitly agreed alternative to individually protected advances.
Each owner receives the senior amount f before the clearing proof arrives.
At resolution p is the original payout (the original refund on timeout).
The owner may relinquish up to b units of excess above f. Each asset
settles separately. Priority 0,1,2 is fixed before any selector is known.

The budget below is a sponsor's *net* contribution in addition to the
already locked book. It assumes that escrow can directly back these rights.
If every advance must be liquid before the original locks are spendable,
bridge financing and fees are separate. An implementation must bind the
floors, loss caps, priority and both branches in the signed mandates.
This file does not change the existing unpooled settlement contract.
-/
namespace Coordination.Waterfall

open Coordination.Circuit Coordination.Application
set_option autoImplicit false

abbrev Quote := Asset → Nat

def individualCost (p f : Accounts) (a : Asset) := total (minus f p) a
def pooled (p f : Accounts) (a : Asset) := total f a - total p a

/-- Full protection grants the greater of the original payout and advance. -/
def high (p f : Accounts) : Accounts := plus p (minus f p)

/-- Only the junior layer can absorb a shortfall. -/
def capacity (p f b : Accounts) : Accounts :=
  fun i a => min (p i a - f i a) (b i a)

def required (p f b : Accounts) (a : Asset) :=
  individualCost p f a - total (capacity p f b) a

/-- The sum y includes the prior advance. No paying somebody twice, no
    taking more than authorized, no unsolicited subsidy above full protection.
    The latter rule matters for the upper bound on the sponsor draw. -/
structure Distributes (p f b : Accounts) (r : Quote) (y : Accounts) : Prop where
  senior : covers y f
  retained : covers y (minus p b)
  ceiling : covers (high p f) y
  balance : ∀ a, total y a = total p a + r a

theorem high_total (p f : Accounts) (a : Asset) :
    total (high p f) a = total p a + individualCost p f a :=
  plus_total ..

theorem excess_identity (p f : Accounts) (a : Asset) :
    total p a + individualCost p f a = total f a + total (minus p f) a := by
  rw [← high_total, ← plus_total]
  have eq : high p f = plus f (minus p f) := by
    funext i a
    simp only [high, plus, minus]
    omega
  rw [eq]

theorem individual_exact (p f : Accounts) :
    required p f (fun _ _ => 0) = individualCost p f := by
  funext a
  simp [required, capacity, total]

theorem pooled_exact (p f : Accounts) :
    required p f p = pooled p f := by
  have eq : capacity p f p = minus p f := by
    funext i a
    exact Nat.min_eq_left (Nat.sub_le _ _)
  funext a
  rw [required, eq, pooled]
  have h := excess_identity p f a
  omega

theorem comparison (p f b : Accounts) (a : Asset) :
    pooled p f a ≤ required p f b a ∧ required p f b a ≤ individualCost p f a := by
  have h := excess_identity p f a
  have le : total (capacity p f b) a ≤ total (minus p f) a := by
    simp only [total, capacity, minus]
    omega
  unfold pooled required
  omega

theorem strict_iff (p f : Accounts) (a : Asset) :
    pooled p f a < individualCost p f a ↔
    0 < individualCost p f a ∧ 0 < total (minus p f) a := by
  have h := excess_identity p f a
  unfold pooled
  omega

/-- The best possible reserve reduction is exactly the lesser of the
    shortfall and the authorized junior layer. -/
theorem savings (p f b : Accounts) (a : Asset) :
    individualCost p f a - required p f b a =
      min (individualCost p f a) (total (capacity p f b) a) := by
  unfold required
  omega

variable {p f b y : Accounts} {r : Quote}

theorem Distributes.band (h : Distributes p f b r y) (i : Owner) (a : Asset) :
    y i a ≤ high p f i a ∧ high p f i a ≤ y i a + capacity p f b i a := by
  have lo := h.senior i a
  have held := h.retained i a
  have hi := h.ceiling i a
  simp only [high, plus, minus, capacity] at *
  omega

theorem Distributes.bounds (h : Distributes p f b r y) (a : Asset) :
    required p f b a ≤ r a ∧ r a ≤ individualCost p f a := by
  have band : total y a ≤ total (high p f) a ∧
      total (high p f) a ≤ total y a + total (capacity p f b) a := by
    have h0 := h.band 0 a
    have h1 := h.band 1 a
    have h2 := h.band 2 a
    unfold total
    omega
  rw [high_total, h.balance] at band
  unfold required
  omega

/-- Debit the lowest priority unprotected surplus first. The charge of
    any account is a clipped subtraction, without fractional remainders. -/
def cut (c : Accounts) (a : Asset) (need : Nat) (i : Owner) : Nat :=
  if i = 2 then min (c 2 a) need
  else if i = 1 then min (c 1 a) (need - c 2 a)
  else min (c 0 a) (need - c 2 a - c 1 a)

private theorem cut_le (c : Accounts) (a : Asset) (need : Nat) (i : Owner) :
    cut c a need i ≤ c i a := by
  have hi := (by decide : ∀ i : Owner, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases hi with rfl|rfl|rfl <;> simp [cut] <;> omega

private theorem cut_prefix (c : Accounts) (a : Asset) (need : Nat)
    (room : need ≤ total c a) :
    cut c a need 0 = need - c 2 a - c 1 a ∧
    cut c a need 0 + cut c a need 1 = need - c 2 a ∧
    cut c a need 0 + cut c a need 1 + cut c a need 2 = need := by
  unfold total at room
  simp [cut]
  omega

def losses (p f b : Accounts) (r : Quote) : Accounts :=
  fun i a => cut (capacity p f b) a (individualCost p f a - r a) i

def pay (p f b : Accounts) (r : Quote) : Accounts := minus (high p f) (losses p f b r)

private theorem pay_band (p f b : Accounts) (r : Quote) (i : Owner) (a : Asset) :
    f i a ≤ pay p f b r i a ∧ p i a - b i a ≤ pay p f b r i a ∧
    pay p f b r i a ≤ high p f i a ∧
    pay p f b r i a + losses p f b r i a = high p f i a := by
  have bound : losses p f b r i a ≤ capacity p f b i a := cut_le ..
  simp only [pay, high, plus, minus, capacity] at *
  omega

theorem waterfall (ok : ∀ a, required p f b a ≤ r a ∧ r a ≤ individualCost p f a) :
    Distributes p f b r (pay p f b r) := by
  refine ⟨fun i a => (pay_band p f b r i a).1, fun i a => (pay_band p f b r i a).2.1,
    fun i a => (pay_band p f b r i a).2.2.1, ?_⟩
  intro a
  obtain ⟨lo,hi⟩ := ok a
  have effort := (cut_prefix (capacity p f b) a (individualCost p f a - r a)
    (by unfold required at lo; omega)).2.2
  have balance : total (pay p f b r) a + (individualCost p f a - r a) = total (high p f) a := by
    have h0 := (pay_band p f b r 0 a).2.2.2
    have h1 := (pay_band p f b r 1 a).2.2.2
    have h2 := (pay_band p f b r 2 a).2.2.2
    unfold losses at h0 h1 h2
    unfold total
    omega
  rw [high_total] at balance
  omega

/-- Every integral contribution in this interval is realizable. -/
theorem senior_exact (p f b : Accounts) (r : Quote) :
    (∃ y, Distributes p f b r y) ↔
    ∀ a, required p f b a ≤ r a ∧ r a ≤ individualCost p f a :=
  ⟨fun ⟨_,h⟩ => h.bounds, fun ok => ⟨_, waterfall ok⟩⟩

/-- No admissible settlement using the same sponsor contribution pays more
    to a priority prefix. The third prefix is equal by conservation. -/
theorem priority (h : Distributes p f b r y) (a : Asset) :
    y 0 a ≤ pay p f b r 0 a ∧
    y 0 a + y 1 a ≤ pay p f b r 0 a + pay p f b r 1 a := by
  have lo := (h.bounds a).1
  have pre := cut_prefix (capacity p f b) a (individualCost p f a - r a)
    (by unfold required at lo; omega)
  have yp := h.balance a
  have hp := high_total p f a
  have e0 := (pay_band p f b r 0 a).2.2.2
  have e1 := (pay_band p f b r 1 a).2.2.2
  have b0 := h.band 0 a
  have b1 := h.band 1 a
  have b2 := h.band 2 a
  unfold total at yp hp
  unfold losses at e0 e1
  omega

/-- Once f has been advanced, the only remaining owner credit is y − f.
    This equation charges those advances on both resolution branches. -/
theorem after_advance (h : Distributes p f b r y) (a : Asset) :
    total (minus y f) a + total f a = total p a + r a :=
  (debit_total h.senior a).trans (h.balance a)

/-- The least deposit that covers each listed world, allowing unused
    sponsor funds to be returned based on the outcome. -/
def reserve (f b : Accounts) (a : Asset) : List Accounts → Nat
  | [] => 0
  | p :: ps => max (required p f b a) (reserve f b a ps)

theorem reserve_le (ps : List Accounts) (f b : Accounts) (a : Asset) (z : Nat) :
    reserve f b a ps ≤ z ↔ ∀ p ∈ ps, required p f b a ≤ z := by
  induction ps with
  | nil => simp [reserve]
  | cons p ps ih => simp [reserve, Nat.max_le, ih]

theorem variable_draw (ps : List Accounts) (f b : Accounts) (budget : Quote) :
    (∀ p ∈ ps, ∃ (draw : Quote) (y : Accounts),
      (∀ a, draw a ≤ budget a) ∧ Distributes p f b draw y) ↔
    ∀ a, reserve f b a ps ≤ budget a := by
  constructor
  · intro h a
    apply (reserve_le ..).mpr
    intro p hp
    obtain ⟨_,_,bd,g⟩ := h p hp
    exact Nat.le_trans (g.bounds a).1 (bd a)
  · intro h p hp
    refine ⟨required p f b, pay p f b (required p f b),
      fun a => (reserve_le ..).mp (h a) p hp, ?_⟩
    exact waterfall (fun a => ⟨Nat.le_refl _, (comparison p f b a).2⟩)

/-- If the sponsor sees its exact net draw, what makes that observation
    constant? A single price must lie in every world's interval. If the
    intersection exists the same worst-case reserve suffices. -/
theorem fixed_draw (ps : List Accounts) (f b : Accounts) :
    (∃ r : Quote, ∀ p ∈ ps, ∃ y, Distributes p f b r y) ↔
    ∀ p ∈ ps, ∀ q ∈ ps, ∀ a, required p f b a ≤ individualCost q f a := by
  constructor
  · rintro ⟨r,h⟩ p hp q hq a
    exact Nat.le_trans (((senior_exact ..).mp (h p hp) a).1)
      (((senior_exact ..).mp (h q hq) a).2)
  · intro h
    refine ⟨fun a => reserve f b a ps, ?_⟩
    intro q hq
    apply (senior_exact ..).mpr
    intro a
    exact ⟨(reserve_le ..).mp (Nat.le_refl _) q hq,
      (reserve_le ..).mpr (fun p hp => h p hp q hq a)⟩

/-- A shortfall with full protection fixes the draw, so different
    shortfalls are distinguishable by a sponsor receiving exact change. -/
theorem protected_draw (h : Distributes p f (fun _ _ => 0) r y) :
    r = individualCost p f := by
  funext a
  have bound := h.bounds a
  rw [individual_exact] at bound
  exact Nat.le_antisymm bound.2 bound.1

/-- When all advances fit under the original refund, that branch pins a
    common draw to zero. Hiding the exact net draw then requires covering
    *every* shortfall internally, even if paid outcomes are very likely. -/
theorem fixed_with_refund (ps : List Accounts) (base f b : Accounts)
    (refund : covers base f) :
    (∃ r : Quote, ∀ p ∈ base :: ps, ∃ y, Distributes p f b r y) ↔
    ∀ p ∈ ps, ∀ a, individualCost p f a ≤ total (capacity p f b) a := by
  have zero : ∀ a, individualCost base f a = 0 := by
    intro a
    simp [individualCost, total, minus, Nat.sub_eq_zero_of_le (refund 0 a),
      Nat.sub_eq_zero_of_le (refund 1 a), Nat.sub_eq_zero_of_le (refund 2 a)]
  rw [fixed_draw]
  constructor
  · intro h p hp a
    have le := h p (List.mem_cons_of_mem _ hp) base List.mem_cons_self a
    rw [zero, required] at le
    omega
  · intro palloc p hp q _ a
    rcases List.mem_cons.mp hp with rfl|inps
    · rw [required, zero]; simp
    · have le := palloc p inps a
      rw [required]
      omega

/-- Full pooling. Use the total initial escrow as a public bound on each
    owner's allowable loss, fixed once for every branch. -/
def shared (base : Accounts) : Accounts := fun _ a => total base a

theorem no_branch_leak {base : Accounts}
    (same : ∀ a, total p a = total base a) (f : Accounts) :
    required p f (shared base) = pooled base f := by
  have cap : capacity p f (shared base) = minus p f := by
    funext i a
    have le := individual p i a
    rw [same] at le
    exact Nat.min_eq_left (Nat.le_trans (Nat.sub_le _ _) le)
  funext a
  rw [required, cap, pooled, ← same]
  have h := excess_identity p f a
  omega

/-- One deterministic rule for the three-owner program, independent of
    the hidden selector planes. The timeout branch also uses the rule and
    therefore need not return the original *individual* reservations. -/
def route (x : Order) (posted : Bool) : Accounts :=
  if posted then payment x else lock x

theorem settlement_or_expiry (x : Order) (f : Accounts) (posted : Bool) :
    let base := lock x
    let p := route x posted
    let r := pooled base f
    let y := pay p f (shared base) r
    required p f (shared base) = r ∧
    Distributes p f (shared base) r y ∧
    ∀ a, total (minus y f) a = total base a - total f a := by
  dsimp only
  have h : ∀ a, total (route x posted) a = total (lock x) a := by
    intro a
    cases posted with
    | true => exact settlement x a
    | false => rfl
  have cost := no_branch_leak h f
  have dist := waterfall (p := route x posted) (b := shared (lock x))
    (f := f) (r := pooled (lock x) f) (by
      intro a
      rw [← cost]
      exact ⟨Nat.le_refl _, (comparison ..).2⟩)
  refine ⟨cost, dist, ?_⟩
  intro a
  have div := after_advance dist a
  rw [h, pooled] at div
  omega

/-! Pricing the whole 64-slot program without evaluating private selectors. -/

private theorem one_shift (x f b : Nat) :
    f - x + b = (f + b - x) + min (x - f) b := by omega

/-- A junior layer changes both the synthetic floor used by the original
    quote and the allowance on its right side. No new world search. -/
theorem shifted (p f b : Accounts) (a : Asset) (z : Nat) :
    required p f b a ≤ z ↔ Advance.gap (plus f b) p a ≤ z + total b a := by
  have h0 := one_shift (p 0 a) (f 0 a) (b 0 a)
  have h1 := one_shift (p 1 a) (f 1 a) (b 1 a)
  have h2 := one_shift (p 2 a) (f 2 a) (b 2 a)
  simp only [required, individualCost, capacity, Advance.gap, total, plus, minus]
  omega

variable {n : Nat}

def quote (program : Book n) (f b : Accounts) (a : Asset) (z : Nat) :=
  Advance.quote program (plus f b) a (z + total b a)

/-- For each asset the 64 homogeneous profiles and the timeout branch
    exactly price a variable draw for every partially pooled policy. -/
theorem quote_iff (program : Book n) (f b : Accounts) (a : Asset) (z : Nat) :
    quote program f b a z ↔
      required (Circuit.reserve program) f b a ≤ z ∧
      ∀ w, required (amount program w) f b a ≤ z := by
  rw [quote, Advance.quote, ← Advance.homogeneous]
  simp only [shifted]

def funded (p f b : Accounts) (budget : Quote) :=
  ∃ (draw : Quote) (y : Accounts), (∀ a, draw a ≤ budget a) ∧ Distributes p f b draw y

theorem funded_iff (p f b : Accounts) (budget : Quote) :
    funded p f b budget ↔ ∀ a, required p f b a ≤ budget a := by
  constructor
  · rintro ⟨_,_,bd,h⟩ a
    exact Nat.le_trans (h.bounds a).1 (bd a)
  · intro le
    exact ⟨_,_,le,waterfall (fun a => ⟨Nat.le_refl _, (comparison ..).2⟩)⟩

theorem budget_exact (program : Book n) (f b : Accounts) (budget : Quote) :
    (∀ a, quote program f b a (budget a)) ↔
      funded (Circuit.reserve program) f b budget ∧
      ∀ w, funded (amount program w) f b budget := by
  simp only [quote_iff, funded_iff]
  exact ⟨fun h => ⟨fun a => (h a).1, fun w a => (h a).2 w⟩,
    fun h a => ⟨h.1 a, fun w => h.2 w a⟩⟩

/-- Apply the funded guarantee to a recovered row vector using the actual
    prefix tape theorem. The cryptographic extraction of w is an assumption. -/
theorem recovered (program : Book n) (f b : Accounts) (budget : Quote)
    (priced : ∀ a, quote program f b a (budget a)) (report : Masked)
    (pins : Pins) (w : Witness) (small : n ≤ 6)
    (sat : Dsig.DarkCoord.evalR1csTape (Circuit.compile program report pins) w = true) :
    funded (recover report w) f b budget := by
  have eq : recover report w = amount program w :=
    funext fun i => funext (Circuit.sound program report pins w small sat i)
  rw [eq]
  exact ((budget_exact ..).mp priced).2 w

/-- When refund dominates the advance, the finite homogeneous price
    test at zero is also exact for *constant* sponsor disclosure. -/
theorem constant_with_refund (program : Book n) (f b : Accounts)
    (refund : covers (Circuit.reserve program) f) :
    (∃ r : Quote,
      (∃ y, Distributes (Circuit.reserve program) f b r y) ∧
      ∀ w, ∃ y, Distributes (amount program w) f b r y) ↔
    ∀ a, quote program f b a 0 := by
  constructor
  · rintro ⟨r,⟨_,dist⟩,h⟩ a
    have zero : individualCost (Circuit.reserve program) f a = 0 := by
      simp [individualCost, total, minus, Nat.sub_eq_zero_of_le (refund 0 a),
        Nat.sub_eq_zero_of_le (refund 1 a), Nat.sub_eq_zero_of_le (refund 2 a)]
    have le := Nat.le_trans (dist.bounds a).2 (Nat.le_of_eq zero)
    exact (quote_iff ..).mpr ⟨Nat.le_trans (dist.bounds a).1 le, fun w =>
      Nat.le_trans (((senior_exact ..).mp (h w) a).1) le⟩
  · intro h
    refine ⟨fun _ => 0, (senior_exact ..).mpr ?_, fun w => (senior_exact ..).mpr ?_⟩
    · exact fun a => ⟨((quote_iff ..).mp (h a)).1, Nat.zero_le _⟩
    · exact fun a => ⟨((quote_iff ..).mp (h a)).2 w, Nat.zero_le _⟩

namespace Example

-- Abstract payout profiles in units of the first asset. No randomness
-- is assumed. The second asset is zero throughout.
def profile (x y z : Nat) : Accounts := fun i a =>
  if a = 0 then (if i = 0 then x else if i = 1 then y else z) else 0

def original := profile 64 64 64
def outcome := profile 0 64 128
def advance := profile 48 48 48
def partialLoss := profile 0 0 16

/-- In the paid branch a junior cap of 16 shrinks the needed deposit
    from 48 to 32. Full pooling shrinks it to zero and assigns the 48
    surplus loss to the last owner. -/
theorem cost_and_payout :
    individualCost outcome advance 0 = 48 ∧
    required outcome advance partialLoss 0 = 32 ∧
    pooled original advance 0 = 0 ∧
    pay outcome advance (shared original) (pooled original advance) = profile 48 64 80 ∧
    pay original advance (shared original) (pooled original advance) = original := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;> funext i a <;>
    have hi := (by decide : ∀ i : Owner, i = 0 ∨ i = 1 ∨ i = 2) i <;>
    have ha := (by decide : ∀ a : Asset, a = 0 ∨ a = 1) a <;>
    rcases hi with rfl|rfl|rfl <;> rcases ha with rfl|rfl <;> rfl

/-- No constant sponsor payment can preserve these partial caps across
    the same two branches without exceeding someone's full entitlement. -/
theorem partial_reveals :
    ¬ ∃ r : Quote, ∀ p ∈ [original,outcome], ∃ y, Distributes p advance partialLoss r y := by
  intro h
  have le := (fixed_draw ..).mp h outcome (by simp) original (by simp) 0
  change 32 ≤ 0 at le
  omega

/-- A single optional leg, 64 independently chosen units. At either
    homogeneous endpoint a protected sponsor pays 32. A mixed 32/32 book
    pays both floors with no draw. Thus the maximum-only search cannot
    certify constant disclosure when the advance exceeds a refund. -/
theorem mixed_minimum :
    let f := profile 32 32 0
    individualCost (profile 64 0 0) f 0 = 32 ∧
    individualCost (profile 0 64 0) f 0 = 32 ∧
    individualCost (profile 32 32 0) f 0 = 0 := by
  exact ⟨rfl,rfl,rfl⟩

end Example

end Coordination.Waterfall
