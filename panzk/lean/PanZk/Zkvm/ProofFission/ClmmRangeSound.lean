-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmRange
import Dsig.Tooth
import Dsig.Tactics.KernelDecide

/-!
# Ranges come and go, and every one of them can leave

The account `solana_squared::fission_clmm::ranges`, act by act. A `Ranged` is what a pool's account holds, its price, its ticks with what was
earned at each, and its ranges. Whoever has money makes a range (`mint`): it pays in at most what it says, and what its liquidity does not
need at the price is owed back to it. A range's owner takes liquidity out (`burn`), which with the fees earned so far becomes an amount the
range is owed, and takes out what it is owed (`collect`). Between them orders trade (`trade`) as `Clmm.fill` says.

* `Good`: what holds after any run (`Runs.good`): the pool's own conditions (`Good.pool_ok`), and that what the account holds covers what
  every range is worth, its fees and what it is owed, all at once.
* `trades_pool`: orders do to the ranges' pool what `fill` says. `ClmmRangeLeg` has what that makes of a leg that the pool's proof shows.
* `every_range_leaves`: after any run, whatever the others did, a range's owner can take out all of it by two acts that need nobody else:
  its lamports and tokens at the price, rounded down, its fees, and what it was owed.
* `a_place_for_more`: so many ranges have liquidity at once. When they do, whoever comes with a range that is worth more at the price than some one there has its place, and that one is owed all it came
  to. So nobody keeps others out by ranges that are worth nothing.
* `port_is_moves`: the account's balances change by what the acts say, and by nothing else.
* `fees_to_who_was_there`: an order's fee goes to a range for the lanes that the range was in force in, and for no other.
-/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

/-- The fixed ticks at the ends of all prices. No range reaches them, and there is always one on either side of the price. -/
def bottom : Nat := 1
def top : Nat := high - 1

structure Ranged where
  reserves : Pool
  price : Nat
  /-- The last tick at or below the price; of a price that is a tick, that one or the one before. -/
  here : Nat
  cells : List Cell
  ranges : List Range

/-- **The pool that orders trade with.** -/
def Ranged.pool (s : Ranged) : ClmmPool := ⟨s.reserves, ⟨s.price, force s.ranges s.here, rank s.cells s.here - 1⟩, s.cells.map (tk s.ranges)⟩

/-- Somebody's liquidity is in force, so that orders are taken. -/
def Ranged.Live (s : Ranged) : Prop := 0 < force s.ranges s.here

/-- Executable check that positive liquidity is active at `s.here`. -/
def checkRangedLive (s : Ranged) : Bool := decide (0 < force s.ranges s.here)

theorem checkRangedLive_ok {s : Ranged} (h : checkRangedLive s = true) : s.Live := by
  unfold Ranged.Live
  exact of_decide_eq_true h

/-! ## An order -/

/-- What a lane's part of the fee `F` adds for a unit of liquidity; `all` is what the lanes moved together. -/
def Lane.share (F all : Nat) (l : Lane) : Nat := F * l.lamports / all * Q / l.liq

/-- The fee `F` to the lanes that earned it. -/
def credit (F all : Nat) : List Lane → List Cell → List Cell
  | [], cs => cs
  | l :: ls, cs => credit F all ls (bump l.here (l.share F all) cs)

def lamportsOf : List Lane → Nat
  | [] => 0
  | l :: ls => l.lamports + lamportsOf ls

/-- The lanes of an order on the pool `p`. -/
def lanesOf (t : Terms) (p : ClmmPool) (o : ClmmOrder) : List Lane :=
  trail p.ticks o.sell (room p.ticks.length o.sell p.spot.tick) p.spot (o.amount - (feeIn t o.sell).of o.amount)

/-- An order: the pool's answer (`fill`), and its fee to the ranges. -/
def Ranged.trade (t : Terms) (s : Ranged) (o : ClmmOrder) : Ranged × Nat :=
  let r := fill t s.pool o
  if r.2 = 0 then (s, 0) else
    let ls := lanesOf t s.pool o
    (⟨r.1.reserves, r.1.spot.price, (tickAt s.pool.ticks r.1.spot.tick).price,
      credit (r.1.reserves.fees - s.reserves.fees) (lamportsOf ls) ls s.cells, s.ranges⟩, r.2)

def Ranged.trades (t : Terms) : Ranged → List ClmmOrder → Ranged × List Nat
  | s, [] => (s, [])
  | s, o :: os => ((Ranged.trades t (s.trade t o).1 os).1, (s.trade t o).2 :: (Ranged.trades t (s.trade t o).1 os).2)

/-! ## The acts on ranges -/

/-- Whether a tick at `x` stays: it is at an end of all prices, or a range with liquidity ends there. -/
def keeps (rs : List Range) (x : Nat) : Bool :=
  decide (x = bottom) || decide (x = top) || rs.any fun r => decide (0 < r.liq ∧ (r.lo = x ∨ r.hi = x))

/-- What `liq` between `lo` and `hi` needs at the price, rounded up: lamports and tokens. -/
def needs (liq lo hi price : Nat) : Nat × Nat := (deltaB true liq lo (max lo (min price hi)), deltaA true liq (max lo (min price hi)) hi)
/-- What it comes to, rounded down. -/
def comes (liq lo hi price : Nat) : Nat × Nat := (deltaB false liq lo (max lo (min price hi)), deltaA false liq (max lo (min price hi)) hi)

/-- A new range that `x` lamports and `y` tokens are paid in for. -/
def Ranged.mint (s : Ranged) (owner lo hi liq x y : Nat) : Ranged :=
  let n := needs liq lo hi s.price
  let cells := putTick hi (putTick lo s.cells)
  ⟨⟨s.reserves.lamports + n.1, s.reserves.tokens + n.2, s.reserves.fees + (x - n.1), s.reserves.withheld + (y - n.2)⟩, s.price,
    below cells s.price, cells, s.ranges ++ [⟨owner, lo, hi, liq, inside cells lo hi, x - n.1, y - n.2⟩]⟩

/-- What the range `r` has earned since its fees were last taken out. -/
def earned (cs : List Cell) (r : Range) : Nat := r.liq * (inside cs r.lo r.hi - r.seen) / Q

/-- `r` with `d` less liquidity: what that comes to, and its fees, are owed to it. -/
def burnt (cs : List Cell) (price d : Nat) (r : Range) : Range :=
  { r with liq := r.liq - d, seen := inside cs r.lo r.hi, lamports := r.lamports + (comes d r.lo r.hi price).1 + earned cs r,
           tokens := r.tokens + (comes d r.lo r.hi price).2 }

def Ranged.burn (s : Ranged) (l : List Range) (r : Range) (m : List Range) (d : Nat) : Ranged :=
  let c := comes d r.lo r.hi s.price
  let rs := l ++ burnt s.cells s.price d r :: m
  let cells := tidy (keeps rs) s.cells
  ⟨⟨s.reserves.lamports - c.1, s.reserves.tokens - c.2, s.reserves.fees + c.1, s.reserves.withheld + c.2⟩, s.price, below cells s.price, cells, rs⟩

/-- What is left of a range that takes out what it is owed. -/
def left_ (r : Range) : List Range := if r.liq = 0 then [] else [{ r with lamports := 0, tokens := 0 }]

def Ranged.collect (s : Ranged) (l : List Range) (r : Range) (m : List Range) : Ranged :=
  { s with reserves := { s.reserves with fees := s.reserves.fees - r.lamports, withheld := s.reserves.withheld - r.tokens },
           ranges := l ++ left_ r ++ m }

/-- Ranges with liquidity that a pool has at once. -/
def mostRanges : Nat := 256
/-- The liquidity of one range is below this. -/
def mostLiquidity : Nat := lim / mostRanges

/-- How many have liquidity. -/
def crowd : List Range → Nat
  | [] => 0
  | r :: l => (if 0 < r.liq then 1 else 0) + crowd l

theorem crowd_append : ∀ l m : List Range, crowd (l ++ m) = crowd l + crowd m
  | [], m => by simp [crowd]
  | r :: l, m => by simp only [List.cons_append, crowd, crowd_append l m]; omega

/-- One act, and the lamports and tokens it moves into the account. Who may do it is the receiver's to check: a range is its owner's. -/
inductive Step (t : Terms) : Ranged → Int × Int → Ranged → Prop
  | trade (s : Ranged) (o : ClmmOrder) (live : s.Live) :
      Step t s (-(gained o.sell o.amount (s.trade t o).2).1, -(gained o.sell o.amount (s.trade t o).2).2) (s.trade t o).1
  | mint (s : Ranged) (owner lo hi liq x y : Nat) (above : bottom < lo) (some_ : lo < hi) (under : hi < top) (pos : 0 < liq)
      (free : crowd s.ranges < mostRanges) (small : liq < mostLiquidity)
      (few : load (·.liq) s.ranges + liq < lim) (enough : (needs liq lo hi s.price).1 ≤ x ∧ (needs liq lo hi s.price).2 ≤ y)
      (fits : s.reserves.sol.held + x < lim ∧ s.reserves.token.held + y < lim) :
      Step t s (x, y) (s.mint owner lo hi liq x y)
  | burn (s : Ranged) (l m : List Range) (r : Range) (d : Nat) (there : s.ranges = l ++ r :: m) (le : d ≤ r.liq) : Step t s (0, 0) (s.burn l r m d)
  | collect (s : Ranged) (l m : List Range) (r : Range) (there : s.ranges = l ++ r :: m) :
      Step t s (-(r.lamports : Int), -(r.tokens : Int)) (s.collect l r m)

/-- A pool that has nothing yet, at a price. -/
def start (price : Nat) : Ranged := ⟨⟨0, 0, 0, 0⟩, price, bottom, [⟨bottom, 0⟩, ⟨top, 0⟩], []⟩

inductive Runs (t : Terms) : Ranged → Int × Int → Ranged → Prop
  | refl (s : Ranged) : Runs t s (0, 0) s
  | step {s u v : Ranged} {a b : Int × Int} (h : Runs t s a u) (k : Step t u b v) : Runs t s (a.1 + b.1, a.2 + b.2) v

/-! ## What holds -/

/-- What a range is owed in lamports beside its liquidity: its fees, exactly, and what was put aside for it. -/
def dues (cs : List Cell) (r : Range) : Rat := ((r.liq * (inside cs r.lo r.hi - r.seen) : Nat) : Rat) / (Q : Rat) + (r.lamports : Rat)

structure Good (s : Ranged) : Prop where
  up : Up 0 s.cells
  at_ : At s.cells s.here s.price
  ends_ : Has s.cells bottom ∧ Has s.cells top
  under : s.price < top
  reserves : s.reserves.Ok
  few : load (·.liq) s.ranges < lim
  ends : ∀ r ∈ s.ranges, Ends s.cells r
  /-- The reserves cover what every range's liquidity is worth, exactly; the rest covers fees and what was put aside. -/
  sol : worth (solOf s.price) s.ranges ≤ (s.reserves.lamports : Rat)
  token : worth (tokOf s.price) s.ranges ≤ (s.reserves.tokens : Rat)
  fees : worth (dues s.cells) s.ranges ≤ (s.reserves.fees : Rat)
  kept : load (·.tokens) s.ranges ≤ s.reserves.withheld

theorem force_le (rs : List Range) (h : Nat) : force rs h ≤ load (·.liq) rs := load_le fun r _ => by split <;> omega

theorem Good.placed {s : Ranged} (g : Good s) (live : s.Live) : Placed s.pool.ticks s.pool.spot ∧ (tickAt s.pool.ticks s.pool.spot.tick).price = s.here :=
  At.placed s.ranges g.up g.at_ ⟨live, Nat.lt_of_le_of_lt (force_le _ _) g.few⟩

/-- **The ranges' pool is one that orders can trade with** while anybody's liquidity is in force. -/
theorem Good.pool_ok {s : Ranged} (g : Good s) (live : s.Live) : s.pool.Ok := ⟨g.reserves, g.up.rise, (g.placed live).1⟩

theorem start_good {price : Nat} (lo : bottom ≤ price) (hi : price < top) : Good (start price) := by
  have hb : Has (start price).cells bottom := has_cons.2 (.inl rfl)
  have ht : Has (start price).cells top := has_cons.2 (.inr (has_cons.2 (.inl rfl)))
  have only : ∀ x, Has (start price).cells x → x = bottom ∨ x = top := fun x h => by
    rcases has_cons.1 h with e | h
    · exact .inl e.symm
    · rcases has_cons.1 h with e | h
      · exact .inr e.symm
      · obtain ⟨_, m, _⟩ := h; cases m
  refine ⟨⟨by decide, by decide, by decide, by decide, trivial⟩, ⟨hb, lo, fun x h l => ?_, top, ht, (show bottom < top by decide)⟩, ⟨hb, ht⟩, hi,
    ⟨(show 0 < lim by decide), (show 0 < lim by decide)⟩, (show 0 < lim by decide), (fun _ m => absurd m List.not_mem_nil), ?_, ?_, ?_, Nat.le_refl _⟩
  · rcases only x h with rfl | rfl
    · exact absurd l (Nat.lt_irrefl _)
    · exact Nat.le_of_lt hi
  all_goals exact Rat.le_refl

/-! ### Values of one range -/

theorem part_ge (r : Range) (p : Nat) (h : r.lo ≤ r.hi) : r.lo ≤ r.part p ∧ r.part p ≤ r.hi := by unfold Range.part; omega

/-- The lamports of `d` out of a range's liquidity, and of what is left. -/
theorem solOf_split {r : Range} {p d : Nat} (h : r.lo ≤ r.hi) (le : d ≤ r.liq) (r' : Range) (e : r'.lo = r.lo ∧ r'.hi = r.hi ∧ r'.liq = r.liq - d) :
    solOf p r' + ((comes d r.lo r.hi p).1 : Rat) ≤ solOf p r := by
  have g := (part_ge r p h).1
  have part : r'.part p = r.part p := by unfold Range.part; rw [e.1, e.2.1]
  have fl : ((comes d r.lo r.hi p).1 : Rat) ≤ (d : Rat) * ((((r.part p : Nat) : Rat) - (r.lo : Rat)) / (Q : Rat)) := by
    rw [← sol_frac g]; exact rat_floor Q_pos
  obtain ⟨k, hk⟩ := Nat.le.dest le
  have l' : r'.liq = k := by omega
  unfold solOf
  rw [part, e.1, l', ← hk, Rat.natCast_add]
  grind

theorem tokOf_split {r : Range} {p d : Nat} (pos : 0 < r.lo) (h : r.lo ≤ r.hi) (le : d ≤ r.liq) (r' : Range)
    (e : r'.lo = r.lo ∧ r'.hi = r.hi ∧ r'.liq = r.liq - d) : tokOf p r' + ((comes d r.lo r.hi p).2 : Rat) ≤ tokOf p r := by
  have g := part_ge r p h
  have part : r'.part p = r.part p := by unfold Range.part; rw [e.1, e.2.1]
  have fl : ((comes d r.lo r.hi p).2 : Rat) ≤ (d : Rat) * ((Q : Rat) * (((r.part p : Nat) : Rat)⁻¹ - (r.hi : Rat)⁻¹)) := by
    rw [← tok_frac (by omega) g.2]; exact rat_floor (Nat.mul_pos (by omega) (by omega))
  obtain ⟨k, hk⟩ := Nat.le.dest le
  have l' : r'.liq = k := by omega
  unfold tokOf
  rw [part, e.2.1, l', ← hk, Rat.natCast_add]
  grind

theorem solOf_nonneg {r : Range} (p : Nat) (h : r.lo ≤ r.hi) : 0 ≤ solOf p r := by
  have := solOf_split (r := r) (p := p) (d := r.liq) h (Nat.le_refl _) { r with liq := 0 } ⟨rfl, rfl, by simp⟩
  have z : solOf p { r with liq := 0 } = 0 := by unfold solOf; show ((0 : Nat) : Rat) * _ / _ = 0; have : ((0 : Nat) : Rat) = 0 := rfl; grind
  have := Rat.natCast_nonneg (a := (comes r.liq r.lo r.hi p).1)
  grind

theorem tokOf_nonneg {r : Range} (p : Nat) (pos : 0 < r.lo) (h : r.lo ≤ r.hi) : 0 ≤ tokOf p r := by
  have := tokOf_split (r := r) (p := p) (d := r.liq) pos h (Nat.le_refl _) { r with liq := 0 } ⟨rfl, rfl, by simp⟩
  have z : tokOf p { r with liq := 0 } = 0 := by unfold tokOf; show ((0 : Nat) : Rat) * _ = 0; have : ((0 : Nat) : Rat) = 0 := rfl; grind
  have := Rat.natCast_nonneg (a := (comes r.liq r.lo r.hi p).2)
  grind

theorem rat_div_nonneg (a d : Nat) : 0 ≤ (a : Rat) / (d : Rat) := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · have : ((0 : Nat) : Rat) = 0 := rfl
    rw [this]; grind
  · exact Rat.le_trans Rat.natCast_nonneg (rat_floor h)

theorem dues_nonneg (cs : List Cell) (r : Range) : 0 ≤ dues cs r := Rat.add_nonneg (rat_div_nonneg _ _) Rat.natCast_nonneg

/-- One of the terms of a sum is no more than the sum. -/
theorem worth_split {f : Range → Rat} {l m : List Range} {r : Range} : worth f (l ++ r :: m) = worth f l + (f r + worth f m) := by
  rw [worth_append]; rfl

/-! ### An order keeps it -/

theorem credit_tk (rs : List Range) (F all : Nat) : ∀ (ls : List Lane) (cs : List Cell), (credit F all ls cs).map (tk rs) = cs.map (tk rs)
  | [], _ => rfl
  | _ :: ls, cs => by rw [credit, credit_tk rs F all ls, bump_tk]

theorem credit_rank (F all x : Nat) : ∀ (ls : List Lane) (cs : List Cell), rank (credit F all ls cs) x = rank cs x
  | [], _ => rfl
  | _ :: ls, cs => by rw [credit, credit_rank F all x ls, bump_rank]

theorem credit_has (F all x : Nat) : ∀ (ls : List Lane) (cs : List Cell), Has (credit F all ls cs) x ↔ Has cs x
  | [], _ => Iff.rfl
  | l :: ls, cs => by rw [credit, credit_has F all x ls, bump_has]

theorem credit_up (F all : Nat) : ∀ (ls : List Lane) {cs : List Cell}, Up 0 cs → Up 0 (credit F all ls cs)
  | [], _, u => u
  | _ :: ls, _, u => credit_up F all ls (bump_up _ _ u)

/-- What the lanes that a range is in force in add inside it. -/
def shares (F all lo hi : Nat) : List Lane → Nat
  | [] => 0
  | l :: ls => (if lo ≤ l.here ∧ l.here < hi then l.share F all else 0) + shares F all lo hi ls

/-- **An order's fee goes to a range for the lanes it was in force in, and for no other.** -/
theorem fees_to_who_was_there (F all lo hi : Nat) : ∀ {ls : List Lane} {cs : List Cell}, (∀ l ∈ ls, Has cs l.here) →
    inside (credit F all ls cs) lo hi = inside cs lo hi + shares F all lo hi ls
  | [], _, _ => rfl
  | l :: ls, cs, h => by
    rw [credit, fees_to_who_was_there F all lo hi (ls := ls) fun x m => (bump_has _ _ _ _).2 (h x (List.mem_cons_of_mem _ m)),
      inside_bump _ _ _ (h l List.mem_cons_self), shares]
    omega

/-- The fee's parts together are no more than the fee. -/
theorem parts_le (F all : Nat) : ∀ ls : List Lane, lamportsOf ls ≤ all → 0 < all →
    (ls.map fun l => F * l.lamports / all).sum * all ≤ F * lamportsOf ls
  | [], _, _ => by simp [lamportsOf]
  | l :: ls, h, pos => by
    simp only [lamportsOf] at h
    have ih := parts_le F all ls (by omega) pos
    have := Nat.div_mul_le_self (F * l.lamports) all
    simp only [List.map_cons, List.sum_cons, lamportsOf, Nat.add_mul, Nat.mul_add]; omega

theorem dues_bump {cs : List Cell} {rs : List Range} {h δ : Nat} (there : Has cs h) :
    worth (dues (bump h δ cs)) rs ≤ worth (dues cs) rs + (force rs h : Rat) * ((δ : Rat) / (Q : Rat)) := by
  have one : ∀ r : Range, dues (bump h δ cs) r ≤ dues cs r + (if r.lo ≤ h ∧ h < r.hi then (r.liq : Rat) else 0) * ((δ : Rat) / (Q : Rat)) := fun r => by
    unfold dues
    rw [inside_bump δ r.lo r.hi there]
    by_cases c : r.lo ≤ h ∧ h < r.hi
    · rw [ite_eq_left c, ite_eq_left c]
      have le : r.liq * (inside cs r.lo r.hi + δ - r.seen) ≤ r.liq * (inside cs r.lo r.hi - r.seen) + r.liq * δ := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have le := Rat.natCast_le_natCast.2 le
      rw [Rat.natCast_add, Rat.natCast_mul r.liq δ] at le
      have q : (0 : Rat) < (Q : Rat)⁻¹ := Rat.inv_pos.2 (Rat.natCast_pos.2 Q_pos)
      have m := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt q)
      simp only [Rat.div_def]
      grind
    · rw [ite_eq_right c, ite_eq_right c, Nat.add_zero]; grind
  have eq := worth_lin (rs := rs) (h := h) (k := (δ : Rat) / (Q : Rat))
    (f := fun r => dues cs r + (if r.lo ≤ h ∧ h < r.hi then (r.liq : Rat) else 0) * ((δ : Rat) / (Q : Rat))) (g := dues cs) fun _ _ => rfl
  rw [← eq]
  clear eq
  induction rs with
  | nil => exact Rat.le_refl
  | cons r rs ih => have := one r; simp only [worth]; grind

/-- **What the ranges earn by a fee is no more than the fee.** -/
theorem dues_credit {rs : List Range} (F all : Nat) : ∀ {ls : List Lane} {cs : List Cell}, (∀ l ∈ ls, l.Of cs rs) →
    worth (dues (credit F all ls cs)) rs ≤ worth (dues cs) rs + (((ls.map fun l => F * l.lamports / all).sum : Nat) : Rat)
  | [], _, _ => by
    show _ ≤ _ + ((0 : Nat) : Rat)
    have : ((0 : Nat) : Rat) = 0 := rfl
    simp only [credit]; grind
  | l :: ls, cs, h => by
    obtain ⟨e, pos, there⟩ := h l List.mem_cons_self
    have ih := dues_credit F all (ls := ls) (cs := bump l.here (l.share F all) cs) (rs := rs) fun x m => by
      obtain ⟨a, b, c⟩ := h x (List.mem_cons_of_mem _ m)
      exact ⟨a, b, (bump_has _ _ _ _).2 c⟩
    have one := dues_bump (δ := l.share F all) (rs := rs) there
    have part : (force rs l.here : Rat) * ((l.share F all : Rat) / (Q : Rat)) ≤ ((F * l.lamports / all : Nat) : Rat) := by
      rw [← e]
      have n := rat_le_of (a := l.liq * l.share F all) (n := F * l.lamports / all) Q_pos (by
        unfold Lane.share; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
      rw [Rat.natCast_mul] at n
      grind
    simp only [List.map_cons, List.sum_cons, Rat.natCast_add, credit]
    grind

/-- The balances after an order that is filled. -/
theorem swapped_parts {t : Terms} {p : Pool} {sell : Bool} {n gross least : Nat} (h : (swapped t p sell n gross least).2 ≠ 0) :
    let q := (swapped t p sell n gross least).1
    let net := n - (feeIn t sell).of n
    p.fees ≤ q.fees ∧ p.withheld ≤ q.withheld ∧
      if sell then q.tokens = p.tokens + net ∧ q.lamports + gross = p.lamports else q.lamports = p.lamports + net ∧ q.tokens + gross = p.tokens := by
  cases sell with
  | true =>
    simp only [swapped, ite_true, settled] at h ⊢
    split at h
    · rename_i c
      rw [ite_eq_left c]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, rfl, Nat.sub_add_cancel c.2.2.2⟩
    · exact absurd rfl h
  | false =>
    simp only [swapped, Bool.false_eq_true, ite_false, settled] at h ⊢
    split at h
    · rename_i c
      rw [ite_eq_left c]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, rfl, Nat.sub_add_cancel c.2.2.2⟩
    · exact absurd rfl h

/-- What an order that is filled comes to: the walk that filled it. -/
theorem fill_some {t : Terms} {p : ClmmPool} {o : ClmmOrder} (h : (fill t p o).2 ≠ 0) :
    ∃ s g, walk p.ticks o.sell o.limit (room p.ticks.length o.sell p.spot.tick) p.spot (o.amount - (feeIn t o.sell).of o.amount) 0 = some (s, g) ∧
      (swapped t p.reserves o.sell o.amount g o.least).2 ≠ 0 ∧ fill t p o = (⟨(swapped t p.reserves o.sell o.amount g o.least).1, s, p.ticks⟩,
        (swapped t p.reserves o.sell o.amount g o.least).2) := by
  unfold fill finish at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i s g w
    dsimp only at h
    split at h
    · exact absurd rfl h
    · rename_i z
      exact ⟨s, g, w, z, by dsimp only; rw [ite_eq_right z]⟩

theorem trade_none {t : Terms} {s : Ranged} {o : ClmmOrder} (h : (fill t s.pool o).2 = 0) : s.trade t o = (s, 0) := by
  unfold Ranged.trade; dsimp only; rw [ite_eq_left h]

theorem trade_some {t : Terms} {s : Ranged} {o : ClmmOrder} (h : (fill t s.pool o).2 ≠ 0) : s.trade t o =
    (⟨(fill t s.pool o).1.reserves, (fill t s.pool o).1.spot.price, (tickAt s.pool.ticks (fill t s.pool o).1.spot.tick).price,
      credit ((fill t s.pool o).1.reserves.fees - s.reserves.fees) (lamportsOf (lanesOf t s.pool o)) (lanesOf t s.pool o) s.cells, s.ranges⟩,
      (fill t s.pool o).2) := by
  unfold Ranged.trade; dsimp only; rw [ite_eq_right h]

set_option maxHeartbeats 800000 in
/-- **An order keeps every range covered**, leaves somebody's liquidity in force, and does to the ranges' pool just what `fill` says. -/
theorem trade_keeps {t : Terms} (ht : t.Ok) {s : Ranged} (g : Good s) (live : s.Live) (o : ClmmOrder) :
    Good (s.trade t o).1 ∧ (s.trade t o).1.Live ∧ (s.trade t o).1.pool = (fill t s.pool o).1 ∧ (s.trade t o).2 = (fill t s.pool o).2 := by
  by_cases z : (fill t s.pool o).2 = 0
  · rw [trade_none z]
    exact ⟨g, live, ((fill_least ht s.pool o).1 z).symm, z.symm⟩
  obtain ⟨s', gr, w, paid, eq⟩ := fill_some z
  obtain ⟨pl, here⟩ := g.placed live
  have okr := (fill_ok ht (g.pool_ok live) o).reserves
  have pl' := walk_placed g.up.rise rfl pl w
  obtain ⟨liq, ⟨d, gd, mv⟩, lanes⟩ := walk_value g.up g.ends rfl pl (by
    show force s.ranges s.here = _
    exact congrArg (force s.ranges) here.symm) w
  obtain ⟨at', rank'⟩ := at_of_placed g.up pl'
  have parts := swapped_parts (p := s.pool.reserves) paid
  rw [trade_some z]
  rw [eq] at okr ⊢
  simp only [Nat.zero_add] at gd
  subst gd
  have live' : 0 < force s.ranges (tickAt (s.cells.map (tk s.ranges)) s'.tick).price := by rw [← liq]; exact pl'.liq.1
  generalize hq : (swapped t s.pool.reserves o.sell o.amount gr o.least).1 = q at parts okr ⊢
  generalize hh : (tickAt (s.cells.map (tk s.ranges)) s'.tick).price = h' at at' rank' live' liq
  have hh' : (tickAt s.pool.ticks s'.tick).price = h' := hh
  have lanes : ∀ l ∈ lanesOf t s.pool o, l.Of s.cells s.ranges := lanes
  dsimp only at parts ⊢
  rw [hh']
  refine ⟨⟨credit_up _ _ _ g.up, ⟨(credit_has ..).2 at'.there, at'.le, fun x m l => at'.next x ((credit_has ..).1 m) l, ?_⟩,
    ⟨(credit_has ..).2 g.ends_.1, (credit_has ..).2 g.ends_.2⟩, ?_, okr, g.few, fun r m => ?_, ?_, ?_, ?_, ?_⟩, live', ?_, rfl⟩
  · obtain ⟨x, m, l⟩ := at'.more
    exact ⟨x, (credit_has ..).2 m, l⟩
  · -- A range is in force there, and ends before the last tick.
    obtain ⟨r, m, hr⟩ := load_pos live'
    have hr : 0 < if r.lo ≤ h' ∧ h' < r.hi then r.liq else 0 := hr
    split at hr
    · rename_i c
      have e := g.ends r m
      rcases e.ticks with z | ⟨_, b⟩
      · omega
      · have := at'.next _ b c.2
        have := e.hi
        show s'.price < high - 1
        omega
    · exact absurd hr (Nat.lt_irrefl _)
  · obtain ⟨a, b, c, e⟩ := g.ends r m
    exact ⟨a, b, c, e.imp id fun e => ⟨(credit_has ..).2 e.1, (credit_has ..).2 e.2⟩⟩
  · show worth (solOf s'.price) s.ranges ≤ (q.lamports : Rat)
    have h₀ : worth (solOf s.pool.spot.price) s.ranges ≤ (s.pool.reserves.lamports : Rat) := g.sol
    obtain ⟨_, _, p⟩ := parts
    unfold Moves at mv
    cases hs : o.sell <;> rw [hs] at mv p <;> simp only [Bool.false_eq_true, ite_false, ite_true] at mv p
    · rw [p.1, Rat.natCast_add]; have := mv.1; rw [hs] at *; grind
    · have e := congrArg (fun n : Nat => (n : Rat)) p.2
      simp only [Rat.natCast_add] at e
      have := mv.2; grind
  · show worth (tokOf s'.price) s.ranges ≤ (q.tokens : Rat)
    have h₀ : worth (tokOf s.pool.spot.price) s.ranges ≤ (s.pool.reserves.tokens : Rat) := g.token
    obtain ⟨_, _, p⟩ := parts
    unfold Moves at mv
    cases hs : o.sell <;> rw [hs] at mv p <;> simp only [Bool.false_eq_true, ite_false, ite_true] at mv p
    · have e := congrArg (fun n : Nat => (n : Rat)) p.2
      simp only [Rat.natCast_add] at e
      have := mv.2; grind
    · rw [p.1, Rat.natCast_add]; have := mv.1; rw [hs] at *; grind
  · show worth (dues (credit _ _ _ s.cells)) s.ranges ≤ (q.fees : Rat)
    have le := parts.1
    have c := dues_credit (rs := s.ranges) (q.fees - s.reserves.fees) (lamportsOf (lanesOf t s.pool o)) lanes
    have sum : ((lanesOf t s.pool o).map fun l => (q.fees - s.reserves.fees) * l.lamports / lamportsOf (lanesOf t s.pool o)).sum ≤ q.fees - s.reserves.fees := by
      rcases Nat.eq_zero_or_pos (lamportsOf (lanesOf t s.pool o)) with z | pos
      · rw [z]
        simp only [Nat.div_zero]
        have : ∀ l : List Lane, (l.map fun _ => 0).sum = 0 := fun l => by induction l <;> simp_all
        rw [this]; exact Nat.zero_le _
      · exact Nat.le_of_mul_le_mul_right (parts_le _ _ _ (Nat.le_refl _) pos) pos
    have sum := Rat.natCast_le_natCast.2 sum
    have le : s.reserves.fees ≤ q.fees := le
    have back := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel le)
    simp only [Rat.natCast_add] at back
    have := g.fees
    grind
  · exact Nat.le_trans g.kept parts.2.1
  · show (⟨q, ⟨s'.price, force s.ranges h', rank (credit _ _ _ s.cells) h' - 1⟩, (credit _ _ _ s.cells).map (tk s.ranges)⟩ : ClmmPool) = ⟨q, s', s.pool.ticks⟩
    rw [credit_rank, credit_tk, rank', ← liq]; rfl

/-! ### The acts on ranges keep it -/

theorem top_eq : top = 79228162514264337593543950335 := rfl

/-- A range `r` more, for `n₁` lamports and `n₂` tokens that cover what its liquidity is worth, and what it is owed put aside. -/
theorem mint_good_of {s : Ranged} (g : Good s) {r : Range} {n₁ n₂ : Nat} (above : bottom < r.lo) (some_ : r.lo < r.hi) (under : r.hi < top)
    (few : load (·.liq) s.ranges + r.liq < lim) (hs : solOf s.price r ≤ (n₁ : Rat)) (ht : tokOf s.price r ≤ (n₂ : Rat))
    (seen : r.seen = inside s.cells r.lo r.hi)
    (fits : s.reserves.lamports + s.reserves.fees + n₁ + r.lamports < lim ∧ s.reserves.tokens + s.reserves.withheld + n₂ + r.tokens < lim) :
    Good ⟨⟨s.reserves.lamports + n₁, s.reserves.tokens + n₂, s.reserves.fees + r.lamports, s.reserves.withheld + r.tokens⟩, s.price,
      below (putTick r.hi (putTick r.lo s.cells)) s.price, putTick r.hi (putTick r.lo s.cells), s.ranges ++ [r]⟩ := by
  have te := top_eq
  have he : high = 79228162514264337593543950336 := rfl
  have be : bottom = 1 := rfl
  have has : ∀ {z}, Has (putTick r.hi (putTick r.lo s.cells)) z ↔ z = r.hi ∨ z = r.lo ∨ Has s.cells z := by intro z; rw [put_has, put_has]
  have ins : ∀ a b, inside (putTick r.hi (putTick r.lo s.cells)) a b = inside s.cells a b := fun a b => by rw [inside_put, inside_put]
  have same : ∀ q, dues (putTick r.hi (putTick r.lo s.cells)) q = dues s.cells q := fun q => by unfold dues; rw [ins]
  have b₁ : bottom ≤ s.price := by have := g.at_.le; have := (g.up.has g.at_.there).1; omega
  have ndue : dues s.cells r = (r.lamports : Rat) := by
    unfold dues
    rw [seen, Nat.sub_self, Nat.mul_zero]
    have : ((0 : Nat) : Rat) = 0 := rfl
    grind
  refine ⟨put_up (by omega) (put_up (by omega) g.up (by omega)) (by omega),
    below_at (has.2 (.inr (.inr g.ends_.1))) b₁ (has.2 (.inr (.inr g.ends_.2))) g.under,
    ⟨has.2 (.inr (.inr g.ends_.1)), has.2 (.inr (.inr g.ends_.2))⟩, g.under, ⟨?_, ?_⟩, ?_, fun q m => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pool.sol, Half.held]; omega
  · simp only [Pool.token, Half.held]; omega
  · dsimp only; rw [load_append]; simp only [load]; omega
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨a, b, c, e⟩ := g.ends q m
      exact ⟨a, b, c, e.imp id fun e => ⟨has.2 (.inr (.inr e.1)), has.2 (.inr (.inr e.2))⟩⟩
    · rw [List.mem_singleton.1 m]
      exact ⟨above, some_, under, .inr ⟨has.2 (.inr (.inl rfl)), has.2 (.inl rfl)⟩⟩
  · dsimp only
    rw [worth_append, Rat.natCast_add]
    have := g.sol
    simp only [worth]; grind
  · dsimp only
    rw [worth_append, Rat.natCast_add]
    have := g.token
    simp only [worth]; grind
  · dsimp only
    rw [worth_append, Rat.natCast_add, worth_congr fun q _ => same q]
    have := g.fees
    simp only [worth]
    rw [same, ndue]; grind
  · dsimp only
    rw [load_append]
    have := g.kept
    simp only [load]; omega

theorem mint_good {s : Ranged} (g : Good s) {owner lo hi liq x y : Nat} (above : bottom < lo) (some_ : lo < hi) (under : hi < top)
    (few : load (·.liq) s.ranges + liq < lim) (enough : (needs liq lo hi s.price).1 ≤ x ∧ (needs liq lo hi s.price).2 ≤ y)
    (fits : s.reserves.sol.held + x < lim ∧ s.reserves.token.held + y < lim) : Good (s.mint owner lo hi liq x y) := by
  have at_ : lo ≤ max lo (min s.price hi) ∧ max lo (min s.price hi) ≤ hi := by omega
  have be : bottom = 1 := rfl
  have h₁ := need_takes (sell := false) (L := liq) (cur := lo) (t := max lo (min s.price hi)) (by omega) (by simp only [Bool.false_eq_true, ite_false]; exact at_.1)
  have h₂ := need_takes (sell := true) (L := liq) (cur := hi) (t := max lo (min s.price hi)) (by omega) (by simp only [ite_true]; exact at_.2)
  simp only [Takes, need, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
  have n₁ : deltaB true liq lo (max lo (min s.price hi)) = (needs liq lo hi s.price).1 := by simp only [needs]
  have n₂ : deltaA true liq (max lo (min s.price hi)) hi = (needs liq lo hi s.price).2 := by simp only [needs]
  rw [n₁] at h₁
  rw [n₂] at h₂
  unfold Ranged.mint
  generalize needs liq lo hi s.price = n at *
  dsimp only
  simp only [Pool.sol, Pool.token, Half.held] at fits
  refine mint_good_of g (r := ⟨owner, lo, hi, liq, inside (putTick hi (putTick lo s.cells)) lo hi, x - n.1, y - n.2⟩) above some_ under few ?_ ?_
    (by dsimp only; rw [inside_put, inside_put]) ⟨by dsimp only; omega, by dsimp only; omega⟩
  · have e : solOf s.price ⟨owner, lo, hi, liq, inside (putTick hi (putTick lo s.cells)) lo hi, x - n.1, y - n.2⟩ =
        (liq : Rat) * ((((max lo (min s.price hi) : Nat) : Rat) - (lo : Rat)) / (Q : Rat)) := by simp only [solOf, Range.part]; grind
    rw [e]; exact h₁
  · have e : tokOf s.price ⟨owner, lo, hi, liq, inside (putTick hi (putTick lo s.cells)) lo hi, x - n.1, y - n.2⟩ =
        (liq : Rat) * ((Q : Rat) * (((max lo (min s.price hi) : Nat) : Rat)⁻¹ - (hi : Rat)⁻¹)) := by simp only [tokOf, Range.part]
    rw [e]; exact h₂

theorem keeps_end {rs : List Range} {r : Range} (m : r ∈ rs) (pos : r.liq ≠ 0) : keeps rs r.lo = true ∧ keeps rs r.hi = true := by
  unfold keeps
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact ⟨.inr ⟨r, m, by omega, .inl rfl⟩, .inr ⟨r, m, by omega, .inr rfl⟩⟩

/-- What is worth as much as before of the ranges that stay. -/
theorem tidy_inside {cs : List Cell} {rs : List Range} {r : Range} (u : Up 0 cs) (m : r ∈ rs) (e : Ends cs r) (nz : r.liq ≠ 0) :
    inside (tidy (keeps rs) cs) r.lo r.hi = inside cs r.lo r.hi := by
  obtain ⟨kl, kh⟩ := keeps_end m nz
  rcases e.ticks with z | ⟨a, b⟩
  · exact absurd z nz
  · cases cs with
    | nil => rfl
    | cons c cs =>
      have side : ∀ {x}, Has (c :: cs) x → keeps rs x = true → x ≤ c.price ∨ (Has cs x ∧ keeps rs x = true) := fun h k => by
        rcases has_cons.1 h with e | h
        · exact .inl (by omega)
        · exact .inr ⟨h, k⟩
      exact inside_tidyFrom u (side a kl) (side b kh)

theorem tidy_has {cs : List Cell} {rs : List Range} {x : Nat} (k : keeps rs x = true) (h : Has cs x) : Has (tidy (keeps rs) cs) x := by
  cases cs with
  | nil => exact h
  | cons c cs => exact tidyFrom_has k h

theorem tidy_up {cs : List Cell} {rs : List Range} (u : Up 0 cs) : Up 0 (tidy (keeps rs) cs) := by
  cases cs with
  | nil => exact u
  | cons c cs => exact tidyFrom_up u

theorem dues_zero {cs : List Cell} {r : Range} (z : r.liq = 0) : dues cs r = (r.lamports : Rat) := by
  unfold dues
  rw [z, Nat.zero_mul]
  have : ((0 : Nat) : Rat) = 0 := rfl
  grind

/-- What liquidity that is taken out comes to is there. -/
theorem comes_le {s : Ranged} (g : Good s) {l m : List Range} {r : Range} {d : Nat} (there : s.ranges = l ++ r :: m) (le : d ≤ r.liq) :
    (comes d r.lo r.hi s.price).1 ≤ s.reserves.lamports ∧ (comes d r.lo r.hi s.price).2 ≤ s.reserves.tokens := by
  have at_ : ∀ q ∈ s.ranges, q.lo ≤ q.hi ∧ 0 < q.lo := fun q h => by have e := g.ends q h; have := e.lo; have := e.some_; omega
  have mr : r ∈ s.ranges := by rw [there]; exact List.mem_append_right _ List.mem_cons_self
  have ml : ∀ q ∈ l, q ∈ s.ranges := fun q h => by rw [there]; exact List.mem_append_left _ h
  have mm : ∀ q ∈ m, q ∈ s.ranges := fun q h => by rw [there]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have h₁ := solOf_split (p := s.price) (at_ r mr).1 le { r with liq := r.liq - d } ⟨rfl, rfl, rfl⟩
  have h₂ := tokOf_split (p := s.price) (at_ r mr).2 (at_ r mr).1 le { r with liq := r.liq - d } ⟨rfl, rfl, rfl⟩
  have z₁ := solOf_nonneg (r := { r with liq := r.liq - d }) s.price (at_ r mr).1
  have z₂ := tokOf_nonneg (r := { r with liq := r.liq - d }) s.price (at_ r mr).2 (at_ r mr).1
  have a₁ := worth_nonneg (l := l) fun q h => solOf_nonneg s.price (at_ q (ml q h)).1
  have a₂ := worth_nonneg (l := m) fun q h => solOf_nonneg s.price (at_ q (mm q h)).1
  have b₁ := worth_nonneg (l := l) fun q h => tokOf_nonneg s.price (at_ q (ml q h)).2 (at_ q (ml q h)).1
  have b₂ := worth_nonneg (l := m) fun q h => tokOf_nonneg s.price (at_ q (mm q h)).2 (at_ q (mm q h)).1
  have s₁ := g.sol
  have s₂ := g.token
  rw [there, worth_split] at s₁ s₂
  constructor <;> refine Rat.natCast_le_natCast.1 ?_ <;> grind

/-- A range `r` that becomes `r'`, with `c₁` lamports and `c₂` tokens less in its liquidity and as much more put aside for it. -/
theorem burn_good_of {s : Ranged} (g : Good s) {l m : List Range} {r r' : Range} {c₁ c₂ : Nat} (there : s.ranges = l ++ r :: m)
    (lo : r'.lo = r.lo) (hi : r'.hi = r.hi) (less : r'.liq ≤ r.liq) (h₁ : c₁ ≤ s.reserves.lamports) (h₂ : c₂ ≤ s.reserves.tokens)
    (hs : solOf s.price r' + (c₁ : Rat) ≤ solOf s.price r) (ht : tokOf s.price r' + (c₂ : Rat) ≤ tokOf s.price r)
    (hd : dues s.cells r' ≤ dues s.cells r + (c₁ : Rat)) (hk : r'.tokens = r.tokens + c₂) :
    Good ⟨⟨s.reserves.lamports - c₁, s.reserves.tokens - c₂, s.reserves.fees + c₁, s.reserves.withheld + c₂⟩, s.price,
      below (tidy (keeps (l ++ r' :: m)) s.cells) s.price, tidy (keeps (l ++ r' :: m)) s.cells, l ++ r' :: m⟩ := by
  have mr : r ∈ s.ranges := by rw [there]; exact List.mem_append_right _ List.mem_cons_self
  have er := g.ends r mr
  have old : ∀ q ∈ l ++ r' :: m, q = r' ∨ q ∈ s.ranges := fun q h => by
    rcases List.mem_append.1 h with h | h
    · exact .inr (there ▸ List.mem_append_left _ h)
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr (there ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have ends' : ∀ q ∈ l ++ r' :: m, Ends s.cells q := fun q h => by
    rcases old q h with rfl | h
    · obtain ⟨a, b, c, e⟩ := er
      refine ⟨by rw [lo]; exact a, by rw [lo, hi]; exact b, by rw [hi]; exact c, ?_⟩
      rcases e with z | t
      · exact .inl (by omega)
      · rw [lo, hi]; exact .inr t
    · exact g.ends q h
  have dues_ : ∀ q ∈ l ++ r' :: m, dues (tidy (keeps (l ++ r' :: m)) s.cells) q = dues s.cells q := fun q h => by
    by_cases z : q.liq = 0
    · rw [dues_zero z, dues_zero z]
    · unfold dues; rw [tidy_inside g.up h (ends' q h) z]
  have hb : Has (tidy (keeps (l ++ r' :: m)) s.cells) bottom := tidy_has (by simp [keeps]) g.ends_.1
  have ht' : Has (tidy (keeps (l ++ r' :: m)) s.cells) top := tidy_has (by simp [keeps]) g.ends_.2
  have be : bottom = 1 := rfl
  have b₁ : bottom ≤ s.price := by have := g.at_.le; have := (g.up.has g.at_.there).1; omega
  have r₁ := g.reserves.sol
  have r₂ := g.reserves.token
  simp only [Pool.sol, Pool.token, Half.held] at r₁ r₂
  have back₁ := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel h₁)
  have back₂ := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel h₂)
  simp only [Rat.natCast_add] at back₁ back₂
  refine ⟨tidy_up g.up, below_at hb b₁ ht' g.under, ⟨hb, ht'⟩, g.under, ⟨?_, ?_⟩, ?_, fun q h => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pool.sol, Half.held]; omega
  · simp only [Pool.token, Half.held]; omega
  · have := g.few
    rw [there, load_append] at this
    dsimp only
    rw [load_append]
    simp only [load] at *; omega
  · obtain ⟨a, b, c, e⟩ := ends' q h
    refine ⟨a, b, c, ?_⟩
    by_cases z : q.liq = 0
    · exact .inl z
    · obtain ⟨kl, kh⟩ := keeps_end h z
      rcases e with e | e
      · exact absurd e z
      · exact .inr ⟨tidy_has kl e.1, tidy_has kh e.2⟩
  · have k := g.sol
    rw [there, worth_split] at k
    dsimp only
    rw [worth_split]
    grind
  · have k := g.token
    rw [there, worth_split] at k
    dsimp only
    rw [worth_split]
    grind
  · have k := g.fees
    rw [there, worth_split] at k
    dsimp only
    rw [worth_congr dues_, worth_split, Rat.natCast_add]
    grind
  · have k := g.kept
    rw [there, load_append] at k
    dsimp only
    rw [load_append]
    simp only [load] at *; omega

theorem burn_good {s : Ranged} (g : Good s) {l m : List Range} {r : Range} {d : Nat} (there : s.ranges = l ++ r :: m) (le : d ≤ r.liq) :
    Good (s.burn l r m d) := by
  have er := g.ends r (by rw [there]; exact List.mem_append_right _ List.mem_cons_self)
  have pos : 0 < r.lo := by have := er.lo; omega
  have some_ := Nat.le_of_lt er.some_
  obtain ⟨c₁, c₂⟩ := comes_le g there le
  have h₁ := solOf_split (p := s.price) some_ le (burnt s.cells s.price d r) ⟨rfl, rfl, rfl⟩
  have h₂ := tokOf_split (p := s.price) pos some_ le (burnt s.cells s.price d r) ⟨rfl, rfl, rfl⟩
  have e : dues s.cells (burnt s.cells s.price d r) = ((r.lamports + (comes d r.lo r.hi s.price).1 + earned s.cells r : Nat) : Rat) := by
    simp only [dues, burnt, Nat.sub_self, Nat.mul_zero]
    have : ((0 : Nat) : Rat) = 0 := rfl
    grind
  have f : ((earned s.cells r : Nat) : Rat) + (r.lamports : Rat) ≤ dues s.cells r := by
    have := rat_floor (a := r.liq * (inside s.cells r.lo r.hi - r.seen)) Q_pos
    simp only [dues, earned]; grind
  have h₃ : dues s.cells (burnt s.cells s.price d r) ≤ dues s.cells r + ((comes d r.lo r.hi s.price).1 : Rat) := by
    rw [e, Rat.natCast_add, Rat.natCast_add]; grind
  have t : (burnt s.cells s.price d r).tokens = r.tokens + (comes d r.lo r.hi s.price).2 := rfl
  unfold Ranged.burn
  dsimp only
  exact burn_good_of g there rfl rfl (Nat.sub_le _ _) c₁ c₂ h₁ h₂ h₃ t

/-- What a range is owed was put aside. -/
theorem owed_le {s : Ranged} (g : Good s) {l m : List Range} {r : Range} (there : s.ranges = l ++ r :: m) :
    r.lamports ≤ s.reserves.fees ∧ r.tokens ≤ s.reserves.withheld := by
  have k := g.fees
  have k' := g.kept
  rw [there, worth_split] at k
  rw [there, load_append] at k'
  have a := worth_nonneg (l := l) fun q _ => dues_nonneg s.cells q
  have b := worth_nonneg (l := m) fun q _ => dues_nonneg s.cells q
  have c := rat_div_nonneg (r.liq * (inside s.cells r.lo r.hi - r.seen)) Q
  refine ⟨Rat.natCast_le_natCast.1 ?_, by simp only [load] at k'; omega⟩
  unfold dues at k a b
  grind

theorem collect_good {s : Ranged} (g : Good s) {l m : List Range} {r : Range} (there : s.ranges = l ++ r :: m) : Good (s.collect l r m) := by
  obtain ⟨o₁, o₂⟩ := owed_le g there
  have mr : r ∈ s.ranges := by rw [there]; exact List.mem_append_right _ List.mem_cons_self
  have wsol : ∀ p, worth (solOf p) (left_ r) = solOf p r := fun p => by
    unfold left_
    split
    · rename_i z
      have : (r.liq : Rat) = 0 := by rw [z]; rfl
      unfold solOf; rw [this]; simp only [worth]; grind
    · simp only [worth]; show solOf p r + 0 = _; grind
  have wtok : ∀ p, worth (tokOf p) (left_ r) = tokOf p r := fun p => by
    unfold left_
    split
    · rename_i z
      have : (r.liq : Rat) = 0 := by rw [z]; rfl
      unfold tokOf; rw [this]; simp only [worth]; grind
    · simp only [worth]; show tokOf p r + 0 = _; grind
  have wdue : worth (dues s.cells) (left_ r) + (r.lamports : Rat) = dues s.cells r := by
    unfold left_
    split
    · rename_i z
      rw [dues_zero z]; simp only [worth]; grind
    · simp only [worth]
      have : ((0 : Nat) : Rat) = 0 := rfl
      show ((((r.liq * (inside s.cells r.lo r.hi - r.seen) : Nat) : Rat) / (Q : Rat) + ((0 : Nat) : Rat)) + 0) + (r.lamports : Rat) = _
      unfold dues; grind
  have wtk : load (·.tokens) (left_ r) = 0 := by unfold left_; split <;> rfl
  have wlq : load (·.liq) (left_ r) = r.liq := by
    unfold left_; split
    · rename_i z; rw [z]; rfl
    · rfl
  have wfc : ∀ h, load (fun q => if q.lo ≤ h ∧ h < q.hi then q.liq else 0) (left_ r) = if r.lo ≤ h ∧ h < r.hi then r.liq else 0 := fun h => by
    unfold left_; split
    · rename_i z; rw [z]; simp [load]
    · rfl
  have res := g.reserves
  refine ⟨g.up, g.at_, g.ends_, g.under, ⟨?_, ?_⟩, ?_, fun q h => ?_, ?_, ?_, ?_, ?_⟩
  · have := res.sol
    simp only [Ranged.collect, Pool.sol, Half.held] at this ⊢; omega
  · have := res.token
    simp only [Ranged.collect, Pool.token, Half.held] at this ⊢; omega
  · have := g.few
    rw [there, load_append] at this
    show load (·.liq) (l ++ left_ r ++ m) < lim
    rw [load_append, load_append, wlq]
    simp only [load] at this; omega
  · have h : q ∈ l ++ left_ r ++ m := h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact g.ends q (there ▸ List.mem_append_left _ h)
      · unfold left_ at h
        split at h
        · cases h
        · rw [List.mem_singleton.1 h]
          obtain ⟨a, b, c, e⟩ := g.ends r mr
          exact ⟨a, b, c, e⟩
    · exact g.ends q (there ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · have k := g.sol
    rw [there, worth_split] at k
    show worth (solOf s.price) (l ++ left_ r ++ m) ≤ (s.reserves.lamports : Rat)
    rw [worth_append, worth_append, wsol]; grind
  · have k := g.token
    rw [there, worth_split] at k
    show worth (tokOf s.price) (l ++ left_ r ++ m) ≤ (s.reserves.tokens : Rat)
    rw [worth_append, worth_append, wtok]; grind
  · have k := g.fees
    rw [there, worth_split] at k
    show worth (dues s.cells) (l ++ left_ r ++ m) ≤ ((s.reserves.fees - r.lamports : Nat) : Rat)
    rw [worth_append, worth_append]
    have back := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel o₁)
    simp only [Rat.natCast_add] at back
    grind
  · have k := g.kept
    rw [there, load_append] at k
    show load (·.tokens) (l ++ left_ r ++ m) ≤ s.reserves.withheld - r.tokens
    rw [load_append, load_append, wtk]
    simp only [load] at k; omega

/-! ## Runs -/

theorem Step.good {t : Terms} (ht : t.Ok) {s u : Ranged} {a : Int × Int} (h : Step t s a u) (g : Good s) : Good u := by
  cases h with
  | trade o live => exact (trade_keeps ht g live o).1
  | mint owner lo hi liq x y above some_ under _ _ _ few enough fits => exact mint_good g above some_ under few enough fits
  | burn l m r d there le => exact burn_good g there le
  | collect l m r there => exact collect_good g there

/-- **After any run every range is covered**, all of them at once: by the lamports and tokens beside the fees what their liquidity is worth, and
by the rest their fees and what was put aside for them. -/
theorem Runs.good {t : Terms} (ht : t.Ok) {s u : Ranged} {a : Int × Int} (h : Runs t s a u) (g : Good s) : Good u := by
  induction h with
  | refl => exact g
  | step _ k ih => exact k.good ht ih

/-- What an act moves is what the account's balances change by. -/
theorem Step.moves {t : Terms} (ht : t.Ok) {s u : Ranged} {a : Int × Int} (h : Step t s a u) (g : Good s) :
    (u.reserves.sol.held : Int) = s.reserves.sol.held + a.1 ∧ (u.reserves.token.held : Int) = s.reserves.token.held + a.2 := by
  cases h with
  | trade o live =>
    obtain ⟨_, _, e, p⟩ := trade_keeps ht g live o
    have m := fill_moves ht s.pool o
    rw [← e, ← p] at m
    have a : ((s.trade t o).1.reserves.sol.held : Int) = s.reserves.sol.held - (gained o.sell o.amount (s.trade t o).2).1 := m.1
    have b : ((s.trade t o).1.reserves.token.held : Int) = s.reserves.token.held - (gained o.sell o.amount (s.trade t o).2).2 := m.2
    exact ⟨by rw [a]; exact Int.sub_eq_add_neg, by rw [b]; exact Int.sub_eq_add_neg⟩
  | mint owner lo hi liq x y _ _ _ _ _ _ _ enough _ =>
    simp only [Ranged.mint, Pool.sol, Pool.token, Half.held]; omega
  | burn l m r d there le =>
    obtain ⟨a, b⟩ := comes_le g there le
    simp only [Ranged.burn, Pool.sol, Pool.token, Half.held]; omega
  | collect l m r there =>
    obtain ⟨a, b⟩ := owed_le g there
    simp only [Ranged.collect, Pool.sol, Pool.token, Half.held]; omega

/-- **The account has what the acts moved into it**, and nothing is made. -/
theorem port_is_moves {t : Terms} (ht : t.Ok) {s u : Ranged} {a : Int × Int} (h : Runs t s a u) (g : Good s) :
    (u.reserves.sol.held : Int) = s.reserves.sol.held + a.1 ∧ (u.reserves.token.held : Int) = s.reserves.token.held + a.2 := by
  induction h with
  | refl => exact ⟨by simp, by simp⟩
  | step h k ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨c, d⟩ := k.moves ht (h.good ht g)
    exact ⟨by rw [c, a]; omega, by rw [d, b]; omega⟩

/-- What a range comes to at the price: its liquidity there, its fees, and what was put aside for it. -/
def Range.all (s : Ranged) (r : Range) : Nat × Nat :=
  (r.lamports + (comes r.liq r.lo r.hi s.price).1 + earned s.cells r, r.tokens + (comes r.liq r.lo r.hi s.price).2)

/-- **Every range can leave**, after any run and whatever the others did: two acts of its owner, which ask nothing of anybody, take out all it
comes to. The account has that much, and the others are where they were. -/
theorem every_range_leaves {t : Terms} (ht : t.Ok) {p : Nat} (lo : bottom ≤ p) (hi : p < top) {s : Ranged} {a : Int × Int}
    (h : Runs t (start p) a s) {r : Range} (there : r ∈ s.ranges) :
    ∃ l m u v, s.ranges = l ++ r :: m ∧ Step t s (0, 0) u ∧ Step t u (-((r.all s).1 : Int), -((r.all s).2 : Int)) v ∧ v.ranges = l ++ m ∧
      v.reserves.sol.held + (r.all s).1 = s.reserves.sol.held ∧ v.reserves.token.held + (r.all s).2 = s.reserves.token.held := by
  have g := h.good ht (start_good lo hi)
  obtain ⟨l, m, e⟩ := List.append_of_mem there
  have first : Step t s (0, 0) (s.burn l r m r.liq) := .burn s l m r r.liq e (Nat.le_refl _)
  have second : Step t (s.burn l r m r.liq) (-((burnt s.cells s.price r.liq r).lamports : Int), -((burnt s.cells s.price r.liq r).tokens : Int))
    ((s.burn l r m r.liq).collect l (burnt s.cells s.price r.liq r) m) := .collect _ l m _ rfl
  have m₁ := first.moves ht g
  have m₂ := second.moves ht (first.good ht g)
  refine ⟨l, m, _, _, e, first, second, ?_, ?_, ?_⟩
  · show l ++ left_ (burnt s.cells s.price r.liq r) ++ m = l ++ m
    have : (burnt s.cells s.price r.liq r).liq = 0 := Nat.sub_self _
    unfold left_; rw [ite_eq_left this, List.append_nil]
  · have a := m₁.1; have b := m₂.1
    have : ((burnt s.cells s.price r.liq r).lamports : Int) = ((r.all s).1 : Int) := rfl
    omega
  · have a := m₁.2; have b := m₂.2
    have : ((burnt s.cells s.price r.liq r).tokens : Int) = ((r.all s).2 : Int) := rfl
    omega

/-! ### Who has a place -/

/-- What liquidity between two prices comes to now, in lamports. -/
def Ranged.value (s : Ranged) (liq lo hi : Nat) : Nat := (comes liq lo hi s.price).1 + s.price * s.price * (comes liq lo hi s.price).2 / (Q * Q)

/-- The ranges have their places. -/
structure Seated (rs : List Range) : Prop where
  few : crowd rs ≤ mostRanges
  small : ∀ r ∈ rs, r.liq < mostLiquidity

/-- Burning part of a range or clearing its dues can only decrease its load. -/
theorem Seated.replace {l m : List Range} {r q : Range} (h : Seated (l ++ r :: m)) (le : q.liq ≤ r.liq) :
    Seated (l ++ q :: m) := by
  have k := h.few
  rw [crowd_append, crowd] at k
  refine ⟨?_, fun x hx => ?_⟩
  · rw [crowd_append, crowd]
    split <;> split at k <;> omega
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.small x (List.mem_append_left _ hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.lt_of_le_of_lt le (h.small r (List.mem_append_right _ List.mem_cons_self))
      · exact h.small x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))

/-- Every mint needs a free place and fits the individual limit. A trade leaves all
ranges intact. Burns and collections can release places but cannot take new ones. -/
theorem Step.seated {t : Terms} {s u : Ranged} {a : Int × Int} (h : Step t s a u) (g : Seated s.ranges) : Seated u.ranges := by
  cases h with
  | trade o live =>
    simp only [Ranged.trade]
    split <;> exact g
  | mint owner lo hi liq x y _ _ _ _ free small =>
    unfold Ranged.mint
    dsimp only
    refine ⟨?_, fun q hq => ?_⟩
    · rw [crowd_append]; simp only [crowd]; split <;> omega
    · rcases List.mem_append.1 hq with hq | hq
      · exact g.small q hq
      · rw [List.mem_singleton.1 hq]; exact small
  | burn l m r d there le =>
    rw [there] at g
    exact g.replace (q := burnt s.cells s.price d r) (Nat.sub_le _ _)
  | collect l m r there =>
    rw [there] at g
    show Seated (l ++ left_ r ++ m)
    unfold left_
    split
    · rw [List.append_nil]
      have k := g.few
      rw [crowd_append, crowd] at k
      refine ⟨by rw [crowd_append]; omega, fun q hq => g.small q ?_⟩
      exact (List.mem_append.1 hq).elim (List.mem_append_left _) fun hm => List.mem_append_right _ (List.mem_cons_of_mem _ hm)
    · rw [List.append_assoc, List.singleton_append]
      exact g.replace (Nat.le_refl _)

/-- Both limits hold after every history from an empty pool. -/
theorem Runs.seated {t : Terms} {p : Nat} {u : Ranged} {a : Int × Int} (h : Runs t (start p) a u) : Seated u.ranges := by
  induction h with
  | refl => exact ⟨Nat.zero_le _, fun _ m => absurd m List.not_mem_nil⟩
  | step _ k ih => exact k.seated ih

/-- So their liquidity together has room below the limit of amounts, whatever each has. -/
theorem crowd_load : ∀ {rs : List Range}, (∀ r ∈ rs, r.liq < mostLiquidity) → load (·.liq) rs ≤ crowd rs * (mostLiquidity - 1)
  | [], _ => Nat.zero_le _
  | r :: l, h => by
    have := h r List.mem_cons_self
    have := crowd_load (rs := l) fun x m => h x (List.mem_cons_of_mem _ m)
    simp only [load, crowd]
    split
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [Nat.zero_add]; omega

/-- A new range, and before it, where all places are taken, one with less leaves its place to it. -/
inductive Enter (t : Terms) (s : Ranged) (owner lo hi liq x y : Nat) : Ranged → Prop
  | room (free : crowd s.ranges < mostRanges) (h : Step t s (x, y) (s.mint owner lo hi liq x y)) : Enter t s owner lo hi liq x y (s.mint owner lo hi liq x y)
  | place (l m : List Range) (r : Range) (there : s.ranges = l ++ r :: m) (less : s.value r.liq r.lo r.hi < s.value liq lo hi) (out : Step t s (0, 0) (s.burn l r m r.liq))
      (h : Step t (s.burn l r m r.liq) (x, y) ((s.burn l r m r.liq).mint owner lo hi liq x y)) : Enter t s owner lo hi liq x y ((s.burn l r m r.liq).mint owner lo hi liq x y)

/-- **There is a place for whoever brings more.** After any run, whatever ranges strangers made: a range with something between two prices, less liquidity than the most of one, and enough paid in, comes in,
unless every place is had by a range that is worth as much at the price or more. The places are as many as before, and whoever left one is owed all that its range came to (`burnt`), covered like
everybody's (`Runs.good`). -/
theorem a_place_for_more {t : Terms} (ht : t.Ok) {p : Nat} (lo_ : bottom ≤ p) (hi_ : p < top) {s : Ranged} {a : Int × Int} (h : Runs t (start p) a s)
    {owner lo hi liq x y : Nat} (above : bottom < lo) (some_ : lo < hi) (under : hi < top) (pos : 0 < liq) (small : liq < mostLiquidity)
    (enough : (needs liq lo hi s.price).1 ≤ x ∧ (needs liq lo hi s.price).2 ≤ y) (fits : s.reserves.sol.held + x < lim ∧ s.reserves.token.held + y < lim)
    (brings : crowd s.ranges < mostRanges ∨ ∃ r ∈ s.ranges, 0 < r.liq ∧ s.value r.liq r.lo r.hi < s.value liq lo hi) :
    ∃ u, Enter t s owner lo hi liq x y u ∧ Seated u.ranges ∧ ∃ r ∈ u.ranges, r.owner = owner ∧ r.liq = liq ∧ r.lo = lo ∧ r.hi = hi := by
  have g := h.good ht (start_good lo_ hi_)
  have seats := h.seated
  have sum : ∀ {rs : List Range}, (∀ r ∈ rs, r.liq < mostLiquidity) → crowd rs < mostRanges → load (·.liq) rs + liq < lim := fun {rs} sm fw => by
    have k := crowd_load sm
    have k' : crowd rs * (mostLiquidity - 1) ≤ (mostRanges - 1) * (mostLiquidity - 1) := Nat.mul_le_mul_right _ (by omega)
    have e : (mostRanges - 1) * (mostLiquidity - 1) + mostLiquidity ≤ lim := by decide
    omega
  have seated : ∀ {rs : List Range} (n : Range), n.liq = liq → (∀ r ∈ rs, r.liq < mostLiquidity) → crowd rs < mostRanges → Seated (rs ++ [n]) := fun {rs} n e sm fw => by
    refine ⟨?_, fun r m => ?_⟩
    · rw [crowd_append]; simp only [crowd]; split <;> omega
    · rcases List.mem_append.1 m with m | m
      · exact sm r m
      · rw [List.mem_singleton.1 m, e]; exact small
  by_cases free : crowd s.ranges < mostRanges
  · exact ⟨_, .room free (.mint s owner lo hi liq x y above some_ under pos free small (sum seats.small free) enough fits), seated _ rfl seats.small free,
      _, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl, rfl⟩
  · obtain ⟨r, m, has, less⟩ := brings.resolve_left free
    obtain ⟨l, n, there⟩ := List.append_of_mem m
    have out : Step t s (0, 0) (s.burn l r n r.liq) := .burn s l n r r.liq there (Nat.le_refl _)
    have still := out.moves ht g
    have gone : (burnt s.cells s.price r.liq r).liq = 0 := Nat.sub_self _
    have sm : ∀ q ∈ (s.burn l r n r.liq).ranges, q.liq < mostLiquidity := fun q hq => by
      have hq : q ∈ l ++ burnt s.cells s.price r.liq r :: n := hq
      rcases List.mem_append.1 hq with hq | hq
      · exact seats.small q (there ▸ List.mem_append_left _ hq)
      · rcases List.mem_cons.1 hq with rfl | hq
        · rw [gone]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) small
        · exact seats.small q (there ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have fw : crowd (s.burn l r n r.liq).ranges < mostRanges := by
      have k := seats.few
      rw [there, crowd_append] at k
      show crowd (l ++ burnt s.cells s.price r.liq r :: n) < mostRanges
      rw [crowd_append]
      simp only [crowd, ite_eq_left has] at k
      simp only [crowd, gone, Nat.lt_irrefl, ite_false]; omega
    refine ⟨_, .place l n r there less out (.mint _ owner lo hi liq x y above some_ under pos fw small (sum sm fw) enough ⟨?_, ?_⟩), seated _ rfl sm fw,
      _, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl, rfl⟩
    · have := still.1; have := fits.1; omega
    · have := still.2; have := fits.2; omega

/-- **A batch of orders does to the ranges' pool what the pool's proof says**: `runs` of the venue that `clmm_batch_fills` speaks of. -/
theorem trades_pool {t : Terms} (ht : t.Ok) : ∀ (os : List ClmmOrder) {s : Ranged}, Good s → s.Live →
    Good (s.trades t os).1 ∧ (s.trades t os).1.Live ∧ ((clmm t ht).runs s.pool os).1 = (s.trades t os).1.pool ∧
      ((clmm t ht).runs s.pool os).2.map (·.2) = (s.trades t os).2
  | [], _, g, live => ⟨g, live, rfl, rfl⟩
  | o :: os, s, g, live => by
    obtain ⟨g', live', e, p⟩ := trade_keeps ht g live o
    obtain ⟨a, b, c, d⟩ := trades_pool ht os g' live'
    have st : (clmm t ht).step s.pool o = fill t s.pool o := rfl
    simp only [Venue.runs, Ranged.trades, st, ← e, ← p, List.map_cons]
    exact ⟨a, b, c, by rw [d]⟩

theorem trades_pool_of_check {t : Terms} (ht : t.Ok) (os : List ClmmOrder) {s : Ranged}
    (g : Good s) (live : checkRangedLive s = true) :
    Good (s.trades t os).1 ∧ (s.trades t os).1.Live ∧ ((clmm t ht).runs s.pool os).1 = (s.trades t os).1.pool ∧
      ((clmm t ht).runs s.pool os).2.map (·.2) = (s.trades t os).2 :=
  trades_pool ht os g (checkRangedLive_ok live)

/-! ## A run -/

namespace RangeExample

def terms : Terms := ⟨⟨30, lim⟩, ⟨100, 5000⟩⟩

/-- Two ranges about a price of one, the second inside the first. -/
def two_ : Ranged := ((start 18446744073709551616).mint 1 18262276632972456099 18631211514446647132 1000000000 20000000 20000000).mint 2
  18354510353341003857 18538977794078099374 2000000000 20000000 20000000

theorem two_pool : two_.pool.spot = ⟨18446744073709551616, 3000000000, 2⟩ ∧ two_.ranges.map (fun r => (r.lamports, r.tokens)) =
    [(9999999, 10099009), (9999999, 10049751)] ∧ two_.pool.ticks.map (·.net) = [0, 1000000000, 2000000000, -2000000000, -1000000000, 0] := by kernel_decide

/-- A real mint is admitted. A mint at the individual limit is unreachable
even where the aggregate load would still fit. -/
#tooth tooth_mint_capacity :
    let p := 18446744073709551616
    let s := start p
    let lo := 18262276632972456099
    let hi := 18631211514446647132
    (Step terms s (20000000, 20000000) (s.mint 1 lo hi 1000000000 20000000 20000000)) ∧
    mostLiquidity < lim ∧
    ∀ a x y, ¬ Runs terms s a (s.mint 1 lo hi mostLiquidity x y) := by
  intro p s lo hi
  refine ⟨.mint s 1 lo hi 1000000000 20000000 20000000 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro a x y h
    have k := h.seated.small _ (List.mem_append_right _ List.mem_cons_self)
    exact Nat.lt_irrefl mostLiquidity k

/-- A sale that goes on past the inner range, and what each has earned by it: the outer one in both lanes, the inner in one. -/
theorem sale : ((two_.trade terms ⟨true, 16000000, 1, none⟩).2 ≠ 0) ∧
    (two_.trade terms ⟨true, 16000000, 1, none⟩).1.ranges.map (earned (two_.trade terms ⟨true, 16000000, 1, none⟩).1.cells) = [17727, 29999] ∧
    (two_.trade terms ⟨true, 16000000, 1, none⟩).1.reserves.fees - two_.reserves.fees = 47729 := by kernel_decide

/-- **By a tick that stays when nobody ends there fees go astray, and by one that goes when somebody does.** With the tick between two ranges of like
liquidity taken out, since its net is zero, the lower would have the fees that were earned in the upper. -/
#tooth tooth_a_net_of_zero_is_not_nobody :
    let a : Range := ⟨1, 10, 20, 5, 0, 0, 0⟩
    let b : Range := ⟨2, 20, 30, 5, 0, 0, 0⟩
    let cs : List Cell := [⟨1, 0⟩, ⟨10, 0⟩, ⟨20, Q⟩, ⟨30, 0⟩, ⟨top, 0⟩]
    netAt [a, b] 20 = 0 ∧ (earned cs a, earned cs b) = (0, 5) ∧
      (earned (tidy (fun x => x != 20) cs) a, earned (tidy (fun x => x != 20) cs) b) = (5, 0) ∧ tidy (keeps [a, b]) cs = cs := by kernel_decide

end RangeExample

#assert_std_axioms start_good Good.pool_ok trade_keeps mint_good burn_good collect_good Runs.good port_is_moves fees_to_who_was_there dues_credit
  every_range_leaves Seated.replace Step.seated Runs.seated crowd_load a_place_for_more trades_pool checkRangedLive_ok trades_pool_of_check RangeExample.tooth_mint_capacity RangeExample.two_pool RangeExample.sale RangeExample.tooth_a_net_of_zero_is_not_nobody

end PanZk.Zkvm.ProofFission.Clmm
