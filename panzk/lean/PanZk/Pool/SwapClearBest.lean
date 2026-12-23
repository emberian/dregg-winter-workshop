-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.SwapClearSlabEmit

/-!
# A cleared batch leaves no trade undone

`SwapClear.ClearOk` says of each intent by itself that it is filled, or that the rate is not past its limit by more than `near` units. Here is
what follows of a batch as a whole. It is the argument of `Dsig.DarkCoord.DarkFbaSound` for an auction on a grid of ticks (weak duality with
one multiplier an order, `max 0 (value - price)`, and complementary slackness), for limits that are ratios of two amounts, with rounding.

* `no_two_left_cross`: no two intents of opposite directions, of both of which something is left, would trade with each other: had each asked
  for `near + 1` units more, their limits would not meet, but for what lies between the two rates.
* `no_batch_is_worth_more`: take any other fills of the same intents, each up to what its intent gives, paid out of what the others give and of
  what a pool adds that asks no less than the rate. What their owners gain over their limits is no more, at the batch's rate, than what they
  gain by this clearing, `near + 2` units an intent, and what lies between the two rates on what the second direction gives.
* `tooth_skipped_pair`: two intents that cross, both passed over, are in no clearing.
-/

namespace PanZk.Pool.SwapClear

set_option autoImplicit false

/-! ## What is left -/

/-- An intent and how much of it was not taken. An empty slot has none. -/
def Lot.rests : Lot → Option (Intent × Nat)
  | .empty => none
  | .passed i => some (i, i.amount.toNat)
  | .filled i take _ => some (i, i.amount.toNat - take.toNat)

theorem Each.of_right {A B : Type} {P : A → B → Prop} {b : B} : ∀ {l : List A} {m : List B}, Each P l m → b ∈ m → ∃ a ∈ l, P a b
  | _, _, .cons h t, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, h'⟩ := t.of_right hm; exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

/-- Where something is left, the rate is at the limit. -/
theorem rest_at_limit {p : Pair} {r : Rate} {near : Nat} {s : Slot} {f : Lot} (ok : LotOk p r near s f) {i : Intent} {n : Nat}
    (h : f.rests = some (i, n)) (pos : 0 < n) : r.pays i.gives i.amount.toNat ≤ i.least.toNat + near := by
  cases f with
  | empty => cases h
  | passed j => obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact ok.2.2
  | filled j take paid =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rcases ok.2.2.2.2.2 with e | e
    · subst e; omega
    · exact e

theorem pos_of {w : Word} (h : w ≠ 0#64) : 0 < w.toNat := Nat.pos_of_ne_zero fun e => h (BitVec.eq_of_toNat_eq e)

/-- A quotient that is at most `m` is of less than `m + 1` divisors. -/
theorem lt_of_div_le {x d m : Nat} (hd : 0 < d) (h : x / d ≤ m) : x < (m + 1) * d :=
  (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_of_le h)

/-- **No two intents are left that would trade with each other.** `i` gives the first asset and `j` the second. A trade between the two would
have to give `i` its `least` for its `amount` and `j` the same, which one price does when `i.least * j.least ≤ i.amount * j.amount`. Where the two
rates are inverse, `r.b * r.c = r.a * r.d`, those factors fall away (`no_two_left_cross_at_one_price`). -/
theorem no_two_left_cross {p : Pair} {r : Rate} {near : Nat} {da db : Border} {back : List Word} {slots : List Slot} {fs : List Lot}
    (ok : ClearOk p r near da db back slots fs) {f g : Lot} (hf : f ∈ fs) (hg : g ∈ fs) {i j : Intent} {m n : Nat} (hi : f.rests = some (i, m))
    (hj : g.rests = some (j, n)) (hm : 0 < m) (hn : 0 < n) (gi : i.gives = false) (gj : j.gives = true) :
    i.amount.toNat * j.amount.toNat * (r.b.toNat * r.c.toNat) < (i.least.toNat + near + 1) * (j.least.toNat + near + 1) * (r.a.toNat * r.d.toNat) := by
  obtain ⟨_, _, of⟩ := ok.each.of_right hf
  obtain ⟨_, _, og⟩ := ok.each.of_right hg
  have h₁ := rest_at_limit of hi hm
  have h₂ := rest_at_limit og hj hn
  have pa := pos_of ok.rate.1
  have pb := pos_of ok.rate.2
  simp only [Rate.pays, gi, gj, Bool.false_eq_true, ite_true, ite_false] at h₁ h₂
  have k₁ := lt_of_div_le pa h₁
  have k₂ := lt_of_div_le pb h₂
  generalize r.a.toNat = a at *
  generalize r.b.toNat = b at *
  generalize r.c.toNat = c at *
  generalize r.d.toNat = d at *
  generalize i.amount.toNat = x at *
  generalize j.amount.toNat = y at *
  generalize i.least.toNat + near + 1 = u at *
  generalize j.least.toNat + near + 1 = v at *
  have := Nat.mul_lt_mul'' k₁ k₂
  rwa [show x * b * (y * c) = x * y * (b * c) by grind, show u * a * (v * d) = u * v * (a * d) by grind] at this

theorem no_two_left_cross_at_one_price {p : Pair} {r : Rate} {near : Nat} {da db : Border} {back : List Word} {slots : List Slot} {fs : List Lot}
    (ok : ClearOk p r near da db back slots fs) (one : r.b.toNat * r.c.toNat = r.a.toNat * r.d.toNat) {f g : Lot} (hf : f ∈ fs) (hg : g ∈ fs)
    {i j : Intent} {m n : Nat} (hi : f.rests = some (i, m)) (hj : g.rests = some (j, n)) (hm : 0 < m) (hn : 0 < n) (gi : i.gives = false)
    (gj : j.gives = true) : i.amount.toNat * j.amount.toNat < (i.least.toNat + near + 1) * (j.least.toNat + near + 1) := by
  have := no_two_left_cross ok hf hg hi hj hm hn gi gj
  rw [one] at this
  exact Nat.lt_of_mul_lt_mul_right this

/-- Two intents that cross by more than `near` units, both passed over. -/
#tooth tooth_skipped_pair : ∀ {p : Pair} {r : Rate} {near : Nat} {da db : Border} {back : List Word} {slots : List Slot} {fs : List Lot}
    {i j : Intent}, i.gives = false → j.gives = true → 0 < i.amount.toNat → 0 < j.amount.toNat →
    (i.least.toNat + near + 1) * (j.least.toNat + near + 1) * (r.a.toNat * r.d.toNat) ≤ i.amount.toNat * j.amount.toNat * (r.b.toNat * r.c.toNat) →
    Lot.passed i ∈ fs → Lot.passed j ∈ fs → ¬ ClearOk p r near da db back slots fs := by
  intro p r near da db back slots fs i j gi gj pi pj cross mi mj ok
  have := no_two_left_cross ok mi mj (i := i) (j := j) rfl rfl pi pj gi gj
  omega

/-! ## No other fills are worth more

At the rate of the first direction, `r.a` units of the first asset are worth `r.b` of the second: so a unit of the first counts `r.b` and one of
the second `r.a` (`unit`). The second direction is paid less by what lies between the rates (`between`). An owner that gives `x` and is paid `y` gains, over its limit, `y` units of what it is paid in less `least / amount` of them for each
unit it gave. -/

/-- What a unit of an asset counts. -/
def Rate.unit (r : Rate) (b : Bool) : Rat := if b then (r.a.toNat : Rat) else (r.b.toNat : Rat)

/-- What an intent gives and is paid, in some fills. -/
structure Fill where
  intent : Intent
  gives : Rat
  paid : Rat

/-- What its owner gains over its limit, at the rate. -/
def Fill.gain (r : Rate) (f : Fill) : Rat :=
  (f.paid - (f.intent.least.toNat : Rat) / (f.intent.amount.toNat : Rat) * f.gives) * r.unit (!f.intent.gives)

def gains (r : Rate) : List Fill → Rat
  | [] => 0
  | f :: l => f.gain r + gains r l

/-- What the fills give of an asset, and are paid of it. -/
def putIn (b : Bool) : List Fill → Rat
  | [] => 0
  | f :: l => (if f.intent.gives = b then f.gives else 0) + putIn b l
def paidOut (b : Bool) : List Fill → Rat
  | [] => 0
  | f :: l => (if f.intent.gives = b then 0 else f.paid) + paidOut b l

/-- Other fills of the same intents: each gives up to its amount, and of each asset no more is paid than was given and the pool `adds`. A pool that
asks no less than the rate adds nothing, counted at the rate. -/
structure Feasible (r : Rate) (is : List Intent) (l : List Fill) (adds : Bool → Rat) : Prop where
  same : l.map (·.intent) = is
  box : ∀ f ∈ l, 0 ≤ f.gives ∧ f.gives ≤ (f.intent.amount.toNat : Rat)
  even : ∀ b, paidOut b l ≤ putIn b l + adds b
  dear : adds false * r.unit false + adds true * r.unit true ≤ 0

/-- What a unit an intent gives is worth to the others over its limit: the multiplier of its bound, when it is positive. -/
def Intent.over (r : Rate) (i : Intent) : Rat := r.unit i.gives - (i.least.toNat : Rat) / (i.amount.toNat : Rat) * r.unit (!i.gives)
def Intent.dual (r : Rate) (i : Intent) : Rat := if 0 ≤ i.over r then i.over r * (i.amount.toNat : Rat) else 0

def duals (r : Rate) : List Intent → Rat
  | [] => 0
  | i :: l => i.dual r + duals r l

theorem Rate.unit_nonneg (r : Rate) (b : Bool) : 0 ≤ r.unit b := by
  unfold Rate.unit; split <;> exact Rat.natCast_nonneg

/-- What fills gain is what their bounds are worth and what passes between the assets at the rate. -/
theorem gains_eq (r : Rate) : ∀ l : List Fill, gains r l =
    (paidOut false l - putIn false l) * r.unit false + (paidOut true l - putIn true l) * r.unit true +
      (l.map fun f => f.intent.over r * f.gives).sum
  | [] => by simp [gains, paidOut, putIn]; grind
  | f :: l => by
    simp only [gains, paidOut, putIn, List.map_cons, List.sum_cons, gains_eq r l, Fill.gain, Intent.over]
    cases f.intent.gives <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false] <;> grind

theorem over_le_dual (r : Rate) {f : Fill} (h : 0 ≤ f.gives ∧ f.gives ≤ (f.intent.amount.toNat : Rat)) :
    f.intent.over r * f.gives ≤ f.intent.dual r := by
  unfold Intent.dual
  split
  · rename_i pos; exact Rat.mul_le_mul_of_nonneg_left h.2 pos
  · rename_i neg
    have := Rat.mul_nonneg (a := -f.intent.over r) (b := f.gives) (by grind) h.1
    grind

theorem sum_le_duals (r : Rate) : ∀ l : List Fill, (∀ f ∈ l, 0 ≤ f.gives ∧ f.gives ≤ (f.intent.amount.toNat : Rat)) →
    (l.map fun f => f.intent.over r * f.gives).sum ≤ duals r (l.map (·.intent))
  | [], _ => by simp [duals]
  | f :: l, h => by
    have h₁ := over_le_dual r (h f List.mem_cons_self)
    have h₂ := sum_le_duals r l fun g m => h g (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons, duals]; grind

/-- **Weak duality**: whatever is filled, the gain is within the intents' bounds at their multipliers. -/
theorem gains_le_duals {r : Rate} {is : List Intent} {l : List Fill} {adds : Bool → Rat} (h : Feasible r is l adds) : gains r l ≤ duals r is := by
  have e := gains_eq r l
  have s := sum_le_duals r l h.box
  rw [h.same] at s
  have f := Rat.mul_le_mul_of_nonneg_right (h.even false) (r.unit_nonneg false)
  have t := Rat.mul_le_mul_of_nonneg_right (h.even true) (r.unit_nonneg true)
  have := h.dear
  grind

/-- The fills of a clearing. What was passed over gives nothing. -/
def Lot.fill : Lot → Option Fill
  | .empty => none
  | .passed i => some ⟨i, 0, 0⟩
  | .filled i take paid => some ⟨i, take.toNat, paid.toNat⟩

def intents (fs : List Lot) : List Intent := (fs.filterMap Lot.fill).map (·.intent)

/-- What the second direction is paid less than at the first one's rate, counted for a unit it gives. -/
def Rate.between (r : Rate) (g : Bool) : Rat := if g then (r.a.toNat : Rat) - (r.c.toNat : Rat) / (r.d.toNat : Rat) * (r.b.toNat : Rat) else 0

/-- What a clearing may lose on some intents: `n` units of what each is paid in, and what lies between the rates. -/
def dust (r : Rate) (n : Nat) : List Intent → Rat
  | [] => 0
  | i :: l => (n : Rat) * r.unit (!i.gives) + (i.amount.toNat : Rat) * r.between i.gives + dust r n l

theorem Rate.between_nonneg {r : Rate} (hd : r.d ≠ 0#64) (one : r.b.toNat * r.c.toNat ≤ r.a.toNat * r.d.toNat) (g : Bool) : 0 ≤ r.between g := by
  unfold Rate.between
  split
  · have d₀ : (0 : Rat) < (r.d.toNat : Rat) := Rat.natCast_lt_natCast.2 (pos_of hd)
    have h := Rat.natCast_le_natCast.2 one
    rw [Rat.natCast_mul, Rat.natCast_mul] at h
    have c : (r.c.toNat : Rat) / (r.d.toNat : Rat) * (r.d.toNat : Rat) = (r.c.toNat : Rat) := Rat.div_mul_cancel (by grind)
    generalize (r.c.toNat : Rat) / (r.d.toNat : Rat) = q at c ⊢
    rw [← c] at h
    apply Classical.byContradiction
    intro n
    have := Rat.mul_pos (a := q * (r.b.toNat : Rat) - (r.a.toNat : Rat)) (b := (r.d.toNat : Rat)) (by grind) d₀
    grind
  · exact Rat.le_refl

/-- What an amount is paid, within a unit. -/
theorem pays_bounds (r : Rate) (ha : r.a ≠ 0#64) (hd : r.d ≠ 0#64) (g : Bool) (n : Nat) :
    (r.pays g n : Rat) * r.unit (!g) ≤ (n : Rat) * (r.unit g - r.between g) ∧
      (n : Rat) * (r.unit g - r.between g) ≤ ((r.pays g n : Rat) + 1) * r.unit (!g) := by
  have key : ∀ x d : Nat, 0 < d → ((x / d : Nat) : Rat) * (d : Rat) ≤ (x : Rat) ∧ (x : Rat) ≤ (((x / d : Nat) : Rat) + 1) * (d : Rat) := by
    intro x d hd
    have h₁ : x / d * d ≤ x := Nat.div_mul_le_self x d
    have h₂ : x ≤ (x / d + 1) * d := Nat.le_of_lt (lt_of_div_le hd (Nat.le_refl _))
    constructor
    · have := Rat.natCast_le_natCast.2 h₁; rwa [Rat.natCast_mul] at this
    · have := Rat.natCast_le_natCast.2 h₂; rwa [Rat.natCast_mul, Rat.natCast_add] at this
  cases g with
  | false =>
    have := key (n * r.b.toNat) r.a.toNat (pos_of ha)
    simp only [Rate.pays, Rate.unit, Rate.between, Bool.false_eq_true, Bool.not_false, ite_true, ite_false, Rat.natCast_mul] at this ⊢
    grind
  | true =>
    have d₀ : (0 : Rat) < (r.d.toNat : Rat) := Rat.natCast_lt_natCast.2 (pos_of hd)
    have b₀ : (0 : Rat) ≤ (r.b.toNat : Rat) := Rat.natCast_nonneg
    have := key (n * r.c.toNat) r.d.toNat (pos_of hd)
    simp only [Rate.pays, Rate.unit, Rate.between, Bool.false_eq_true, Bool.not_true, ite_true, ite_false, Rat.natCast_mul] at this ⊢
    have c : (r.c.toNat : Rat) / (r.d.toNat : Rat) * (r.d.toNat : Rat) = (r.c.toNat : Rat) := Rat.div_mul_cancel (by grind)
    generalize (r.c.toNat : Rat) / (r.d.toNat : Rat) = q at c ⊢
    generalize ((n * r.c.toNat / r.d.toNat : Nat) : Rat) = m at this ⊢
    rw [← c] at this
    -- Both sides without the divisor.
    have cancel : ∀ x y : Rat, x * (r.d.toNat : Rat) ≤ y * (r.d.toNat : Rat) → x ≤ y := fun x y h => by
      apply Classical.byContradiction
      intro n
      have := Rat.mul_pos (a := x - y) (by grind) d₀
      grind
    have h₁ := cancel m (n * q) (by grind)
    have h₂ := cancel (n * q) (m + 1) (by grind)
    have k₁ := Rat.mul_le_mul_of_nonneg_right h₁ b₀
    have k₂ := Rat.mul_le_mul_of_nonneg_right h₂ b₀
    constructor <;> grind

/-- **A slot gains what its bound is worth, but for `near + 2` units and what lies between the rates.** -/
theorem lot_gain {p : Pair} {r : Rate} {near : Nat} {s : Slot} {f : Lot} (ok : LotOk p r near s f) (ha : r.a ≠ 0#64) (hd : r.d ≠ 0#64)
    (one : r.b.toNat * r.c.toNat ≤ r.a.toNat * r.d.toNat) {x : Fill} (hx : f.fill = some x) :
    x.intent.dual r ≤ x.gain r + (((near + 2 : Nat) : Rat) * r.unit (!x.intent.gives) + (x.intent.amount.toNat : Rat) * r.between x.intent.gives) := by
  -- Of the intent, `take` is taken and `paid` for it; `short` says that what is left is at the limit.
  have main : ∀ (i : Intent) (take paid : Nat), paid = r.pays i.gives take → take ≤ i.amount.toNat →
      (take = i.amount.toNat ∨ r.pays i.gives i.amount.toNat ≤ i.least.toNat + near) → (take = 0 ∨ i.least.toNat ≤ r.pays i.gives i.amount.toNat) →
      i.dual r ≤ Fill.gain r ⟨i, take, paid⟩ + (((near + 2 : Nat) : Rat) * r.unit (!i.gives) + (i.amount.toNat : Rat) * r.between i.gives) := by
    intro i take paid hp le short met
    have u := r.unit_nonneg (!i.gives)
    have bt := Rate.between_nonneg hd one i.gives
    have b₁ := (pays_bounds r ha hd i.gives take).2
    have b₂ := (pays_bounds r ha hd i.gives i.amount.toNat).2
    have b₃ := (pays_bounds r ha hd i.gives i.amount.toNat).1
    rw [← hp] at b₁
    have eg : Fill.gain r ⟨i, take, paid⟩ = (paid : Rat) * r.unit (!i.gives) - (take : Rat) * r.unit i.gives + i.over r * (take : Rat) := by
      simp only [Fill.gain, Intent.over]; grind
    have le' : (take : Rat) ≤ (i.amount.toNat : Rat) := Rat.natCast_le_natCast.2 le
    have t₀ : (0 : Rat) ≤ (take : Rat) := Rat.natCast_nonneg
    have n₀ : (0 : Rat) ≤ (near : Rat) := Rat.natCast_nonneg
    have p₀ : (0 : Rat) ≤ (paid : Rat) := Rat.natCast_nonneg
    have nu := Rat.mul_nonneg n₀ u
    have pu := Rat.mul_nonneg p₀ u
    have c2 : ((near + 2 : Nat) : Rat) = (near : Rat) + 2 := by rw [Rat.natCast_add]; rfl
    rw [eg, c2]
    by_cases z : i.amount.toNat = 0
    · -- An intent of nothing.
      have t : take = 0 := by omega
      have d0 : i.dual r = 0 := by unfold Intent.dual; rw [z]; split <;> grind
      have e0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [d0, t, z, e0]; grind
    have am : (0 : Rat) < (i.amount.toNat : Rat) := Rat.natCast_lt_natCast.2 (Nat.pos_of_ne_zero z)
    have c : (i.least.toNat : Rat) / (i.amount.toNat : Rat) * (i.amount.toNat : Rat) = (i.least.toNat : Rat) := Rat.div_mul_cancel (by grind)
    have whole : i.over r * (i.amount.toNat : Rat) = (i.amount.toNat : Rat) * r.unit i.gives - (i.least.toNat : Rat) * r.unit (!i.gives) := by
      simp only [Intent.over]; grind
    have ab := Rat.mul_nonneg (Rat.le_of_lt am) bt
    by_cases pos : 0 ≤ i.over r
    · have ed : i.dual r = i.over r * (i.amount.toNat : Rat) := by unfold Intent.dual; rw [ite_eq_left pos]
      -- What the multiplier makes of what is left.
      have left : i.over r * ((i.amount.toNat : Rat) - (take : Rat)) ≤
          ((near : Rat) + 1) * r.unit (!i.gives) + ((i.amount.toNat : Rat) - (take : Rat)) * r.between i.gives := by
        rcases short with e | e
        · subst e; grind
        · have e' : (r.pays i.gives i.amount.toNat : Rat) ≤ (i.least.toNat : Rat) + near := by
            have := Rat.natCast_le_natCast.2 e; rwa [Rat.natCast_add] at this
          have m := Rat.mul_le_mul_of_nonneg_right e' u
          have most : i.over r * (i.amount.toNat : Rat) ≤ ((near : Rat) + 1) * r.unit (!i.gives) + (i.amount.toNat : Rat) * r.between i.gives := by grind
          have k₀ : 0 ≤ ((near : Rat) + 1) * r.unit (!i.gives) := by grind
          generalize ((near : Rat) + 1) * r.unit (!i.gives) = k at most k₀ ⊢
          have l₀ : 0 ≤ (i.amount.toNat : Rat) - (take : Rat) := by grind
          have l₁ : (i.amount.toNat : Rat) - (take : Rat) ≤ (i.amount.toNat : Rat) := by grind
          generalize (i.amount.toNat : Rat) - (take : Rat) = l at l₀ l₁ ⊢
          have h₁ := Rat.mul_le_mul_of_nonneg_left most l₀
          have h₂ := Rat.mul_le_mul_of_nonneg_right l₁ k₀
          apply Classical.byContradiction
          intro n
          have := Rat.mul_pos (a := i.over r * l - (k + l * r.between i.gives)) (by grind) am
          grind
      rw [ed]; grind
    · have ed : i.dual r = 0 := by unfold Intent.dual; rw [ite_eq_right pos]
      -- The rate does not meet its limit: nothing was taken of it.
      have none : take = 0 := by
        rcases met with e | e
        · exact e
        · exfalso
          have m := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 e) u
          have := Rat.mul_pos (a := -i.over r) (by grind) am
          grind
      have e0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [ed, none, e0]; grind
  cases f with
  | empty => cases hx
  | passed i =>
    obtain rfl := Option.some.inj hx
    have := main i 0 0 (by cases i.gives <;> simp [Rate.pays]) (Nat.zero_le _) (.inr ok.2.2) (.inl rfl)
    exact this
  | filled i take paid =>
    obtain rfl := Option.some.inj hx
    exact main i take.toNat paid.toNat ok.2.2.1 ok.2.2.2.1 (ok.2.2.2.2.2.imp (fun h => by rw [h]) id) (.inr ok.2.2.2.2.1)

theorem lots_gain {p : Pair} {r : Rate} {near : Nat} (ha : r.a ≠ 0#64) (hd : r.d ≠ 0#64) (one : r.b.toNat * r.c.toNat ≤ r.a.toNat * r.d.toNat) : ∀ {slots : List Slot} {fs : List Lot},
    Each (LotOk p r near) slots fs → duals r (intents fs) ≤ gains r (fs.filterMap Lot.fill) + dust r (near + 2) (intents fs)
  | _, _, .nil => by simp only [intents, List.filterMap_nil, List.map_nil, duals, gains, dust]; grind
  | _, f :: fs, .cons h t => by
    have ih := lots_gain ha hd one t
    cases e : f.fill with
    | none => simpa only [intents, List.filterMap_cons, e] using ih
    | some x =>
      have := lot_gain h ha hd one e
      simp only [intents, List.filterMap_cons, e, List.map_cons, duals, gains, dust] at ih ⊢
      grind

/-- **No other fills of a cleared batch are worth more.** `l` are any fills of the same intents that the intents can pay for with a pool that asks
no less than the rate. Counted at the first direction's rate, their owners gain by `l` at most what they gain by the clearing, `near + 2` units
each, and what the second direction is paid less. So whoever clears cannot make a batch worse than it could be by leaving a trade out. `one`: the
two rates together leave nobody better off than one price would. -/
theorem no_batch_is_worth_more {p : Pair} {r : Rate} {near : Nat} {da db : Border} {back : List Word} {slots : List Slot} {fs : List Lot}
    (ok : ClearOk p r near da db back slots fs) (one : r.b.toNat * r.c.toNat ≤ r.a.toNat * r.d.toNat) {l : List Fill} {adds : Bool → Rat} (other : Feasible r (intents fs) l adds) :
    gains r l ≤ gains r (fs.filterMap Lot.fill) + dust r (near + 2) (intents fs) :=
  Rat.le_trans (gains_le_duals other) (lots_gain ok.rate.1 ok.rate.2 one ok.each)

/-! ## An example -/

namespace Example

def z3 : List Word := List.replicate 3 0#64
def pair : Pair := ⟨[0#64, 0#64, 0#64, 0#64], [7#64, 0#64, 0#64, 0#64]⟩
/-- One gives 1,000 of the first asset and takes anything, one gives 2,000 of the second, and one wants five times the price. -/
def buyer : Intent := ⟨false, 1000#64, none4, 1#64, z3, z3⟩
def seller : Intent := ⟨true, 2000#64, none4, 1#64, z3, z3⟩
def dear : Intent := ⟨false, 1000#64, none4, 10000#64, z3, z3⟩
def rate : Rate := ⟨1#64, 2#64, 1#64, 2#64⟩
def slots : List Slot := [(buyer.note pair, buyer.payout pair 2000#64), (seller.note pair, seller.payout pair 1000#64), (dear.note pair, none4)]
def lots : List Lot := [.filled buyer 1000#64 2000#64, .filled seller 2000#64 1000#64, .passed dear]

/-- The first two trade with each other, all of both, and the third is passed over. -/
theorem crosses : ClearOk pair rate 0 ⟨0#64, 0#64, 0#64⟩ ⟨0#64, 0#64, 0#64⟩ (buyer.back pair 0#64) slots lots where
  each := .cons ⟨⟨rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, .inl rfl⟩
    (.cons ⟨⟨rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, .inl rfl⟩ (.cons ⟨⟨rfl, rfl, rfl⟩, rfl, by decide⟩ .nil))
  whole f h := by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · rw [List.mem_singleton.1 h]; trivial
  back f h := by obtain rfl := Option.some.inj h; exact ⟨0#64, by decide, rfl⟩
  evenA := ⟨0, by decide, by decide⟩
  evenB := ⟨0, by decide, by decide⟩
  rate := by decide

/-- Another way to fill the same three: not at all. -/
theorem idle : Feasible rate (intents lots) [⟨buyer, 0, 0⟩, ⟨seller, 0, 0⟩, ⟨dear, 0, 0⟩] fun _ => 0 where
  same := rfl
  box f h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨Rat.le_refl, Rat.natCast_nonneg⟩
  even b := by cases b <;> simp [paidOut, putIn, buyer, seller, dear] <;> grind
  dear := by simp; grind

end Example

#assert_std_axioms Example.crosses Example.idle no_two_left_cross no_two_left_cross_at_one_price tooth_skipped_pair gains_le_duals no_batch_is_worth_more

end PanZk.Pool.SwapClear
