-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Rights that are paid whatever anybody does

A `Component` is what an account under a program's key is to those who hold claims on it: a market, a book of payments, a
ladder of offers, an issuer of dated or bearer sub-asset claims. It holds assets (`held`), and each holder has claims of
several kinds against it (`has`). A kind has `Terms`, fixed when it is made: what its holder can see of it (`View`), what
one unit can be given up for in that view (`exit`), how the view may change without the holder (`drift`: time, chain
evidence, a fill at the holder's own limit, or weak surplus growth), what a holder hands in per unit (`hand`), optional
per-unit redemption fee retained in reserve (`fee`), whether anybody may pay a unit out to its holder (`pushed`: a refund
when a book expires), and the slot from which a unit can be given up whatever happened (`due`).

* **What a step that lowers several kinds hands in (`tenderedBy`)**: `Honors.consent` asks for the sum of what the kinds
  ask, over every list of distinct kinds. A step that hands in the most that any one kind asks is refused
  (`tooth_multikind_max_wipeout_refused`). A step that anybody makes may pay several holders at once (`Act.paidTo`), each
  no less than its terms give (`Honors.lowered_is_paid`).
* **Steps that are computed (`ConstructiveHonors`)**: `CollectWitness`, `TickWitness`, `OpenWitness`, `IdleTrace` and
  `ReachTrace` are data, so whoever builds a transaction has the step and the state after it (`buildDueExit`), and
  `ConstructiveHonors.toHonors` forgets them.
* **Along any steps**: `Honors.clock_reach`, `Honors.open_persists_for_holder`, `Honors.stayer_payout_monotone`.
* **Other names for the assets (`Component.reindexAsset`)**: a component over its own assets is one over a ledger's, and
  keeps its terms there (`Honors.reindexAsset`).
* **Claims counted in parts (`RationalRepresentation`)**: `denom * collateral = scale * units + dust` with `dust < scale`;
  redeeming some parts leaves the others covered, and redeeming in two goes is worth no more than in one.
* **A series of bearer claims with pockets (`BearerSeries`)**: an asset sold and redeemed one for one, passed from pocket
  to pocket by its holder alone. `BearerSeries.constructiveHonors`, `pocket_is_paid`, `exit_leaves_frame`.
-/

namespace PanZk.Zkvm.Rights

set_option autoImplicit false

/-- The terms of one kind of claim. -/
structure Terms (A : Type) where
  /-- What its holder can see of it. -/
  View : Type
  /-- What one unit can be given up for, of each asset; `none` while it cannot be. -/
  exit : View → Option (A → Nat)
  /-- How the view may change without the holder (time, chain evidence, fills, weak surplus improvement). -/
  drift : View → View → Prop
  /-- What a holder hands in with one unit that it gives up: the claim's own bearer sub-asset, or strike quote + sub-asset. -/
  hand : A → Nat
  /-- Optional per-unit redemption fee retained inside the component's reserve (`0` by default). -/
  fee : View → A → Nat := fun _ _ => 0
  /-- Whether anybody may pay a unit out to its holder in this view. -/
  pushed : View → Bool
  /-- The slot from which a unit can be given up, whatever happened. -/
  due : Nat

/-- Weak payout improvement from view `v` to view `w`: every open exit payout at `v` remains open at `w` with no smaller payout. -/
def Terms.WeaklyImproves {A : Type} (T : Terms A) (v w : T.View) : Prop :=
  ∀ p, T.exit v = some p → ∃ q, T.exit w = some q ∧ ∀ a, p a ≤ q a

/-- A change of view that adds an asset-indexed bonus to each open payout
preserves redemption and improves every payment coordinate. -/
theorem Terms.weaklyImproves_of_bonus {A : Type} {T : Terms A} {v w : T.View}
    (bonus : A → Nat) (upgrade : T.exit w = (T.exit v).map (fun p a => p a + bonus a)) :
    T.WeaklyImproves v w := by
  intro p was
  refine ⟨fun a => p a + bonus a, ?_, fun a => Nat.le_add_right _ _⟩
  simp only [upgrade, was, Option.map_some]

/-- Where a view can come to by its terms. -/
inductive Terms.Drifts {A : Type} (T : Terms A) (v : T.View) : T.View → Prop
  | refl : T.Drifts v v
  | tail {w x : T.View} : T.Drifts v w → T.drift w x → T.Drifts v x

theorem Terms.Drifts.trans {A : Type} {T : Terms A} {u v w : T.View} (a : T.Drifts u v) (b : T.Drifts v w) :
    T.Drifts u w := by
  induction b with
  | refl => exact a
  | tail _ d ih => exact .tail ih d

theorem Terms.Drifts.weaklyImproves {A : Type} {T : Terms A} {v w : T.View}
    (mono : ∀ x y, T.drift x y → T.WeaklyImproves x y) (d : T.Drifts v w) :
    T.WeaklyImproves v w := by
  induction d with
  | refl => exact fun p hp => ⟨p, hp, fun _ => Nat.le_refl _⟩
  | @tail u x _ step ih =>
    intro p hp
    obtain ⟨q, hq, hle₁⟩ := ih p hp
    obtain ⟨r, hr, hle₂⟩ := mono u x step q hq
    exact ⟨r, hr, fun a => Nat.le_trans (hle₁ a) (hle₂ a)⟩

/-- What a step does to those outside the component. -/
structure Act (H A : Type) where
  /-- The holder that makes it, if a holder does. -/
  who : Option H
  /-- The single holder that it pays, if it pays a single named holder. -/
  to : Option H
  /-- What goes out of the component in total. -/
  out : A → Nat
  /-- What comes into the component in total. -/
  put : A → Nat
  /-- Per-holder push distribution when a step refunds multiple holders simultaneously (`0` by default). -/
  paidTo : H → A → Nat := fun _ _ => 0

/-- A step that anybody makes, for nothing. -/
def Act.Free {H A : Type} (x : Act H A) : Prop :=
  x.who = none ∧ x.to = none ∧ (∀ a, x.out a = 0) ∧ (∀ a, x.put a = 0)

/-- An account that claims are out against. -/
structure Component (S A K H : Type) where
  terms : K → Terms A
  view : (k : K) → S → (terms k).View
  /-- What each holder has of each kind. -/
  has : S → H → K → Nat
  /-- What the component holds in required reserve. -/
  held : S → A → Nat
  now : S → Nat
  step : S → Act H A → S → Prop

variable {S A K H : Type}

/-- Whether any of a kind is out. -/
def Component.Out (c : Component S A K H) (s : S) (k : K) : Prop := ∃ h, 0 < c.has s h k

/-- Whether a unit of a kind can be given up. -/
def Component.Open (c : Component S A K H) (s : S) (k : K) : Prop := ((c.terms k).exit (c.view k s)).isSome

/-- What one unit of `k` can be given up for in `s`, and nothing while it cannot be. -/
def Component.pays (c : Component S A K H) (s : S) (k : K) (a : A) : Nat :=
  match (c.terms k).exit (c.view k s) with
  | some p => p a
  | none => 0

/-- Per-unit tender plus fee required by `k` in state `s`. -/
def Component.unitPut (c : Component S A K H) (s : S) (k : K) (a : A) : Nat :=
  (c.terms k).hand a + (c.terms k).fee (c.view k s) a

/-- Total `hand` tender required across a duplicate-free list `ks` of claim kinds reduced for `h` from `s` to `t`. -/
def tenderedBy (c : Component S A K H) (s t : S) (h : H) (ks : List K) (a : A) : Nat :=
  (ks.map fun k => (c.has s h k - c.has t h k) * (c.terms k).hand a).sum

/-- Total `pays` push obligation across a duplicate-free list `ks` of claim kinds pushed to `h` from `s` to `t`. -/
def pushedToBy (c : Component S A K H) (s t : S) (h : H) (ks : List K) (a : A) : Nat :=
  (ks.map fun k => (c.has s h k - c.has t h k) * c.pays s k a).sum

theorem tenderedBy_singleton (c : Component S A K H) (s t : S) (h : H) (k : K) (a : A) :
    tenderedBy c s t h [k] a = (c.has s h k - c.has t h k) * (c.terms k).hand a := by
  simp [tenderedBy]

theorem tenderedBy_cons (c : Component S A K H) (s t : S) (h : H) (k : K) (ks : List K) (a : A) :
    tenderedBy c s t h (k :: ks) a = (c.has s h k - c.has t h k) * (c.terms k).hand a + tenderedBy c s t h ks a := by
  simp [tenderedBy]

/-- Kinds of which a holder has no less hand nothing in. -/
theorem tenderedBy_eq_zero (c : Component S A K H) {s t : S} {h : H} (a : A) :
    ∀ (ks : List K), (∀ k ∈ ks, c.has s h k ≤ c.has t h k) → tenderedBy c s t h ks a = 0
  | [], _ => rfl
  | k :: ks, le => by
    have z : c.has s h k - c.has t h k = 0 := Nat.sub_eq_zero_of_le (le k List.mem_cons_self)
    rw [tenderedBy_cons, z, Nat.zero_mul, Nat.zero_add]
    exact tenderedBy_eq_zero c a ks fun j hj => le j (List.mem_cons_of_mem _ hj)

/-- Kinds that ask for nothing are handed nothing. -/
theorem tenderedBy_eq_zero_of_no_hand (c : Component S A K H) {s t : S} {h : H} (a : A)
    (noHand : ∀ k, (c.terms k).hand a = 0) : ∀ ks : List K, tenderedBy c s t h ks a = 0
  | [] => rfl
  | k :: ks => by
    rw [tenderedBy_cons, noHand k, Nat.mul_zero, Nat.zero_add]
    exact tenderedBy_eq_zero_of_no_hand c a noHand ks

/-- When at most one kind `k₀` falls for `h`, what any list of distinct kinds hands in is no more than that kind's. -/
theorem tenderedBy_le_of_single_kind (c : Component S A K H) {s t : S} {h : H} {k₀ : K} {put : A → Nat}
    (onlyOne : ∀ j, c.has t h j < c.has s h j → j = k₀)
    (bound : ∀ a, (c.has s h k₀ - c.has t h k₀) * (c.terms k₀).hand a ≤ put a) :
    ∀ (ks : List K), ks.Nodup → ∀ a, tenderedBy c s t h ks a ≤ put a
  | [], _, _ => Nat.zero_le _
  | j :: rest, nd, a => by
    obtain ⟨hjNotMem, ndRest⟩ := List.nodup_cons.1 nd
    rw [tenderedBy_cons]
    rcases Nat.lt_or_ge (c.has t h j) (c.has s h j) with hlt | hge
    · have hjk : j = k₀ := onlyOne j hlt
      subst hjk
      have restZero : tenderedBy c s t h rest a = 0 :=
        tenderedBy_eq_zero c a rest fun m hm =>
          Nat.le_of_not_lt fun mlt => hjNotMem (onlyOne m mlt ▸ hm)
      rw [restZero, Nat.add_zero]
      exact bound a
    · rw [Nat.sub_eq_zero_of_le hge, Nat.zero_mul, Nat.zero_add]
      exact tenderedBy_le_of_single_kind c onlyOne bound rest ndRest a

/-- States that steps lead to which anybody makes for nothing, and which change neither the time nor what anybody has. -/
inductive Idle (c : Component S A K H) (s : S) : S → Prop
  | refl : Idle c s s
  | tail {t u : S} {x : Act H A} : Idle c s t → c.step t x u → x.Free → c.now u = c.now t →
      (∀ h j, c.has u h j = c.has t h j) → Idle c s u

/-- Constructive `Type`-valued witness trace of free idle steps from `s` to `t`. -/
inductive IdleTrace (c : Component S A K H) (s : S) : S → Type
  | refl : IdleTrace c s s
  | tail {t u : S} (prev : IdleTrace c s t) (x : Act H A) (st : c.step t x u) (free : x.Free)
      (nowEq : c.now u = c.now t) (hasEq : ∀ h j, c.has u h j = c.has t h j) : IdleTrace c s u

theorem IdleTrace.toIdle {c : Component S A K H} {s t : S} : IdleTrace c s t → Idle c s t
  | .refl => .refl
  | .tail prev _ st free nowEq hasEq => .tail prev.toIdle st free nowEq hasEq

def IdleTrace.acts {c : Component S A K H} {s t : S} : IdleTrace c s t → List (Act H A)
  | .refl => []
  | .tail prev x _ _ _ _ => prev.acts ++ [x]

/-- **The component keeps its terms against everybody.** -/
structure Honors (c : Component S A K H) (inv : S → Prop) : Prop where
  keeps : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → inv t
  clock : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → c.now s ≤ c.now t
  balance : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → ∀ a, c.held t a + x.out a = c.held s a + x.put a
  drifts : ∀ {s t : S} {x : Act H A} (k : K), inv s → c.step s x t → c.Out s k → c.Out t k →
    c.view k t = c.view k s ∨ (c.terms k).drift (c.view k s) (c.view k t)
  stays : ∀ {s t : S} {x : Act H A} (k : K), inv s → c.step s x t → c.Open s k → c.Out t k → c.Open t k
  consent : ∀ {s t : S} {x : Act H A} (h : H) (k : K), inv s → c.step s x t → c.has t h k < c.has s h k →
    (x.who = some h ∧ ∀ (ks : List K), ks.Nodup → ∀ a, tenderedBy c s t h ks a ≤ x.put a) ∨
      (x.to = some h ∧ (c.terms k).pushed (c.view k s) = true ∧ (∀ j, j ≠ k → c.has s h j ≤ c.has t h j) ∧
        ∃ p, (c.terms k).exit (c.view k s) = some p ∧ ∀ a, (c.has s h k - c.has t h k) * p a ≤ x.out a) ∨
      ((c.terms k).pushed (c.view k s) = true ∧ ((c.terms k).exit (c.view k s)).isSome = true ∧
        (∀ (ks : List K), ks.Nodup → ∀ a, pushedToBy c s t h ks a ≤ x.paidTo h a) ∧
        ∀ (hs : List H), hs.Nodup → ∀ a, (hs.map fun h' => x.paidTo h' a).sum ≤ x.out a)
  collects : ∀ {s : S} (h : H) (k : K) {p : A → Nat} (n : Nat), inv s → (c.terms k).exit (c.view k s) = some p →
    0 < n → n ≤ c.has s h k →
    ∃ x t, c.step s x t ∧ x.who = some h ∧ x.to = some h ∧ (∀ a, x.out a = n * p a) ∧
      (∀ a, x.put a = n * c.unitPut s k a) ∧ c.has t h k + n = c.has s h k ∧
      (∀ h' k', h' ≠ h ∨ k' ≠ k → c.has t h' k' = c.has s h' k') ∧
      c.now t = c.now s ∧ ∀ j, c.Out t j → c.view j t = c.view j s
  ticks : ∀ {s : S} (u : Nat), inv s → c.now s ≤ u →
    ∃ x t, c.step s x t ∧ x.Free ∧ c.now t = u ∧ ∀ h k, c.has t h k = c.has s h k
  opens : ∀ {s : S} (k : K), inv s → (c.terms k).due ≤ c.now s → c.Out s k → ∃ t, Idle c s t ∧ c.Open t k

/-! ## Constructive `Type`-Valued Witness Builders (`ConstructiveHonors`) -/

/-- Constructive `Type`-valued witness for collecting `n` open units of kind `k` for holder `h`. -/
structure CollectWitness (c : Component S A K H) (s : S) (h : H) (k : K) (p : A → Nat) (n : Nat) where
  act : Act H A
  next : S
  step : c.step s act next
  whoEq : act.who = some h
  toEq : act.to = some h
  outEq : ∀ a, act.out a = n * p a
  putEq : ∀ a, act.put a = n * c.unitPut s k a
  hasSelf : c.has next h k + n = c.has s h k
  hasOther : ∀ h' k', h' ≠ h ∨ k' ≠ k → c.has next h' k' = c.has s h' k'
  nowEq : c.now next = c.now s
  viewEq : ∀ j, c.Out next j → c.view j next = c.view j s

/-- Constructive `Type`-valued witness for advancing component time to `u`. -/
structure TickWitness (c : Component S A K H) (s : S) (u : Nat) where
  act : Act H A
  next : S
  step : c.step s act next
  free : act.Free
  nowEq : c.now next = u
  hasEq : ∀ h k, c.has next h k = c.has s h k

/-- Constructive `Type`-valued witness for opening kind `k` at or after its due slot via free idle steps. -/
structure OpenWitness (c : Component S A K H) (s : S) (k : K) where
  opened : S
  trace : IdleTrace c s opened
  payout : A → Nat
  exitEq : (c.terms k).exit (c.view k opened) = some payout

/-- **Constructive `Honors` in `Type`**: transaction builders and escape cranks extract explicit actions and post-states
directly. -/
structure ConstructiveHonors (c : Component S A K H) (inv : S → Prop) where
  keeps : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → inv t
  clock : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → c.now s ≤ c.now t
  balance : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → ∀ a, c.held t a + x.out a = c.held s a + x.put a
  drifts : ∀ {s t : S} {x : Act H A} (k : K), inv s → c.step s x t → c.Out s k → c.Out t k →
    c.view k t = c.view k s ∨ (c.terms k).drift (c.view k s) (c.view k t)
  stays : ∀ {s t : S} {x : Act H A} (k : K), inv s → c.step s x t → c.Open s k → c.Out t k → c.Open t k
  consent : ∀ {s t : S} {x : Act H A} (h : H) (k : K), inv s → c.step s x t → c.has t h k < c.has s h k →
    (x.who = some h ∧ ∀ (ks : List K), ks.Nodup → ∀ a, tenderedBy c s t h ks a ≤ x.put a) ∨
      (x.to = some h ∧ (c.terms k).pushed (c.view k s) = true ∧ (∀ j, j ≠ k → c.has s h j ≤ c.has t h j) ∧
        ∃ p, (c.terms k).exit (c.view k s) = some p ∧ ∀ a, (c.has s h k - c.has t h k) * p a ≤ x.out a) ∨
      ((c.terms k).pushed (c.view k s) = true ∧ ((c.terms k).exit (c.view k s)).isSome = true ∧
        (∀ (ks : List K), ks.Nodup → ∀ a, pushedToBy c s t h ks a ≤ x.paidTo h a) ∧
        ∀ (hs : List H), hs.Nodup → ∀ a, (hs.map fun h' => x.paidTo h' a).sum ≤ x.out a)
  collect : ∀ {s : S} (h : H) (k : K) {p : A → Nat} (n : Nat), inv s → (c.terms k).exit (c.view k s) = some p →
    0 < n → n ≤ c.has s h k → CollectWitness c s h k p n
  tick : ∀ {s : S} (u : Nat), inv s → c.now s ≤ u → TickWitness c s u
  openAt : ∀ {s : S} (k : K), inv s → (c.terms k).due ≤ c.now s → c.Out s k → OpenWitness c s k

theorem ConstructiveHonors.toHonors {c : Component S A K H} {inv : S → Prop} (ch : ConstructiveHonors c inv) :
    Honors c inv where
  keeps := ch.keeps
  clock := ch.clock
  balance := ch.balance
  drifts := ch.drifts
  stays := ch.stays
  consent := ch.consent
  collects := fun {_} h k {_} n i can pos has =>
    let w := ch.collect h k n i can pos has
    ⟨w.act, w.next, w.step, w.whoEq, w.toEq, w.outEq, w.putEq, w.hasSelf, w.hasOther, w.nowEq, w.viewEq⟩
  ticks := fun u i later =>
    let w := ch.tick u i later
    ⟨w.act, w.next, w.step, w.free, w.nowEq, w.hasEq⟩
  opens := fun k i due out =>
    let w := ch.openAt k i due out
    ⟨w.opened, w.trace.toIdle, by unfold Component.Open; rw [w.exitEq]; rfl⟩

/-- States that steps lead to. -/
inductive Reach (c : Component S A K H) (s : S) : S → Prop
  | refl : Reach c s s
  | tail {t u : S} {x : Act H A} : Reach c s t → c.step t x u → Reach c s u

/-- Constructive `Type`-valued witness trace of steps from `s` to `t`. -/
inductive ReachTrace (c : Component S A K H) (s : S) : S → Type
  | refl : ReachTrace c s s
  | tail {t u : S} (prev : ReachTrace c s t) (x : Act H A) (st : c.step t x u) : ReachTrace c s u

theorem ReachTrace.toReach {c : Component S A K H} {s t : S} : ReachTrace c s t → Reach c s t
  | .refl => .refl
  | .tail prev _ st => .tail prev.toReach st

def ReachTrace.trans {c : Component S A K H} {s t u : S} (a : ReachTrace c s t) :
    ReachTrace c t u → ReachTrace c s u
  | .refl => a
  | .tail prev x st => .tail (a.trans prev) x st

def IdleTrace.toReachTrace {c : Component S A K H} {s t : S} : IdleTrace c s t → ReachTrace c s t
  | .refl => .refl
  | .tail prev x st _ _ _ => .tail prev.toReachTrace x st

theorem Reach.trans {c : Component S A K H} {s t u : S} (a : Reach c s t) (b : Reach c t u) : Reach c s u := by
  induction b with
  | refl => exact a
  | tail _ st ih => exact .tail ih st

theorem Reach.head {c : Component S A K H} {s t u : S} {x : Act H A} (st : c.step s x t) (b : Reach c t u) :
    Reach c s u :=
  (Reach.tail .refl st).trans b

/-- States that steps lead to, none of them the holder `h`'s. -/
inductive Others (c : Component S A K H) (h : H) (s : S) : S → Prop
  | refl : Others c h s s
  | tail {t u : S} {x : Act H A} : Others c h s t → c.step t x u → x.who ≠ some h → Others c h s u

theorem Others.reach {c : Component S A K H} {h : H} {s t : S} (r : Others c h s t) : Reach c s t := by
  induction r with
  | refl => exact .refl
  | tail _ st _ ih => exact .tail ih st

variable {c : Component S A K H} {inv : S → Prop}

theorem Honors.drift1 (h : Honors c inv) {s t : S} {x : Act H A} (k : K) (i : inv s) (st : c.step s x t)
    (os : c.Out s k) (ot : c.Out t k) : (c.terms k).Drifts (c.view k s) (c.view k t) := by
  rcases h.drifts k i st os ot with e | d
  · rw [e]; exact .refl
  · exact .tail .refl d

theorem Honors.reach (h : Honors c inv) {s t : S} (i : inv s) (r : Reach c s t) : inv t := by
  induction r with
  | refl => exact i
  | tail _ st ih => exact h.keeps ih st

/-- Multi-step clock monotonicity along any `Reach` path. -/
theorem Honors.clock_reach (h : Honors c inv) {s t : S} (i : inv s) (r : Reach c s t) : c.now s ≤ c.now t := by
  induction r with
  | refl => exact Nat.le_refl _
  | @tail u v _ ru st ih => exact Nat.le_trans ih (h.clock (h.reach i ru) st)

/-- **Nobody's steps but a holder's own lower what it has**, where the terms let nobody pay a claim out for its holder. -/
theorem Honors.untouched (h : Honors c inv) (quiet : ∀ k v, (c.terms k).pushed v = false) {who : H} {s t : S} (i : inv s)
    (r : Others c who s t) (k : K) : c.has s who k ≤ c.has t who k := by
  induction r with
  | refl => exact Nat.le_refl _
  | @tail t u x r st other ih =>
    refine Nat.le_trans ih ?_
    rcases Nat.lt_or_ge (c.has u who k) (c.has t who k) with lt | ge
    · rcases h.consent who k (h.reach i r.reach) st lt with ⟨own, _⟩ | ⟨_, push, _⟩ | ⟨push, _⟩
      · exact absurd own other
      · rw [quiet] at push; cases push
      · rw [quiet] at push; cases push
    · exact ge

/-- **Whatever others do, what a holder sees of its claim is where its terms lead**, and it has no less of it. -/
theorem Honors.kept (h : Honors c inv) (quiet : ∀ k v, (c.terms k).pushed v = false) {who : H} {s t : S} (i : inv s)
    (r : Others c who s t) (k : K) (pos : 0 < c.has s who k) :
    c.has s who k ≤ c.has t who k ∧ (c.terms k).Drifts (c.view k s) (c.view k t) := by
  induction r with
  | refl => exact ⟨Nat.le_refl _, .refl⟩
  | @tail t u x r st other ih =>
    have le := h.untouched quiet i (Others.tail r st other) k
    have out : ∀ w, c.has s who k ≤ c.has w who k → c.Out w k := fun w l => ⟨who, Nat.lt_of_lt_of_le pos l⟩
    exact ⟨le, ih.2.trans (h.drift1 k (h.reach i r.reach) st (out t ih.1) (out u le))⟩

/-- Once `k` is open and `who` holds a positive amount of `k` without pushing, `k` stays open across any steps of others. -/
theorem Honors.open_persists_for_holder (h : Honors c inv) (quiet : ∀ k v, (c.terms k).pushed v = false)
    {who : H} {s t : S} (i : inv s) (r : Others c who s t) (k : K) (pos : 0 < c.has s who k) (op : c.Open s k) :
    c.Open t k := by
  induction r with
  | refl => exact op
  | @tail u v x ru st other ih =>
    have le := h.untouched quiet i (Others.tail ru st other) k
    exact h.stays k (h.reach i ru.reach) st ih ⟨who, Nat.lt_of_lt_of_le pos le⟩

/-- When `drift` weakly improves payouts, any remaining holder's per-unit exit payout never decreases across others' steps. -/
theorem Honors.stayer_payout_monotone (h : Honors c inv) (quiet : ∀ k v, (c.terms k).pushed v = false)
    {who : H} {s t : S} {k : K} (mono : ∀ x y, (c.terms k).drift x y → (c.terms k).WeaklyImproves x y)
    (i : inv s) (r : Others c who s t) (pos : 0 < c.has s who k) {p : A → Nat}
    (can : (c.terms k).exit (c.view k s) = some p) :
    ∃ q, (c.terms k).exit (c.view k t) = some q ∧ ∀ a, p a ≤ q a :=
  Terms.Drifts.weaklyImproves mono (h.kept quiet i r k pos).2 p can

/-- **After any steps of anybody, a holder is paid in full for a claim that can be given up.** -/
theorem Honors.paid (h : Honors c inv) {s t : S} (i : inv s) (r : Reach c s t) (who : H) (k : K) {p : A → Nat} (n : Nat)
    (can : (c.terms k).exit (c.view k t) = some p) (pos : 0 < n) (has : n ≤ c.has t who k) :
    ∃ x u, c.step t x u ∧ x.who = some who ∧ x.to = some who ∧ (∀ a, x.out a = n * p a) ∧
      c.has u who k + n = c.has t who k ∧
      ∀ a, c.held u a + n * p a = c.held t a + n * c.unitPut t k a := by
  obtain ⟨x, u, tu, w, to, out, put, hk, _, _, _⟩ := h.collects who k n (h.reach i r) can pos has
  refine ⟨x, u, tu, w, to, out, hk, fun a => ?_⟩
  have := h.balance (h.reach i r) tu a
  rw [out a, put a] at this
  exact this

theorem Idle.reach {c : Component S A K H} {s t : S} (r : Idle c s t) : Reach c s t := by
  induction r with
  | refl => exact .refl
  | tail _ st _ _ _ ih => exact .tail ih st

theorem Idle.same {c : Component S A K H} {s t : S} (r : Idle c s t) :
    c.now t = c.now s ∧ ∀ h j, c.has t h j = c.has s h j := by
  induction r with
  | refl => exact ⟨rfl, fun _ _ => rfl⟩
  | tail _ _ _ now has ih => exact ⟨now.trans ih.1, fun h j => (has h j).trans (ih.2 h j)⟩

theorem IdleTrace.same {c : Component S A K H} {s t : S} (r : IdleTrace c s t) :
    c.now t = c.now s ∧ ∀ h j, c.has t h j = c.has s h j :=
  r.toIdle.same

/-- Steps that anybody makes for nothing change what is seen of a kind that is out only as its terms let them. -/
theorem Honors.idle_drifts (h : Honors c inv) {s t : S} (i : inv s) (r : Idle c s t) (k : K) (out : c.Out s k) :
    (c.terms k).Drifts (c.view k s) (c.view k t) := by
  induction r with
  | refl => exact .refl
  | @tail t u x r st _ _ has ih =>
    obtain ⟨w, pos⟩ := out
    have ot : c.Out t k := ⟨w, by rw [r.same.2 w k]; exact pos⟩
    have ou : c.Out u k := ⟨w, by rw [has w k, r.same.2 w k]; exact pos⟩
    exact ih.trans (h.drift1 k (h.reach i r.reach) st ot ou)

/-- **From the due slot on, a holder is paid for all it has of a kind, by steps that need nobody else.** -/
theorem Honors.due_paid (h : Honors c inv) {s : S} (i : inv s) (who : H) (k : K) (pos : 0 < c.has s who k) (u : Nat)
    (due : (c.terms k).due ≤ u) (later : c.now s ≤ u) :
    ∃ tick : TickWitness c s u, ∃ t x v p, Idle c tick.next t ∧ Reach c s t ∧ c.now t = u ∧
      c.has t who k = c.has s who k ∧ (c.terms k).exit (c.view k t) = some p ∧
      c.step t x v ∧ x.who = some who ∧ x.to = some who ∧ (∀ a, x.out a = c.has s who k * p a) ∧
      (∀ a, x.put a = c.has s who k * c.unitPut t k a) ∧ c.now v = u ∧ c.has v who k = 0 ∧
      (c.terms k).Drifts (c.view k s) (c.view k t) := by
  obtain ⟨x₁, t₁, st₁, free₁, now₁, has₁⟩ := h.ticks u i later
  have i₁ := h.keeps i st₁
  have out₁ : c.Out t₁ k := ⟨who, by rw [has₁]; exact pos⟩
  have d₁ : (c.terms k).Drifts (c.view k s) (c.view k t₁) := h.drift1 k i st₁ ⟨who, pos⟩ out₁
  obtain ⟨t, idle, op⟩ := h.opens k i₁ (by rw [now₁]; exact due) out₁
  have r : Reach c s t := (Reach.tail .refl st₁).trans idle.reach
  have ht : c.has t who k = c.has s who k := (idle.same.2 who k).trans (has₁ who k)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp op
  obtain ⟨x, v, tv, w, to, out, put, hk, _, time, _⟩ :=
    h.collects who k (c.has t who k) (h.reach i r) hp (by rw [ht]; exact pos) (Nat.le_refl _)
  exact ⟨⟨x₁, t₁, st₁, free₁, now₁, has₁⟩, t, x, v, p, idle, r, idle.same.1.trans now₁, ht, hp, tv, w, to,
    fun a => by rw [out a, ht], fun a => by rw [put a, ht], time.trans (idle.same.1.trans now₁), by omega,
    d₁.trans (h.idle_drifts i₁ idle k out₁)⟩

/-- The exit at a due slot, as data: the tick witness, open trace, and final
collection witness paying `who` in full at slot `u ≥ due`. -/
structure DueExitPlan (c : Component S A K H) (s : S) (who : H) (k : K) (u : Nat) where
  due : (c.terms k).due ≤ u
  later : c.now s ≤ u
  positive : 0 < c.has s who k
  tick : TickWitness c s u
  opened : S
  idle : IdleTrace c tick.next opened
  final : S
  payout : A → Nat
  claimAct : Act H A
  claimStep : c.step opened claimAct final
  nowOpened : c.now opened = u
  exitEq : (c.terms k).exit (c.view k opened) = some payout
  whoEq : claimAct.who = some who
  toEq : claimAct.to = some who
  outEq : ∀ a, claimAct.out a = c.has s who k * payout a
  putEq : ∀ a, claimAct.put a = c.has s who k * c.unitPut opened k a
  nowFinal : c.now final = u
  cleared : c.has final who k = 0

/-- The only prefix of this plan is its own free tick followed by its idle opening. -/
def DueExitPlan.preTrace {s : S} {who : H} {k : K} {u : Nat} (plan : DueExitPlan c s who k u) :
    ReachTrace c s plan.opened :=
  (ReachTrace.tail .refl plan.tick.act plan.tick.step).trans plan.idle.toReachTrace

def ConstructiveHonors.buildDueExit (ch : ConstructiveHonors c inv) {s : S} (i : inv s) (who : H) (k : K)
    (pos : 0 < c.has s who k) (u : Nat) (due : (c.terms k).due ≤ u) (later : c.now s ≤ u) :
    DueExitPlan c s who k u :=
  let h := ch.toHonors
  let tw := ch.tick u i later
  let i₁ := ch.keeps i tw.step
  let out₁ : c.Out tw.next k := ⟨who, by rw [tw.hasEq]; exact pos⟩
  let ow := ch.openAt k i₁ (by rw [tw.nowEq]; exact due) out₁
  let pre := (ReachTrace.tail .refl tw.act tw.step).trans ow.trace.toReachTrace
  let ht : c.has ow.opened who k = c.has s who k := (ow.trace.same.2 who k).trans (tw.hasEq who k)
  let cw := ch.collect who k (c.has ow.opened who k) (h.reach i pre.toReach) ow.exitEq
    (by rw [ht]; exact pos) (Nat.le_refl _)
  { due, later, positive := pos
    tick := tw
    opened := ow.opened
    idle := ow.trace
    final := cw.next
    payout := ow.payout
    claimAct := cw.act
    claimStep := cw.step
    nowOpened := ow.trace.same.1.trans tw.nowEq
    exitEq := ow.exitEq
    whoEq := cw.whoEq
    toEq := cw.toEq
    outEq := fun a => by rw [cw.outEq a, ht]
    putEq := fun a => by rw [cw.putEq a, ht]
    nowFinal := cw.nowEq.trans (ow.trace.same.1.trans tw.nowEq)
    cleared := by have := cw.hasSelf; omega }

/-- What a list of claims given up comes to in `s`: the holder and the kind of each, and how many. -/
def Component.owed (c : Component S A K H) (s : S) : List ((H × K) × Nat) → A → Nat
  | [], _ => 0
  | x :: xs, a => x.2 * c.pays s x.1.2 a + c.owed s xs a

/-- What the holders of a list hand in (tender + fee) with their claims in `s`. -/
def Component.handedIn (c : Component S A K H) (s : S) : List ((H × K) × Nat) → A → Nat
  | [], _ => 0
  | x :: xs, a => x.2 * c.unitPut s x.1.2 a + c.handedIn s xs a

/-- Pure `hand` tender of a list of claims (equal to `handedIn` whenever `fee = 0`). -/
def Component.handed (c : Component S A K H) : List ((H × K) × Nat) → A → Nat
  | [], _ => 0
  | x :: xs, a => x.2 * (c.terms x.1.2).hand a + c.handed xs a

/-- How many units a list gives up for one holder of one kind. -/
def asked [DecidableEq H] [DecidableEq K] : List ((H × K) × Nat) → H × K → Nat
  | [], _ => 0
  | x :: xs, j => (if x.1 = j then x.2 else 0) + asked xs j

theorem le_asked [DecidableEq H] [DecidableEq K] :
    ∀ (xs : List ((H × K) × Nat)) {x : (H × K) × Nat}, x ∈ xs → x.2 ≤ asked xs x.1
  | y :: ys, x, hx => by
    simp only [asked]
    rcases List.mem_cons.mp hx with rfl | m
    · simp only [ite_true]; omega
    · have := le_asked ys m; omega

theorem Component.owed_congr (c : Component S A K H) {s t : S} (a : A) :
    ∀ xs : List ((H × K) × Nat), (∀ x ∈ xs, 0 < x.2 → c.view x.1.2 t = c.view x.1.2 s) → c.owed t xs a = c.owed s xs a
  | [], _ => rfl
  | x :: xs, v => by
    have ih := c.owed_congr a xs (fun y hy => v y (List.mem_cons_of_mem _ hy))
    simp only [Component.owed, ih]
    rcases Nat.eq_zero_or_pos x.2 with z | pos
    · rw [z, Nat.zero_mul, Nat.zero_mul]
    · have e := v x (List.mem_cons_self ..) pos
      unfold Component.pays; rw [e]

theorem Component.handedIn_congr (c : Component S A K H) {s t : S} (a : A) :
    ∀ xs : List ((H × K) × Nat), (∀ x ∈ xs, 0 < x.2 → c.view x.1.2 t = c.view x.1.2 s) → c.handedIn t xs a = c.handedIn s xs a
  | [], _ => rfl
  | x :: xs, v => by
    have ih := c.handedIn_congr a xs (fun y hy => v y (List.mem_cons_of_mem _ hy))
    simp only [Component.handedIn, ih]
    rcases Nat.eq_zero_or_pos x.2 with z | pos
    · rw [z, Nat.zero_mul, Nat.zero_mul]
    · have e := v x (List.mem_cons_self ..) pos
      unfold Component.unitPut; rw [e]

/-- Each positive request is paid by a separate collection in list order. Only a zero
request may be skipped. The next request starts at that collection's post-state. -/
inductive PaymentTrace (c : Component S A K H) : S → List ((H × K) × Nat) → S → Prop
  | nil {s} : PaymentTrace c s [] s
  | skip {s t who k xs} (rest : PaymentTrace c s xs t) : PaymentTrace c s (((who, k), 0) :: xs) t
  | collect {s t who k n p xs} (pos : 0 < n) (can : (c.terms k).exit (c.view k s) = some p)
      (receipt : CollectWitness c s who k p n) (rest : PaymentTrace c receipt.next xs t) :
      PaymentTrace c s (((who, k), n) :: xs) t

theorem PaymentTrace.reach {s t : S} {xs} (trace : PaymentTrace c s xs t) : Reach c s t := by
  induction trace with
  | nil => exact .refl
  | skip _ ih => exact ih
  | collect _ _ receipt _ ih => exact Reach.head receipt.step ih

theorem PaymentTrace.nil_eq {s t : S} (trace : PaymentTrace c s [] t) : s = t := by
  cases trace
  rfl

/-- A reflexive path can never stand in for a positive collection. -/
#tooth tooth_skipping_payment_refused :
    ∀ (s : S) (who : H) (k : K) (n : Nat),
      Reach c s s ∧ ¬ PaymentTrace c s [((who, k), n + 1)] s := by
  intro s who k n
  refine ⟨.refl, fun trace => ?_⟩
  cases trace with
  | collect _ _ receipt rest =>
    have self := receipt.hasSelf
    rw [rest.nil_eq] at self
    omega

/-- A plan cannot claim an early collection or use an intervening transfer to
change anyone's holdings between its tick and the claim. -/
#tooth tooth_due_plan_refuses_early_or_changed :
    ∀ {s : S} {who : H} {k : K} {u : Nat} (plan : DueExitPlan c s who k u),
      ¬ (u < (c.terms k).due ∨ ∃ h j, c.has plan.opened h j ≠ c.has s h j) := by
  intro s who k u plan bad
  rcases bad with early | ⟨h, j, changed⟩
  · exact Nat.not_lt_of_le plan.due early
  · exact changed ((plan.idle.same.2 h j).trans (plan.tick.hasEq h j))

/-- **All holders are paid for all that can be given up now, in any order.** -/
theorem Honors.all_paid [DecidableEq H] [DecidableEq K] (h : Honors c inv) :
    ∀ (xs : List ((H × K) × Nat)) {s : S}, inv s →
      (∀ x ∈ xs, 0 < x.2 → c.Open s x.1.2) → (∀ j, asked xs j ≤ c.has s j.1 j.2) →
      ∃ t, PaymentTrace c s xs t ∧ (∀ a, c.held t a + c.owed s xs a = c.held s a + c.handedIn s xs a) ∧
        ∀ j, c.has t j.1 j.2 + asked xs j = c.has s j.1 j.2
  | [], s, _, _, _ => ⟨s, .nil, fun _ => rfl, fun _ => rfl⟩
  | ((who, k), n) :: xs, s, i, op, fit => by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · have fit' : ∀ j, asked xs j ≤ c.has s j.1 j.2 := fun j => by
        have := fit j; simp only [asked, ite_self, Nat.zero_add] at this; exact this
      obtain ⟨u, su, hu, pu⟩ := Honors.all_paid h xs i (fun x hx => op x (List.mem_cons_of_mem _ hx)) fit'
      refine ⟨u, .skip su, fun a => ?_, fun j => ?_⟩
      · simp only [Component.owed, Component.handedIn, Nat.zero_mul, Nat.zero_add]; exact hu a
      · simp only [asked, ite_self, Nat.zero_add]; exact pu j
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (op ((who, k), n) (List.mem_cons_self ..) pos)
      have hn : n ≤ c.has s who k := by
        have := fit (who, k)
        simp only [asked, ite_true] at this
        omega
      obtain ⟨x, t, st, byWho, to, out, put, sk, so, time, vv⟩ := h.collects who k n i hp pos hn
      have other : ∀ j : H × K, ¬ (who, k) = j → c.has t j.1 j.2 = c.has s j.1 j.2 := fun j e =>
        if hj : j.1 = who then
          so j.1 j.2 (.inr fun b => e (by cases j; simp only at hj b; rw [hj, b]))
        else
          so j.1 j.2 (.inl hj)
      have fit' : ∀ j, asked xs j ≤ c.has t j.1 j.2 := by
        intro j
        have := fit j
        simp only [asked] at this
        by_cases e : (who, k) = j
        · subst e; simp only [ite_true] at this; dsimp only at this ⊢; omega
        · rw [ite_eq_right e] at this; rw [other j e]; omega
      have same : ∀ x ∈ xs, 0 < x.2 → c.view x.1.2 t = c.view x.1.2 s := fun x hx px =>
        vv x.1.2 ⟨x.1.1, by have := le_asked xs hx; have := fit' x.1; omega⟩
      have op' : ∀ x ∈ xs, 0 < x.2 → c.Open t x.1.2 := fun x hx px => by
        unfold Component.Open; rw [same x hx px]; exact op x (List.mem_cons_of_mem _ hx) px
      obtain ⟨u, tu, hu, su⟩ := Honors.all_paid h xs (h.keeps i st) op' fit'
      refine ⟨u, .collect pos hp ⟨x, t, st, byWho, to, out, put, sk, so, time, vv⟩ tu, fun a => ?_, fun j => ?_⟩
      · have e : c.pays s k a = p a := by unfold Component.pays; rw [hp]
        have h1 := hu a
        have h2 := h.balance i st a
        rw [out a, put a] at h2
        rw [c.owed_congr a xs same, c.handedIn_congr a xs same] at h1
        simp only [Component.owed, Component.handedIn, e]
        generalize n * p a = z at h2 ⊢
        generalize n * c.unitPut s k a = y at h2 ⊢
        omega
      · have h1 := su j
        simp only [asked]
        by_cases e : (who, k) = j
        · subst e; simp only [ite_true]; dsimp only at h1 ⊢; omega
        · rw [ite_eq_right e]; rw [other j e] at h1; omega

/-- **The component holds all that can be asked of it at once.** -/
theorem Honors.funded [DecidableEq H] [DecidableEq K] (h : Honors c inv) (xs : List ((H × K) × Nat)) {s : S} (i : inv s)
    (op : ∀ x ∈ xs, 0 < x.2 → c.Open s x.1.2) (fit : ∀ j, asked xs j ≤ c.has s j.1 j.2) (a : A) :
    c.owed s xs a ≤ c.held s a + c.handedIn s xs a := by
  obtain ⟨t, _, hh, _⟩ := h.all_paid xs i op fit
  have := hh a
  omega

/-- Where no kind has a fee, what is handed in is the claims' own tender. -/
theorem Component.handedIn_eq_handed (c : Component S A K H) (noFee : ∀ k v a, (c.terms k).fee v a = 0) (s : S) (a : A) :
    ∀ xs : List ((H × K) × Nat), c.handedIn s xs a = c.handed xs a
  | [] => rfl
  | x :: xs => by
    simp only [Component.handedIn, Component.handed, Component.unitPut, noFee, Nat.add_zero,
      c.handedIn_eq_handed noFee s a xs]

theorem Honors.funded_no_fee [DecidableEq H] [DecidableEq K] (h : Honors c inv)
    (noFee : ∀ k v a, (c.terms k).fee v a = 0) (xs : List ((H × K) × Nat)) {s : S} (i : inv s)
    (op : ∀ x ∈ xs, 0 < x.2 → c.Open s x.1.2) (fit : ∀ j, asked xs j ≤ c.has s j.1 j.2) (a : A) :
    c.owed s xs a ≤ c.held s a + c.handed xs a := by
  rw [← c.handedIn_eq_handed noFee s a xs]
  exact h.funded xs i op fit a

/-- **A holder whose claims fall by another's step is paid for them.** Where what `who` has of `k` falls in a step that is
not its own, the kind is one that anybody may pay out, it can be given up there, and the step pays `who` no less than its
terms give for what fell: as the one holder the step pays, or as its share of a step that pays several. -/
theorem Honors.lowered_is_paid (h : Honors c inv) {s t : S} {x : Act H A} (i : inv s) (st : c.step s x t) (who : H) (k : K)
    (lt : c.has t who k < c.has s who k) (other : x.who ≠ some who) :
    (c.terms k).pushed (c.view k s) = true ∧ ∃ p, (c.terms k).exit (c.view k s) = some p ∧
      ((x.to = some who ∧ ∀ a, (c.has s who k - c.has t who k) * p a ≤ x.out a) ∨
        ∀ a, (c.has s who k - c.has t who k) * p a ≤ x.paidTo who a) := by
  rcases h.consent who k i st lt with ⟨own, _⟩ | ⟨to, push, _, p, hp, out⟩ | ⟨push, op, paid, _⟩
  · exact absurd own other
  · exact ⟨push, p, hp, .inl ⟨to, out⟩⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp op
    refine ⟨push, p, hp, .inr fun a => ?_⟩
    have one := paid [k] (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩) a
    have e : c.pays s k a = p a := by unfold Component.pays; rw [hp]
    simp only [pushedToBy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, e] at one
    exact one

/-! ## A component over other names for its assets -/

section ReindexAsset

variable {B : Type}

/-- An amount of each `A` as an amount of each `B`: of `b`, what it is of the `A` that `b` names, and nothing where `b`
names none. -/
def pull (invF : B → Option A) (p : A → Nat) (b : B) : Nat :=
  match invF b with
  | some a => p a
  | none => 0

theorem pull_le {invF : B → Option A} {p q : A → Nat} (le : ∀ a, p a ≤ q a) (b : B) :
    pull invF p b ≤ pull invF q b := by
  unfold pull
  cases invF b with
  | none => exact Nat.le_refl _
  | some a => exact le a

/-- At the name of `a`, an amount is what it is of `a`. -/
theorem pull_at {f : A → B} {invF : B → Option A} (ret : ∀ a, invF (f a) = some a) (p : A → Nat) (a : A) :
    pull invF p (f a) = p a := by
  unfold pull; rw [ret a]

def Terms.reindexAsset (invF : B → Option A) (T : Terms A) : Terms B where
  View := T.View
  exit v := (T.exit v).map (pull invF)
  drift := T.drift
  hand := pull invF T.hand
  fee v := pull invF (T.fee v)
  pushed := T.pushed
  due := T.due

def Act.reindexAsset (invF : B → Option A) (x : Act H A) : Act H B where
  who := x.who
  to := x.to
  out := pull invF x.out
  put := pull invF x.put
  paidTo h := pull invF (x.paidTo h)

theorem Act.Free.reindexAsset (invF : B → Option A) {x : Act H A} (free : x.Free) : (x.reindexAsset invF).Free := by
  refine ⟨free.1, free.2.1, fun b => ?_, fun b => ?_⟩
  · show pull invF x.out b = 0
    unfold pull
    cases invF b with
    | none => rfl
    | some a => exact free.2.2.1 a
  · show pull invF x.put b = 0
    unfold pull
    cases invF b with
    | none => rfl
    | some a => exact free.2.2.2 a

/-- A component whose assets are `A`, with each asset under the name that `invF` reads back: the assets of a ledger that
the component's own are some of. A name that `invF` reads as none is an asset the component neither holds nor moves. -/
def Component.reindexAsset (invF : B → Option A) (c : Component S A K H) : Component S B K H where
  terms k := (c.terms k).reindexAsset invF
  view k s := c.view k s
  has := c.has
  held s := pull invF (c.held s)
  now := c.now
  step s y t := ∃ x : Act H A, y = x.reindexAsset invF ∧ c.step s x t

theorem Component.reindexAsset_open (invF : B → Option A) (c : Component S A K H) (s : S) (k : K) :
    (c.reindexAsset invF).Open s k ↔ c.Open s k := by
  show ((((c.terms k).exit (c.view k s)).map (pull invF)).isSome = true) ↔ (((c.terms k).exit (c.view k s)).isSome = true)
  rw [Option.isSome_map]

theorem Component.reindexAsset_pays (invF : B → Option A) (c : Component S A K H) (s : S) (k : K) (b : B) :
    (c.reindexAsset invF).pays s k b = pull invF (c.pays s k) b := by
  unfold Component.pays
  simp only [Component.reindexAsset, Terms.reindexAsset]
  cases (c.terms k).exit (c.view k s) with
  | none => unfold pull; cases invF b <;> rfl
  | some p => rfl

theorem pushedToBy_cons (c : Component S A K H) (s t : S) (h : H) (k : K) (ks : List K) (a : A) :
    pushedToBy c s t h (k :: ks) a = (c.has s h k - c.has t h k) * c.pays s k a + pushedToBy c s t h ks a := by
  simp [pushedToBy]

theorem tenderedBy_reindexAsset (invF : B → Option A) (c : Component S A K H) (s t : S) (h : H) (b : B) :
    ∀ ks : List K, tenderedBy (c.reindexAsset invF) s t h ks b = pull invF (tenderedBy c s t h ks) b
  | [] => by unfold pull; cases invF b <;> rfl
  | k :: ks => by
    rw [tenderedBy_cons, tenderedBy_reindexAsset invF c s t h b ks]
    show (c.has s h k - c.has t h k) * pull invF (c.terms k).hand b + pull invF (tenderedBy c s t h ks) b =
      pull invF (tenderedBy c s t h (k :: ks)) b
    unfold pull
    cases invF b with
    | none => simp
    | some a => simp [tenderedBy_cons]

theorem pushedToBy_reindexAsset (invF : B → Option A) (c : Component S A K H) (s t : S) (h : H) (b : B) :
    ∀ ks : List K, pushedToBy (c.reindexAsset invF) s t h ks b = pull invF (pushedToBy c s t h ks) b
  | [] => by unfold pull; cases invF b <;> rfl
  | k :: ks => by
    rw [pushedToBy_cons, pushedToBy_reindexAsset invF c s t h b ks, Component.reindexAsset_pays]
    show (c.has s h k - c.has t h k) * pull invF (c.pays s k) b + pull invF (pushedToBy c s t h ks) b =
      pull invF (pushedToBy c s t h (k :: ks)) b
    unfold pull
    cases invF b with
    | none => simp
    | some a => simp [pushedToBy_cons]

theorem sum_pull (invF : B → Option A) (g : H → A → Nat) (b : B) :
    ∀ hs : List H, (hs.map fun h' => pull invF (g h') b).sum = pull invF (fun a => (hs.map fun h' => g h' a).sum) b
  | [] => by unfold pull; cases invF b <;> rfl
  | h :: hs => by
    simp only [List.map_cons, List.sum_cons, sum_pull invF g b hs]
    unfold pull
    cases invF b with
    | none => rfl
    | some a => simp

theorem Idle.reindexAsset (invF : B → Option A) {s t : S} (r : Idle c s t) : Idle (c.reindexAsset invF) s t := by
  induction r with
  | refl => exact .refl
  | tail _ st free now has ih => exact .tail ih ⟨_, rfl, st⟩ (Act.Free.reindexAsset invF free) now has

/-- **A component keeps its terms under other names for its assets.** -/
theorem Honors.reindexAsset (invF : B → Option A) (h : Honors c inv) : Honors (c.reindexAsset invF) inv where
  keeps := fun i ⟨_, _, st⟩ => h.keeps i st
  clock := fun i ⟨_, _, st⟩ => h.clock i st
  balance := fun {s t _} i ⟨x, hy, st⟩ b => by
    subst hy
    show pull invF (c.held t) b + pull invF x.out b = pull invF (c.held s) b + pull invF x.put b
    unfold pull
    cases invF b with
    | none => rfl
    | some a => exact h.balance i st a
  drifts := fun k i ⟨_, _, st⟩ os ot => h.drifts k i st os ot
  stays := fun {s t _} k i ⟨_, _, st⟩ op ot =>
    (c.reindexAsset_open invF t k).2 (h.stays k i st ((c.reindexAsset_open invF s k).1 op) ot)
  consent := fun {s t _} who k i ⟨x, hy, st⟩ lt => by
    subst hy
    rcases h.consent who k i st lt with ⟨hw, htend⟩ | ⟨hto, hpushed, honly, p, hex, hout⟩ | ⟨hpushed, hop, hpaid, hsum⟩
    · refine .inl ⟨hw, fun ks nd b => ?_⟩
      rw [tenderedBy_reindexAsset]
      exact pull_le (htend ks nd) b
    · refine .inr (.inl ⟨hto, hpushed, honly, pull invF p, ?_, fun b => ?_⟩)
      · show ((c.terms k).exit (c.view k s)).map (pull invF) = some (pull invF p)
        rw [hex]; rfl
      · show (c.has s who k - c.has t who k) * pull invF p b ≤ pull invF x.out b
        unfold pull
        cases invF b with
        | none => simp
        | some a => exact hout a
    · refine .inr (.inr ⟨hpushed, ?_, fun ks nd b => ?_, fun hs nd b => ?_⟩)
      · show (((c.terms k).exit (c.view k s)).map (pull invF)).isSome = true
        rw [Option.isSome_map]; exact hop
      · rw [pushedToBy_reindexAsset]
        exact pull_le (hpaid ks nd) b
      · show (hs.map fun h' => pull invF (x.paidTo h') b).sum ≤ pull invF x.out b
        rw [sum_pull]
        exact pull_le (hsum hs nd) b
  collects := fun {s} who k {pB} n i can pos has => by
    have can' : ((c.terms k).exit (c.view k s)).map (pull invF) = some pB := can
    obtain ⟨pA, hpA, rfl⟩ := Option.map_eq_some_iff.1 can'
    obtain ⟨x, t, st, hw, hto, hout, hput, hself, hother, hnow, hview⟩ := h.collects who k n i hpA pos has
    refine ⟨x.reindexAsset invF, t, ⟨x, rfl, st⟩, hw, hto, fun b => ?_, fun b => ?_, hself, hother, hnow, hview⟩
    · show pull invF x.out b = n * pull invF pA b
      unfold pull
      cases invF b with
      | none => simp
      | some a => exact hout a
    · show pull invF x.put b = n * (pull invF (c.terms k).hand b + pull invF ((c.terms k).fee (c.view k s)) b)
      unfold pull
      cases invF b with
      | none => simp
      | some a => exact hput a
  ticks := fun u i later => by
    obtain ⟨x, t, st, free, hnow, hhas⟩ := h.ticks u i later
    exact ⟨x.reindexAsset invF, t, ⟨x, rfl, st⟩, Act.Free.reindexAsset invF free, hnow, hhas⟩
  opens := fun k i due out => by
    obtain ⟨t, idle, op⟩ := h.opens k i due out
    exact ⟨t, idle.reindexAsset invF, (c.reindexAsset_open invF t k).2 op⟩

/-- Under the name of one of its assets a component holds what it holds of that asset. -/
theorem Component.reindexAsset_held {f : A → B} {invF : B → Option A} (ret : ∀ a, invF (f a) = some a)
    (c : Component S A K H) (s : S) (a : A) : (c.reindexAsset invF).held s (f a) = c.held s a :=
  pull_at ret (c.held s) a

end ReindexAsset

/-! ## Claims that are parts of a unit -/

/-- A reserve against claims that are counted in parts: `denom` of collateral is `scale` of a claim's parts, and `dust` is
what the collateral has over the claims. So claims are divided and joined in whole parts, and nothing is rounded. -/
structure RationalRepresentation where
  denom : Nat
  scale : Nat
  collateral : Nat
  claimUnits : Nat
  dust : Nat
  denomPos : 0 < denom
  scalePos : 0 < scale
  dustLt : dust < scale
  exact : denom * collateral = scale * claimUnits + dust
  deriving DecidableEq, Repr

/-- What `n` parts are redeemed for: rounded down, so what stays covers the parts that stay. -/
def RationalRepresentation.payoutFor (r : RationalRepresentation) (n : Nat) : Nat :=
  (r.scale * n) / r.denom

/-- **Redeeming some parts leaves the others covered**: the reserve has what `n` of its parts are redeemed for, and what
stays is no less than the parts that stay and the dust. -/
theorem RationalRepresentation.payout_funded (r : RationalRepresentation) {n : Nat} (hn : n ≤ r.claimUnits) :
    r.payoutFor n ≤ r.collateral ∧
      r.scale * (r.claimUnits - n) + r.dust ≤ r.denom * (r.collateral - r.payoutFor n) := by
  have hmul : r.scale * n ≤ r.scale * r.claimUnits := Nat.mul_le_mul_left r.scale hn
  have hex := r.exact
  have hdiv : r.denom * r.payoutFor n ≤ r.scale * n := Nat.mul_div_le (r.scale * n) r.denom
  have hp : r.payoutFor n ≤ r.collateral := Nat.le_of_mul_le_mul_left (by omega) r.denomPos
  refine ⟨hp, ?_⟩
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

/-- **Redeeming in two goes is worth no more than in one.** -/
theorem RationalRepresentation.split_payout_superadditive (r : RationalRepresentation) (u₁ u₂ : Nat) :
    r.payoutFor u₁ + r.payoutFor u₂ ≤ r.payoutFor (u₁ + u₂) := by
  unfold payoutFor
  have h₁ := Nat.mul_div_le (r.scale * u₁) r.denom
  have h₂ := Nat.mul_div_le (r.scale * u₂) r.denom
  refine (Nat.le_div_iff_mul_le r.denomPos).2 ?_
  rw [Nat.add_mul, Nat.mul_add]
  have : (r.scale * u₁ / r.denom) * r.denom = r.denom * (r.scale * u₁ / r.denom) := Nat.mul_comm _ _
  have : (r.scale * u₂ / r.denom) * r.denom = r.denom * (r.scale * u₂ / r.denom) := Nat.mul_comm _ _
  omega

/-- Three claims of a third each against one unit of collateral, and one of them redeemed. -/
def thirds : RationalRepresentation := ⟨3, 1, 1, 3, 0, by decide, by decide, by decide, by decide⟩

theorem thirds_redeem : thirds.payoutFor 1 = 0 ∧ thirds.payoutFor 3 = 1 := by decide

/-! ## Two kinds given up in one step hand in for both -/

section MultiKindTooth

/-- Two kinds, each paid one for one: a unit of the first hands in 3 and a unit of the second 4. -/
def badTwoKindTerms (k : Bool) : Terms Unit where
  View := Unit
  exit _ := some fun _ => if k then 4 else 3
  drift _ _ := True
  hand _ := if k then 4 else 3
  pushed _ := false
  due := 0

/-- A step that takes one unit of each kind from its holder and has it hand in 4: enough for either, and not for both. -/
inductive BadWipeStep : (Bool → Nat) × Nat → Act Unit Unit → (Bool → Nat) × Nat → Prop
  | wipeBoth :
      BadWipeStep (fun _ => 1, 7) ⟨some (), none, fun _ => 0, fun _ => 4, fun _ _ => 0⟩ (fun _ => 0, 11)

def badTwoKindComponent : Component ((Bool → Nat) × Nat) Unit Bool Unit where
  terms := badTwoKindTerms
  view _ _ := ()
  has s _ k := s.1 k
  held s _ := s.2
  now _ := 0
  step := BadWipeStep

/-- **A step that lowers two kinds hands in for both.** Each kind by itself is met by the 4 that is handed in (`3 ≤ 4`,
`4 ≤ 4`), and the component does not keep its terms: `consent` asks for the sum, 7. -/
#tooth tooth_multikind_max_wipeout_refused :
    let s₀ : (Bool → Nat) × Nat := (fun _ => 1, 7)
    let s₁ : (Bool → Nat) × Nat := (fun _ => 0, 11)
    ((badTwoKindComponent.has s₀ () false - badTwoKindComponent.has s₁ () false) * (badTwoKindTerms false).hand () ≤ 4) ∧
    ((badTwoKindComponent.has s₀ () true - badTwoKindComponent.has s₁ () true) * (badTwoKindTerms true).hand () ≤ 4) ∧
    ¬ Honors badTwoKindComponent (fun s => s = s₀ ∨ s = s₁) := by
  refine ⟨by decide, by decide, fun hon => ?_⟩
  have lt : badTwoKindComponent.has (fun _ => 0, 11) () false < badTwoKindComponent.has (fun _ => 1, 7) () false := by decide
  rcases hon.consent () false (.inl rfl) BadWipeStep.wipeBoth lt with ⟨_, htend⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩
  · have hnd : ([false, true] : List Bool).Nodup := by decide
    have h7 := htend [false, true] hnd ()
    simp [tenderedBy, badTwoKindComponent, badTwoKindTerms] at h7
  · cases hp
  · cases hp

end MultiKindTooth

/-! ## A series of bearer claims, with the pockets they are in

One series of claims that are an asset (`claimAsset`), sold one for one against `cash` up to `cap` and redeemed one for
one from the slot `dueSlot`. A pocket is what one holder has of the asset; a claim passes from pocket to pocket by its
holder's step alone. The series holds a unit of cash for every claim that is out (`Inv`), and is a `ConstructiveHonors`:
the step by which a holder empties its pocket is computed, and leaves every other pocket as it was. -/

namespace BearerSeries

/-- `f` with `v` at `w`. -/
def upd {H : Type} [DecidableEq H] (f : H → Nat) (w : H) (v : Nat) : H → Nat := fun h => if h = w then v else f h

theorem upd_self {H : Type} [DecidableEq H] (f : H → Nat) (w : H) (v : Nat) : upd f w v w = v := by simp [upd]

theorem upd_other {H : Type} [DecidableEq H] (f : H → Nat) {w h : H} (v : Nat) (ne : h ≠ w) : upd f w v h = f h := by
  simp [upd, ne]

/-- Over holders that are apart, a change of one pocket changes what they have together by that pocket, and by nothing
when it is not among them. -/
theorem sum_upd {H : Type} [DecidableEq H] (f : H → Nat) (w : H) (v : Nat) :
    ∀ hs : List H, hs.Nodup →
      (w ∉ hs → (hs.map (upd f w v)).sum = (hs.map f).sum) ∧
      (w ∈ hs → (hs.map (upd f w v)).sum + f w = (hs.map f).sum + v)
  | [], _ => ⟨fun _ => rfl, fun m => nomatch m⟩
  | h :: hs, nd => by
    obtain ⟨hNot, ndRest⟩ := List.nodup_cons.1 nd
    obtain ⟨out, inn⟩ := sum_upd f w v hs ndRest
    simp only [List.map_cons, List.sum_cons]
    by_cases e : h = w
    · rw [e, upd_self, out (e ▸ hNot)]
      exact ⟨fun m => absurd List.mem_cons_self m, fun _ => by omega⟩
    · rw [upd_other f v e]
      refine ⟨fun m => ?_, fun m => ?_⟩
      · rw [out fun x => m (List.mem_cons_of_mem _ x)]
      · rcases List.mem_cons.1 m with q | q
        · exact absurd q.symm e
        · have := inn q; omega

theorem sum_inc {H : Type} [DecidableEq H] (f : H → Nat) (w : H) (n : Nat) (hs : List H) (nd : hs.Nodup) :
    (hs.map (upd f w (f w + n))).sum ≤ (hs.map f).sum + n := by
  obtain ⟨out, inn⟩ := sum_upd f w (f w + n) hs nd
  by_cases m : w ∈ hs
  · have := inn m; omega
  · rw [out m]; omega

theorem sum_dec {H : Type} [DecidableEq H] (f : H → Nat) (w : H) {n T : Nat} (has : n ≤ f w)
    (all : ∀ hs : List H, hs.Nodup → (hs.map f).sum ≤ T) (hs : List H) (nd : hs.Nodup) :
    (hs.map (upd f w (f w - n))).sum + n ≤ T := by
  obtain ⟨out, inn⟩ := sum_upd f w (f w - n) hs nd
  by_cases m : w ∈ hs
  · have := inn m; have := all hs nd; omega
  · have := all (w :: hs) (List.nodup_cons.2 ⟨m, nd⟩)
    rw [List.map_cons, List.sum_cons] at this
    rw [out m]; omega

structure State (H : Type) where
  now : Nat
  cashHeld : Nat
  cap : Nat
  /-- What each holder has of the claim. -/
  pocket : H → Nat
  /-- How many claims are out. -/
  totalOut : Nat

/-- A claim due at `dueSlot` that is the asset `claimAsset`: whoever hands one in from then on is paid one of `cash`. -/
def terms {A : Type} [DecidableEq A] (cash claimAsset : A) (dueSlot : Nat) : Terms A where
  View := Bool
  exit mature := if mature then some fun a => if a = cash then 1 else 0 else none
  drift v w := v = true → w = true
  hand a := if a = claimAsset then 1 else 0
  pushed _ := false
  due := dueSlot

/-- Time passes; somebody pays `n` and has `n` claims more; a holder passes `n` claims to another pocket; or a holder
hands `n` claims in, from the due slot on, for `n`. -/
inductive Step {A H : Type} [DecidableEq A] [DecidableEq H] (cash claimAsset : A) (dueSlot : Nat) :
    State H → Act H A → State H → Prop
  | wait (s : State H) (u : Nat) (later : s.now ≤ u) :
      Step cash claimAsset dueSlot s ⟨none, none, fun _ => 0, fun _ => 0, fun _ _ => 0⟩ { s with now := u }
  | issue (s : State H) (who : H) (n : Nat) (room : s.totalOut + n ≤ s.cap) :
      Step cash claimAsset dueSlot s
        ⟨some who, some who, fun a => if a = claimAsset then n else 0, fun a => if a = cash then n else 0, fun _ _ => 0⟩
        { s with cashHeld := s.cashHeld + n, pocket := upd s.pocket who (s.pocket who + n), totalOut := s.totalOut + n }
  | transfer (s : State H) (src dst : H) (n : Nat) (hne : src ≠ dst) (has : n ≤ s.pocket src) :
      Step cash claimAsset dueSlot s
        ⟨some src, some dst, fun a => if a = claimAsset then n else 0, fun a => if a = claimAsset then n else 0, fun _ _ => 0⟩
        { s with pocket := upd (upd s.pocket src (s.pocket src - n)) dst (s.pocket dst + n) }
  | redeem (s : State H) (who : H) (n : Nat) (due : dueSlot ≤ s.now) (pos : 0 < n) (has : n ≤ s.pocket who) :
      Step cash claimAsset dueSlot s
        ⟨some who, some who, fun a => if a = cash then n else 0, fun a => if a = claimAsset then n else 0, fun _ _ => 0⟩
        { s with cashHeld := s.cashHeld - n, pocket := upd s.pocket who (s.pocket who - n), totalOut := s.totalOut - n }

/-- The series: it holds the cash, and of `cap` claims those that are not out. -/
def component {A H : Type} [DecidableEq A] [DecidableEq H] (cash claimAsset : A) (dueSlot : Nat) :
    Component (State H) A Unit H where
  terms _ := terms cash claimAsset dueSlot
  view _ s := decide (dueSlot ≤ s.now)
  has s h _ := s.pocket h
  held s a := if a = cash then s.cashHeld else if a = claimAsset then s.cap - s.totalOut else 0
  now s := s.now
  step := Step cash claimAsset dueSlot

/-- A unit of cash is held for every claim that is out, no more are out than the cap, and holders that are apart have
together no more than are out. -/
def Inv {H : Type} (s : State H) : Prop :=
  s.totalOut ≤ s.cashHeld ∧ s.totalOut ≤ s.cap ∧ ∀ hs : List H, hs.Nodup → (hs.map s.pocket).sum ≤ s.totalOut

theorem pocket_le {H : Type} {s : State H} (i : Inv s) (h : H) : s.pocket h ≤ s.totalOut := by
  have := i.2.2 [h] (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
  simpa using this

/-- A series with nothing out. -/
theorem sum_map_zero {H : Type} : ∀ hs : List H, (hs.map fun _ => 0).sum = 0
  | [] => rfl
  | _ :: hs => by rw [List.map_cons, List.sum_cons, sum_map_zero hs]

theorem inv_start {H : Type} (t cap : Nat) : Inv (⟨t, 0, cap, fun _ => 0, 0⟩ : State H) :=
  ⟨Nat.le_refl 0, Nat.zero_le cap, fun hs _ => Nat.le_of_eq (sum_map_zero hs)⟩

theorem tender_bound {A : Type} [DecidableEq A] (claimAsset : A) (p n : Nat) (a : A) :
    (p - (p - n)) * (if a = claimAsset then 1 else 0) ≤ if a = claimAsset then n else 0 := by
  by_cases q : a = claimAsset
  · simp only [ite_eq_left q]; omega
  · simp only [ite_eq_right q]; omega

section
variable {A H : Type} [DecidableEq A] [DecidableEq H] {cash claimAsset : A} {dueSlot : Nat}

theorem open_iff {s : State H} : (component (H := H) cash claimAsset dueSlot).Open s () ↔ dueSlot ≤ s.now := by
  show ((if decide (dueSlot ≤ s.now) = true then some (fun a : A => if a = cash then 1 else 0) else none).isSome = true) ↔ _
  by_cases q : dueSlot ≤ s.now <;> simp [q]

/-- **From its due slot the claim can be given up.** -/
theorem open_at_due {s : State H} (due : dueSlot ≤ s.now) :
    (component (H := H) cash claimAsset dueSlot).Open s () :=
  open_iff.2 due

/-- What one claim is given up for once it is due. -/
theorem exit_due {s : State H} (due : dueSlot ≤ s.now) :
    ((component (H := H) cash claimAsset dueSlot).terms ()).exit ((component (H := H) cash claimAsset dueSlot).view () s) =
      some fun a => if a = cash then 1 else 0 := by
  show (if decide (dueSlot ≤ s.now) = true then some (fun a : A => if a = cash then 1 else 0) else none) = _
  rw [ite_eq_left (decide_eq_true due)]

theorem exit_some {s : State H} {p : A → Nat}
    (can : ((component (H := H) cash claimAsset dueSlot).terms ()).exit
      ((component (H := H) cash claimAsset dueSlot).view () s) = some p) :
    dueSlot ≤ s.now ∧ p = fun a => if a = cash then 1 else 0 := by
  have c : (if decide (dueSlot ≤ s.now) = true then some (fun a : A => if a = cash then 1 else 0) else none) = some p := can
  by_cases d : dueSlot ≤ s.now
  · rw [ite_eq_left (decide_eq_true d)] at c
    exact ⟨d, (Option.some.inj c).symm⟩
  · rw [ite_eq_right fun q => d (of_decide_eq_true q)] at c
    cases c

end

/-- **The series keeps its terms against everybody**, and its steps are computed: a holder's step that empties its pocket,
anybody's that lets time pass, and that the claim can be given up from its due slot with no step at all. -/
def constructiveHonors {A H : Type} [DecidableEq A] [DecidableEq H] (cash claimAsset : A)
    (hneAsset : claimAsset ≠ cash) (dueSlot : Nat) :
    ConstructiveHonors (component (H := H) cash claimAsset dueSlot) Inv where
  keeps := by
    intro s t x i st
    obtain ⟨hc, hcap, hp⟩ := i
    cases st with
    | wait u later => exact ⟨hc, hcap, hp⟩
    | issue who n room =>
      exact ⟨Nat.add_le_add_right hc n, room, fun hs nd =>
        Nat.le_trans (sum_inc s.pocket who n hs nd) (Nat.add_le_add_right (hp hs nd) n)⟩
    | transfer src dst n hne has =>
      refine ⟨hc, hcap, fun hs nd => ?_⟩
      have e : upd s.pocket src (s.pocket src - n) dst = s.pocket dst := upd_other _ _ (Ne.symm hne)
      have up := sum_inc (upd s.pocket src (s.pocket src - n)) dst n hs nd
      rw [e] at up
      exact Nat.le_trans up (sum_dec s.pocket src has hp hs nd)
    | redeem who n due pos has =>
      have le : n ≤ s.totalOut := Nat.le_trans has (pocket_le ⟨hc, hcap, hp⟩ who)
      refine ⟨?_, ?_, fun hs nd => ?_⟩
      · show s.totalOut - n ≤ s.cashHeld - n
        omega
      · show s.totalOut - n ≤ s.cap
        omega
      · have := sum_dec s.pocket who has hp hs nd
        show (hs.map (upd s.pocket who (s.pocket who - n))).sum ≤ s.totalOut - n
        omega
  clock := by
    intro s t x _ st
    cases st with
    | wait u later => exact later
    | issue who n room => exact Nat.le_refl _
    | transfer src dst n hne has => exact Nat.le_refl _
    | redeem who n due pos has => exact Nat.le_refl _
  balance := by
    intro s t x i st a
    have i' := i
    obtain ⟨hc, hcap, hp⟩ := i
    cases st with
    | wait u later => rfl
    | issue who n room =>
      show (if a = cash then s.cashHeld + n else if a = claimAsset then s.cap - (s.totalOut + n) else 0) +
          (if a = claimAsset then n else 0) =
        (if a = cash then s.cashHeld else if a = claimAsset then s.cap - s.totalOut else 0) + (if a = cash then n else 0)
      by_cases e₁ : a = cash
      · have e₂ : ¬ a = claimAsset := fun q => hneAsset (q.symm.trans e₁)
        simp only [ite_eq_left e₁, ite_eq_right e₂] <;> omega
      · by_cases e₂ : a = claimAsset
        · simp only [ite_eq_right e₁, ite_eq_left e₂] <;> omega
        · simp only [ite_eq_right e₁, ite_eq_right e₂] <;> omega
    | transfer src dst n hne has => rfl
    | redeem who n due pos has =>
      have le : n ≤ s.totalOut := Nat.le_trans has (pocket_le i' who)
      show (if a = cash then s.cashHeld - n else if a = claimAsset then s.cap - (s.totalOut - n) else 0) +
          (if a = cash then n else 0) =
        (if a = cash then s.cashHeld else if a = claimAsset then s.cap - s.totalOut else 0) +
          (if a = claimAsset then n else 0)
      by_cases e₁ : a = cash
      · have e₂ : ¬ a = claimAsset := fun q => hneAsset (q.symm.trans e₁)
        simp only [ite_eq_left e₁, ite_eq_right e₂] <;> omega
      · by_cases e₂ : a = claimAsset
        · simp only [ite_eq_right e₁, ite_eq_left e₂] <;> omega
        · simp only [ite_eq_right e₁, ite_eq_right e₂] <;> omega
  drifts := by
    intro s t x k _ st _ _
    refine .inr fun was => ?_
    cases st with
    | wait u later => exact decide_eq_true (Nat.le_trans (of_decide_eq_true was) later)
    | issue who n room => exact was
    | transfer src dst n hne has => exact was
    | redeem who n due pos has => exact was
  stays := by
    intro s t x k _ st op _
    have d : dueSlot ≤ s.now := open_iff.1 op
    cases st with
    | wait u later => exact open_iff.2 (Nat.le_trans d later)
    | issue who n room => exact open_iff.2 d
    | transfer src dst n hne has => exact open_iff.2 d
    | redeem who n due pos has => exact open_iff.2 d
  consent := by
    intro s t x h k _ st lt
    cases st with
    | wait u later => exact absurd lt (Nat.lt_irrefl _)
    | issue who n room =>
      have lt' : upd s.pocket who (s.pocket who + n) h < s.pocket h := lt
      by_cases e : h = who
      · rw [e, upd_self] at lt'; omega
      · rw [upd_other _ _ e] at lt'; omega
    | transfer src dst n hne has =>
      have lt' : upd (upd s.pocket src (s.pocket src - n)) dst (s.pocket dst + n) h < s.pocket h := lt
      by_cases e : h = dst
      · rw [e, upd_self] at lt'; omega
      · rw [upd_other _ _ e] at lt'
        by_cases e' : h = src
        · refine .inl ⟨congrArg some e'.symm, tenderedBy_le_of_single_kind _ (k₀ := ()) (fun _ _ => rfl) fun a => ?_⟩
          show (s.pocket h - upd (upd s.pocket src (s.pocket src - n)) dst (s.pocket dst + n) h) *
            (if a = claimAsset then 1 else 0) ≤ if a = claimAsset then n else 0
          rw [upd_other _ _ e, e', upd_self]
          exact tender_bound claimAsset _ n a
        · rw [upd_other _ _ e'] at lt'; omega
    | redeem who n due pos has =>
      have lt' : upd s.pocket who (s.pocket who - n) h < s.pocket h := lt
      by_cases e : h = who
      · refine .inl ⟨congrArg some e.symm, tenderedBy_le_of_single_kind _ (k₀ := ()) (fun _ _ => rfl) fun a => ?_⟩
        show (s.pocket h - upd s.pocket who (s.pocket who - n) h) * (if a = claimAsset then 1 else 0) ≤
          if a = claimAsset then n else 0
        rw [e, upd_self]
        exact tender_bound claimAsset _ n a
      · rw [upd_other _ _ e] at lt'; omega
  collect := fun {s} h k {p} n _ can pos has =>
    if hd : dueSlot ≤ s.now then
      { act := ⟨some h, some h, fun a => if a = cash then n else 0, fun a => if a = claimAsset then n else 0, fun _ _ => 0⟩
        next := { s with cashHeld := s.cashHeld - n, pocket := upd s.pocket h (s.pocket h - n), totalOut := s.totalOut - n }
        step := Step.redeem s h n hd pos has
        whoEq := rfl
        toEq := rfl
        outEq := fun a => by
          rw [(exit_some can).2]
          show (if a = cash then n else 0) = n * (if a = cash then 1 else 0)
          by_cases q : a = cash
          · simp only [ite_eq_left q] <;> omega
          · simp only [ite_eq_right q] <;> omega
        putEq := fun a => by
          show (if a = claimAsset then n else 0) = n * ((if a = claimAsset then 1 else 0) + 0)
          by_cases q : a = claimAsset
          · simp only [ite_eq_left q] <;> omega
          · simp only [ite_eq_right q] <;> omega
        hasSelf := by
          show upd s.pocket h (s.pocket h - n) h + n = s.pocket h
          rw [upd_self]; exact Nat.sub_add_cancel has
        hasOther := fun h' k' ne => by
          show upd s.pocket h (s.pocket h - n) h' = s.pocket h'
          exact upd_other _ _ (ne.resolve_right fun q => q rfl)
        nowEq := rfl
        viewEq := fun _ _ => rfl }
    else
      absurd (exit_some can).1 hd
  tick := fun {s} u _ later =>
    { act := ⟨none, none, fun _ => 0, fun _ => 0, fun _ _ => 0⟩
      next := { s with now := u }
      step := Step.wait s u later
      free := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
      nowEq := rfl
      hasEq := fun _ _ => rfl }
  openAt := fun {s} _ _ due _ =>
    { opened := s
      trace := .refl
      payout := fun a => if a = cash then 1 else 0
      exitEq := exit_due due }

section
variable {A H : Type} [DecidableEq A] [DecidableEq H] {cash claimAsset : A} {dueSlot : Nat}

theorem honors (hneAsset : claimAsset ≠ cash) : Honors (component (H := H) cash claimAsset dueSlot) Inv :=
  (constructiveHonors cash claimAsset hneAsset dueSlot).toHonors

/-- A real advance of this series' clock can only be a wait. It neither moves
assets nor credits a push to any pocket, and preserves the entire non-clock state. -/
theorem Step.clock_advance_free {s t : State H} {x : Act H A}
    (step : Step cash claimAsset dueSlot s x t) (later : s.now < t.now) :
    x.Free ∧ (∀ h a, x.paidTo h a = 0) ∧ t = { s with now := t.now } := by
  cases step with
  | wait => exact ⟨⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, rfl⟩
  | issue | transfer | redeem => exact absurd later (Nat.lt_irrefl _)

/-- Any permitted change of maturity view preserves every open per-asset payout.
A mature view cannot drift back to an immature one. -/
theorem drift_weaklyImproves (cash claimAsset : A) (dueSlot : Nat) (v w : Bool)
    (drift : (terms cash claimAsset dueSlot).drift v w) :
    (terms cash claimAsset dueSlot).WeaklyImproves v w := by
  change (v = true → w = true) at drift
  intro p hp
  cases v with
  | false => cases hp
  | true =>
    have mature := drift rfl
    subst w
    exact ⟨p, hp, fun _ => Nat.le_refl _⟩

/-- Once open, an exit remains worth at least the original payout throughout
any history of other holders' actions. -/
theorem holder_payout_monotone (hneAsset : claimAsset ≠ cash) {s t : State H} (i : Inv s) {who : H}
    (others : Others (component cash claimAsset dueSlot) who s t) (pos : 0 < s.pocket who) {p : A → Nat}
    (can : (terms cash claimAsset dueSlot).exit (decide (dueSlot ≤ s.now)) = some p) :
    ∃ q, (terms cash claimAsset dueSlot).exit (decide (dueSlot ≤ t.now)) = some q ∧ ∀ a, p a ≤ q a :=
  (honors (H := H) (dueSlot := dueSlot) hneAsset).stayer_payout_monotone (k := ()) (fun _ _ => rfl)
    (drift_weaklyImproves cash claimAsset dueSlot) i others pos can

/-- **From the due slot on a holder is paid one of cash for every claim in its pocket**, after any sales, transfers and
redemptions of anybody, by a step of its own after anybody's that lets time pass. -/
theorem pocket_is_paid (hneAsset : claimAsset ≠ cash) {s w : State H} (i : Inv s)
    (before : Reach (component (H := H) cash claimAsset dueSlot) s w) (who : H) (pos : 0 < w.pocket who) (u : Nat)
    (due : dueSlot ≤ u) (later : w.now ≤ u) :
    ∃ t x v, t = { w with now := u } ∧
      Step cash claimAsset dueSlot w ⟨none, none, fun _ => 0, fun _ => 0, fun _ _ => 0⟩ t ∧
      Step cash claimAsset dueSlot t x v ∧ x.who = some who ∧ x.to = some who ∧
      x.out cash = w.pocket who ∧ x.put claimAsset = w.pocket who ∧ v.pocket who = 0 ∧
      v.cashHeld + w.pocket who = w.cashHeld ∧ v.totalOut + w.pocket who = w.totalOut ∧
      (∀ h, h ≠ who → v.pocket h = w.pocket h) ∧ Inv v := by
  have hon := honors (H := H) (dueSlot := dueSlot) hneAsset
  have iw := hon.reach i before
  have funded := pocket_le iw who
  have waitStep := Step.wait (cash := cash) (claimAsset := claimAsset) (dueSlot := dueSlot) w u later
  have redeemStep := Step.redeem (cash := cash) (claimAsset := claimAsset) (dueSlot := dueSlot)
    { w with now := u } who (w.pocket who) due pos (Nat.le_refl _)
  exact ⟨_, _, _, rfl, waitStep, redeemStep, rfl, rfl, ite_eq_left rfl, ite_eq_left rfl,
    by simp [upd_self], Nat.sub_add_cancel (Nat.le_trans funded iw.1), Nat.sub_add_cancel funded,
    fun _ ne => upd_other _ _ ne, hon.keeps (hon.keeps iw waitStep) redeemStep⟩

/-- **A holder's exit is its own pocket's alone.** The step by which `who` hands in `n` claims that are due pays `n` of
cash, takes `n` of the claim, and leaves every other holder's pocket, the time and what is seen of the claim as they
were. -/
theorem exit_leaves_frame (hneAsset : claimAsset ≠ cash) {s : State H} (i : Inv s) (who : H) (n : Nat)
    (due : dueSlot ≤ s.now) (pos : 0 < n) (has : n ≤ s.pocket who) :
    ∃ x t, Step cash claimAsset dueSlot s x t ∧ x.who = some who ∧ x.to = some who ∧ x.out cash = n ∧
      x.put claimAsset = n ∧ t.pocket who + n = s.pocket who ∧ (∀ h, h ≠ who → t.pocket h = s.pocket h) ∧
      t.now = s.now ∧ Inv t := by
  have hon := honors (H := H) (dueSlot := dueSlot) hneAsset
  obtain ⟨x, t, st, hw, to, out, put, self, other, now, _⟩ := hon.collects who () n i (exit_due due) pos has
  refine ⟨x, t, st, hw, to, ?_, ?_, self, fun h ne => other h () (.inl ne), now, hon.keeps i st⟩
  · rw [out cash]
    show n * (if cash = cash then 1 else 0) = n
    rw [ite_eq_left rfl, Nat.mul_one]
  · rw [put claimAsset]
    show n * ((if claimAsset = claimAsset then 1 else 0) + 0) = n
    rw [ite_eq_left rfl]
    omega

end

end BearerSeries

#assert_std_axioms Terms.weaklyImproves_of_bonus Terms.Drifts.weaklyImproves tenderedBy_le_of_single_kind ConstructiveHonors.toHonors Honors.clock_reach
  Honors.untouched Honors.kept Honors.open_persists_for_holder Honors.stayer_payout_monotone Honors.paid Honors.due_paid
  DueExitPlan.preTrace ConstructiveHonors.buildDueExit PaymentTrace.reach PaymentTrace.nil_eq tooth_skipping_payment_refused
  tooth_due_plan_refuses_early_or_changed Honors.all_paid Honors.funded
  Honors.funded_no_fee Honors.lowered_is_paid Honors.reindexAsset
  Component.reindexAsset_held RationalRepresentation.payout_funded RationalRepresentation.split_payout_superadditive
  thirds_redeem tooth_multikind_max_wipeout_refused BearerSeries.sum_upd BearerSeries.inv_start BearerSeries.honors
  BearerSeries.Step.clock_advance_free BearerSeries.drift_weaklyImproves BearerSeries.holder_payout_monotone
  BearerSeries.pocket_is_paid BearerSeries.exit_leaves_frame BearerSeries.open_at_due

end PanZk.Zkvm.Rights
