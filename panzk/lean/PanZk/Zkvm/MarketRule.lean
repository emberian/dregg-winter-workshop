-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# What a market's number is: a function of the states of chains

The rule of a `PartitionMarket` (`solana_squared::market_rule`). A `Feed` names 256 bits of the state of a chain: a block of an account's record in a
ledger like this one, or of what the account's commitment is of; 32 bytes of a Solana account's data; a storage slot of an Ethereum contract. A `Read` makes a
number of them. A `Path` takes the number at the times of a `Window` and makes one of all: the last, the mean, the least, the most, whether a level was
touched, how many times it was inside a range. A `Rule` is a path, the median of several (such as an odd-quorum ensemble over independent chain feeds),
the cell of two rules together or of one given another (`B | A = a`). Every rule is a pure function of chain state; signer-median rules do not exist.

What somebody knows of the chains is a `View`: the blocks at the times that it has. Views of one history are parts of one view (`Part`).

* `eval_mono`: what a rule comes to by a part of the history it comes to by all of it. `receivers_agree`: so two who know different parts never come to two
  numbers.
* `touch_needs_one`: that a level was touched is known from one time, before the others have come; `touch_by_all`: that it was not, from all.
* `off_condition_ignores`: a market on `b` given `a` is settled by `a` alone where the condition fails. `joint_cell`, `given_is_a_row`: the cells of two rules
  are pairs of cells, and those given a row of the one are that row.
* `shown_part`, `shown_agree`: what receivers were shown is of one history where evidence is of one block alone, which `MarketEvidence` proves of ledgers.
* `mean_between`, `least_most`, `median_of_paths_between`, `odd_quorum_ensemble_between`: where each number is among the samples, including odd-quorum `2f + 1` chain-feed ensembles.
* `Rule.proved`, `says_iff_eval`, `says_unique`: every rule is proved from chain state and says at most one number, the one that it evaluates to.
-/

namespace PanZk.Zkvm.SolanaSquared.MarketRule

set_option autoImplicit false

/-! ## Where a number is read -/

/-- 256 bits of the state of a chain, as a number. -/
inductive Feed where
  /-- In the ledger `inst`, of the account at `key`: block `block` of its record, or, below it, the block at the end of the way `way` down the tree of hashes that this
  block is the root of; `true` is right. -/
  | ledger (inst key block : Nat) (way : List Bool)
  /-- Of the Solana account `address`, 32 bytes of its data from `offset` on, the first the lowest. -/
  | solana (chain address offset : Nat)
  /-- The storage word `slot` of the contract `account`. -/
  | evm (chain account slot : Nat)
  deriving DecidableEq, Repr

/-- `n` bits from bit `lo` on. -/
structure Bits where
  lo : Nat
  n : Nat
  deriving DecidableEq, Repr

def Bits.of (b : Bits) (x : Nat) : Nat := x / 2 ^ b.lo % 2 ^ b.n

/-- The most a number is: what is over it is it. -/
def most : Nat := 2 ^ 64 - 1

def cap (n : Nat) : Nat := min n most

/-- How the number is in the bits. -/
inductive Read where
  | whole (a : Bits)
  /-- `unit` times the one over the other: a price, of two reserves. -/
  | ratio (a b : Bits) (unit : Nat)
  /-- `unit` times the square of a root, whose lowest `cut` bits are left out and whose square then has `shift` bits after the point: a price, of the root that a pool keeps. -/
  | square (a : Bits) (cut shift unit : Nat)
  /-- The same price the other way around. -/
  | inverse (a : Bits) (cut shift unit : Nat)
  deriving DecidableEq, Repr

/-- `n / d`, and the most there is over nothing. -/
def over (n d : Nat) : Nat := if d = 0 then most else cap (n / d)

/-- A root of 64 bits at most, or the most. -/
def rootOf (a : Bits) (cut x : Nat) : Nat := cap (a.of x / 2 ^ cut)

def Read.of : Read → Nat → Nat
  | .whole a, x => cap (a.of x)
  | .ratio a b unit, x => over (a.of x * unit) (b.of x)
  | .square a cut shift unit, x => cap (rootOf a cut x * rootOf a cut x * unit / 2 ^ shift)
  | .inverse a cut shift unit, x => over (unit * 2 ^ shift) (rootOf a cut x * rootOf a cut x)

theorem cap_le (n : Nat) : cap n ≤ most := Nat.min_le_right _ _

/-- Every number is one that fits. -/
theorem Read.of_le (r : Read) (x : Nat) : r.of x ≤ most := by
  cases r <;> simp only [Read.of, over]
  any_goals exact cap_le _
  all_goals split
  any_goals exact Nat.le_refl _
  all_goals exact cap_le _

/-! ## What is known of the chains -/

/-- The block of a feed at a time, where it is known. -/
abbrev View := Feed → Nat → Option Nat

/-- `K` knows a part of what `V` does, and nothing else. -/
def Part (K V : View) : Prop := ∀ f t x, K f t = some x → V f t = some x

theorem Part.refl (V : View) : Part V V := fun _ _ _ h => h
theorem Part.trans {A B C : View} (h : Part A B) (g : Part B C) : Part A C := fun f t x e => g f t x (h f t x e)

/-! ## Windows -/

/-- The times `start`, `start + every`, …, `count` of them. -/
structure Window where
  start : Nat
  every : Nat
  count : Nat
  deriving DecidableEq, Repr

def Window.times (w : Window) : List Nat := (List.range w.count).map fun i => w.start + i * w.every

/-- What a path is asked. -/
inductive Stat where
  | last
  /-- Rounded down. The times are evenly apart, so it is an average over time. -/
  | mean
  | least
  | most
  /-- `1` when some sample is at `level` or over it (`up`), or at it or under it, and `0` when none is. -/
  | touches (up : Bool) (level : Nat)
  /-- How many samples are from `lo` to `hi`. -/
  | within (lo hi : Nat)
  deriving DecidableEq, Repr

def hits (up : Bool) (level x : Nat) : Bool := if up then level ≤ x else x ≤ level

def leastOf : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: l => min x (leastOf l)

def mostOf : List Nat → Nat
  | [] => 0
  | x :: l => max x (mostOf l)

/-- Of all the samples, in order. -/
def Stat.of : Stat → List Nat → Nat
  | .last, l => l.getLastD 0
  | .mean, l => l.sum / l.length
  | .least, l => leastOf l
  | .most, l => mostOf l
  | .touches up level, l => if l.any (hits up level) then 1 else 0
  | .within lo hi, l => l.countP fun x => lo ≤ x && x ≤ hi

structure Path where
  feed : Feed
  read : Read
  window : Window
  stat : Stat
  deriving DecidableEq, Repr

/-- The samples, each where it is known. -/
def Path.samples (V : View) (p : Path) : List (Option Nat) := p.window.times.map fun t => (V p.feed t).map p.read.of

/-- All of a list, when all are there. -/
def allOf : List (Option Nat) → Option (List Nat)
  | [] => some []
  | none :: _ => none
  | some x :: l => (allOf l).map (x :: ·)

/-- **What a path comes to by what is known.** One sample that touches a level is enough to say so. Everything else takes all of them. -/
def Path.eval (V : View) (p : Path) : Option Nat :=
  if p.window.count = 0 then none else
  match p.stat with
  | .touches up level => if (p.samples V).any (fun o => o.any (hits up level)) then some 1 else (allOf (p.samples V)).map fun _ => 0
  | s => (allOf (p.samples V)).map s.of

/-! ### Knowing more -/

/-- Pointwise: whatever is known of the first list is the same in the second. -/
inductive Known : List (Option Nat) → List (Option Nat) → Prop
  | nil : Known [] []
  | cons {a b : Option Nat} {l m : List (Option Nat)} (h : ∀ x, a = some x → b = some x) (t : Known l m) : Known (a :: l) (b :: m)

theorem samples_known {K V : View} (h : Part K V) (p : Path) : Known (p.samples K) (p.samples V) := by
  unfold Path.samples
  induction p.window.times with
  | nil => exact .nil
  | cons t l ih =>
    refine .cons (fun x e => ?_) ih
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [h _ _ _ hy]

theorem Known.all {l m : List (Option Nat)} (h : Known l m) {xs : List Nat} (e : allOf l = some xs) : allOf m = some xs := by
  induction h generalizing xs with
  | nil => exact e
  | @cons a b l m hx _ ih =>
    cases a with
    | none => simp [allOf] at e
    | some x =>
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 (show (allOf l).map (x :: ·) = some xs from e)
      rw [hx x rfl]
      simp [allOf, ih hy]

theorem Known.any {l m : List (Option Nat)} (h : Known l m) (q : Nat → Bool) (e : l.any (fun o => o.any q) = true) : m.any (fun o => o.any q) = true := by
  induction h with
  | nil => exact e
  | @cons a b l m hx _ ih =>
    simp only [List.any_cons, Bool.or_eq_true] at e ⊢
    rcases e with e | e
    · cases a with
      | none => simp at e
      | some x => rw [hx x rfl]; exact .inl e
    · exact .inr (ih e)

theorem allOf_eq {l : List (Option Nat)} {xs : List Nat} (h : allOf l = some xs) : l = xs.map some := by
  induction l generalizing xs with
  | nil => cases h; rfl
  | cons a l ih =>
    cases a with
    | none => simp [allOf] at h
    | some x =>
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 (show (allOf l).map (x :: ·) = some xs from h)
      simp [ih hy]

theorem allOf_map (xs : List Nat) : allOf (xs.map some) = some xs := by
  induction xs with
  | nil => rfl
  | cons x l ih => simp [allOf, ih]

theorem any_all {l : List (Option Nat)} {xs : List Nat} (q : Nat → Bool) (h : allOf l = some xs) : l.any (fun o => o.any q) = xs.any q := by
  rw [allOf_eq h, List.any_map]; rfl

theorem Path.eval_mono {K V : View} (h : Part K V) {p : Path} {x : Nat} (e : p.eval K = some x) : p.eval V = some x := by
  have k := samples_known h p
  unfold Path.eval at e ⊢
  split at e
  · cases e
  next some_ =>
  rw [ite_eq_right some_]
  split at e
  next up level _ =>
    split at e
    · next hit => rw [ite_eq_left (k.any _ hit)]; exact e
    · next miss =>
      obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [any_all _ hxs] at miss
      rw [ite_eq_right (by rw [any_all _ (k.all hxs)]; exact miss), k.all hxs]; rfl
  · obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [k.all hxs]; rfl

/-- **With all its samples a path comes to its statistic of them.** -/
theorem Path.eval_full {V : View} {p : Path} {xs : List Nat} (some_ : p.window.count ≠ 0) (all : allOf (p.samples V) = some xs) :
    p.eval V = some (p.stat.of xs) := by
  unfold Path.eval
  rw [ite_eq_right some_]
  split
  next up level e =>
    rw [any_all _ all, all, e]
    simp only [Stat.of]
    split <;> rfl
  · rw [all]; rfl

/-- **That a level was touched takes one time**, whatever is not known of the others: before the window is over, if it was early. -/
theorem touch_needs_one {V : View} {p : Path} {up : Bool} {level t y : Nat} (s : p.stat = .touches up level) (ht : t ∈ p.window.times)
    (seen : V p.feed t = some y) (hit : hits up level (p.read.of y) = true) : p.eval V = some 1 := by
  have some_ : p.window.count ≠ 0 := fun e => by simp [Window.times, e] at ht
  unfold Path.eval
  rw [ite_eq_right some_, s]
  refine ite_eq_left (List.any_eq_true.2 ⟨some (p.read.of y), List.mem_map.2 ⟨t, ht, by rw [seen]; rfl⟩, hit⟩)

/-- **And that it was not takes all of them**: then none of them touched it. -/
theorem touch_by_all {V : View} {p : Path} {up : Bool} {level : Nat} (s : p.stat = .touches up level) (e : p.eval V = some 0) :
    ∀ t ∈ p.window.times, ∃ y, V p.feed t = some y ∧ hits up level (p.read.of y) = false := by
  unfold Path.eval at e
  split at e
  · cases e
  rw [s] at e
  simp only at e
  split at e
  · cases e
  next miss =>
  obtain ⟨xs, hxs, _⟩ := Option.map_eq_some_iff.1 e
  intro t ht
  have m : (V p.feed t).map p.read.of ∈ p.samples V := List.mem_map.2 ⟨t, ht, rfl⟩
  have m' := m
  rw [allOf_eq hxs] at m'
  obtain ⟨x, _, ex⟩ := List.mem_map.1 m'
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ex.symm
  refine ⟨y, hy, ?_⟩
  cases c : hits up level (p.read.of y) with
  | false => rfl
  | true => exact absurd (List.any_eq_true.2 ⟨_, ex ▸ m, by simpa using c⟩) miss

/-! ### Where a statistic is -/

theorem leastOf_le : ∀ {l : List Nat} {x : Nat}, x ∈ l → leastOf l ≤ x
  | [y], x, h => by simp only [List.mem_singleton] at h; subst h; exact Nat.le_refl _
  | y :: z :: l, x, h => by
    simp only [leastOf]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (leastOf_le h)

theorem le_mostOf : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ mostOf l
  | y :: l, x, h => by
    simp only [mostOf]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_mostOf h) (Nat.le_max_right _ _)

theorem leastOf_mem : ∀ {l : List Nat}, l ≠ [] → leastOf l ∈ l
  | [], h => absurd rfl h
  | [x], _ => List.mem_singleton.2 rfl
  | x :: y :: l, _ => by
    simp only [leastOf]
    rcases Nat.le_total x (leastOf (y :: l)) with h | h
    · rw [Nat.min_eq_left h]; exact List.mem_cons_self
    · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem _ (leastOf_mem (List.cons_ne_nil _ _))

theorem mostOf_mem : ∀ {l : List Nat}, l ≠ [] → mostOf l ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp [mostOf]
  | x :: y :: l, _ => by
    rw [mostOf]
    rcases Nat.le_total (mostOf (y :: l)) x with h | h
    · rw [Nat.max_eq_left h]; exact List.mem_cons_self
    · rw [Nat.max_eq_right h]; exact List.mem_cons_of_mem _ (mostOf_mem (List.cons_ne_nil _ _))

/-- The least and the most are samples, and every sample is between them. -/
theorem least_most {l : List Nat} (h : l ≠ []) :
    Stat.least.of l ∈ l ∧ Stat.most.of l ∈ l ∧ ∀ x ∈ l, Stat.least.of l ≤ x ∧ x ≤ Stat.most.of l :=
  ⟨leastOf_mem h, mostOf_mem h, fun _ m => ⟨leastOf_le m, le_mostOf m⟩⟩

theorem sum_bounds {a b : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, a ≤ x ∧ x ≤ b) → l.length * a ≤ l.sum ∧ l.sum ≤ l.length * b
  | [], _ => by simp
  | x :: l, h => by
    have h₁ := h x List.mem_cons_self
    have h₂ := sum_bounds (l := l) fun y m => h y (List.mem_cons_of_mem _ m)
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **An average is between any bounds that all samples keep**, so one sample out of `n` moves it by an `n`-th of its size at most. -/
theorem mean_between {l : List Nat} (h : l ≠ []) {a b : Nat} (all : ∀ x ∈ l, a ≤ x ∧ x ≤ b) : a ≤ Stat.mean.of l ∧ Stat.mean.of l ≤ b := by
  have pos : 0 < l.length := List.length_pos_iff.2 h
  obtain ⟨lo, hi⟩ := sum_bounds all
  exact ⟨(Nat.le_div_iff_mul_le pos).2 (by rw [Nat.mul_comm]; exact lo), Nat.div_le_of_le_mul hi⟩

/-! ## Rules -/

/-- `m` is one of the numbers, and at most half are on either side. -/
def IsMedian (m : Nat) (l : List Nat) : Prop := m ∈ l ∧ 2 * l.countP (· < m) ≤ l.length ∧ 2 * l.countP (m < ·) ≤ l.length

instance (m : Nat) (l : List Nat) : Decidable (IsMedian m l) := by unfold IsMedian; infer_instance

/-- The least median of a list, where there is one: the first of its numbers that is one and has none smaller. -/
def medianOf (l : List Nat) : Option Nat := (l.filter fun m => decide (IsMedian m l)).min?

/-- The cell of a number between `cuts`: how many it has reached (`ranges`). -/
def cellOf (cuts : List Nat) (x : Nat) : Nat := cuts.countP (· ≤ x)

theorem cellOf_lt (cuts : List Nat) (x : Nat) : cellOf cuts x < cuts.length + 1 := Nat.lt_succ_of_le List.countP_le_length

/-- How a market takes its number: purely from chain-state paths. -/
inductive Rule where
  | path (p : Path)
  /-- The least median of several paths: of what several pools or chains say of one thing. -/
  | median (of : List Path)
  /-- The cell of the one among `cuts` and of the other among `cuts'`: `a * (cuts'.length + 1) + b`. -/
  | joint (a : Rule) (cuts : List Nat) (b : Rule) (cuts' : List Nat)
  /-- The cell of `b` among `cuts'` where `a` is in the cell `row` of `cuts`, and one more cell where it is in another. -/
  | given (a : Rule) (cuts : List Nat) (row : Nat) (b : Rule) (cuts' : List Nat)
  deriving Repr

/-- What a rule comes to by what is known. -/
def Rule.eval (V : View) : Rule → Option Nat
  | .path p => p.eval V
  | .median l => (allOf (l.map (Path.eval V))).bind medianOf
  | .joint a cuts b cuts' => (a.eval V).bind fun x => (b.eval V).map fun y => cellOf cuts x * (cuts'.length + 1) + cellOf cuts' y
  | .given a cuts row b cuts' => (a.eval V).bind fun x => if cellOf cuts x = row then (b.eval V).map (cellOf cuts') else some (cuts'.length + 1)

/-- What a receiver was shown and checked: blocks of feeds at times. -/
abbrev Shown := List ((Feed × Nat) × Nat)

def Shown.view (l : Shown) : View := fun f t => l.lookup (f, t)

theorem Shown.checked {l : Shown} {E : Feed → Nat → Nat → Prop} (ok : ∀ e ∈ l, E e.1.1 e.1.2 e.2) :
    ∀ f t x, l.view f t = some x → E f t x := by
  intro f t x h
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    change List.lookup (f, t) ((k, v) :: l) = some x at h
    by_cases q : (f, t) = k
    · subst q
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact ok ((f, t), v) List.mem_cons_self
    · refine ih (fun e m => ok e (List.mem_cons_of_mem _ m)) ?_
      show List.lookup (f, t) l = some x
      simpa [List.lookup, beq_eq_false_iff_ne.2 q] using h

/-- A path result is supported either by a single observed touch or by a full window.
Each raw word comes from this receiver's view and satisfies the evidence predicate. -/
def Path.Supported (p : Path) (V : View) (E : Feed → Nat → Nat → Prop) (x : Nat) : Prop :=
  (∃ up level t y, p.stat = .touches up level ∧ t ∈ p.window.times ∧ V p.feed t = some y ∧
    E p.feed t y ∧ hits up level (p.read.of y) = true ∧ x = 1) ∨
  (∃ xs, allOf (p.samples V) = some xs ∧ x = p.stat.of xs ∧
    ∀ t ∈ p.window.times, ∃ y, V p.feed t = some y ∧ E p.feed t y)

theorem Path.supported {p : Path} {V : View} {E : Feed → Nat → Nat → Prop}
    (ok : ∀ f t y, V f t = some y → E f t y) {x : Nat} (h : p.eval V = some x) :
    p.Supported V E x := by
  have nonempty : p.window.count ≠ 0 := fun z => by simp [Path.eval, z] at h
  have full : ∀ xs, allOf (p.samples V) = some xs → p.Supported V E x := by
    intro xs all
    refine .inr ⟨xs, all, Option.some.inj (h.symm.trans (Path.eval_full nonempty all)), fun t ht => ?_⟩
    have mem : (V p.feed t).map p.read.of ∈ p.samples V := List.mem_map.2 ⟨t, ht, rfl⟩
    rw [allOf_eq all] at mem
    obtain ⟨_, _, e⟩ := List.mem_map.1 mem
    obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.1 e.symm
    exact ⟨y, hy, ok _ _ _ hy⟩
  unfold Path.eval at h
  rw [ite_eq_right nonempty] at h
  split at h
  next up level stat =>
    split at h
    · next hit =>
      obtain ⟨o, mem, yes⟩ := List.any_eq_true.1 hit
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 mem
      cases e : V p.feed t with
      | none => simp [e] at yes
      | some y => exact .inl ⟨up, level, t, y, stat, ht, e, ok _ _ _ e, by simpa [e] using yes, (Option.some.inj h).symm⟩
    · obtain ⟨xs, all, _⟩ := Option.map_eq_some_iff.1 h
      exact full xs all
  · obtain ⟨xs, all, _⟩ := Option.map_eq_some_iff.1 h
    exact full xs all

/-- Every successful leaf evaluation on checked evidence has the reads it needs.
At a median this accounts for every constituent path. -/
def Rule.Proved : Rule → Prop
  | .path p => ∀ (l : Shown) (E : Feed → Nat → Nat → Prop), (∀ e ∈ l, E e.1.1 e.1.2 e.2) →
      ∀ x, p.eval l.view = some x → p.Supported l.view E x
  | .median ps => ∀ (l : Shown) (E : Feed → Nat → Nat → Prop), (∀ e ∈ l, E e.1.1 e.1.2 e.2) →
      ∀ x, (Rule.median ps).eval l.view = some x →
        ∃ xs, ps.map (Path.eval l.view) = xs.map some ∧ medianOf xs = some x ∧
          ∀ p ∈ ps, ∃ y, p.eval l.view = some y ∧ p.Supported l.view E y
  | .joint a _ b _ | .given a _ _ b _ => a.Proved ∧ b.Proved

theorem Rule.proved : ∀ r : Rule, r.Proved
  | .path _ => fun _ _ ok _ h => Path.supported (Shown.checked ok) h
  | .median ps => by
    intro l E ok x h
    obtain ⟨xs, all, median⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨xs, allOf_eq all, median, fun p hp => ?_⟩
    have mem : p.eval l.view ∈ ps.map (Path.eval l.view) := List.mem_map.2 ⟨p, hp, rfl⟩
    rw [allOf_eq all] at mem
    obtain ⟨y, _, hy⟩ := List.mem_map.1 mem
    exact ⟨y, hy.symm, Path.supported (Shown.checked ok) hy.symm⟩
  | .joint a _ b _ | .given a _ _ b _ => ⟨a.proved, b.proved⟩

theorem evals_known {K V : View} (h : Part K V) : ∀ l : List Path, Known (l.map (Path.eval K)) (l.map (Path.eval V))
  | [] => .nil
  | _ :: l => .cons (fun _ e => Path.eval_mono h e) (evals_known h l)

/-- **Knowing more changes no number.** -/
theorem eval_mono {K V : View} (h : Part K V) : ∀ {r : Rule} {x : Nat}, r.eval K = some x → r.eval V = some x
  | .path _, _, e => Path.eval_mono h e
  | .median l, _, e => by
    obtain ⟨xs, hxs, m⟩ := Option.bind_eq_some_iff.1 e
    exact Option.bind_eq_some_iff.2 ⟨xs, (evals_known h l).all hxs, m⟩
  | .joint a cuts b cuts', _, e => by
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [Rule.eval, eval_mono h hx, eval_mono h hy]
  | .given a cuts row b cuts', z, e => by
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    refine Option.bind_eq_some_iff.2 ⟨x, eval_mono h hx, ?_⟩
    split at e
    · next c =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
      simp [c, eval_mono h hy]
    · next c => rw [ite_eq_right c]; exact e

/-- **Two who know different parts of one history do not come to two numbers.** -/
theorem receivers_agree {K K' V : View} (h : Part K V) (h' : Part K' V) {r : Rule} {x x' : Nat} (e : r.eval K = some x) (e' : r.eval K' = some x') :
    x = x' := Option.some.inj ((eval_mono h e).symm.trans (eval_mono h' e'))

/-- What there is to know: the states of the chains alone. -/
structure Seen where
  view : View

/-- `r.Says R x`: by `r` the number is `x`. -/
def Rule.Says (R : Seen) : Rule → Nat → Prop
  | .path p, x => p.eval R.view = some x
  | .median l, x => (Rule.median l).eval R.view = some x
  | .joint a cuts b cuts', z => ∃ x y, a.Says R x ∧ b.Says R y ∧ z = cellOf cuts x * (cuts'.length + 1) + cellOf cuts' y
  | .given a cuts row b cuts', z => ∃ x, a.Says R x ∧ ((cellOf cuts x = row ∧ ∃ y, b.Says R y ∧ z = cellOf cuts' y) ∨ (cellOf cuts x ≠ row ∧ z = cuts'.length + 1))

/-- **Every rule says what it evaluates to**, and nobody's word is in it. -/
theorem says_iff_eval {R : Seen} : ∀ {r : Rule}, r.Proved → ∀ x, r.Says R x ↔ r.eval R.view = some x
  | .path _, _, _ => Iff.rfl
  | .median _, _, _ => Iff.rfl
  | .joint a cuts b cuts', h, z => by
    simp only [Rule.Says, Rule.eval, says_iff_eval h.1, says_iff_eval h.2, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact ⟨fun ⟨x, y, hx, hy, e⟩ => ⟨x, hx, y, hy, e.symm⟩, fun ⟨x, hx, y, hy, e⟩ => ⟨x, y, hx, hy, e.symm⟩⟩
  | .given a cuts row b cuts', h, z => by
    simp only [Rule.Says, Rule.eval, says_iff_eval h.1, says_iff_eval h.2, Option.bind_eq_some_iff]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    by_cases c : cellOf cuts x = row
    · simp only [c, true_and, ne_eq, not_true_eq_false, false_and, or_false, ite_true, Option.map_eq_some_iff]
      exact exists_congr fun y => and_congr_right fun _ => eq_comm
    · simp only [c, false_and, false_or, ne_eq, not_false_eq_true, true_and, ite_false, Option.some.injEq]
      exact eq_comm

/-- **And it says one number**, to everybody who knows a part of one history. -/
theorem says_unique {R R' : Seen} {V : View} (h : Part R.view V) (h' : Part R'.view V) {r : Rule} (p : r.Proved := r.proved) {x x' : Nat} (s : r.Says R x)
    (s' : r.Says R' x') : x = x' := receivers_agree h h' ((says_iff_eval p x).1 s) ((says_iff_eval p x').1 s')

/-! ### Medians -/

/-- The median that a rule takes is one, and is the least. -/
theorem medianOf_is {l : List Nat} {m : Nat} (h : medianOf l = some m) : IsMedian m l ∧ ∀ m', IsMedian m' l → m ≤ m' := by
  obtain ⟨mem, le⟩ := List.min?_eq_some_iff.1 h
  exact ⟨of_decide_eq_true (List.mem_filter.1 mem).2, fun m' h' => le m' (List.mem_filter.2 ⟨h'.1, decide_eq_true h'⟩)⟩

/-- **A median is between good numbers** when fewer than half are not good, whatever those are. -/
theorem median_between {α : Type} {m : Nat} {l : List α} (num : α → Nat) (good : α → Bool) (h : IsMedian m (l.map num))
    (few : 2 * l.countP (fun w => !good w) < l.length) :
    (∃ w ∈ l, good w = true ∧ num w ≤ m) ∧ ∃ w ∈ l, good w = true ∧ m ≤ num w := by
  obtain ⟨_, below, above⟩ := h
  rw [List.countP_map, List.length_map] at below above
  have one : ∀ p : α → Bool, 2 * l.countP (fun w => !p w) ≤ l.length → ∃ w ∈ l, good w = true ∧ p w = true := by
    intro p hp
    refine Classical.byContradiction fun no => ?_
    have h₁ : l.countP p ≤ l.countP fun w => !good w := List.countP_mono_left fun w hw pw => by
      cases e : good w with
      | false => rfl
      | true => exact absurd ⟨w, hw, e, pw⟩ no
    have h₂ := List.length_eq_countP_add_countP p (l := l)
    have h₃ : l.countP (fun w => !p w) = l.countP (fun a => decide ¬ p a = true) := List.countP_congr fun w _ => by cases p w <;> simp
    omega
  constructor
  · obtain ⟨w, hw, g, le⟩ := one (fun w => decide (num w ≤ m)) (by
      refine Nat.le_trans (Nat.le_of_eq ?_) above
      congr 1
      exact List.countP_congr fun w _ => by simp)
    exact ⟨w, hw, g, of_decide_eq_true le⟩
  · obtain ⟨w, hw, g, le⟩ := one (fun w => decide (m ≤ num w)) (by
      refine Nat.le_trans (Nat.le_of_eq ?_) below
      congr 1
      exact List.countP_congr fun w _ => by simp)
    exact ⟨w, hw, g, of_decide_eq_true le⟩

theorem allOf_paths {V : View} : ∀ {l : List Path} {xs : List Nat}, allOf (l.map (Path.eval V)) = some xs →
    xs = l.map (fun p => (p.eval V).getD 0) ∧ ∀ p ∈ l, p.eval V = some ((p.eval V).getD 0)
  | [], xs, h => by cases h; exact ⟨rfl, nofun⟩
  | p :: l, xs, h => by
    cases e : p.eval V with
    | none => simp [allOf, e] at h
    | some x =>
      simp only [List.map_cons, e, allOf] at h
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, all⟩ := allOf_paths hy
      refine ⟨by simp [e], fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · simp [e]
      · exact all q hq

/-- **The median of several paths is between what good ones come to**, when fewer than half are of pools that somebody moved. -/
theorem median_of_paths_between {V : View} {l : List Path} {m : Nat} (h : (Rule.median l).eval V = some m) (good : Path → Bool)
    (few : 2 * l.countP (fun p => !good p) < l.length) :
    (∃ p ∈ l, ∃ x, good p = true ∧ p.eval V = some x ∧ x ≤ m) ∧ ∃ p ∈ l, ∃ x, good p = true ∧ p.eval V = some x ∧ m ≤ x := by
  obtain ⟨xs, hxs, hm⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rfl, all⟩ := allOf_paths hxs
  obtain ⟨⟨p, hp, gp, le⟩, q, hq, gq, ge⟩ := median_between (fun p => (p.eval V).getD 0) good (medianOf_is hm).1 few
  exact ⟨⟨p, hp, _, gp, all p hp, le⟩, q, hq, _, gq, all q hq, ge⟩

/-! ### Two together -/

/-- **A joint cell is a pair of cells**, and which ones is read off it. -/
theorem joint_cell {V : View} {a b : Rule} {cuts cuts' : List Nat} {z : Nat} (h : (Rule.joint a cuts b cuts').eval V = some z) :
    ∃ x y, a.eval V = some x ∧ b.eval V = some y ∧ z / (cuts'.length + 1) = cellOf cuts x ∧ z % (cuts'.length + 1) = cellOf cuts' y ∧
      z < (cuts.length + 1) * (cuts'.length + 1) := by
  obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  have lt := cellOf_lt cuts' y
  have lt' := cellOf_lt cuts x
  refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  · calc cellOf cuts x * (cuts'.length + 1) + cellOf cuts' y
        < cellOf cuts x * (cuts'.length + 1) + (cuts'.length + 1) := by omega
      _ = (cellOf cuts x + 1) * (cuts'.length + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ lt'

/-- **Where the condition fails nothing of the other rule is asked**, nor waited for. -/
theorem off_condition_ignores {V : View} {a b : Rule} {cuts cuts' : List Nat} {row x : Nat} (h : a.eval V = some x) (off : cellOf cuts x ≠ row) :
    (Rule.given a cuts row b cuts').eval V = some (cuts'.length + 1) := by
  simp [Rule.eval, h, off]

/-- **The cells of `b` given a row of `a` are that row of the joint cells.** -/
theorem given_is_a_row {V : View} {a b : Rule} {cuts cuts' : List Nat} {row x z : Nat} (ha : a.eval V = some x) (on : cellOf cuts x = row)
    (h : (Rule.given a cuts row b cuts').eval V = some z) :
    z < cuts'.length + 1 ∧ (Rule.joint a cuts b cuts').eval V = some (row * (cuts'.length + 1) + z) := by
  simp only [Rule.eval, ha, Option.bind_some, on, ite_true] at h ⊢
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨cellOf_lt _ _, by simp [hy]⟩

/-! ## Evidence -/

/-- `E f t x` : there is evidence that a receiver takes that the block of `f` at `t` is `x`. Where it is evidence of one block alone, what is shown is of one history. -/
theorem shown_part {E : Feed → Nat → Nat → Prop} (one : ∀ f t x y, E f t x → E f t y → x = y) :
    ∃ V : View, (∀ f t x, V f t = some x ↔ E f t x) ∧ ∀ l : Shown, (∀ e ∈ l, E e.1.1 e.1.2 e.2) → Part l.view V := by
  classical
  refine ⟨fun f t => if h : ∃ x, E f t x then some h.choose else none, fun f t x => ?_, fun l ok f t x h => ?_⟩
  · by_cases h : ∃ x, E f t x
    · simp only [h, dite_true, Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun e => one _ _ _ _ h.choose_spec e⟩
    · simp only [h, dite_false]
      exact ⟨nofun, fun e => absurd ⟨x, e⟩ h⟩
  · have e := Shown.checked ok f t x h
    have h' : ∃ x, E f t x := ⟨x, e⟩
    simp only [h', dite_true, Option.some.injEq]
    exact one _ _ _ _ h'.choose_spec e

/-- **Whatever two receivers were shown, they come to one number**, where evidence is of one block alone. -/
theorem shown_agree {E : Feed → Nat → Nat → Prop} (one : ∀ f t x y, E f t x → E f t y → x = y) {l l' : Shown} (ok : ∀ e ∈ l, E e.1.1 e.1.2 e.2)
    (ok' : ∀ e ∈ l', E e.1.1 e.1.2 e.2) {r : Rule} {x x' : Nat} (h : r.eval l.view = some x) (h' : r.eval l'.view = some x') : x = x' := by
  obtain ⟨V, _, part⟩ := shown_part one
  exact receivers_agree (part l ok) (part l' ok') h h'

/-! ## Examples -/

/-- A pool whose price is the square of a root with 64 bits after the point, in lamports a million units; at times 10 to 13. -/
def poolFeed : Feed := .ledger 1 2 4 [false, false, true]
def priceOf : Read := .square ⟨0, 128⟩ 32 64 1000000

/-- Roots of 1, 2, 3 and 2. -/
def fourTimes : View := fun f t => if f = poolFeed then [(10, 1), (11, 2), (12, 3), (13, 2)].lookup t |>.map (· * 2 ^ 64) else none

/-- What a view has before the time `now`. -/
def before (now : Nat) (V : View) : View := fun f t => if t < now then V f t else none

theorem before_part (now : Nat) (V : View) : Part (before now V) V := fun f t x h => by
  unfold before at h; split at h
  · exact h
  · cases h

def overPool (s : Stat) : Path := ⟨poolFeed, priceOf, ⟨10, 1, 4⟩, s⟩

/-- Prices of 1, 4, 9 and 4 million: the last, the mean, the least and the most; that 9 was touched and 10 was not; and two times from 2 to 5. -/
theorem path_table : [Stat.last, .mean, .least, .most, .touches true 9000000, .touches true 10000000, .within 2000000 5000000].map
    (fun s => (overPool s).eval fourTimes) = [4000000, 4500000, 1000000, 9000000, 1, 0, 2].map some := by decide +kernel

/-- **A barrier pays when it is touched.** At time 13 that 9 was touched is known, and that 10 was not is not known. The mean is not known either. -/
theorem barrier_is_early : (overPool (.touches true 9000000)).eval (before 13 fourTimes) = some 1 ∧
    (overPool (.touches true 10000000)).eval (before 13 fourTimes) = none ∧ (overPool .mean).eval (before 13 fourTimes) = none := by decide +kernel

/-- **Odd-quorum ensemble resolution (`2f + 1` chain feeds)**: when `l` is an odd-sized ensemble of `2 * f + 1` chain paths
and at most `f` feeds are manipulated, `Rule.median l` lies within the inclusive convex interval of good feeds: some good feed
reads at most the median and some good feed reads at least it. -/
theorem odd_quorum_ensemble_between {V : View} {l : List Path} {f m : Nat}
    (oddQuorum : l.length = 2 * f + 1) (h : (Rule.median l).eval V = some m)
    (good : Path → Bool) (corruptedBound : l.countP (fun p => !good p) ≤ f) :
    (∃ p ∈ l, ∃ x, good p = true ∧ p.eval V = some x ∧ x ≤ m) ∧
    (∃ p ∈ l, ∃ x, good p = true ∧ p.eval V = some x ∧ m ≤ x) :=
  median_of_paths_between h good (by omega)

#assert_std_axioms cap_le Part.refl Part.trans samples_known Known.all Known.any allOf_eq allOf_map any_all leastOf_le le_mostOf leastOf_mem
  mostOf_mem sum_bounds cellOf_lt Shown.checked Path.supported evals_known allOf_paths
#assert_std_axioms Read.of_le Path.eval_mono Path.eval_full touch_needs_one touch_by_all least_most mean_between eval_mono receivers_agree Rule.proved says_iff_eval says_unique
  medianOf_is median_between median_of_paths_between odd_quorum_ensemble_between joint_cell off_condition_ignores given_is_a_row shown_part shown_agree before_part path_table barrier_is_early

end PanZk.Zkvm.SolanaSquared.MarketRule
