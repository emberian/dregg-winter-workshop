-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookShared

/-!
# From the tournament to a bounded walk over the entire book

A leaf is an order and its uncollected proceeds. At every fork the two
winners compete again. Sequence uniqueness makes the winner unique even
if the physical leaf position was recycled. The bounded sweep below is
over *all* the leaves. Its fuel counts counterparties, not levels.
-/

namespace PanZk.Zkvm.ProofFission.Lob.Shared

open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.ProofFission.Clmm (feeIn)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

inductive Tree where
  | leaf (s : Slot)
  | fork (l r : Tree)

def Tree.flatten : Tree → List Slot
  | .leaf s => [s]
  | .fork l r => l.flatten ++ r.flatten

def choose (sell : Bool) : Option Slot → Option Slot → Option Slot
  | none, b => b
  | a, none => a
  | some a, some b => if a.before sell b then some a else some b

def Tree.winner (sell : Bool) : Tree → Option Slot
  | .leaf s => if s.meets sell then some s else none
  | .fork l r => choose sell (l.winner sell) (r.winner sell)

def Wins (sell : Bool) (xs : List Slot) : Option Slot → Prop
  | none => ∀ s ∈ xs, s.meets sell = false
  | some s => s ∈ xs ∧ s.meets sell = true ∧ ∀ t ∈ xs, t.meets sell = true → t.before sell s = false

private theorem later {sell : Bool} {a b c : Slot} (h : a.before sell b = false) (i : b.before sell c = false) :
    a.before sell c = false := by
  cases sell <;> simp only [Slot.before, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    ite_true, Bool.false_eq_true, ite_false] at * <;> omega

private theorem winners {sell : Bool} {l r : List Slot} {a b : Option Slot}
    (x : Wins sell l a) (y : Wins sell r b) : Wins sell (l ++ r) (choose sell a b) := by
  cases a <;> cases b
  · intro t h
    exact (List.mem_append.mp h).elim (x t) (y t)
  · rename_i b
    obtain ⟨m,q,h⟩ := y
    refine ⟨List.mem_append.mpr (.inr m),q,fun t i j => ?_⟩
    exact (List.mem_append.mp i).elim (fun k => by simp [x t k] at j) (fun k => h t k j)
  · rename_i a
    obtain ⟨m,q,h⟩ := x
    refine ⟨List.mem_append.mpr (.inl m),q,fun t i j => ?_⟩
    exact (List.mem_append.mp i).elim (fun k => h t k j) (fun k => by simp [y t k] at j)
  · rename_i a b
    obtain ⟨ma,qa,ha⟩ := x
    obtain ⟨mb,qb,hb⟩ := y
    change Wins sell (l ++ r) (if a.before sell b then some a else some b)
    split
    · rename_i earlier
      refine ⟨List.mem_append.mpr (.inl ma),qa,fun t i j => ?_⟩
      exact (List.mem_append.mp i).elim (fun k => ha t k j) (fun k => before_trans (hb t k j) earlier)
    · rename_i h
      refine ⟨List.mem_append.mpr (.inr mb),qb,fun t i j => ?_⟩
      exact (List.mem_append.mp i).elim (fun k => later (ha t k j) (Bool.eq_false_iff.mpr h)) (fun k => hb t k j)

theorem winner_global (sell : Bool) (tr : Tree) : Wins sell tr.flatten (tr.winner sell) := by
  induction tr with
  | leaf s =>
    simp only [Tree.winner,Tree.flatten]
    split <;> simp_all [Wins,before_irrefl]
  | fork _ _ a b => exact winners a b

/-- Equal priority is equal price and equal time. -/
private theorem same_time {sell : Bool} {a b : Slot} (ab : a.before sell b = false)
    (ba : b.before sell a = false) : a.seq = b.seq := by
  cases sell <;> simp only [Slot.before, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, ite_true, Bool.false_eq_true, ite_false] at * <;> omega

def Unique (xs : List Slot) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.qty ≠ 0 → b.qty ≠ 0 → a.seq = b.seq → a = b

theorem winner_scan (sell : Bool) (tr : Tree) (u : Unique tr.flatten) :
    tr.winner sell = (scan sell tr.flatten 0 none).map Prod.snd := by
  have h := winner_global sell tr
  cases x : scan sell tr.flatten 0 none with
  | none =>
    have g := scan_is_best sell tr.flatten
    rw [x] at g
    cases y : tr.winner sell with
    | none => rfl
    | some s =>
      rw [y] at h
      obtain ⟨m,q,_⟩ := h
      simp [g s m] at q
  | some p =>
    obtain ⟨i,s⟩ := p
    obtain ⟨m,q,hs⟩ := scan_some x
    have mem := List.mem_of_getElem? m
    cases y : tr.winner sell with
    | none =>
      rw [y] at h
      simp [h s mem] at q
    | some t =>
      rw [y] at h
      obtain ⟨mt,qt,ht⟩ := h
      exact congrArg some (u t mt s mem (meets_qty qt) (meets_qty q) (same_time (hs t mt qt) (ht s mem q)))

/-- Every successful bounded walk agrees with Lob on the entire book.
The comparison includes all balances owed, untouched slots and the final
partially filled order. -/
theorem sweep_full {sell : Bool} {price : Option Nat} {k : Nat} {xs ys : List Slot} {rem out paid : Nat}
    (h : sweep sell price k xs rem out = some (ys,paid)) :
    sweep sell price (left xs) xs rem out = some (ys,paid) := by
  induction k generalizing xs rem out with
  | zero => simp [sweep] at h
  | succ k ih =>
    rw [sweep] at h
    split at h
    · cases h
    rename_i i s scanEq
    rw [sweep_step scanEq]
    split at h
    · cases h
    rename_i okay
    rw [ite_eq_right okay]
    split at h
    · rename_i ended
      rw [ite_eq_left ended]
      exact h
    · rename_i more
      rw [ite_eq_right more]
      exact ih h

def sweepTake (t : Terms) (b : Orderbook) (sell : Bool) (amount least price : Nat) : Orderbook × Nat :=
  finish t b sell amount least (sweep sell (some price) width b.slots (amount - (feeIn t sell).of amount) 0)

theorem sweep_agrees (t : Terms) (b : Orderbook) (sell : Bool) (amount least price : Nat)
    (paid : (sweepTake t b sell amount least price).2 ≠ 0) :
    sweepTake t b sell amount least price = take t b sell amount least (some price) := by
  unfold sweepTake at paid ⊢
  unfold take
  cases h : sweep sell (some price) width b.slots (amount - (feeIn t sell).of amount) 0 with
  | none => rw [h] at paid; exact False.elim (paid rfl)
  | some r =>
    obtain ⟨xs,n⟩ := r
    rw [sweep_full h]

/-- A signed, bounded taker operation, a fresh post, or the release of an
existing order. The account map supplies the full owner in a receipt. -/
inductive Op where
  | postLimit (index : Nat) (ask : Bool) (price qty : Nat)
  | sweepTake (sell : Bool) (amount least price : Nat)
  | collectOrCancel (index id : Nat)

def Op.inner (b : Orderbook) : Op → LobOp
  | .postLimit i ask p q => .quote (b.next+1) i ask p q
  | .sweepTake sell amt least p => .take sell amt least (some p)
  | .collectOrCancel i id => .quote id i false 0 0

def applyOp (t : Terms) (b : Orderbook) : Op → Orderbook × Answer
  | .sweepTake sell n l p =>
    let r := sweepTake t b sell n l p
    (r.1,.paid r.2)
  | a => step t b (a.inner b)

theorem bounded_effects {t : Terms} (ht : t.Ok) {b : Orderbook} (back : Backed b) (a : Op) :
    let r := applyOp t b a
    Backed r.1 ∧ (r.1.reserves.sol.held : Int) = b.reserves.sol.held - (gainsOf (a.inner b) r.2).1 ∧
      (r.1.reserves.token.held : Int) = b.reserves.token.held - (gainsOf (a.inner b) r.2).2 := by
  have good := And.intro (orderbook_backed ht back (a.inner b)) (step_moves ht b (a.inner b))
  cases a with
  | postLimit => exact good
  | collectOrCancel => exact good
  | sweepTake sell n l p =>
    simp only [applyOp,Op.inner]
    by_cases paid : (sweepTake t b sell n l p).2 = 0
    · have same : (sweepTake t b sell n l p).1 = b := by
        unfold sweepTake at paid ⊢
        cases h : sweep sell (some p) width b.slots (n - (feeIn t sell).of n) 0 with
        | none => rfl
        | some pair =>
          obtain ⟨xs,gross⟩ := pair
          rw [h] at paid
          by_cases z : (swapped t b.reserves sell n gross l).2 = 0
          · simp [finish,z]
          · simp [finish,z] at paid
      rw [same,paid]
      simpa [gainsOf,gained,gains] using back
    · rw [sweep_agrees t b sell n l p paid]
      exact good

theorem collect_exact {t : Terms} {b : Orderbook} (back : Backed b) (ok : b.Ok)
    (room : b.next + 1 < lim) {i : Nat} (hi : i < b.slots.length) :
    let s := b.slots.getD i .free
    let r := applyOp t b (.collectOrCancel i s.maker)
    r.2 = .moved s.quoteIn s.baseIn ∧ r.1.slots = b.slots.set i .free := by
  obtain ⟨paid,gone⟩ := maker_can_leave back ok.reserves room hi false 0
  simp only [applyOp,Op.inner,step,paid,gone,and_self]

namespace Walk
def terms : Terms := ⟨⟨0,0⟩,⟨0,0⟩⟩
def empty : Orderbook := ⟨⟨0,0,0,0⟩,0,List.replicate (2^depth) .free⟩
def post (b : Orderbook) (i p : Nat) := (applyOp terms b (.postLimit i true (p*scale) 100000)).1
def resting := post (post (post empty 9 2) 7 1) 3 1
def trade := applyOp terms resting (.sweepTake false 300000 250000 (2*scale))
def c₁ := applyOp terms trade.1 (.collectOrCancel 3 3)
def c₂ := applyOp terms c₁.1 (.collectOrCancel 9 1)
def c₃ := applyOp terms c₂.1 (.collectOrCancel 7 2)

set_option maxHeartbeats 8000000 in
theorem three_makers :
    resting.slots.length = 256 ∧ resting.next = 3 ∧
    (applyOp terms resting (.sweepTake false 120000 1 scale)).1.slots[3]?.map Slot.qty = some 80000 ∧
    trade.2 = .paid 250000 ∧ c₁.2 = .moved 100000 0 ∧ c₂.2 = .moved 100000 50000 ∧ c₃.2 = .moved 100000 0 ∧
    c₃.1.reserves = empty.reserves ∧ c₃.1.slots = empty.slots := by kernel_decide
end Walk

#assert_std_axioms winner_global winner_scan sweep_full sweep_agrees bounded_effects collect_exact Walk.three_makers


/-- Live sequences are assigned once, below the next unallocated sequence.
This is stronger than uniqueness of the decoded slot values. -/
structure Fresh (next : Nat) (xs : List Slot) : Prop where
  bound : ∀ (i : Nat) (s : Slot), xs[i]? = some s → s.qty ≠ 0 → s.seq < next
  unique : ∀ (i j : Nat) (s t : Slot), xs[i]? = some s → xs[j]? = some t → s.qty ≠ 0 → t.qty ≠ 0 → s.seq = t.seq → i = j

theorem Fresh.values {next : Nat} {xs : List Slot} (h : Fresh next xs) : Unique xs := by
  intro a ha b hb qa qb e
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  obtain rfl := h.unique i j a b hi hj qa qb e
  exact Option.some.inj (hi.symm.trans hj)

theorem fresh_empty (n : Nat) : Fresh 0 (List.replicate n .free) := by
  have none : ∀ (i : Nat) (s : Slot), (List.replicate n Slot.free)[i]? = some s → s.qty ≠ 0 → False := by
    intro i s hs q
    obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hs)).2
    exact q rfl
  exact ⟨fun i s e q => (none i s e q).elim,fun i _ s _ e _ q _ _ => (none i s e q).elim⟩

theorem Fresh.replace {next next' i : Nat} {xs : List Slot} {u : Slot}
    (h : Fresh next xs) (mono : next ≤ next') (within : u.qty ≠ 0 → u.seq < next')
    (from_ : u.qty ≠ 0 → u.seq = next ∨ ∃ old : Slot, xs[i]? = some old ∧ old.qty ≠ 0 ∧ old.seq = u.seq) :
    Fresh next' (xs.set i u) := by
  have atIndex : ∀ (s : Slot), (xs.set i u)[i]? = some s → s = u := by
    intro s e
    have hi := (List.getElem?_eq_some_iff.mp e).1
    rw [List.length_set] at hi
    exact Option.some.inj (e.symm.trans (List.getElem?_set_self hi))
  have onlyHere : ∀ (j : Nat) (s : Slot), xs[j]? = some s → u.qty ≠ 0 → s.qty ≠ 0 → u.seq = s.seq → i = j := by
    intro j s e qu qs same
    rcases from_ qu with new | ⟨old,ho,qo,eo⟩
    · have := h.bound j s e qs
      omega
    · exact h.unique i j old s ho e qo qs (eo.trans same)
  constructor
  · intro j s e q
    by_cases a : i = j
    · subst j; rw [atIndex s e] at q ⊢; exact within q
    · rw [List.getElem?_set_ne a] at e
      exact Nat.lt_of_lt_of_le (h.bound j s e q) mono
  · intro j k s t e f qs qt same
    by_cases a : i = j
    · subst j
      by_cases b : i = k
      · exact b
      · rw [List.getElem?_set_ne b] at f
        rw [atIndex s e] at qs same
        exact onlyHere k t f qs qt same
    · rw [List.getElem?_set_ne a] at e
      by_cases b : i = k
      · subst k
        rw [atIndex t f] at qt same
        exact (onlyHere j s e qt qs same.symm).symm
      · rw [List.getElem?_set_ne b] at f
        exact h.unique j k s t e f qs qt same

theorem fresh_sweep {sell : Bool} {price : Option Nat} {next : Nat} :
    ∀ {k : Nat} {xs ys : List Slot} {rem out g : Nat}, Fresh next xs →
    sweep sell price k xs rem out = some (ys,g) → Fresh next ys
  | 0, _, _, _, _, _, _, h => by simp [sweep] at h
  | k+1, xs, ys, rem, out, g, f, h => by
    unfold sweep at h
    split at h
    · cases h
    rename_i i s sc
    obtain ⟨hi,meets,_⟩ := scan_some sc
    have live := meets_qty meets
    have changed : Fresh next (xs.set i (s.hit sell rem)) :=
      f.replace (Nat.le_refl next) (fun _ => f.bound i s hi live) (fun _ => .inr ⟨s,hi,live,rfl⟩)
    split at h
    · cases h
    split at h
    · cases h; exact changed
    · exact fresh_sweep changed h

theorem fresh_quote {b : Orderbook} (f : Fresh b.next b.slots) (maker i : Nat) (ask : Bool) (p q : Nat) :
    Fresh (quote b maker i ask p q).1.next (quote b maker i ask p q).1.slots := by
  unfold quote
  split
  · by_cases z : q = 0
    · simp only [fresh,z,ite_true]
      exact f.replace (Nat.le_refl _) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    · simp only [fresh,ite_eq_right z]
      exact f.replace (Nat.le_succ _) (fun _ => Nat.lt_succ_self _) (fun _ => .inl rfl)
  · exact f

theorem fresh_step {b : Orderbook} (f : Fresh b.next b.slots) (t : Terms) (op : Op) :
    Fresh (applyOp t b op).1.next (applyOp t b op).1.slots := by
  cases op with
  | postLimit i ask p q => exact fresh_quote f (b.next+1) i ask p q
  | collectOrCancel i id => exact fresh_quote f id i false 0 0
  | sweepTake sell n l p =>
    simp only [applyOp,sweepTake,finish]
    split
    · exact f
    · rename_i xs gross h
      try dsimp only
      split
      · exact f
      · exact fresh_sweep f h

theorem reachable_priority (t : Terms) (ops : List Op) (sell : Bool) (tr : Tree)
    (opened : tr.flatten = (ops.foldl (fun b op => (applyOp t b op).1) Walk.empty).slots) :
    tr.winner sell = (scan sell tr.flatten 0 none).map Prod.snd := by
  have keep : ∀ (os : List Op) (b : Orderbook), Fresh b.next b.slots →
      let r := os.foldl (fun q op => (applyOp t q op).1) b
      Fresh r.next r.slots := by
    intro os
    induction os with
    | nil => exact fun _ h => h
    | cons a os ih => exact fun b h => ih _ (fresh_step h t a)
  apply winner_scan
  rw [opened]
  exact (keep ops Walk.empty (fresh_empty _)).values

#assert_std_axioms fresh_empty Fresh.replace fresh_sweep fresh_quote fresh_step reachable_priority
end PanZk.Zkvm.ProofFission.Lob.Shared
