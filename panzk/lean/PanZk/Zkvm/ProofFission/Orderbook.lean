-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Clmm

/-!
# A limit-order book with a ring of makers

A book has a fixed number of slots, each a resting quote of one maker, and holds in its account what every quote needs. Prices are
lamports for a million units of the token.

* A maker's `quote` puts a slot in the state the maker asks for: it pays back what the slot has of the maker's, both what is left of
  the quote and what takers gave for it, and takes in what the new quote needs. So posting, replacing, claiming and cancelling (a quote
  of nothing) are one operation. The slot must be free or the maker's, and the new quote must not cross the other side.
* A taker's order goes through the resting quotes of the other side, the best price first and the earliest among equals, until it is
  used up. It is filled whole or not at all, as an order of the pools is; one that is not leaves every quote as it was.

What a taker gives is the maker's to the last unit, and what it gets is rounded down, so a book never owes more than it has:

* `orderbook_price_time_priority`: a quote that was filled leaves no quote of its side with a better price, or its price and an
  earlier place, unfilled.
* `orderbook_backed`: what the slots are owed stays within the escrow, and `maker_can_leave`: so a maker can always take its quote back.
* `orderbook_fission_zero_inflation`, `orderbook_fission_subchain_telescopes`: what `Venue` says of `lob`.
-/

namespace PanZk.Zkvm.ProofFission.Lob

open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.ProofFission.Clmm (ceilDiv ceilDiv_le lt_ceilDiv feeIn)

set_option autoImplicit false

/-- Prices are for this many units of the token. -/
def scale : Nat := 1000000

theorem scale_pos : 0 < scale := by decide

/-- A resting quote, and what takers gave for it that its maker has not taken out: lamports for an ask, tokens for a bid. -/
@[ext] structure Slot where
  maker : Nat
  price : Nat
  /-- Tokens still offered, or still wanted. -/
  qty : Nat
  /-- When it was posted. -/
  seq : Nat
  owed : Nat
  ask : Bool
  deriving DecidableEq

/-- A free slot. -/
def Slot.free : Slot := ⟨0, 0, 0, 0, 0, false⟩

@[ext] structure Orderbook where
  /-- What the book holds: the makers' lamports and tokens, and beside them the takers' fees and the token's transfer fees. -/
  reserves : Pool
  /-- The place the next quote gets. -/
  next : Nat
  slots : List Slot
  deriving DecidableEq

/-- Lamports for `q` tokens at `p`, rounded up and down. -/
def cost (p q : Nat) : Nat := ceilDiv (q * p) scale
def worth (p q : Nat) : Nat := q * p / scale

/-- What a slot holds of its maker's, in lamports and in tokens. -/
def Slot.quoteIn (s : Slot) : Nat := if s.ask then s.owed else cost s.price s.qty
def Slot.baseIn (s : Slot) : Nat := if s.ask then s.qty else s.owed

inductive LobOp where
  /-- A taker sells or buys the token. -/
  | take (sell : Bool) (amount least : Nat) (limit : Option Nat)
  /-- A maker's slot from now on; `qty = 0` empties it. -/
  | quote (maker slot : Nat) (ask : Bool) (price qty : Nat)
  deriving DecidableEq

inductive Answer where
  | paid (n : Nat)
  /-- What the maker gets back less what it puts in: lamports and tokens. -/
  | moved (quote base : Int)
  deriving DecidableEq

/-! ## Makers -/

/-- The slot a maker asks for. -/
def fresh (maker : Nat) (ask : Bool) (price qty next : Nat) : Slot :=
  if qty = 0 then .free else ⟨maker, price, qty, next, 0, ask⟩

/-- `s` is on the other side of a quote at `price`, and would trade with it. -/
def crosses (ask : Bool) (price : Nat) (s : Slot) : Bool :=
  decide (s.qty ≠ 0) && (s.ask != ask) && !(if ask then decide (s.price < price) else decide (price < s.price))

/-- No slot but `i` crosses a quote at `price`; `k` is the number of the first. -/
def clear (ask : Bool) (price i : Nat) : Nat → List Slot → Bool
  | _, [] => true
  | k, s :: l => (decide (k = i) || !crosses ask price s) && clear ask price i (k + 1) l

/-- The conditions on a maker's operation. -/
def Allowed (b : Orderbook) (maker slot : Nat) (ask : Bool) (price qty : Nat) : Prop :=
  let old := b.slots.getD slot .free
  let new := fresh maker ask price qty b.next
  slot < b.slots.length ∧ (old.qty = 0 ∧ old.owed = 0 ∨ old.maker = maker) ∧ (qty = 0 ∨ price ≠ 0 ∧ clear ask price slot 0 b.slots = true) ∧
    b.reserves.sol.held + new.quoteIn < lim ∧ b.reserves.token.held + new.baseIn < lim ∧
    old.quoteIn ≤ b.reserves.lamports + new.quoteIn ∧ old.baseIn ≤ b.reserves.tokens + new.baseIn ∧ b.next + 1 < lim

instance (b : Orderbook) (maker slot : Nat) (ask : Bool) (price qty : Nat) : Decidable (Allowed b maker slot ask price qty) := by
  unfold Allowed; infer_instance

/-- **A maker's operation**: the book after, and what the maker gains. -/
def quote (b : Orderbook) (maker slot : Nat) (ask : Bool) (price qty : Nat) : Orderbook × Int × Int :=
  let old := b.slots.getD slot .free
  let new := fresh maker ask price qty b.next
  if Allowed b maker slot ask price qty then
    (⟨{ b.reserves with lamports := b.reserves.lamports + new.quoteIn - old.quoteIn, tokens := b.reserves.tokens + new.baseIn - old.baseIn },
      if qty = 0 then b.next else b.next + 1, b.slots.set slot new⟩, (old.quoteIn : Int) - new.quoteIn, (old.baseIn : Int) - new.baseIn)
  else (b, 0, 0)

/-! ## Takers -/

/-- A taker that sells meets bids; one that buys, asks. -/
def Slot.meets (s : Slot) (sell : Bool) : Bool := decide (s.qty ≠ 0) && (s.ask != sell)

/-- `s` comes before `t`: a better price for the taker, or the same and an earlier place. -/
def Slot.before (sell : Bool) (s t : Slot) : Bool :=
  (if sell then decide (t.price < s.price) else decide (s.price < t.price)) || (decide (s.price = t.price) && decide (s.seq < t.seq))

/-- `s` comes before the best so far. -/
def beats (sell : Bool) (s : Slot) : Option (Nat × Slot) → Bool
  | none => true
  | some b => s.before sell b.2

/-- The best slot of `l` for the taker, with its number, on from `best`; `i` is the number of the first. -/
def scan (sell : Bool) : List Slot → Nat → Option (Nat × Slot) → Option (Nat × Slot)
  | [], _, best => best
  | s :: l, i, best =>
    scan sell l (i + 1) (if s.meets sell && beats sell s best then some (i, s) else best)

/-- Whether the quote takes less than all that is left of the order, `rem`. -/
def whole (sell : Bool) (s : Slot) (rem : Nat) : Bool := if sell then decide (s.qty ≤ rem) else decide (cost s.price s.qty ≤ rem)
/-- What a taker gives for the quote and gets from it. -/
def give (sell : Bool) (s : Slot) (rem : Nat) : Nat :=
  if whole sell s rem then (if sell then s.qty else cost s.price s.qty) else rem
def get_ (sell : Bool) (s : Slot) (rem : Nat) : Nat :=
  if sell then worth s.price (give sell s rem) else if whole sell s rem then s.qty else rem * scale / s.price
/-- The slot when `q` tokens of it traded, for `n` of what its maker is given. -/
def Slot.less (s : Slot) (q n : Nat) : Slot := { s with qty := s.qty - q, owed := s.owed + n }
def Slot.hit (sell : Bool) (s : Slot) (rem : Nat) : Slot := s.less (if sell then give sell s rem else get_ sell s rem) (give sell s rem)

/-- The price is past the taker's limit. -/
def beyond (sell : Bool) (limit : Option Nat) (p : Nat) : Bool :=
  match limit with
  | none => false
  | some l => if sell then decide (p < l) else decide (l < p)

/-- **The walk of a taker's order**: `rem` of it left and `out` owed so far. `none` when the quotes within its limit end before it does.
Every lane but the last uses up a quote, so the first number, the quotes there are and one, is never used up (`left`). -/
def sweep (sell : Bool) (limit : Option Nat) : Nat → List Slot → Nat → Nat → Option (List Slot × Nat)
  | 0, _, _, _ => none
  | n + 1, l, rem, out =>
    match scan sell l 0 none with
    | none => none
    | some (i, s) =>
      if beyond sell limit s.price || !decide (s.owed + give sell s rem < lim) then none
      else if give sell s rem = rem then some (l.set i (s.hit sell rem), out + get_ sell s rem)
      else sweep sell limit n (l.set i (s.hit sell rem)) (rem - give sell s rem) (out + get_ sell s rem)

/-- Quotes there are, and one. -/
def left (l : List Slot) : Nat := (l.filter fun s => decide (s.qty ≠ 0)).length + 1

/-- The book after a walk that ended at `r`, and what the taker is paid. -/
def finish (t : Terms) (b : Orderbook) (sell : Bool) (amount least : Nat) (r : Option (List Slot × Nat)) : Orderbook × Nat :=
  match r with
  | none => (b, 0)
  | some (l, gross) =>
    let r := swapped t b.reserves sell amount gross least
    if r.2 = 0 then (b, 0) else (⟨r.1, b.next, l⟩, r.2)

/-- **A taker's order.** -/
def take (t : Terms) (b : Orderbook) (sell : Bool) (amount least : Nat) (limit : Option Nat) : Orderbook × Nat :=
  finish t b sell amount least (sweep sell limit (left b.slots) b.slots (amount - (feeIn t sell).of amount) 0)

/-- **The book's answer to an operation.** -/
def step (t : Terms) (b : Orderbook) : LobOp → Orderbook × Answer
  | .take sell amount least limit => let r := take t b sell amount least limit; (r.1, .paid r.2)
  | .quote maker slot ask price qty => let r := quote b maker slot ask price qty; (r.1, .moved r.2.1 r.2.2)

/-- What the owner of an operation gains. -/
def gainsOf : LobOp → Answer → Int × Int
  | .take sell amount _ _, .paid n => gained sell amount n
  | .quote .., .moved q b => (q, b)
  | _, _ => (0, 0)

/-! ## The best quote -/

/-- What `scan` has when it has looked at the slots `seen`. -/
def Best (sell : Bool) (seen : List Slot) : Option (Nat × Slot) → Prop
  | none => ∀ s ∈ seen, s.meets sell = false
  | some (i, b) => seen[i]? = some b ∧ b.meets sell = true ∧ ∀ s ∈ seen, s.meets sell = true → s.before sell b = false

theorem before_trans {sell : Bool} {a b c : Slot} (h₁ : a.before sell b = false) (h₂ : c.before sell b = true) : a.before sell c = false := by
  cases sell <;> simp only [Slot.before, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not, ite_true, Bool.false_eq_true, ite_false] at * <;> omega

theorem before_irrefl (sell : Bool) (a : Slot) : a.before sell a = false := by cases sell <;> simp [Slot.before]

theorem scan_best (sell : Bool) : ∀ (l seen : List Slot) (best : Option (Nat × Slot)), Best sell seen best →
    Best sell (seen ++ l) (scan sell l seen.length best)
  | [], seen, best, h => by rw [List.append_nil]; exact h
  | s :: l, seen, best, h => by
    have ih := scan_best sell l (seen ++ [s]) (if s.meets sell && beats sell s best then some (seen.length, s) else best) ?_
    · rw [List.append_assoc, List.length_append, List.length_singleton] at ih
      exact ih
    · have here : (seen ++ [s])[seen.length]? = some s := by simp
      cases m : s.meets sell with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        cases best with
        | none =>
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h x hx
          · rw [List.mem_singleton.1 hx]; exact m
        | some b =>
          obtain ⟨i, b⟩ := b
          obtain ⟨h₁, h₂, h₃⟩ := h
          refine ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₁).1]; exact h₁, h₂, fun x hx mx => ?_⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact h₃ x hx mx
          · rw [List.mem_singleton.1 hx, m] at mx; cases mx
      | true =>
        cases best with
        | none =>
          simp only [beats, Bool.and_self, ite_true]
          refine ⟨here, m, fun x hx mx => ?_⟩
          rcases List.mem_append.1 hx with hx | hx
          · rw [h x hx] at mx; cases mx
          · rw [List.mem_singleton.1 hx]; exact before_irrefl _ _
        | some b =>
          obtain ⟨i, b⟩ := b
          obtain ⟨h₁, h₂, h₃⟩ := h
          cases q : s.before sell b with
          | true =>
            simp only [beats, q, Bool.and_self, ite_true]
            refine ⟨here, m, fun x hx mx => ?_⟩
            rcases List.mem_append.1 hx with hx | hx
            · exact before_trans (h₃ x hx mx) q
            · rw [List.mem_singleton.1 hx]; exact before_irrefl _ _
          | false =>
            simp only [beats, q, Bool.and_false, Bool.false_eq_true, ite_false]
            refine ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₁).1]; exact h₁, h₂, fun x hx mx => ?_⟩
            rcases List.mem_append.1 hx with hx | hx
            · exact h₃ x hx mx
            · rw [List.mem_singleton.1 hx]; exact q

/-- What `scan` finds is the best of all slots. -/
theorem scan_is_best (sell : Bool) (l : List Slot) : Best sell l (scan sell l 0 none) :=
  scan_best sell l [] none fun _ m => absurd m List.not_mem_nil

/-- **The slot a taker meets next is the best there is.** -/
theorem scan_some {sell : Bool} {l : List Slot} {i : Nat} {s : Slot} (h : scan sell l 0 none = some (i, s)) :
    l[i]? = some s ∧ s.meets sell = true ∧ ∀ t ∈ l, t.meets sell = true → t.before sell s = false := by
  have := scan_is_best sell l
  rw [h] at this
  exact this

/-! ## Priority -/

/-- A quote's price, place and side are its own; a walk only takes from it. -/
theorem sweep_keeps {sell : Bool} {limit : Option Nat} : ∀ {n : Nat} {l l' : List Slot} {rem out g : Nat}, sweep sell limit n l rem out = some (l', g) →
    ∀ (j : Nat) (t : Slot), l[j]? = some t → ∃ t', l'[j]? = some t' ∧ t'.price = t.price ∧ t'.seq = t.seq ∧ t'.ask = t.ask ∧ t'.maker = t.maker ∧ t'.qty ≤ t.qty
  | 0, _, _, _, _, _, h => by simp [sweep] at h
  | n + 1, l, l', rem, out, g, h => by
    intro j t ht
    unfold sweep at h
    split at h
    · cases h
    rename_i i s hs
    have at_ := (scan_some hs).1
    have one : ∃ t', (l.set i (s.hit sell rem))[j]? = some t' ∧ t'.price = t.price ∧ t'.seq = t.seq ∧ t'.ask = t.ask ∧ t'.maker = t.maker ∧ t'.qty ≤ t.qty := by
      by_cases e : i = j
      · subst e
        obtain rfl : s = t := Option.some.inj (at_.symm.trans ht)
        exact ⟨s.hit sell rem, List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩
      · exact ⟨t, by rw [List.getElem?_set_ne e]; exact ht, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    split at h
    · cases h
    split at h
    · cases h; exact one
    · obtain ⟨t', a, b, c, d, e, f⟩ := one
      obtain ⟨u, a', b', c', d', e', f'⟩ := sweep_keeps h j t' a
      exact ⟨u, a', b'.trans b, c'.trans c, d'.trans d, e'.trans e, Nat.le_trans f' f⟩

/-- A quote that does not end the order is used up. -/
theorem used_up {sell : Bool} {s : Slot} {rem : Nat} (h : give sell s rem ≠ rem) : (s.hit sell rem).qty = 0 := by
  have w : whole sell s rem = true := by
    cases q : whole sell s rem with
    | true => rfl
    | false => exact absurd (by unfold give; rw [q]; rfl) h
  unfold Slot.hit Slot.less get_ give
  rw [w]
  cases sell <;> simp

theorem before_same {sell : Bool} {a a' b b' : Slot} (h₁ : a'.price = a.price) (h₂ : a'.seq = a.seq) (h₃ : b'.price = b.price) (h₄ : b'.seq = b.seq) :
    a'.before sell b' = a.before sell b := by unfold Slot.before; rw [h₁, h₂, h₃, h₄]

/-- **Price, then time.** After a taker's walk, take a quote `i` that gave something and another quote `j` of the same side that still has
something. Then `j` did not come before `i`: it has no better price, and with the same price no earlier place. -/
theorem orderbook_price_time_priority {sell : Bool} {limit : Option Nat} : ∀ {n : Nat} {l l' : List Slot} {rem out g : Nat},
    sweep sell limit n l rem out = some (l', g) → ∀ (i j : Nat) (s t s' t' : Slot), l[i]? = some s → l[j]? = some t →
    l'[i]? = some s' → l'[j]? = some t' → s'.qty < s.qty → t.meets sell = true → t'.qty ≠ 0 → t.before sell s = false
  | 0, _, _, _, _, _, h => by simp [sweep] at h
  | n + 1, l, l', rem, out, g, h => by
    intro i j s t s' t' hs ht hs' ht' less mt more
    unfold sweep at h
    split at h
    · cases h
    rename_i k b hb
    obtain ⟨at_, mb, best⟩ := scan_some hb
    have lt := (List.getElem?_eq_some_iff.1 at_).1
    -- The slot this lane met is the best.
    have first : k = i → t.before sell s = false := by
      rintro rfl
      obtain rfl : b = s := Option.some.inj (at_.symm.trans hs)
      exact best t (List.mem_of_getElem? ht) mt
    split at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      by_cases e : k = i
      · exact first e
      · rw [List.getElem?_set_ne e, hs] at hs'
        obtain rfl := Option.some.inj hs'
        omega
    · rename_i on
      by_cases e : k = i
      · exact first e
      have si : (l.set k (b.hit sell rem))[i]? = some s := by rw [List.getElem?_set_ne e]; exact hs
      by_cases e' : k = j
      · -- It was used up.
        subst e'
        have tk : (l.set k (b.hit sell rem))[k]? = some (b.hit sell rem) := List.getElem?_set_self lt
        obtain ⟨u, hu, _, _, _, _, le⟩ := sweep_keeps h k _ tk
        obtain rfl := Option.some.inj (hu.symm.trans ht')
        rw [used_up on] at le
        omega
      · have tj : (l.set k (b.hit sell rem))[j]? = some t := by rw [List.getElem?_set_ne e']; exact ht
        exact orderbook_price_time_priority h i j s t s' t' si tj hs' ht' less mt more

/-! ## Escrow -/

theorem cost_split {p q d : Nat} (h : d ≤ q) : worth p d + cost p (q - d) ≤ cost p q := by
  have s := scale_pos
  unfold worth cost
  have a : d * p / scale * scale ≤ d * p := Nat.div_mul_le_self _ _
  have b : (q - d) * p ≤ ceilDiv (q * p) scale * scale - d * p := by
    have c := (ceilDiv_le (n := q * p) (q := ceilDiv (q * p) scale) s).1 (Nat.le_refl _)
    rw [Nat.sub_mul]; omega
  have e : ceilDiv ((q - d) * p) scale ≤ ceilDiv (q * p) scale - d * p / scale := by
    refine (ceilDiv_le s).2 ?_
    rw [Nat.sub_mul (ceilDiv (q * p) scale)]; omega
  have f : d * p / scale ≤ ceilDiv (q * p) scale := by
    have c := (ceilDiv_le (n := q * p) (q := ceilDiv (q * p) scale) s).1 (Nat.le_refl _)
    have g : d * p ≤ q * p := Nat.mul_le_mul_right p h
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans a (Nat.le_trans g c)) s
  omega

theorem give_le (sell : Bool) (s : Slot) (rem : Nat) : give sell s rem ≤ rem := by
  unfold give whole
  cases sell <;> simp only [Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq] <;> split <;> omega

theorem Slot.bid {s : Slot} (h : s.ask = false) : s.quoteIn = cost s.price s.qty ∧ s.baseIn = s.owed := by
  unfold Slot.quoteIn Slot.baseIn; rw [h]; exact ⟨ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true⟩
theorem Slot.offer {s : Slot} (h : s.ask = true) : s.quoteIn = s.owed ∧ s.baseIn = s.qty := by
  unfold Slot.quoteIn Slot.baseIn; rw [h]; exact ⟨ite_eq_left rfl, ite_eq_left rfl⟩
theorem Slot.less_bid {s : Slot} {q n : Nat} (h : s.ask = false) :
    (s.less q n).quoteIn = cost s.price (s.qty - q) ∧ (s.less q n).baseIn = s.owed + n := Slot.bid (s := s.less q n) h
theorem Slot.less_ask {s : Slot} {q n : Nat} (h : s.ask = true) :
    (s.less q n).quoteIn = s.owed + n ∧ (s.less q n).baseIn = s.qty - q := Slot.offer (s := s.less q n) h

/-- **What a quote gives is the maker's**, and what it gets is all that the taker gives: rounding is never at the escrow's cost. -/
theorem hit_backed {sell : Bool} {s : Slot} {rem : Nat} (m : s.meets sell = true) (hp : s.price ≠ 0) :
    (s.hit sell rem).quoteIn + (if sell then get_ sell s rem else 0) ≤ s.quoteIn + (if sell then 0 else give sell s rem) ∧
    (s.hit sell rem).baseIn + (if sell then 0 else get_ sell s rem) ≤ s.baseIn + (if sell then give sell s rem else 0) := by
  have side : s.ask = !sell := by
    unfold Slot.meets at m
    cases h : s.ask <;> cases sell <;> simp [h] at m ⊢
  cases sell with
  | true =>
    have le : give true s rem ≤ s.qty := by
      unfold give whole; simp only [ite_true, decide_eq_true_eq]; split <;> omega
    have e : get_ true s rem = worth s.price (give true s rem) := by unfold get_; rw [ite_eq_left rfl]
    unfold Slot.hit
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, e]
    generalize give true s rem = g at *
    obtain ⟨h₁, h₂⟩ := Slot.less_bid (q := g) (n := g) side
    rw [h₁, h₂, (Slot.bid side).1, (Slot.bid side).2]
    have := cost_split (p := s.price) le
    omega
  | false =>
    have le : get_ false s rem ≤ s.qty := by
      unfold get_
      cases w : whole false s rem with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        simp only [whole, Bool.false_eq_true, ite_false, decide_eq_false_iff_not, Nat.not_le] at w
        unfold cost at w
        have := (lt_ceilDiv (n := s.qty * s.price) (d := scale) scale_pos).1 w
        exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hp)).2 this)
    have no : ¬ false = true := Bool.false_ne_true
    unfold Slot.hit
    rw [ite_eq_right no, ite_eq_right no, ite_eq_right no, ite_eq_right no, ite_eq_right no]
    generalize give false s rem = g at *
    generalize get_ false s rem = q at *
    obtain ⟨h₁, h₂⟩ := Slot.less_ask (q := q) (n := g) side
    rw [h₁, h₂, (Slot.offer side).1, (Slot.offer side).2]
    omega

/-- What all slots hold. -/
def quoteAll (l : List Slot) : Nat := (l.map Slot.quoteIn).sum
def baseAll (l : List Slot) : Nat := (l.map Slot.baseIn).sum

theorem sum_set (f : Slot → Nat) : ∀ {l : List Slot} {i : Nat} {s : Slot} (t : Slot), l[i]? = some s →
    ((l.set i t).map f).sum + f s = (l.map f).sum + f t
  | [], _, _, _, h => by simp at h
  | x :: l, 0, s, t, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
  | x :: l, i + 1, s, t, h => by
    have := sum_set f (l := l) (i := i) t (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega

theorem le_sum (f : Slot → Nat) {l : List Slot} {i : Nat} {s : Slot} (h : l[i]? = some s) : f s ≤ (l.map f).sum := by
  have := List.mem_of_getElem? h
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp only [List.map_cons, List.sum_cons]; omega
    | succ i =>
      have h : l[i]? = some s := by simpa using h
      have := ih h (List.mem_of_getElem? h)
      simp only [List.map_cons, List.sum_cons]; omega

/-- The escrow has what the slots hold, and a quote has a price. -/
structure Backed (b : Orderbook) : Prop where
  quote : quoteAll b.slots ≤ b.reserves.lamports
  base : baseAll b.slots ≤ b.reserves.tokens
  priced : ∀ s ∈ b.slots, s.qty ≠ 0 → s.price ≠ 0

/-- A walk leaves the slots with no more than they had, what the taker gave and what it is owed counted. -/
theorem sweep_backed {sell : Bool} {limit : Option Nat} : ∀ {n : Nat} {l l' : List Slot} {rem out g : Nat},
    sweep sell limit n l rem out = some (l', g) → (∀ s ∈ l, s.qty ≠ 0 → s.price ≠ 0) →
    quoteAll l' + (if sell then g else 0) ≤ quoteAll l + (if sell then out else rem) ∧
    baseAll l' + (if sell then 0 else g) ≤ baseAll l + (if sell then rem else out) ∧ (∀ s ∈ l', s.qty ≠ 0 → s.price ≠ 0)
  | 0, _, _, _, _, _, h, _ => by simp [sweep] at h
  | n + 1, l, l', rem, out, g, h, hp => by
    unfold sweep at h
    split at h
    · cases h
    rename_i i s hs
    obtain ⟨at_, m, _⟩ := scan_some hs
    have p : s.price ≠ 0 := hp s (List.mem_of_getElem? at_) (by
      unfold Slot.meets at m; rw [Bool.and_eq_true, decide_eq_true_eq] at m; exact m.1)
    obtain ⟨h₁, h₂⟩ := hit_backed (rem := rem) m p
    have s₁ := sum_set Slot.quoteIn (s.hit sell rem) at_
    have s₂ := sum_set Slot.baseIn (s.hit sell rem) at_
    have hp' : ∀ t ∈ l.set i (s.hit sell rem), t.qty ≠ 0 → t.price ≠ 0 := by
      intro t mt
      rcases List.mem_or_eq_of_mem_set mt with mt | rfl
      · exact hp t mt
      · exact fun _ => p
    have gl := give_le sell s rem
    split at h
    · cases h
    split at h
    · rename_i all
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold quoteAll baseAll
      refine ⟨?_, ?_, hp'⟩ <;> cases sell <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> omega
    · obtain ⟨a, b, c⟩ := sweep_backed h hp'
      unfold quoteAll baseAll at *
      refine ⟨?_, ?_, c⟩ <;> cases sell <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> omega

theorem fresh_priced {maker price qty next : Nat} {ask : Bool} (h : qty = 0 ∨ price ≠ 0) :
    (fresh maker ask price qty next).qty ≠ 0 → (fresh maker ask price qty next).price ≠ 0 := by
  unfold fresh; split
  · simp [Slot.free]
  · rename_i z; exact fun _ => h.resolve_left z

theorem getD_of_lt {l : List Slot} {i : Nat} (h : i < l.length) : l[i]? = some (l.getD i .free) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- **The escrow stays enough**, whatever takers and makers do. -/
theorem orderbook_backed {t : Terms} (ht : t.Ok) {b : Orderbook} (h : Backed b) (op : LobOp) : Backed (step t b op).1 := by
  obtain ⟨hq, hb, hp⟩ := h
  cases op with
  | quote maker slot ask price qty =>
    simp only [step, quote]
    split
    · rename_i a
      obtain ⟨len, _, pr, _, _, f₁, f₂, _⟩ := a
      have at_ := getD_of_lt len
      have s₁ := sum_set Slot.quoteIn (fresh maker ask price qty b.next) at_
      have s₂ := sum_set Slot.baseIn (fresh maker ask price qty b.next) at_
      refine ⟨?_, ?_, fun s m => ?_⟩
      · show quoteAll (b.slots.set slot (fresh maker ask price qty b.next)) ≤ b.reserves.lamports + _ - _
        unfold quoteAll at *; omega
      · show baseAll (b.slots.set slot (fresh maker ask price qty b.next)) ≤ b.reserves.tokens + _ - _
        unfold baseAll at *; omega
      · rcases List.mem_or_eq_of_mem_set m with m | rfl
        · exact hp s m
        · exact fresh_priced (pr.imp id (·.1))
    · exact ⟨hq, hb, hp⟩
  | take sell amount least limit =>
    simp only [step, take, finish]
    split
    · exact ⟨hq, hb, hp⟩
    · rename_i l g w
      split
      · exact ⟨hq, hb, hp⟩
      · rename_i z
        obtain ⟨a₁, a₂, a₃⟩ := sweep_backed w hp
        have fl : (feeIn t sell).of amount ≤ amount := by unfold feeIn; split; exact Rate.of_le ht.transfer _; exact Rate.of_le ht.fee _
        unfold swapped settled at z ⊢
        cases sell <;> simp only [Bool.false_eq_true, ite_true, ite_false, feeIn] at a₁ a₂ z ⊢ <;> split at z <;> rename_i c <;>
          first
          | exact absurd rfl z
          | (rw [ite_eq_left c]
             have cc := c.2.2.2
             refine ⟨?_, ?_, a₃⟩ <;> simp only [Pool.of, Pool.sol, Pool.token] at cc ⊢ <;> omega)

/-- **A maker can always leave**: a quote of nothing in its own slot is allowed, and pays back all the slot holds. -/
theorem maker_can_leave {b : Orderbook} (h : Backed b) (ok : b.reserves.Ok) (room : b.next + 1 < lim) {slot : Nat} (len : slot < b.slots.length) (ask : Bool)
    (price : Nat) :
    let s := b.slots.getD slot .free
    (quote b s.maker slot ask price 0).2 = ((s.quoteIn : Int), (s.baseIn : Int)) ∧ (quote b s.maker slot ask price 0).1.slots = b.slots.set slot .free := by
  have at_ := getD_of_lt len
  have q := le_sum Slot.quoteIn at_
  have b' := le_sum Slot.baseIn at_
  have hq := h.quote
  have hb := h.base
  unfold quoteAll at hq
  unfold baseAll at hb
  have f₁ : Slot.free.quoteIn = 0 := by decide
  have f₂ : Slot.free.baseIn = 0 := by decide
  have a : Allowed b (b.slots.getD slot .free).maker slot ask price 0 := by
    unfold Allowed fresh
    simp only [ite_true, f₁, f₂, Nat.add_zero, true_or, or_true, true_and]
    exact ⟨len, ok.sol, ok.token, by omega, by omega, room⟩
  simp only [quote, ite_eq_left a, fresh, ite_true, f₁, f₂]
  exact ⟨by simp, trivial⟩

/-! ## The venue -/

/-- The words of a slot are amounts. -/
structure Slot.Ok (s : Slot) : Prop where
  price : s.price < lim
  qty : s.qty < lim
  seq : s.seq < lim
  owed : s.owed < lim

structure Orderbook.Ok (b : Orderbook) : Prop where
  reserves : b.reserves.Ok
  next : b.next < lim
  slots : ∀ s ∈ b.slots, Slot.Ok s

theorem sweep_ok {sell : Bool} {limit : Option Nat} : ∀ {n : Nat} {l l' : List Slot} {rem out g : Nat},
    sweep sell limit n l rem out = some (l', g) → (∀ s ∈ l, Slot.Ok s) → ∀ s ∈ l', Slot.Ok s
  | 0, _, _, _, _, _, h, _ => by simp [sweep] at h
  | n + 1, l, l', rem, out, g, h, ok => by
    unfold sweep at h
    split at h
    · cases h
    rename_i i s hs
    have o := ok s (List.mem_of_getElem? (scan_some hs).1)
    split at h
    · cases h
    rename_i c
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at c
    have ok' : ∀ t ∈ l.set i (s.hit sell rem), Slot.Ok t := by
      intro t mt
      rcases List.mem_or_eq_of_mem_set mt with mt | rfl
      · exact ok t mt
      · exact ⟨o.price, Nat.lt_of_le_of_lt (Nat.sub_le _ _) o.qty, o.seq, c.2⟩
    split at h
    · cases h; exact ok'
    · exact sweep_ok h ok'

/-- What a maker asks for is in range: an operation that is not is no lane's. -/
def LobOp.InRange : LobOp → Prop
  | .take .. => True
  | .quote _ _ _ price qty => price < lim ∧ qty < lim

instance : (op : LobOp) → Decidable op.InRange
  | .take .. => inferInstanceAs (Decidable True)
  | .quote _ _ _ price qty => inferInstanceAs (Decidable (price < lim ∧ qty < lim))

/-- The book's answer to an operation, which it leaves alone when a number of it is out of range. -/
def answer (t : Terms) (b : Orderbook) (op : LobOp) : Orderbook × Answer :=
  if op.InRange then step t b op else (b, .paid 0)

theorem step_ok {t : Terms} (ht : t.Ok) {b : Orderbook} (h : b.Ok) (op : LobOp) (r : op.InRange) : (step t b op).1.Ok := by
  cases op with
  | quote maker slot ask price qty =>
    simp only [step, quote]
    split
    · rename_i a
      obtain ⟨len, _, _, l₁, l₂, f₁, f₂, l₃⟩ := a
      refine ⟨⟨?_, ?_⟩, by dsimp only; split; exact h.next; exact l₃, fun s m => ?_⟩
      · simp only [Pool.sol, Half.held] at *; omega
      · simp only [Pool.token, Half.held] at *; omega
      · rcases List.mem_or_eq_of_mem_set m with m | rfl
        · exact h.slots s m
        · unfold fresh; split
          · exact ⟨by decide, by decide, by decide, by decide⟩
          · exact ⟨r.1, r.2, h.next, by show 0 < lim; decide⟩
    · exact h
  | take sell amount least limit =>
    simp only [step, take, finish]
    split
    · exact h
    · rename_i l g w
      split
      · exact h
      · exact ⟨(swapped_spec ht b.reserves sell amount g least).2.2.1 h.reserves, h.next, sweep_ok w h.slots⟩

theorem step_moves {t : Terms} (ht : t.Ok) (b : Orderbook) (op : LobOp) :
    ((step t b op).1.reserves.sol.held : Int) = b.reserves.sol.held - (gainsOf op (step t b op).2).1 ∧
    ((step t b op).1.reserves.token.held : Int) = b.reserves.token.held - (gainsOf op (step t b op).2).2 := by
  cases op with
  | quote maker slot ask price qty =>
    simp only [step, quote, gainsOf]
    split
    · rename_i a
      obtain ⟨_, _, _, _, _, f₁, f₂, _⟩ := a
      constructor <;> simp only [Pool.sol, Pool.token, Half.held] <;> omega
    · simp
  | take sell amount least limit =>
    simp only [step, take, finish, gainsOf]
    split
    · simp [gained, gains]
    · rename_i l g _
      split
      · simp [gained, gains]
      · exact (swapped_spec ht b.reserves sell amount g least).2.2.2

/-- **An order that is not filled leaves every quote as it was**, and one that is pays at least what its owner takes. -/
theorem take_least {t : Terms} (ht : t.Ok) (b : Orderbook) (sell : Bool) (amount least : Nat) (limit : Option Nat) :
    ((take t b sell amount least limit).2 = 0 → (take t b sell amount least limit).1 = b) ∧
    ((take t b sell amount least limit).2 ≠ 0 → least ≤ (take t b sell amount least limit).2) := by
  unfold take finish
  split
  · simp
  · rename_i l g _
    dsimp only
    split
    · simp
    · rename_i z
      exact ⟨fun h => absurd h z, (swapped_spec ht b.reserves sell amount g least).2.1⟩

/-- The order book as a venue. -/
def lob (t : Terms) (ht : t.Ok) : Venue Orderbook LobOp Answer where
  Ok := Orderbook.Ok
  step := answer t
  held := Orderbook.reserves
  gains := gainsOf
  held_ok h := h.reserves
  step_ok op h := by unfold answer; split; exact step_ok ht h op (by assumption); exact h
  moves {b} op _ := by
    unfold answer; split
    · exact step_moves ht b op
    · cases op <;> simp [gainsOf, gained, gains]

def lobSpec (commit : Orderbook → Digest) (asset : Asset) (other : asset ≠ native) (t : Terms) (ht : t.Ok) :
    FissionedChainSpec Orderbook LobOp := (lob t ht).spec commit asset other

/-- **Nothing is made**: of lamports and of the token, the book's account (the makers' escrow, what they are owed and have not taken out,
the takers' fees and the transfer fees kept apart) and all makers and takers have together after a batch what they had before. -/
theorem orderbook_fission_zero_inflation {t : Terms} (ht : t.Ok) (asset a : Asset) (ops : List LobOp) {b : Orderbook} (h : b.Ok) :
    net (((lob t ht).runs b ops).1.reserves.port asset) a + net ((lob t ht).ownersGain asset ((lob t ht).runs b ops).2) a =
      net (b.reserves.port asset) a := (lob t ht).zero_inflation asset a ops h

/-- **`K` operations of makers and takers open the ledger at the book once.** -/
theorem orderbook_fission_subchain_telescopes {P : Type} {t : Terms} (ht : t.Ok) {commit : Orderbook → Digest} {asset : Asset}
    {other : asset ≠ native} {cfg : Config} {be : Backend P} {hot : Key} {vk : Digest} {floor : Option Digest} {s : L2State}
    {b : Orderbook} {n : Nat} {l : Ledger} {ops : List LobOp} {sides : List (Side P)} (ok : b.Ok) (len : sides.length = ops.length)
    (at_ : SolanaSquared.get hot s.accounts = some (hotAccount (lobSpec commit asset other t ht) vk floor b n))
    (cold : coldAll be s.slot s.accounts sides = some l)
    (c : Contends (lobSpec commit asset other t ht) cfg be hot vk s n (((lob t ht).rows b ops).zip sides))
    (backed : solvent s.vault = true) :
    applyAll cfg be s ((((lob t ht).rows b ops).zip sides).map fun x => .exec (rowExec (lobSpec commit asset other t ht) hot x)) = some { s with
      accounts := put hot (hotAccount (lobSpec commit asset other t ht) vk floor ((lob t ht).runs b ops).1 (n + ops.length)) l
      fees := s.fees + (sides.map (·.fee)).sum
      done := (sides.map (·.tx)).reverse ++ s.done } := (lob t ht).telescopes ok len at_ cold c backed

#assert_std_axioms scan_some orderbook_price_time_priority hit_backed orderbook_backed maker_can_leave step_ok step_moves take_least lob
  orderbook_fission_zero_inflation orderbook_fission_subchain_telescopes

end PanZk.Zkvm.ProofFission.Lob
