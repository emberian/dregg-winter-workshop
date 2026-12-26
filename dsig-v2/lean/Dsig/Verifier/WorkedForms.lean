-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.HidArena
import Dsig.BinField.GF2
import Dsig.Tactics.KernelDecide

/-! # Carried values of a small hiding evaluation, as words

The End modules ask of an evaluation's operations that every call meet its clause. That some
operations do, at an evaluation that accepts, is shown by running each compiled receiver on a small
statement in the kernel (`Dsig.Verifier.WorkedWiring`, `WorkedWordRows` and the others). This module
is the arithmetic those runs use, over `GF(2)`: a handle is a word that spells what it names.

* bit `63`: whether the value is carried; bit `62`: its constant; bits `0 .. 61`, of a carried
  value, the bank slots whose sum is added to the constant. `carry h` is that value as a
  `FlatCHid.BH`.
* `addW`, `mulW prods`: the sum, and the product: by a public value the value or zero, of two
  carried values the wire that the list `prods` gives for them. `eval_addW`, `eval_mulW`: they name
  the sum and the product at every bank, the second where `prods`' wires are products.
* `prod_mulW`, `zero_zeroOk`: that product and a check that passed are what `HidArena.Prod` and
  `HidArena.Zero` say an arena's calls do; `eval_mulW` and `zero_of_ok`, which every clause of the
  worked runs about a product or a check goes through, are those two read at a bank at which the
  arena holds (`Prod.at`, `Zero.at`).
* `wireW v o`: the handle of the received value `v` with the slot `o` (`eval_wireW`).

`kernel_rfl` proves an equation of a run by the kernel's evaluation alone, the goal's free
variables (the bank) included. -/

namespace Dsig.Verifier.WorkedForms

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.BinField (GF2)
open Dsig.Verifier.FlatCHid Dsig.Verifier.HidArena

set_option autoImplicit false

/-- `kernel_rfl` closes a goal `a = b` with `Eq.refl b`, checked by the kernel and by nothing before
it. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (α, _, b) := ty.eq? | throwError "kernel_rfl: not an equation"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α b)

/-- An element as a bit, and back. -/
def bb (v : GF2) : Bool := v
def g2 (v : Bool) : GF2 := v

theorem bb_true {v : GF2} (h : bb v = true) : v = one := h
theorem bb_false {v : GF2} (h : ¬ bb v = true) : v = zero := by
  have h' : bb v = false := by simpa using h
  exact h'

theorem add5 : ∀ p q r u v : Bool, add (mul (add (g2 p) (g2 q)) (g2 r)) (add (g2 u) (g2 v)) =
    add (add (mul (g2 p) (g2 r)) (g2 u)) (add (mul (g2 q) (g2 r)) (g2 v)) := by decide
theorem add4 : ∀ p q u v : Bool, add (add (g2 p) (g2 q)) (add (g2 u) (g2 v)) =
    add (add (g2 p) (g2 u)) (add (g2 q) (g2 v)) := by decide

/-- Bit `i` of a handle. -/
def bitW (h : UInt64) (i : Nat) : GF2 := g2 (h.toNat.testBit i)

/-- Whether the handle names a carried value. -/
def car (h : UInt64) : Bool := h.toNat.testBit 63

/-- Its constant. -/
def cst (h : UInt64) : GF2 := bitW h 62

/-- `Σ_{s ∈ l} (bit s of h) b(s)`. -/
def evL (b : Nat → GF2) (h : UInt64) (l : List Nat) : GF2 :=
  l.foldr (fun s acc => add (mul (bitW h s) (b s)) acc) zero

/-- The value the handle `h` names. -/
def carry (h : UInt64) : BH GF2 := ⟨car h, cst h, fun b => add (cst h) (evL b h (List.range 62))⟩

theorem eval_pubW (b : Nat → GF2) (h : UInt64) (hc : car h = false) : (carry h).eval b = cst h := by
  simp [BH.eval, carry, hc]

theorem eval_carW (b : Nat → GF2) (h : UInt64) (hc : car h = true) :
    (carry h).eval b = add (cst h) (evL b h (List.range 62)) := by
  simp [BH.eval, carry, hc]

def flagW : UInt64 := 0x8000000000000000
def cstW : UInt64 := 0x4000000000000000

/-- The public value `v`. -/
def pubW (v : GF2) : UInt64 := if bb v then cstW else 0

theorem car_pubW : ∀ v : GF2, car (pubW v) = false := (by decide : ∀ v : Bool, car (pubW (g2 v)) = false)
theorem cst_pubW : ∀ v : GF2, cst (pubW v) = v := (by decide : ∀ v : Bool, bb (cst (pubW (g2 v))) = v)
theorem eval_pubW' (b : Nat → GF2) (v : GF2) : (carry (pubW v)).eval b = v := by
  rw [eval_pubW b _ (car_pubW v), cst_pubW]

theorem evL_add (b : Nat → GF2) (h x y : UInt64) (l : List Nat)
    (hb : ∀ s, s ∈ l → bitW h s = add (bitW x s) (bitW y s)) : evL b h l = add (evL b x l) (evL b y l) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [evL, List.foldr_cons] at ih ⊢
    rw [ih fun s' hs' => hb s' (List.mem_cons_of_mem _ hs'), hb s List.mem_cons_self]
    exact add5 _ _ _ _ _

/-- The sum of two handles. -/
def addW (x y : UInt64) : UInt64 :=
  if car x then (if car y then flagW ||| (x ^^^ y) else if bb (cst y) then x ^^^ cstW else x)
  else if car y then (if bb (cst x) then y ^^^ cstW else y)
  else pubW (add (cst x) (cst y))

theorem flag_bit (i : Nat) : flagW.toNat.testBit i = decide (i = 63) := by
  have : flagW.toNat = 2 ^ 63 := rfl
  rw [this, Nat.testBit_two_pow]; simp [eq_comm]
theorem cstW_bit (i : Nat) : cstW.toNat.testBit i = decide (i = 62) := by
  have : cstW.toNat = 2 ^ 62 := rfl
  rw [this, Nat.testBit_two_pow]; simp [eq_comm]

theorem bit_both (x y : UInt64) (i : Nat) : (flagW ||| (x ^^^ y)).toNat.testBit i =
    (decide (i = 63) || (x.toNat.testBit i ^^ y.toNat.testBit i)) := by
  rw [UInt64.toNat_or, UInt64.toNat_xor, Nat.testBit_or, Nat.testBit_xor, flag_bit]

theorem bit_flip (x : UInt64) (i : Nat) : (x ^^^ cstW).toNat.testBit i = (x.toNat.testBit i ^^ decide (i = 62)) := by
  rw [UInt64.toNat_xor, Nat.testBit_xor, cstW_bit]

theorem evL_congr (b : Nat → GF2) (x y : UInt64) (l : List Nat) (hb : ∀ s, s ∈ l → bitW x s = bitW y s) :
    evL b x l = evL b y l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [evL, List.foldr_cons] at ih ⊢
    rw [ih fun s' hs' => hb s' (List.mem_cons_of_mem _ hs'), hb s List.mem_cons_self]

theorem eval_flip (b : Nat → GF2) (x : UInt64) (hc : car x = true) :
    (carry (x ^^^ cstW)).eval b = add one ((carry x).eval b) := by
  have h1 : car (x ^^^ cstW) = true := by unfold car at hc ⊢; rw [bit_flip, hc]; rfl
  have h2 : cst (x ^^^ cstW) = add one (cst x) := by
    unfold cst bitW; rw [bit_flip]; cases x.toNat.testBit 62 <;> rfl
  rw [eval_carW b _ h1, eval_carW b _ hc, h2,
    evL_congr b (x ^^^ cstW) x _ fun s hs => by
      have : s < 62 := List.mem_range.1 hs
      unfold bitW; rw [bit_flip]; rw [decide_eq_false (show s ≠ 62 by omega), Bool.xor_false], add_assoc]

/-- **The sum names the sum**, at every bank. -/
theorem eval_addW (b : Nat → GF2) (x y : UInt64) :
    (carry (addW x y)).eval b = add ((carry x).eval b) ((carry y).eval b) := by
  unfold addW
  cases hx : car x <;> cases hy : car y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_pubW', eval_pubW b x hx, eval_pubW b y hy]
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_pubW b x hx]
    by_cases h : bb (cst x) = true
    · rw [ite_eq_left h, eval_flip b y hy, bb_true h]
    · rw [ite_eq_right h, bb_false h, zero_add]
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_pubW b y hy]
    by_cases h : bb (cst y) = true
    · rw [ite_eq_left h, eval_flip b x hx, bb_true h, add_comm]
    · rw [ite_eq_right h, bb_false h, add_zero]
  · simp only [↓reduceIte]
    have h1 : car (flagW ||| (x ^^^ y)) = true := by unfold car; rw [bit_both]; rfl
    have h2 : cst (flagW ||| (x ^^^ y)) = add (cst x) (cst y) := by unfold cst bitW; rw [bit_both]; rfl
    rw [eval_carW b _ h1, eval_carW b _ hx, eval_carW b _ hy, h2,
      evL_add b _ x y _ fun s hs => by
        have : s < 62 := List.mem_range.1 hs
        unfold bitW; rw [bit_both]; simp only [show s ≠ 63 by omega, decide_false, Bool.false_or]; rfl]
    exact add4 _ _ _ _

/-- The wire the list gives for the factors `x`, `y`. -/
def look (x y : UInt64) : List (UInt64 × UInt64 × UInt64) → Option UInt64
  | [] => none
  | (p, q, w) :: r => if p = x ∧ q = y then some w else look x y r

theorem look_mem {x y w : UInt64} {l : List (UInt64 × UInt64 × UInt64)} (h : look x y l = some w) : (x, y, w) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨p, q, v⟩ := a
    unfold look at h
    by_cases hc : p = x ∧ q = y
    · rw [ite_eq_left hc] at h
      obtain ⟨rfl, rfl⟩ := hc; cases h; exact List.mem_cons_self
    · rw [ite_eq_right hc] at h; exact List.mem_cons_of_mem _ (ih h)

/-- The product of two handles, `l` the products of two carried values. -/
def mulW (l : List (UInt64 × UInt64 × UInt64)) (x y : UInt64) : UInt64 :=
  if car x then (if car y then (look x y l).getD 0 else if bb (cst y) then x else 0)
  else if bb (cst x) then y else 0

/-- The product is one the evaluation has: an operand is public, or the list has it. -/
def mulOk (l : List (UInt64 × UInt64 × UInt64)) (x y : UInt64) : Bool :=
  !car x || !car y || (look x y l).isSome

/-- The products as an arena keeps them. -/
def prodsOf (l : List (UInt64 × UInt64 × UInt64)) : List (BH GF2 × BH GF2 × BH GF2) :=
  l.map fun p => (carry p.1, carry p.2.1, carry p.2.2)

/-- **A product of this arithmetic is one the arena makes** (`HidArena.Prod`), in any arena whose handles are read
by `carry` and whose products are the list's: with a public operand it names the product at every bank, and of two
carried operands it is the wire the list has for them. -/
theorem prod_mulW (l : List (UInt64 × UInt64 × UInt64)) (scr : List UInt64) (ok : Bool) (qs : List (BH GF2))
    (x y : UInt64) (hok : mulOk l x y = true) :
    Prod (⟨carry, scr, ok, prodsOf l, qs⟩ : HArena GF2) x y (mulW l x y) := by
  have h0 : ∀ b : Nat → GF2, (carry 0).eval b = (zero : GF2) := fun _ => rfl
  unfold mulW
  cases hx : car x
  · refine Or.inl fun b => ?_
    show (carry _).eval b = mul ((carry x).eval b) ((carry y).eval b)
    simp only [Bool.false_eq_true, ↓reduceIte, eval_pubW b x hx]
    by_cases h : bb (cst x) = true
    · rw [ite_eq_left h, bb_true h, one_mul]
    · rw [ite_eq_right h, bb_false h, zero_mul, h0]
  · cases hy : car y
    · refine Or.inl fun b => ?_
      show (carry _).eval b = mul ((carry x).eval b) ((carry y).eval b)
      simp only [Bool.false_eq_true, ↓reduceIte, eval_pubW b y hy]
      by_cases h : bb (cst y) = true
      · rw [ite_eq_left h, bb_true h, mul_one]
      · rw [ite_eq_right h, bb_false h, mul_zero, h0]
    · refine Or.inr ?_
      show (carry x, carry y, carry _) ∈ prodsOf l
      simp only [↓reduceIte]
      unfold mulOk at hok
      rw [hx, hy] at hok
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (by simpa using hok)
      rw [hw]
      exact List.mem_map.2 ⟨_, look_mem hw, rfl⟩

/-- **The product names the product**, at a bank at which the list's wires are products: `prod_mulW` read at the
bank (`Prod.at`). -/
theorem eval_mulW (b : Nat → GF2) (l : List (UInt64 × UInt64 × UInt64))
    (hl : ∀ p, p ∈ prodsOf l → p.2.2.eval b = mul (p.1.eval b) (p.2.1.eval b)) (x y : UInt64)
    (hok : mulOk l x y = true) :
    (carry (mulW l x y)).eval b = mul ((carry x).eval b) ((carry y).eval b) :=
  (prod_mulW l [] true [] x y hok).at (b := b) ⟨hl, fun _ hq => (List.not_mem_nil hq).elim⟩

/-- The handle of a received value: padded by its slot, or public. -/
def wireW (p : GF2 × Option Nat) : UInt64 :=
  match p.2 with
  | some s => flagW ||| (pubW p.1 ||| 1 <<< UInt64.ofNat s)
  | none => pubW p.1

/-- The slot is one a handle has. -/
def slotOk (p : GF2 × Option Nat) : Bool :=
  match p.2 with
  | some s => decide (s < 62)
  | none => true

theorem wire_bits : ∀ v : Bool, ∀ s : Fin 62, ∀ i : Fin 64,
    (wireW (g2 v, some s.val)).toNat.testBit i.val =
      (decide (i.val = 63) || (v && decide (i.val = 62)) || decide (i.val = s.val)) := by kernel_decide

theorem evL_one (b : Nat → GF2) (h : UInt64) (s : Nat) (l : List Nat) (hn : l.Nodup)
    (hb : ∀ i, i ∈ l → bitW h i = g2 (decide (i = s))) :
    evL b h l = if s ∈ l then b s else zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hn' := List.nodup_cons.1 hn
    have ih' := ih hn'.2 fun i hi => hb i (List.mem_cons_of_mem _ hi)
    simp only [evL, List.foldr_cons] at ih' ⊢
    rw [ih', hb a List.mem_cons_self]
    by_cases has : a = s
    · subst has
      simp only [hn'.1, List.mem_cons_self, ↓reduceIte, decide_true]
      show add (mul one (b a)) zero = b a
      rw [one_mul, add_zero]
    · have : (s ∈ a :: l) ↔ s ∈ l := by simp [Ne.symm has]
      simp only [this, has, decide_false]
      show add (mul zero (b a)) _ = _
      rw [zero_mul, zero_add]

/-- **A received value's handle names it.** -/
theorem eval_wireW (b : Nat → GF2) (p : GF2 × Option Nat) (hs : slotOk p = true) :
    (carry (wireW p)).eval b = padv b p := by
  obtain ⟨v, o⟩ := p
  cases o with
  | none => exact eval_pubW' b v
  | some s =>
    have hlt : s < 62 := of_decide_eq_true hs
    have hb := fun i (hi : i < 64) => wire_bits (bb v) ⟨s, hlt⟩ ⟨i, hi⟩
    have h1 : car (wireW (v, some s)) = true := (hb 63 (by omega)).trans (by simp)
    have h2 : cst (wireW (v, some s)) = v := by
      have h := hb 62 (by omega)
      simp only [show ¬ ((62 : Nat) = 63) by omega, show ¬ ((62 : Nat) = s) by omega, decide_false, decide_true,
        Bool.false_or, Bool.or_false, Bool.and_true] at h
      exact h
    rw [eval_carW b _ h1, h2, evL_one b _ s _ List.nodup_range fun i hi => by
      have hi' : i < 62 := List.mem_range.1 hi
      have h := hb i (by omega)
      simp only [show ¬ (i = 63) by omega, show ¬ (i = 62) by omega, decide_false, Bool.false_or, Bool.and_false] at h
      exact h, ite_eq_left (List.mem_range.2 hlt)]
    rfl

/-- The zero test of a public handle is exact. -/
theorem zeroB_pub (b : Nat → GF2) (h : UInt64) (hc : car h = false) :
    zeroB ((carry h).eval b) = !bb (cst h) := by
  rw [eval_pubW b h hc]
  unfold zeroB
  by_cases hv : bb (cst h) = true
  · rw [hv]
    exact @decide_eq_false _ (Classical.propDecidable _) (fun h0 => by
      rw [show bb (cst h) = false from h0] at hv; cases hv)
  · rw [show bb (cst h) = false by simpa using hv]
    exact @decide_eq_true _ (Classical.propDecidable _) (bb_false hv)

/-! ## What a run is given, and the checks its calls pass -/

/-- A small evaluation as data: the statement's words, the challenges, the prover's messages as wire
values with their slots, and what the arena holds at the end: the scratch list, the products of two
carried values and the queries. -/
structure Data where
  w : UInt64 → UInt64
  ch : List GF2
  Ph : List GF2 → Nat → List (GF2 × Option Nat)
  scr : List UInt64
  prods : List (UInt64 × UInt64 × UInt64)
  qs : List UInt64
  /-- The input coordinates of the point (the claim batch's claims' points). -/
  pts : List GF2 := []

/-- The arena the evaluation leaves; it did not fail. -/
def Data.arena (D : Data) : HArena GF2 := ⟨carry, D.scr, true, prodsOf D.prods, D.qs.map carry⟩

/-- A handle or token of a checked run: the paired run's, and a Boolean that implies that every call
which made it met its clause. -/
structure Chk (P : Type) (good : P → Prop) where
  p : P
  ok : Bool
  g : ok = true → good p

/-- A word of a list, zero past it. -/
def wordsOf (l : List UInt64) (i : UInt64) : UInt64 := l.getD i.toNat 0

/-- The handle of a public zero. -/
def isZ (h : UInt64) : Bool := !car h && !bb (cst h)

theorem isZ_zero (b : Nat → GF2) (h : UInt64) (hz : isZ h = true) : (carry h).eval b = zero := by
  unfold isZ at hz
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
  rw [eval_pubW b h hz.1]
  exact hz.2

/-- A check that did not fail the evaluation: of a public zero, or of a query kept. -/
def zeroOk (D : Data) (h : UInt64) : Bool := isZ h || D.qs.contains h

/-- **A check that passed is one the arena makes** (`HidArena.Zero`): of a public zero, zero at every bank, or of
a query the arena kept. -/
theorem zero_zeroOk {D : Data} {h : UInt64} (hk : zeroOk D h = true) : Zero D.arena h := by
  unfold zeroOk at hk
  rw [Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact Or.inl fun b => isZ_zero b h hk
  · exact Or.inr (List.mem_map.2 ⟨h, by simpa using hk, rfl⟩)

/-- **A product the evaluation has is one its arena makes** (`prod_mulW` at the evaluation's arena). -/
theorem prod_mulOk {D : Data} {x y : UInt64} (hok : mulOk D.prods x y = true) : Prod D.arena x y (mulW D.prods x y) :=
  prod_mulW D.prods D.scr true (D.qs.map carry) x y hok

theorem zero_of_ok {D : Data} {h : UInt64} (hk : zeroOk D h = true) {b : Nat → GF2} (hb : D.arena.Holds b) :
    (carry h).eval b = zero := (zero_zeroOk hk).at hb

/-- A token small enough that the arithmetic on it is exact. -/
def small (t : UInt64) : Bool := decide (t.toNat < 2 ^ 62)

theorem small_succ {t : UInt64} (h : small t = true) : (t + 1).toNat = t.toNat + 1 := by
  have h' : t.toNat < 2 ^ 62 := of_decide_eq_true h
  rw [UInt64.toNat_add]; simp; omega

theorem small_add {t k : UInt64} (h : small t = true) (hk : small k = true) : (t + k).toNat = t.toNat + k.toNat := by
  have h' : t.toNat < 2 ^ 62 := of_decide_eq_true h
  have h'' : k.toNat < 2 ^ 62 := of_decide_eq_true hk
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

/-- Entry `t` of the final scratch list is `h`. -/
def entryOk (D : Data) (t : Nat) (h : UInt64) : Bool := decide (D.scr.getD t 0 = h)

/-- Received value `j` of the message `l` is named by `h`. -/
def valOk (l : List (GF2 × Option Nat)) (j : Nat) (h : UInt64) : Bool :=
  match l[j]? with
  | some p => slotOk p && decide (h = wireW p)
  | none => decide (h = 0)

theorem val_of_ok {l : List (GF2 × Option Nat)} {j : Nat} {h : UInt64} (hk : valOk l j h = true) (b : Nat → GF2) :
    (carry h).eval b = (l.map (padv b)).getD j zero := by
  unfold valOk at hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hl : l[j]? with
  | none => rw [hl] at hk; rw [of_decide_eq_true hk]; rfl
  | some p =>
    rw [hl] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    rw [hk.2, eval_wireW b p hk.1]; rfl

/-- The `k` entries from `t` name the message `l`. -/
def recvOk (D : Data) (l : List (GF2 × Option Nat)) (t k : UInt64) : Bool :=
  (List.range k.toNat).all fun j => valOk l j (D.scr.getD (t.toNat + j) 0)

theorem recv_of_ok {D : Data} {l : List (GF2 × Option Nat)} {t k : UInt64} (hk : recvOk D l t k = true) (b : Nat → GF2)
    (j : Nat) (hj : j < k.toNat) :
    (carry (D.scr.getD (t.toNat + j) 0)).eval b = (l.map (padv b)).getD j zero :=
  val_of_ok (List.all_eq_true.1 hk j (List.mem_range.2 hj)) b

/-! ## Recording what the arena ends with -/

/-- The scratch list, the number of challenges drawn and the carried values checked, of a run that only
records. -/
structure Rec where
  s : List UInt64
  d : Nat
  qs : List UInt64

def Rec.start : Rec := ⟨[], 0, []⟩

/-- The handles of a received message: `k` of them, public zeros past its end. -/
def msgW (l : List (GF2 × Option Nat)) (k : UInt64) : List UInt64 :=
  (List.range k.toNat).map fun j => (l[j]?.map wireW).getD 0

/-- The data with the list and the queries of its recording. -/
def Data.with (D : Data) (r : Rec) : Data := { D with scr := r.s, qs := r.qs }

/-- Whether the arena holds at a bank, computed. -/
def Data.holdsB (D : Data) (b : Nat → GF2) : Bool :=
  (D.prods.all fun p => decide ((carry p.2.2).eval b = mul ((carry p.1).eval b) ((carry p.2.1).eval b))) &&
    D.qs.all fun h => decide ((carry h).eval b = zero)

theorem holds_of {D : Data} {b : Nat → GF2} (h : D.holdsB b = true) : D.arena.Holds b := by
  unfold Data.holdsB at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp; exact of_decide_eq_true (h.1 x hx)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq; exact of_decide_eq_true (h.2 x hx)

/-- The bank with ones at the slots `l`. -/
def bankOf (l : List Nat) (s : Nat) : GF2 := g2 (l.contains s)

/-- The transparent evaluation of the same statement: every message in the clear, with the values the
padded ones have at the bank `b`. -/
def Data.clear (D : Data) (b : Nat → GF2) : Data :=
  { D with Ph := fun c tag => (D.Ph c tag).map fun p => (padv b p, none), scr := [], prods := [], qs := [] }

#assert_std_axioms eval_addW prod_mulW eval_mulW eval_wireW zeroB_pub zero_zeroOk prod_mulOk zero_of_ok recv_of_ok

end Dsig.Verifier.WorkedForms
