-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.KeccakRows
import Dsig.Sheetpan.TraceRows
import Dsig.Tactics.StdAxioms

/-! # What the rows of `KeccakRows` compute

A program of `KeccakRows` returns forms and leaves rows. `Spec m P` says: on a table on which every row that `m` left holds, the
returned value satisfies `P`. It composes along `do` (`Spec.bind`), so each gadget has one statement about the values of its forms
(`E`), and the rows never appear again after `mul_spec`, `put_spec` and `check_spec`. -/
namespace Dsig.Sheetpan.KeccakRowsSound

open Lean.Grind
open Gen KeccakRows
set_option autoImplicit false

variable {F : Type} [CommRing F]

/-- A reading in which adding constants limb by limb is addition and the constant one is one. -/
structure Reads (d : Decode F) : Prop extends d.Lawful where
  xor : ∀ a b : Limbs, (Limbs.xor a b).eval d = a.eval d + b.eval d
  one : one.eval d = 1

variable {d : Decode F} (hd : Reads d) {w : Seg}

/-- The value of a form at lane `l`. -/
def E (d : Decode F) (w : Seg) (l : Nat) (a : Lin) : F := a.eval d 9 w l

def terms (d : Decode F) (w : Seg) (l : Nat) (ts : List Term) : F := ts.foldr (fun t acc => t.eval d 9 w l + acc) 0

omit hd in
theorem E_eq (l : Nat) (a : Lin) : E d w l a = terms d w l a.terms + a.const.eval d := by
  unfold E Lin.eval terms
  induction a.terms with
  | nil => simp only [List.foldr_nil]; grind
  | cons t ts ih => simp only [List.foldr_cons, ih]; grind

omit hd in
theorem terms_append (l : Nat) (a b : List Term) : terms d w l (a ++ b) = terms d w l a + terms d w l b := by
  induction a with
  | nil => simp only [List.nil_append, terms, List.foldr_nil]; grind
  | cons t ts ih =>
    have : terms d w l (t :: ts ++ b) = t.eval d 9 w l + terms d w l (ts ++ b) := rfl
    have h2 : terms d w l (t :: ts) = t.eval d 9 w l + terms d w l ts := rfl
    rw [this, h2, ih]; grind

include hd

theorem E_canon (l : Nat) (a : Lin) : E d w l a.canon = E d w l a := Lin.eval_canon d hd.toLawful 9 w l a

theorem E_zero (l : Nat) : E d w l zero = 0 := by
  rw [E_eq]; have : Limbs.eval d {} = 0 := hd.zero
  simp only [zero, terms, List.foldr_nil, this]; grind

theorem E_unit (l : Nat) : E d w l unit = 1 := by
  rw [E_eq]; simp only [unit, terms, List.foldr_nil, hd.one]; grind

theorem E_add (l : Nat) (a b : Lin) : E d w l (a + b) = E d w l a + E d w l b := by
  change E d w l (add a b) = _
  unfold add
  rw [E_canon hd, E_eq, E_eq, E_eq, terms_append, hd.xor]
  grind

theorem E_sum (l : Nat) (as : List Lin) : E d w l (sum as) = (as.map (E d w l)).foldl (· + ·) 0 := by
  have : ∀ (as : List Lin) (z : Lin), E d w l (as.foldl add z) = (as.map (E d w l)).foldl (· + ·) (E d w l z) := by
    intro as
    induction as with
    | nil => intro z; rfl
    | cons a as ih => intro z; rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]; congr 1; exact E_add hd l z a
  rw [sum, this, E_zero hd]

theorem sq_add (x y : F) : (x + y) * (x + y) = x * x + y * y := by have := hd.char2 (x * y); grind

theorem pow2_add (k : Nat) (x y : F) : (x + y) ^ 2 ^ k = x ^ 2 ^ k + y ^ 2 ^ k := by
  induction k generalizing x y with
  | zero => simp only [Nat.pow_zero]; grind
  | succ k ih => rw [TraceRows.pow_two_pow_succ, TraceRows.pow_two_pow_succ, TraceRows.pow_two_pow_succ, ih, sq_add hd]

theorem pow2_pow2 (j k : Nat) (x : F) : x ^ 2 ^ (j + k) = (x ^ 2 ^ j) ^ 2 ^ k := by
  induction k with
  | zero => simp only [Nat.add_zero, Nat.pow_zero]; grind
  | succ k ih => rw [← Nat.add_assoc, TraceRows.pow_two_pow_succ, TraceRows.pow_two_pow_succ, ih]

theorem zero_pow2 (k : Nat) : (0 : F) ^ 2 ^ k = 0 := by
  induction k with
  | zero => simp only [Nat.pow_zero]; grind
  | succ k ih => rw [TraceRows.pow_two_pow_succ, ih]; grind

/-- Squaring a form that has no constant. -/
theorem E_frob (l k : Nat) (a : Lin) (hc : a.const = {}) : E d w l (frob k a) = E d w l a ^ 2 ^ k := by
  unfold frob
  rw [E_canon hd, E_eq, E_eq, hc]
  have h0 : Limbs.eval d {} = 0 := hd.zero
  have ht : ∀ ts : List Term, terms d w l (ts.map fun t => { t with frob := t.frob + k }) = terms d w l ts ^ 2 ^ k := by
    intro ts
    induction ts with
    | nil => exact (zero_pow2 hd k).symm
    | cons t ts ih =>
      change Term.eval d 9 w l { t with frob := t.frob + k } + terms d w l _ = (t.eval d 9 w l + terms d w l ts) ^ 2 ^ k
      rw [ih, pow2_add hd]
      congr 1
      simp only [Term.eval, hd.frob]
      exact pow2_pow2 hd _ _ _
  rw [ht, h0, pow2_add hd, zero_pow2 hd]

omit hd in
/-- All the terms of a form are on the row's own lane. -/
def Own (a : Lin) : Prop := ∀ t ∈ a.terms, t.lane = .same

omit hd in
theorem mem_cancel : ∀ (ts : List Term) (t : Term), t ∈ cancelPairs ts → t ∈ ts
  | [], _, h => h
  | [_], _, h => h
  | a :: b :: rest, t, h => by
    unfold cancelPairs at h
    split at h
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_cancel rest t h))
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_cancel (b :: rest) t h)

omit hd in
theorem Own.canon {a : Lin} (h : Own a) : Own a.canon := fun t ht =>
  h t (List.mem_mergeSort.1 (mem_cancel _ t ht))

omit hd in
theorem Own.add {a b : Lin} (ha : Own a) (hb : Own b) : Own (a + b) :=
  Own.canon fun t ht => (List.mem_append.1 ht).elim (ha t) (hb t)

omit hd in
theorem own_slot (s : Nat) : Own (slot s) := fun t ht => by rw [List.mem_singleton.1 ht]
omit hd in
theorem own_unit : Own unit := by intro t ht; cases ht
omit hd in
theorem own_zero : Own zero := by intro t ht; cases ht

omit hd in
theorem term_shift (l m : Nat) (δ : Int) (h : ((l : Int) + δ).toNat = m) (t : Term) (ht : t.lane = .same) :
    Term.eval d 9 w l { t with lane := shiftLane δ t.lane } = Term.eval d 9 w m t := by
  obtain ⟨s, f, ln, g⟩ := t
  cases ht
  simp only [Term.eval, shiftLane, LaneRef.resolve, h]

/-- A term read from the lane `δ` away. -/
def moveTerm (δ : Int) (t : Term) : Term := { t with lane := shiftLane δ t.lane }

omit hd in
theorem terms_shift (l m : Nat) (δ : Int) (h : ((l : Int) + δ).toNat = m) (ts : List Term) (ht : ∀ t ∈ ts, t.lane = .same) :
    terms d w l (ts.map (moveTerm δ)) = terms d w m ts := by
  unfold terms
  rw [List.foldr_map]
  have step : ∀ us : List Term, (∀ t ∈ us, t ∈ ts) → us.foldr (fun t acc => Term.eval d 9 w l (moveTerm δ t) + acc) 0 =
      us.foldr (fun t acc => Term.eval d 9 w m t + acc) (0 : F) := by
    intro us hu
    induction us with
    | nil => simp only [List.foldr_nil]
    | cons t us ih =>
      simp only [List.foldr_cons]
      rw [ih fun q hq => hu q (List.mem_cons_of_mem _ hq)]
      exact congrArg (· + _) (term_shift l m δ h t (ht t (hu t List.mem_cons_self)))
  exact step ts fun _ h => h

/-- A form of its own lane, read from the lane `δ` away. -/
theorem E_shift (l m : Nat) (δ : Int) (h : ((l : Int) + δ).toNat = m) (a : Lin) (ha : Own a) : E d w l (shift δ a) = E d w m a := by
  have e : shift δ a = Lin.canon { terms := a.terms.map (moveTerm δ), const := a.const } := rfl
  rw [e, E_canon hd, E_eq, E_eq]
  exact congrArg (· + a.const.eval d) (terms_shift l m δ h a.terms ha)

/-! ## Programs -/

omit hd

/-- Every row of a region's list holds. -/
def Ok (d : Decode F) (w : Seg) (r : Rows) : Prop := (∀ q ∈ r.prods, q.Holds d 9 w) ∧ ∀ q ∈ r.ends, q.Holds d 9 w

/-- On a table on which all rows hold that `m` leaves, the rows before `m` hold and `m` returned something with `P`. -/
def Spec {α : Type} (d : Decode F) (w : Seg) (lane : Nat) (m : B α) (P : α → Prop) : Prop :=
  ∀ r : Rows, r.first = lane → (m r).2.first = lane ∧ (Ok d w (m r).2 → Ok d w r ∧ P (m r).1)

variable {lane : Nat}

theorem Spec.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Spec d w lane (pure a : B α) P :=
  fun _ hr => ⟨hr, fun ho => ⟨ho, h⟩⟩

/-- The meaning of the first program is a hypothesis of the second's. -/
theorem Spec.bind {α β : Type} {m : B α} {f : α → B β} {P : α → Prop} {Q : β → Prop} (hm : Spec d w lane m P)
    (hf : ∀ a, Spec d w lane (f a) fun b => P a → Q b) : Spec d w lane (m >>= f) Q := by
  intro r hr
  have h1 := hm r hr
  have h2 := hf (m r).1 (m r).2 h1.1
  exact ⟨h2.1, fun ho => ⟨(h1.2 (h2.2 ho).1).1, (h2.2 ho).2 (h1.2 (h2.2 ho).1).2⟩⟩

theorem Spec.weaken {α : Type} {m : B α} {P Q : α → Prop} (h : Spec d w lane m P) (hq : ∀ a, P a → Q a) : Spec d w lane m Q :=
  fun r hr => ⟨(h r hr).1, fun ho => ⟨((h r hr).2 ho).1, hq _ ((h r hr).2 ho).2⟩⟩

theorem Spec.map {α β : Type} {m : B α} {f : α → β} {P : β → Prop} (h : Spec d w lane m fun a => P (f a)) :
    Spec d w lane (f <$> m) P := fun r hr => h r hr

/-- Two lists related element by element. -/
inductive Each {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : Each P [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : P a b → Each P as bs → Each P (a :: as) (b :: bs)

/-- A program for each element of a list. -/
theorem Spec.mapM {α β : Type} {g : α → B β} {P : α → β → Prop} (h : ∀ a, Spec d w lane (g a) (P a)) :
    ∀ l : List α, Spec d w lane (l.mapM g) fun vs => Each P l vs
  | [] => by rw [List.mapM_nil]; exact .pure .nil
  | a :: l => by
    rw [List.mapM_cons]
    refine .bind (h a) fun v => .bind (Spec.mapM h l) fun vs => .pure fun h2 h1 => .cons h1 h2

theorem each_getD {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β} (h : Each P xs ys) (x : α) (y : β) :
    xs.length = ys.length ∧ ∀ i, i < xs.length → P (xs.getD i x) (ys.getD i y) := by
  induction h with
  | nil => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons h _ ih =>
    refine ⟨congrArg (· + 1) ih.1, fun i hi => ?_⟩
    cases i with
    | zero => exact h
    | succ i => exact ih.2 i (Nat.lt_of_succ_lt_succ hi)

/-- The values of a table of forms. -/
theorem tabM_spec {n : Nat} {g : Nat → B Lin} {P : Nat → Lin → Prop} (h : ∀ i, Spec d w lane (g i) (P i)) :
    Spec d w lane (tabM n g) fun vs => vs.length = n ∧ ∀ i, i < n → P i (at' vs i) :=
  (Spec.mapM h _).weaken fun vs h => by
    have := each_getD h 0 zero
    simp only [List.length_range] at this
    refine ⟨this.1.symm, fun i hi => ?_⟩
    have e := this.2 i hi
    rwa [show (List.range n).getD i 0 = i by simp [List.getD_eq_getElem?_getD, hi]] at e

/-- The lanes of a region. -/
def On (lane l : Nat) : Prop := lane ≤ l ∧ l < lane + 12

/-- `v` is on its own lane and has the value `x l` at every lane `l` of the region. -/
def Val (d : Decode F) (w : Seg) (lane : Nat) (v : Lin) (x : Nat → F) : Prop := Own v ∧ v.const = {} ∧ ∀ l, On lane l → E d w l v = x l

include hd

/-- **A product row.** -/
theorem mul_spec (x y : Lin) : Spec d w lane (mul x y) fun v => Val d w lane v fun l => E d w l x * E d w l y := by
  intro r hr
  refine ⟨hr, fun ho => ⟨⟨fun q hq => ho.1 q (Array.mem_push_of_mem _ hq), ho.2⟩, own_slot _, rfl, fun l hl => ?_⟩⟩
  have e := ho.1 _ Array.mem_push_self l (by rw [hr]; exact hl.1) (by rw [hr]; exact hl.2)
  have := hd.char2 (E d w l (slot r.prods.size))
  change E d w l x * E d w l y + E d w l (slot r.prods.size) = 0 at e
  change E d w l (slot r.prods.size) = _
  grind

theorem copy_spec (x : Lin) : Spec d w lane (copy x) fun v => Val d w lane v fun l => E d w l x :=
  (mul_spec hd x unit).weaken fun v h => ⟨h.1, h.2.1, fun l hl => (h.2.2 l hl).trans (by simp only [E_unit hd]; grind)⟩

/-- A fixed output. -/
theorem put_spec (s : Nat) (x : Lin) : Spec d w lane (put s x) fun _ => ∀ l, On lane l → E d w l (slot s) = E d w l x := by
  intro r hr
  refine ⟨hr, fun ho => ⟨⟨ho.1, fun q hq => ho.2 q (Array.mem_push_of_mem _ hq)⟩, fun l hl => ?_⟩⟩
  have e := ho.2 _ Array.mem_push_self l (by rw [hr]; exact hl.1) (by rw [hr]; exact hl.2)
  have := hd.char2 (E d w l (slot s))
  change E d w l x * E d w l unit + E d w l (slot s) = 0 at e
  rw [E_unit hd] at e
  grind

/-- A check, once the switch is one. -/
theorem check_spec (hnz : cell d 9 w 0 aNz = 1) (x : Lin) : Spec d w lane (check x) fun _ => ∀ l, On lane l → E d w l x = 0 := by
  intro r hr
  refine ⟨hr, fun ho => ⟨⟨ho.1, fun q hq => ho.2 q (Array.mem_push_of_mem _ hq)⟩, fun l hl => ?_⟩⟩
  have e := ho.2 _ Array.mem_push_self l (by rw [hr]; exact hl.1) (by rw [hr]; exact hl.2)
  have hn : E d w l { terms := [{ slot := aNz, lane := .fixed 0 }] } = 1 := by
    rw [E_eq]
    have h0 : Limbs.eval d {} = 0 := hd.zero
    simp only [terms, List.foldr_cons, List.foldr_nil, Term.eval, LaneRef.resolve, hd.frob, hnz, h0, Nat.pow_zero]
    grind
  change E d w l { terms := [{ slot := aNz, lane := .fixed 0 }] } * E d w l x + E d w l zero = 0 at e
  rw [hn, E_zero hd] at e
  grind

/-! ## Equality tables -/

/-- The equality table, low bit first. -/
def eqT : List F → Nat → F
  | [], _ => 1
  | r :: rs, x => (if x % 2 = 1 then r else 1 + r) * eqT rs (x / 2)

/-- The three-variable table. -/
theorem eq3_spec (v : Nat → Lin) (hv : ∀ i, Own (v i)) :
    Spec d w lane (eq3 v) fun t => t.length = 8 ∧ ∀ i, i < 8 → Own (at' t i) ∧
      ∀ l, On lane l → E d w l (at' t i) = eqT [E d w l (v 0), E d w l (v 1), E d w l (v 2)] i := by
  unfold eq3
  refine .bind (mul_spec hd _ _) fun m => ?_
  refine .bind (tabM_spec fun i => mul_spec hd _ _) fun h => .pure fun hh hm => ⟨by simp, fun i hi => ?_⟩
  obtain ⟨_, hh⟩ := hh
  have h0 := hh 0 (by decide); have h1 := hh 1 (by decide); have h2 := hh 2 (by decide); have h3 := hh 3 (by decide)
  have o1 : Own (unit + v 0 + v 1 + m) := ((own_unit.add (hv 0)).add (hv 1)).add hm.1
  have o2 : Own (v 0 + m) := (hv 0).add hm.1
  have o3 : Own (v 1 + m) := (hv 1).add hm.1
  have c := hd.char2
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨o1.add h0.1, fun l hl => ?_⟩
    have a := h0.2.2 l hl; have b := hm.2.2 l hl
    change E d w l ((unit + v 0 + v 1 + m) + at' h 0) = _
    change _ = E d w l (unit + v 0 + v 1 + m) * _ at a
    simp only [E_add hd, E_unit hd, eqT] at a ⊢
    simp; grind
  · refine ⟨o2.add h1.1, fun l hl => ?_⟩
    have a := h1.2.2 l hl; have b := hm.2.2 l hl
    change E d w l ((v 0 + m) + at' h 1) = _
    change _ = E d w l (v 0 + m) * _ at a
    simp only [E_add hd, eqT] at a ⊢
    simp; grind
  · refine ⟨o3.add h2.1, fun l hl => ?_⟩
    have a := h2.2.2 l hl; have b := hm.2.2 l hl
    change E d w l ((v 1 + m) + at' h 2) = _
    change _ = E d w l (v 1 + m) * _ at a
    simp only [E_add hd, eqT] at a ⊢
    simp; grind
  · refine ⟨hm.1.add h3.1, fun l hl => ?_⟩
    have a := h3.2.2 l hl; have b := hm.2.2 l hl
    change E d w l (m + at' h 3) = _
    change _ = E d w l m * _ at a
    simp only [E_add hd, eqT] at a ⊢
    simp; grind
  · refine ⟨h0.1, fun l hl => ?_⟩
    have a := h0.2.2 l hl; have b := hm.2.2 l hl
    change E d w l (at' h 0) = _
    change _ = E d w l (unit + v 0 + v 1 + m) * _ at a
    simp only [E_add hd, E_unit hd, eqT] at a ⊢
    simp; grind
  · refine ⟨h1.1, fun l hl => ?_⟩
    have a := h1.2.2 l hl; have b := hm.2.2 l hl
    change E d w l (at' h 1) = _
    change _ = E d w l (v 0 + m) * _ at a
    simp only [E_add hd, eqT] at a ⊢
    simp; grind
  · refine ⟨h2.1, fun l hl => ?_⟩
    have a := h2.2.2 l hl; have b := hm.2.2 l hl
    change E d w l (at' h 2) = _
    change _ = E d w l (v 1 + m) * _ at a
    simp only [E_add hd, eqT] at a ⊢
    simp; grind
  · refine ⟨h3.1, fun l hl => ?_⟩
    have a := h3.2.2 l hl; have b := hm.2.2 l hl
    change E d w l (at' h 3) = _
    change _ = E d w l m * _ at a
    simp only [eqT] at a ⊢
    simp; grind

omit hd in
theorem eqT_append : ∀ (xs ys : List F) (k : Nat), eqT (xs ++ ys) k = eqT xs (k % 2 ^ xs.length) * eqT ys (k / 2 ^ xs.length)
  | [], ys, k => by
    change eqT ys k = 1 * eqT ys (k / 1)
    rw [Nat.div_one]; grind
  | x :: xs, ys, k => by
    have hp : 2 ^ (x :: xs).length = 2 * 2 ^ xs.length := Nat.pow_succ'
    change (if k % 2 = 1 then x else 1 + x) * eqT (xs ++ ys) (k / 2) =
      ((if k % 2 ^ (x :: xs).length % 2 = 1 then x else 1 + x) * eqT xs (k % 2 ^ (x :: xs).length / 2)) * _
    rw [eqT_append xs ys, hp, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
    grind

/-- The five-variable table at the 25 lanes. -/
theorem eq25_spec (v : Nat → Lin) (hv : ∀ i, Own (v i)) :
    Spec d w lane (eq25 v) fun t => t.length = 25 ∧ ∀ i, i < 25 → Own (at' t i) ∧
      ∀ l, On lane l → E d w l (at' t i) = eqT [E d w l (v 0), E d w l (v 1), E d w l (v 2), E d w l (v 3), E d w l (v 4)] i := by
  unfold eq25
  refine .bind (eq3_spec hd v hv) fun lo => .bind (mul_spec hd _ _) fun m => ?_
  refine (tabM_spec fun i => mul_spec hd _ _).weaken fun t ht hm hlo => ⟨ht.1, fun i hi => ?_⟩
  obtain ⟨o, _, e⟩ := ht.2 i hi
  refine ⟨o, fun l hl => ?_⟩
  have split := eqT_append [E d w l (v 0), E d w l (v 1), E d w l (v 2)] [E d w l (v 3), E d w l (v 4)] i
  change eqT [_, _, _, _, _] i = eqT _ (i % 8) * eqT _ (i / 8) at split
  refine (e l hl).trans ?_
  rw [split]
  dsimp only
  rw [(hlo.2 (i % 8) (by omega)).2 l hl]
  refine congrArg _ ?_
  have b := hm.2.2 l hl
  have c := hd.char2
  rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3) with h | h | h | h <;> rw [h]
  · change E d w l (unit + v 3 + v 4 + m) = _
    simp only [E_add hd, E_unit hd, eqT]; simp; grind
  · change E d w l (v 3 + m) = _
    simp only [E_add hd, eqT]; simp; grind
  · change E d w l (v 4 + m) = _
    simp only [E_add hd, eqT]; simp; grind
  · change E d w l m = _
    simp only [eqT]; simp; grind

/-! ## Products of polynomials -/

omit hd in
/-- Coefficient `n` of the product of the polynomials with coefficients `a` and `b`. -/
def conv (a b : Nat → F) : Nat → Nat → F
  | 0, n => a 0 * b n
  | j + 1, n => conv a b j n + (if j + 1 ≤ n then a (j + 1) * b (n - (j + 1)) else 0)

omit hd in
/-- Coefficients cut off at `m`. -/
def cut (m : Nat) (a : Nat → F) (i : Nat) : F := if i < m then a i else 0

omit hd in
theorem conv_high (h : Nat) (a b : Nat → F) (n i : Nat) (hn : n < h) (hi : 2 * h ≤ i + 1) : conv (cut h a) (cut h b) n i = 0 := by
  induction n with
  | zero => simp only [conv, cut, ite_eq_right (show ¬i < h by omega)]; grind
  | succ n ih =>
    rw [conv, ih (by omega)]
    split
    · simp only [cut, ite_eq_right (show ¬i - (n + 1) < h by omega)]; grind
    · grind

/-- What `karatsuba k` returns, for `m = 2 ^ k`: coefficients past the last are zero. -/
def Prod (d : Decode F) (w : Seg) (lane m : Nat) (a b vs : List Lin) : Prop :=
  ∀ i, Own (at' vs i) ∧ ∀ l, On lane l →
    E d w l (at' vs i) = conv (cut m fun j => E d w l (at' a j)) (cut m fun j => E d w l (at' b j)) (m - 1) i

omit hd in
theorem at'_table (n : Nat) (g : Nat → Lin) (i : Nat) : at' ((List.range n).map g) i = if i < n then g i else zero := by
  unfold at'
  split
  · next h => simp [List.getD_eq_getElem?_getD, h]
  · next h => simp [List.getD_eq_getElem?_getD, h]

/-- A table of coefficients is a product when its coefficients below `2 m - 1` are. -/
theorem prod_of (m : Nat) (hm : 0 < m) (a b : List Lin) (g : Nat → Lin)
    (h : ∀ i, i < 2 * m - 1 → Own (g i) ∧ ∀ l, On lane l →
      E d w l (g i) = conv (cut m fun j => E d w l (at' a j)) (cut m fun j => E d w l (at' b j)) (m - 1) i) :
    Prod d w lane m a b ((List.range (2 * m - 1)).map g) := by
  intro i
  rw [at'_table]
  split
  · next hi => exact h i hi
  · next hi => exact ⟨own_zero, fun l _ => by rw [E_zero hd, conv_high m _ _ _ _ (by omega) (by omega)]⟩

theorem karatsuba0 (a b : List Lin) : Spec d w lane (karatsuba 0 a b) (Prod d w lane 1 a b) := by
  unfold karatsuba
  refine .bind (mul_spec hd _ _) fun m => .pure fun hm => ?_
  refine prod_of hd 1 (by decide) a b (fun _ => m) fun i hi => ?_
  obtain rfl : i = 0 := by omega
  exact ⟨hm.1, fun l hl => by rw [hm.2.2 l hl]; simp [conv, cut]⟩

omit hd in
/-- The product from the products of the halves and of their sum. -/
def halves (h : Nat) (a b : Nat → F) (i : Nat) : F :=
  conv (cut h a) (cut h b) (h - 1) i +
    (if h ≤ i then conv (cut h fun j => a j + a (h + j)) (cut h fun j => b j + b (h + j)) (h - 1) (i - h) -
      conv (cut h a) (cut h b) (h - 1) (i - h) - conv (cut h fun j => a (h + j)) (cut h fun j => b (h + j)) (h - 1) (i - h) else 0) +
    (if 2 * h ≤ i then conv (cut h fun j => a (h + j)) (cut h fun j => b (h + j)) (h - 1) (i - 2 * h) else 0)

omit hd in
theorem halves1 (a b : Nat → F) (i : Nat) (hi : i < 3) : halves 1 a b i = conv (cut 2 a) (cut 2 b) 1 i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [halves, conv, cut] <;> grind

omit hd in
theorem halves2 (a b : Nat → F) (i : Nat) (hi : i < 7) : halves 2 a b i = conv (cut 4 a) (cut 4 b) 3 i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [halves, conv, cut] <;> grind

omit hd in
theorem halves4 (a b : Nat → F) (i : Nat) (hi : i < 15) : halves 4 a b i = conv (cut 8 a) (cut 8 b) 7 i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
    i = 13 ∨ i = 14) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [halves, conv, cut] <;> grind

omit hd in
theorem at'_take (a : List Lin) (h j : Nat) (hj : j < h) : at' (a.take h) j = at' a j := by
  simp [at', List.getD_eq_getElem?_getD, List.getElem?_take, hj]
omit hd in
theorem at'_drop (a : List Lin) (h j : Nat) : at' (a.drop h) j = at' a (h + j) := by
  simp [at', List.getD_eq_getElem?_getD]

omit hd in
theorem cut_congr {m : Nat} {a b : Nat → F} (h : ∀ j, j < m → a j = b j) : cut m a = cut m b := by
  funext j; unfold cut; split
  · next hj => exact h j hj
  · rfl

/-- One step, for a size at which the halves give the product. -/
theorem karatsuba_step (k : Nat) (rec' : ∀ a b, Spec d w lane (karatsuba k a b) (Prod d w lane (2 ^ k) a b))
    (id' : ∀ (a b : Nat → F) i, i < 4 * 2 ^ k - 1 → halves (2 ^ k) a b i = conv (cut (2 * 2 ^ k) a) (cut (2 * 2 ^ k) b) (2 * 2 ^ k - 1) i)
    (a b : List Lin) : Spec d w lane (karatsuba (k + 1) a b) (Prod d w lane (2 * 2 ^ k) a b) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold karatsuba
  dsimp only
  refine .bind (rec' _ _) fun z0 => .bind (rec' _ _) fun z2 => .bind (rec' _ _) fun z1 => .pure fun h1 h2 h0 => ?_
  rw [show 4 * 2 ^ k - 1 = 2 * (2 * 2 ^ k) - 1 by omega]
  refine prod_of hd _ (by omega) a b _ fun i hi => ⟨?_, fun l hl => ?_⟩
  · refine ((h0 i).1.add ?_).add ?_
    · split
      · exact ((h1 _).1.add (h0 _).1).add (h2 _).1
      · exact own_zero
    · split
      · exact (h2 _).1
      · exact own_zero
  · rw [← id' _ _ i (by omega)]
    have c := hd.char2
    have e0 := fun n => (h0 n).2 l hl
    have e1 := fun n => (h1 n).2 l hl
    have e2 := fun n => (h2 n).2 l hl
    rw [cut_congr fun j hj => by rw [at'_take _ _ _ hj], cut_congr (a := fun j => E d w l (at' (b.take _) j)) fun j hj => by
      rw [at'_take _ _ _ hj]] at e0
    simp only [at'_drop] at e2
    rw [cut_congr fun j hj => by rw [at'_table, ite_eq_left hj, E_add hd], cut_congr (a := fun j => E d w l (at' ((List.range (2 ^ k)).map
      fun i => at' b i + at' b (2 ^ k + i)) j)) fun j hj => by rw [at'_table, ite_eq_left hj, E_add hd]] at e1
    unfold halves
    rw [E_add hd, E_add hd, e0]
    have two : ∀ (p : Prop) [Decidable p] (x y : Lin), E d w l (if p then x else y) = if p then E d w l x else E d w l y := by
      intro p _ x y; split <;> rfl
    have minus : ∀ x y z : F, x + y + z = x - y - z := by intro x y z; have := c y; have := c z; grind
    rw [two, two, E_add hd, E_add hd, E_zero hd, e0, e1, e2, e2]
    refine congrArg (· + _) (congrArg (_ + ·) ?_)
    by_cases h : 2 ^ k ≤ i
    · rw [ite_eq_left h, ite_eq_left h]; exact minus _ _ _
    · rw [ite_eq_right h, ite_eq_right h]

theorem karatsuba_spec (a b : List Lin) : Spec d w lane (karatsuba 3 a b) (Prod d w lane 8 a b) :=
  karatsuba_step hd 2 (karatsuba_step hd 1 (karatsuba_step hd 0 (karatsuba0 hd) halves1) halves2) halves4 a b

/-! ## Rotated sums -/

omit hd

/-- `Σ_{i < n} f i`. -/
def S : Nat → (Nat → F) → F
  | 0, _ => 0
  | n + 1, f => S n f + f n

theorem S_congr {n : Nat} {f g : Nat → F} (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => simp only [S]
  | succ n ih => rw [S, S, ih fun i hi => h i (by omega), h n (by omega)]

theorem S_mul (n : Nat) (c : F) (f : Nat → F) : c * S n f = S n fun i => c * f i := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih => rw [S, S, ← ih]; grind

theorem S_add (n : Nat) (f g : Nat → F) : (S n fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih => rw [S, S, S, ih]; grind

theorem S_64 (f : Nat → F) : S 64 f = S 8 fun j => S 8 fun k => f (8 * k + j) := by simp only [S]; grind

/-- `Σ_z A(z) B(z - r)` over the 64 bits of a lane. -/
def rot (A B : Nat → F) (r : Nat) : F := S 64 fun z => A z * B ((z + 64 - r) % 64)

variable (xl xh ul uh : Nat → F)

theorem rot_low (q : Nat) (hq : q < 8) : conv (cut 8 xl) (cut 8 fun j => ul (7 - j)) 7 (7 + q) =
    S 8 fun j => if q ≤ j then xl j * ul (j - q) else 0 := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [S, conv, cut] <;> grind

theorem rot_carry (q : Nat) (h0 : 0 < q) (hq : q < 8) : conv (cut 8 xl) (cut 8 fun j => ul (7 - j)) 7 (q - 1) =
    S 8 fun j => if q ≤ j then 0 else xl j * ul (j + 8 - q) := by
  rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [S, conv, cut] <;> grind

/-- The eight values of the high half, whose product wraps. -/
theorem rot_high (q : Nat) (hq : q < 8) :
    (if q = 0 then conv (cut 8 xh) (cut 8 fun j => uh (7 - j)) 7 7 else
      conv (cut 8 xh) (cut 8 fun j => uh (7 - j)) 7 (7 + q) + conv (cut 8 xh) (cut 8 fun j => uh (7 - j)) 7 (q - 1)) =
    S 8 fun k => xh k * uh ((k + 8 - q) % 8) := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [S, conv, cut] <;> grind

/-- **A rotated sum from the two halves.** -/
theorem rot_split (r : Nat) (hr : r < 64) (H : Nat → F) (hH : ∀ q, q < 8 → H q = S 8 fun k => xh k * uh ((k + 8 - q) % 8)) :
    rot (fun z => xl (z % 8) * xh (z / 8)) (fun z => ul (z % 8) * uh (z / 8)) r =
      (S 8 fun j => if r % 8 ≤ j then xl j * ul (j - r % 8) else 0) * H (r / 8) +
        (S 8 fun j => if r % 8 ≤ j then 0 else xl j * ul (j + 8 - r % 8)) * H ((r / 8 + 1) % 8) := by
  have comm : ∀ (c : F) (f : Nat → F), S 8 f * c = S 8 fun i => f i * c := by
    intro c f
    rw [show S 8 f * c = c * S 8 f by grind, S_mul]
    exact S_congr fun i _ => by grind
  rw [rot, S_64, comm, comm, ← S_add]
  refine S_congr fun j hj => ?_
  by_cases h : r % 8 ≤ j
  · rw [ite_eq_left h, ite_eq_left h, hH _ (by omega)]
    rw [show (xl j * ul (j - r % 8) * S 8 fun k => xh k * uh ((k + 8 - r / 8) % 8)) + 0 * H ((r / 8 + 1) % 8) =
      xl j * ul (j - r % 8) * S 8 fun k => xh k * uh ((k + 8 - r / 8) % 8) by grind, S_mul]
    refine S_congr fun k hk => ?_
    rw [show (8 * k + j) % 8 = j by omega, show (8 * k + j) / 8 = k by omega,
      show (8 * k + j + 64 - r) % 64 % 8 = j - r % 8 by omega, show (8 * k + j + 64 - r) % 64 / 8 = (k + 8 - r / 8) % 8 by omega]
    grind
  · rw [ite_eq_right h, ite_eq_right h, hH ((r / 8 + 1) % 8) (by omega)]
    rw [show 0 * H (r / 8) + (xl j * ul (j + 8 - r % 8) * S 8 fun k => xh k * uh ((k + 8 - (r / 8 + 1) % 8) % 8)) =
      xl j * ul (j + 8 - r % 8) * S 8 fun k => xh k * uh ((k + 8 - (r / 8 + 1) % 8) % 8) by grind, S_mul]
    refine S_congr fun k hk => ?_
    rw [show (8 * k + j) % 8 = j by omega, show (8 * k + j) / 8 = k by omega,
      show (8 * k + j + 64 - r) % 64 % 8 = j + 8 - r % 8 by omega,
      show (8 * k + j + 64 - r) % 64 / 8 = (k + 8 - (r / 8 + 1) % 8) % 8 by omega]
    grind

/-! ## The transposed linear layer -/

theorem each_length {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β} (h : Each P xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-- A keyed list read at one of its keys. -/
theorem lookup_each {P : Nat → Lin → Prop} {xs : List Nat} {ys : List (Nat × Lin)} (h : Each (fun x y => y.1 = x ∧ P x y.2) xs ys)
    (r : Nat) (hr : r ∈ xs) : P r ((ys.lookup r).getD zero) := by
  induction h with
  | nil => cases hr
  | @cons a b as bs hab _ ih =>
    obtain ⟨k, v⟩ := b
    obtain ⟨rfl, hv⟩ := hab
    by_cases e : r = k
    · subst e; simpa [List.lookup] using hv
    · rcases List.mem_cons.1 hr with h | h
      · exact absurd h e
      · rw [List.lookup, show (r == k) = false by simpa using e]; exact ih h

/-- `eq(X)` at lane `s`, from the five lane coordinates. -/
def lane5 (x : Nat → F) (s : Nat) : F := eqT [x 6, x 7, x 8, x 9, x 10] s
/-- `eq(X)` at bit `z` of a lane. -/
def bit6 (x : Nat → F) (z : Nat) : F := eqT [x 0, x 1, x 2] (z % 8) * eqT [x 3, x 4, x 5] (z / 8)
/-- The parity of column `c` of `eq(U)`. -/
def col (u : Nat → F) (c : Nat) : F := lane5 u c + lane5 u (c + 5) + lane5 u (c + 10) + lane5 u (c + 15) + lane5 u (c + 20)
/-- What lane `s` before rho and pi brings: `Σ_z eq(X, z) · (theta applied to eq(U))` at the rotated places. -/
def lanes (x u : Nat → F) (s : Nat) : F :=
  (lane5 u s + col u ((s + 4) % 5)) * rot (bit6 x) (bit6 u) (rho.getD s 0) +
    col u ((s + 1) % 5) * rot (bit6 x) (bit6 u) ((rho.getD s 0 + 1) % 64)
/-- `eq(X)` on lane `b`, with `β` and `β²` times the lanes one and two before it in the row. -/
def weights (x : Nat → F) (β : F) (b : Nat) : F :=
  lane5 x b + β * lane5 x ((b % 5 + 4) % 5 + 5 * (b / 5)) + β ^ 2 * lane5 x ((b % 5 + 3) % 5 + 5 * (b / 5))

include hd

theorem E_sumS (l n : Nat) (g : Nat → Lin) : E d w l (sum ((List.range n).map g)) = S n fun i => E d w l (g i) := by
  rw [E_sum hd]
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.foldl_append, ih]
    rfl

theorem own_sum (as : List Lin) (h : ∀ a ∈ as, Own a) : Own (sum as) := by
  have : ∀ (as : List Lin) (z : Lin), Own z → (∀ a ∈ as, Own a) → Own (as.foldl add z) := by
    intro as
    induction as with
    | nil => intro z hz _; exact hz
    | cons a as ih =>
      intro z hz h
      exact ih _ (hz.add (h a List.mem_cons_self)) fun b hb => h b (List.mem_cons_of_mem _ hb)
  exact this as zero own_zero h

omit hd in
theorem at'_reverse (a : List Lin) (h : a.length = 8) (j : Nat) (hj : j < 8) : at' a.reverse j = at' a (7 - j) := by
  unfold at'
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), h]

omit hd in
theorem mem_used (s : Nat) (hs : s < 25) : rho.getD s 0 ∈ usedRotations ∧ (rho.getD s 0 + 1) % 64 ∈ usedRotations := by
  revert s; decide

omit hd in
theorem used_lt (r : Nat) (h : r ∈ usedRotations) : r < 64 := by
  unfold usedRotations at h
  exact List.mem_range.1 (List.mem_filter.1 h).1

omit hd in
theorem own_at' (as : List Lin) (h : ∀ i, i < as.length → Own (at' as i)) : ∀ a ∈ as, Own a := by
  intro a ha
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ha
  have := h i hi
  rwa [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e] at this

omit hd in
theorem table_eq (as : List Lin) (n : Nat) (h : as.length = n) : as = (List.range n).map (at' as) := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [at', List.getD_eq_getElem?_getD, h1]

omit hd in
theorem S_zero (n : Nat) : S n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S, ih]; grind

omit hd in
theorem piSrc_lt (b : Nat) (hb : b < 25) : piSrc b < 25 := by revert b; decide

omit hd in
/-- A rotated sum from the two copied coefficient tables, as the rows of `wiring` combine them. -/
theorem zs_value (a0 a1 b0 b1 cl H : Nat → F)
    (hcl : ∀ i, i < 15 → cl i = conv (cut 8 a0) (cut 8 fun j => b0 (7 - j)) 7 i)
    (hH : ∀ q, q < 8 → H q = S 8 fun k => a1 k * b1 ((k + 8 - q) % 8)) (r : Nat) (hr : r < 64) :
    (cl (7 + r % 8) * H (r / 8) + if r % 8 = 0 then 0 else cl (r % 8 - 1) * H ((r / 8 + 1) % 8)) =
      rot (fun z => a0 (z % 8) * a1 (z / 8)) (fun z => b0 (z % 8) * b1 (z / 8)) r := by
  rw [rot_split a0 a1 b0 b1 r hr H hH, hcl _ (by omega), rot_low a0 b0 (r % 8) (by omega)]
  by_cases h : r % 8 = 0
  · rw [ite_eq_left h, S_congr (f := fun j => if r % 8 ≤ j then 0 else a0 j * b0 (j + 8 - r % 8)) (g := fun _ => (0 : F))
      fun j _ => ite_eq_left (by omega), S_zero]
    grind
  · rw [ite_eq_right h, hcl _ (by omega), rot_carry a0 b0 (r % 8) (by omega) (by omega)]

/-- **The transposed layer.** `x` and `u` are the position points of a layer and of the next, `β` its batching coin. -/
theorem wiring_spec (x u : Nat → Lin) (β : Lin) (hx : ∀ i, Own (x i)) (hu : ∀ i, Own (u i)) (hβ : β.const = {}) :
    Spec d w lane (wiring x u β) fun v => ∀ l, On lane l →
      let X := fun i => E d w l (x i)
      let U := fun i => E d w l (u i)
      E d w l v.w = S 25 (fun b => weights X (E d w l β) b * lanes X U (piSrc b)) ∧
      (∀ i, i < 8 → Own (at' v.lo i) ∧ E d w l (at' v.lo i) = eqT [X 0, X 1, X 2] i) ∧
      (∀ i, i < 8 → Own (at' v.hi i) ∧ E d w l (at' v.hi i) = eqT [X 3, X 4, X 5] i) ∧
      ∀ b, b < 25 → Own (at' v.lanes b) ∧ E d w l (at' v.lanes b) = weights X (E d w l β) b := by
  unfold wiring
  refine .bind (eq3_spec hd x hx) fun xLo => ?_
  refine .bind (eq3_spec hd (fun i => x (3 + i)) fun i => hx _) fun xHi => ?_
  refine .bind (eq3_spec hd u hu) fun uLo => ?_
  refine .bind (eq3_spec hd (fun i => u (3 + i)) fun i => hu _) fun uHi => ?_
  refine .bind (karatsuba_spec hd _ _) fun cLo0 => ?_
  refine .bind (karatsuba_spec hd _ _) fun cHi0 => ?_
  refine .bind (tabM_spec fun i => copy_spec hd _) fun cLo => ?_
  refine .bind (tabM_spec fun i => copy_spec hd _) fun cHi => ?_
  dsimp only
  refine .bind (eq25_spec hd (fun i => x (6 + i)) fun i => hx _) fun ex => ?_
  refine .bind (eq25_spec hd (fun i => u (6 + i)) fun i => hu _) fun eu => ?_
  refine .bind (tabM_spec fun c => copy_spec hd _) fun cu => ?_
  refine .bind (P := Each (fun r (y : Nat × Lin) => y.1 = r ∧ ∀ l, On lane l → E d w l y.2 =
      E d w l (at' cLo (7 + r % 8)) * E d w l (at' ((List.range 8).map fun r => if r = 0 then at' cHi 7 else at' cHi (7 + r) + at' cHi (r - 1)) (r / 8)) +
      if r % 8 = 0 then 0 else E d w l (at' cLo (r % 8 - 1)) *
        E d w l (at' ((List.range 8).map fun r => if r = 0 then at' cHi 7 else at' cHi (7 + r) + at' cHi (r - 1)) ((r / 8 + 1) % 8))) usedRotations)
    (.mapM (fun r => ?_) _) fun z => ?_
  · refine .bind (mul_spec hd _ _) fun p0 => ?_
    split
    · next h => exact .pure fun h0 => ⟨rfl, fun l hl => by rw [h0.2.2 l hl]; grind⟩
    · next h => exact .bind (mul_spec hd _ _) fun p1 => .pure fun h1 h0 => ⟨rfl, fun l hl => by rw [E_add hd, h0.2.2 l hl, h1.2.2 l hl]⟩
  refine .bind (tabM_spec (P := fun s v => ∀ l, On lane l → E d w l v =
      (E d w l (at' eu s) + E d w l (at' cu ((s + 4) % 5))) * E d w l ((z.lookup (rho.getD s 0)).getD zero) +
        E d w l (at' cu ((s + 1) % 5)) * E d w l ((z.lookup ((rho.getD s 0 + 1) % 64)).getD zero)) fun s =>
    .bind (mul_spec hd _ _) fun p0 => .bind (mul_spec hd _ _) fun p1 => .pure fun h1 h0 l hl => by
      rw [E_add hd, h0.2.2 l hl, h1.2.2 l hl]; dsimp only; rw [E_add hd]) fun t => ?_
  refine .bind (tabM_spec fun i => mul_spec hd _ _) fun e1 => ?_
  refine .bind (tabM_spec fun i => mul_spec hd _ _) fun e2 => ?_
  refine .bind (tabM_spec fun i => mul_spec hd _ _) fun ps => .pure ?_
  intro hps he2 he1 ht hz hcu heu hex hcHi hcLo hcHi0 hcLo0 huHi huLo hxHi hxLo l hl
  dsimp only
  -- The four tables of three variables, the two of five.
  have vxl : ∀ i, i < 8 → E d w l (at' xLo i) = eqT [E d w l (x 0), E d w l (x 1), E d w l (x 2)] i :=
    fun i hi => (hxLo.2 i hi).2 l hl
  have vxh : ∀ i, i < 8 → E d w l (at' xHi i) = eqT [E d w l (x 3), E d w l (x 4), E d w l (x 5)] i :=
    fun i hi => by have e := (hxHi.2 i hi).2 l hl; simpa only [Nat.add_zero, Nat.reduceAdd] using e
  have vul : ∀ i, i < 8 → E d w l (at' uLo i) = eqT [E d w l (u 0), E d w l (u 1), E d w l (u 2)] i :=
    fun i hi => (huLo.2 i hi).2 l hl
  have vuh : ∀ i, i < 8 → E d w l (at' uHi i) = eqT [E d w l (u 3), E d w l (u 4), E d w l (u 5)] i :=
    fun i hi => by have e := (huHi.2 i hi).2 l hl; simpa only [Nat.add_zero, Nat.reduceAdd] using e
  have vex : ∀ i, i < 25 → E d w l (at' ex i) = lane5 (fun i => E d w l (x i)) i :=
    fun i hi => by have e := (hex.2 i hi).2 l hl; simpa only [lane5, Nat.add_zero, Nat.reduceAdd] using e
  have veu : ∀ i, i < 25 → E d w l (at' eu i) = lane5 (fun i => E d w l (u i)) i :=
    fun i hi => by have e := (heu.2 i hi).2 l hl; simpa only [lane5, Nat.add_zero, Nat.reduceAdd] using e
  -- The two products of polynomials, copied.
  have conv_of : ∀ (a b c : List Lin) (xa xb : Nat → F), b.length = 8 → (∀ j, j < 8 → E d w l (at' a j) = xa j) →
      (∀ j, j < 8 → E d w l (at' b j) = xb j) → Prod d w lane 8 a b.reverse c →
      ∀ i, E d w l (at' c i) = conv (cut 8 xa) (cut 8 fun j => xb (7 - j)) 7 i := by
    intro a b c xa xb hb ha hb' hp i
    have e := (hp i).2 l hl
    rw [cut_congr ha, cut_congr (a := fun j => E d w l (at' b.reverse j)) (b := fun j => xb (7 - j)) fun j hj => by
      rw [at'_reverse b hb j hj]; exact hb' (7 - j) (by omega)] at e
    exact e
  have vcl : ∀ i, i < 15 → E d w l (at' cLo i) = conv (cut 8 fun i => eqT [E d w l (x 0), E d w l (x 1), E d w l (x 2)] i)
      (cut 8 fun j => eqT [E d w l (u 0), E d w l (u 1), E d w l (u 2)] (7 - j)) 7 i :=
    fun i hi => ((hcLo.2 i hi).2.2 l hl).trans (conv_of _ _ _ _ _ huLo.1 vxl vul hcLo0 i)
  have vch : ∀ i, i < 15 → E d w l (at' cHi i) = conv (cut 8 fun i => eqT [E d w l (x 3), E d w l (x 4), E d w l (x 5)] i)
      (cut 8 fun j => eqT [E d w l (u 3), E d w l (u 4), E d w l (u 5)] (7 - j)) 7 i :=
    fun i hi => ((hcHi.2 i hi).2.2 l hl).trans (conv_of _ _ _ _ _ huHi.1 vxh vuh hcHi0 i)
  -- The rotations.
  have vH : ∀ q, q < 8 → E d w l (at' ((List.range 8).map fun r => if r = 0 then at' cHi 7 else at' cHi (7 + r) + at' cHi (r - 1)) q) =
      S 8 fun k => eqT [E d w l (x 3), E d w l (x 4), E d w l (x 5)] k * eqT [E d w l (u 3), E d w l (u 4), E d w l (u 5)] ((k + 8 - q) % 8) := by
    intro q hq
    rw [at'_table, if_pos hq, ← rot_high _ _ q hq]
    by_cases h : q = 0
    · rw [if_pos h, if_pos h, vch 7 (by omega)]
    · rw [if_neg h, if_neg h, E_add hd, vch _ (by omega), vch _ (by omega)]
  have vz : ∀ r, r ∈ usedRotations → E d w l ((z.lookup r).getD zero) =
      rot (bit6 fun i => E d w l (x i)) (bit6 fun i => E d w l (u i)) r := by
    intro r hr
    have e := lookup_each (P := fun r v => ∀ l, On lane l → E d w l v =
      E d w l (at' cLo (7 + r % 8)) * E d w l (at' ((List.range 8).map fun r => if r = 0 then at' cHi 7 else at' cHi (7 + r) + at' cHi (r - 1)) (r / 8)) +
      if r % 8 = 0 then 0 else E d w l (at' cLo (r % 8 - 1)) *
        E d w l (at' ((List.range 8).map fun r => if r = 0 then at' cHi 7 else at' cHi (7 + r) + at' cHi (r - 1)) ((r / 8 + 1) % 8))) hz r hr l hl
    rw [e]
    exact zs_value _ _ _ _ (fun i => E d w l (at' cLo i)) _ vcl vH r (used_lt r hr)
  -- The columns and the lanes before rho and pi.
  have vcu : ∀ c, c < 5 → E d w l (at' cu c) = col (fun i => E d w l (u i)) c := by
    intro c hc
    rw [(hcu.2 c hc).2.2 l hl]
    dsimp only
    rw [E_sumS hd, S_congr (n := 5) fun y hy => veu (c + 5 * y) (by omega)]
    simp only [S, col, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul]
    grind
  have vt : ∀ s, s < 25 → E d w l (at' t s) = lanes (fun i => E d w l (x i)) (fun i => E d w l (u i)) s := by
    intro s hs
    obtain ⟨m0, m1⟩ := mem_used s hs
    rw [ht.2 s hs l hl, veu s hs, vcu _ (by omega), vcu _ (by omega), vz _ m0, vz _ m1]
    rfl
  have vlanes : ∀ b, b < 25 → Own (at' ((List.range 25).map fun b => at' ex b + at' e1 ((b % 5 + 4) % 5 + 5 * (b / 5)) +
      at' e2 ((b % 5 + 3) % 5 + 5 * (b / 5))) b) ∧ E d w l (at' ((List.range 25).map fun b => at' ex b +
      at' e1 ((b % 5 + 4) % 5 + 5 * (b / 5)) + at' e2 ((b % 5 + 3) % 5 + 5 * (b / 5))) b) =
      weights (fun i => E d w l (x i)) (E d w l β) b := by
    intro b hb
    have h1 : (b % 5 + 4) % 5 + 5 * (b / 5) < 25 := by omega
    have h2 : (b % 5 + 3) % 5 + 5 * (b / 5) < 25 := by omega
    rw [at'_table, if_pos hb]
    refine ⟨((hex.2 b hb).1.add (he1.2 _ h1).1).add (he2.2 _ h2).1, ?_⟩
    rw [E_add hd, E_add hd, (he1.2 _ h1).2.2 l hl, (he2.2 _ h2).2.2 l hl]
    dsimp only
    rw [E_frob hd l 1 β hβ, vex b hb, vex _ h1, vex _ h2]
    simp only [weights, Nat.pow_one]
  refine ⟨?_, fun i hi => ⟨(hxLo.2 i hi).1, vxl i hi⟩, fun i hi => ⟨(hxHi.2 i hi).1, vxh i hi⟩, vlanes⟩
  rw [table_eq ps 25 hps.1, E_sumS hd]
  refine S_congr fun b hb => ?_
  rw [(hps.2 b hb).2.2 l hl]
  dsimp only
  rw [(vlanes b hb).2, vt _ (piSrc_lt b hb)]

/-! ## The powers of `s` -/

omit hd in
/-- A fold over `0, …, n - 1` whose step `k` takes an invariant at `k` to one at `k + 1`. -/
theorem Spec.foldlM_range {β : Type} {f : β → Nat → B β} (I : Nat → β → Prop)
    (h : ∀ k acc, Spec d w lane (f acc k) fun b => I k acc → I (k + 1) b) :
    ∀ n init, Spec d w lane ((List.range n).foldlM f init) fun b => I 0 init → I n b
  | 0, init => by simp only [List.range_zero, List.foldlM_nil]; exact .pure id
  | n + 1, init => by
    rw [List.range_succ, List.foldlM_append]
    refine .bind (Spec.foldlM_range I h n init) fun acc => ?_
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    exact (h n acc).weaken fun b hb h0 hi => hb (h0 hi)

omit hd in
theorem at'_snoc (a : List Lin) (v : Lin) (j : Nat) :
    at' (a ++ [v]) j = if j < a.length then at' a j else if j = a.length then v else zero := by
  unfold at'
  by_cases h1 : j < a.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · rw [if_neg h1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    by_cases h2 : j = a.length
    · subst h2; simp
    · rw [if_neg h2, List.getElem?_eq_none (by simp; omega)]; rfl

omit hd in
theorem getD_snoc_lt {α : Type} (l : List α) (x y : α) (i : Nat) (h : i < l.length) : (l ++ [x]).getD i y = l.getD i y := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit hd in
theorem getD_snoc_len {α : Type} (l : List α) (x y : α) : (l ++ [x]).getD l.length y = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

omit hd in
theorem Own.frob {a : Lin} (h : Own a) (k : Nat) : Own (frob k a) := Own.canon fun t ht => by
  obtain ⟨t0, h0, rfl⟩ := List.mem_map.1 ht
  exact h t0 h0

omit hd in
theorem pow_double (x : F) (m n : Nat) (h : n = m + m) : (x ^ m) ^ 2 ^ 1 = x ^ n := by
  subst h
  rw [TraceRows.pow_add' x m m, Nat.pow_one, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero]
  grind

/-- What the table of powers holds after `k` steps. -/
def PowInv (d : Decode F) (w : Seg) (lane : Nat) (s : Lin) (k : Nat) (pw : List Lin) : Prop :=
  pw.length = k + 2 ∧ at' pw 0 = unit ∧ ∀ b, 1 ≤ b → b < k + 2 →
    Own (at' pw b) ∧ (at' pw b).const = {} ∧ ∀ l, On lane l → E d w l (at' pw b) = E d w l s ^ b

/-- **The powers** `s ^ b`, `b < 24`. -/
theorem powers_spec (s : Lin) (hs : Own s) (hc : s.const = {}) :
    Spec d w lane (powers s) fun pw => pw.length = 24 ∧ at' pw 0 = unit ∧ ∀ b, 1 ≤ b → b < 24 →
      Own (at' pw b) ∧ (at' pw b).const = {} ∧ ∀ l, On lane l → E d w l (at' pw b) = E d w l s ^ b := by
  unfold powers
  refine (Spec.foldlM_range (PowInv d w lane s) (fun k pw => ?_) 22 [unit, s]).weaken fun pw h => h ⟨rfl, rfl, fun b h1 h2 => ?_⟩
  · dsimp only
    have snoc : ∀ v : Lin, PowInv d w lane s k pw → (Own v ∧ v.const = {} ∧ ∀ l, On lane l → E d w l v = E d w l s ^ (k + 2)) →
        PowInv d w lane s (k + 1) (pw ++ [v]) := by
      intro v hI hv
      obtain ⟨hlen, h0, hpw⟩ := hI
      refine ⟨by rw [List.length_append, hlen]; rfl, by rw [at'_snoc, if_pos (by omega)]; exact h0, fun b h1 h2 => ?_⟩
      rw [at'_snoc]
      by_cases e : b < pw.length
      · rw [if_pos e]; exact hpw b h1 (by omega)
      · rw [if_neg e, if_pos (by omega)]
        obtain rfl : b = k + 2 := by omega
        exact hv
    split
    · next hodd =>
      refine .bind (mul_spec hd _ _) fun v => .pure fun hv hI => snoc v hI ⟨hv.1, hv.2.1, fun l hl => ?_⟩
      have e1 := hv.2.2 l hl
      dsimp only at e1
      rw [e1, (hI.2.2 (k + 2 - 1) (by omega) (by omega)).2.2 l hl, show k + 2 = (k + 2 - 1) + 1 by omega,
        Semiring.pow_succ]
      grind
    · next heven =>
      have hh : 1 ≤ (k + 2) / 2 ∧ (k + 2) / 2 < k + 2 := by omega
      have fin : ∀ base : Lin, PowInv d w lane s k pw → Own base → base.const = {} →
          (∀ l, On lane l → E d w l base = E d w l s ^ ((k + 2) / 2)) → PowInv d w lane s (k + 1) (pw ++ [frob 1 base]) :=
        fun base hI o c e => snoc _ hI ⟨o.frob 1, c, fun l hl => by
          rw [E_frob hd l 1 base c, e l hl]
          exact pow_double _ _ _ (by omega)⟩
      split
      · exact .bind (copy_spec hd _) fun base => .pure fun hv hI => fin base hI hv.1 hv.2.1 fun l hl =>
          (hv.2.2 l hl).trans ((hI.2.2 _ hh.1 hh.2).2.2 l hl)
      · simp only [pure_bind]
        exact .pure fun hI => fin _ hI (hI.2.2 _ hh.1 hh.2).1 (hI.2.2 _ hh.1 hh.2).2.1 (hI.2.2 _ hh.1 hh.2).2.2
  · obtain rfl : b = 1 := by omega
    refine ⟨hs, hc, fun l _ => ?_⟩
    show E d w l s = E d w l s ^ 1
    rw [Semiring.pow_succ, Semiring.pow_zero]
    grind

/-! ## The product polynomial at `s`, and the packing weights -/

omit hd in
theorem S_succ_left (f : Nat → F) : ∀ n, S (n + 1) f = f 0 + S n fun j => f (j + 1)
  | 0 => by simp only [S]; grind
  | n + 1 => by rw [S, S_succ_left f n, S]; grind

/-- What Horner's rule holds after `k` steps from the top coefficient. -/
def HornerInv (d : Decode F) (w : Seg) (lane : Nat) (s : Lin) (u : Nat → Lin) (k : Nat) (h : Lin) : Prop :=
  k ≤ 46 → ∀ l, On lane l → E d w l h = S (k + 1) fun j => E d w l (u (46 - k + j)) * E d w l s ^ j

/-- **The product polynomial at `s`** by Horner's rule over its 47 coefficients. -/
theorem horner_spec (s : Lin) (u : Nat → Lin) :
    Spec d w lane ((List.range 46).foldlM (init := u 46) fun h i => do return (← mul h s) + u (45 - i))
      fun h => ∀ l, On lane l → E d w l h = S 47 fun c => E d w l (u c) * E d w l s ^ c := by
  refine (Spec.foldlM_range (HornerInv d w lane s u) (fun k h => ?_) 46 (u 46)).weaken fun h hh l hl => ?_
  · refine .bind (mul_spec hd _ _) fun p => .pure fun hp hI hk l hl => ?_
    have e := hp.2.2 l hl
    dsimp only at e
    rw [E_add hd, e, hI (by omega) l hl, S_succ_left _ (k + 1)]
    have : (S (k + 1) fun j => E d w l (u (46 - (k + 1) + (j + 1))) * E d w l s ^ (j + 1)) =
        E d w l s * S (k + 1) fun j => E d w l (u (46 - k + j)) * E d w l s ^ j := by
      rw [S_mul]
      exact S_congr fun j _ => by rw [show 46 - (k + 1) + (j + 1) = 46 - k + j by omega, Semiring.pow_succ]; grind
    rw [this, show 46 - (k + 1) + 0 = 45 - k by omega, Semiring.pow_zero]
    grind
  · have e := hh (fun _ l hl => by simp only [S, Nat.sub_self, Nat.zero_add, Semiring.pow_zero]; grind) (by omega) l hl
    exact e.trans (S_congr fun j _ => by rw [show 46 - 46 + j = j by omega])

omit hd in
theorem sum_filter (p : Nat → Bool) (g : Nat → F) :
    ∀ n, (((List.range n).filter p).map g).foldl (· + ·) 0 = S n fun c => if p c then g c else 0
  | 0 => by simp [S]
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.foldl_append, sum_filter p g n, S]
    by_cases h : p n
    · simp [List.filter, h]
    · simp [List.filter, h]; grind

/-- The sum of the powers that a mask's bits choose. -/
theorem embed_val (pw : List Lin) (s : Lin) (h0 : at' pw 0 = unit)
    (hp : ∀ b, 1 ≤ b → b < 24 → ∀ l, On lane l → E d w l (at' pw b) = E d w l s ^ b) (mask : Nat) (l : Nat) (hl : On lane l) :
    E d w l (embedAt pw mask) = S 24 fun c => if mask.testBit c then E d w l s ^ c else 0 := by
  unfold embedAt
  rw [E_sum hd, List.map_map, sum_filter]
  refine S_congr fun c hc => ?_
  by_cases e : mask.testBit c
  · rw [if_pos e, if_pos e]
    by_cases c0 : c = 0
    · subst c0; rw [Function.comp_apply, h0, E_unit hd, Semiring.pow_zero]
    · exact hp c (by omega) hc l hl
  · rw [if_neg e, if_neg e]

/-! ## The weights at the round constant's bits -/

/-- `eq(X)` on bit `z`, from the `KA` lane of the layer. -/
def B6 (d : Decode F) (w : Seg) (wr : Wiring) (l z : Nat) : F :=
  E d w l (shift (-(kbLane0 : Int)) (at' wr.lo (z % 8))) * E d w l (shift (-(kbLane0 : Int)) (at' wr.hi (z / 8)))
/-- The batched `eq(X)` weight of lane `b`, from the `KA` lane of the layer. -/
def Wt (d : Decode F) (w : Seg) (wr : Wiring) (l b : Nat) : F := E d w l (shift (-(kbLane0 : Int)) (at' wr.lanes b))

/-- Every stored product has the value of its key. -/
def SeenOk (d : Decode F) (w : Seg) (lane : Nat) (wr : Wiring) (c : Seen) : Prop :=
  (∀ z e, c.bits.lookup z = some e → Own e ∧ ∀ l, On lane l → E d w l e = B6 d w wr l z) ∧
  ∀ q v, c.prods.lookup q = some v → Own v ∧ ∀ l, On lane l → E d w l v = Wt d w wr l q.1 * B6 d w wr l q.2

omit hd in
theorem lookup_cons {α : Type} [BEq α] [LawfulBEq α] {β : Type} (k a : α) (b : β) (l : List (α × β)) :
    ((a, b) :: l).lookup k = if k == a then some b else l.lookup k := by
  simp only [List.lookup]
  cases k == a <;> rfl

theorem readBit_spec (wr : Wiring) (c : Seen) (q : Nat × Nat) :
    Spec d w lane (readBit wr c q) fun r => SeenOk d w lane wr c → SeenOk d w lane wr r.2 ∧ Own r.1 ∧
      ∀ l, On lane l → E d w l r.1 = Wt d w wr l q.1 * B6 d w wr l q.2 := by
  unfold readBit
  dsimp only
  split
  · next v hv => exact .pure fun hS => ⟨hS, hS.2 q v hv⟩
  · next hq =>
    have fin : ∀ (e : Lin) (c' : Seen) (H : Prop), (H → SeenOk d w lane wr c → SeenOk d w lane wr c' ∧ c'.prods = c.prods ∧
        Own e ∧ ∀ l, On lane l → E d w l e = B6 d w wr l q.2) →
        Spec d w lane (mul (shift (-(kbLane0 : Int)) (at' wr.lanes q.1)) e >>= fun v =>
            pure (v, ({ bits := c'.bits, prods := (q, v) :: c'.prods } : Seen)))
          fun r => H → SeenOk d w lane wr c → SeenOk d w lane wr r.2 ∧ Own r.1 ∧
            ∀ l, On lane l → E d w l r.1 = Wt d w wr l q.1 * B6 d w wr l q.2 := by
      intro e c' H hH
      refine .bind (mul_spec hd _ _) fun v => .pure fun hv h hS => ?_
      obtain ⟨hS', _, _, ev⟩ := hH h hS
      refine ⟨⟨hS'.1, fun q' v' h => ?_⟩, hv.1, fun l hl => ?_⟩
      · rw [lookup_cons] at h
        split at h
        · next hz =>
          cases h; obtain rfl := eq_of_beq hz
          exact ⟨hv.1, fun l hl => by have e1 := hv.2.2 l hl; dsimp only at e1; rw [e1, ev l hl]; rfl⟩
        · exact hS'.2 q' v' h
      · have e1 := hv.2.2 l hl; dsimp only at e1; rw [e1, ev l hl]; rfl
    split
    · next e he =>
      simp only [pure_bind]
      exact (fin e c True fun _ hS => ⟨hS, rfl, hS.1 _ e he⟩).weaken fun r h => h trivial
    · refine .bind (mul_spec hd _ _) fun e => ?_
      simp only [pure_bind]
      refine fin e { bits := (q.2, e) :: c.bits, prods := c.prods } _ ?_
      intro he hS
      refine ⟨⟨fun z e' h => ?_, hS.2⟩, rfl, he.1, fun l hl => he.2.2 l hl⟩
      rw [lookup_cons] at h
      split at h
      · next hz => cases h; obtain rfl := eq_of_beq hz; exact ⟨he.1, fun l hl => he.2.2 l hl⟩
      · exact hS.1 z e' h

omit hd in
/-- A fold over a list whose step takes an invariant at the prefix done to one at the prefix one longer. -/
theorem Spec.foldlM_list {α β : Type} {f : β → α → B β} (I : List α → β → Prop)
    (h : ∀ pre x acc, Spec d w lane (f acc x) fun b => I pre acc → I (pre ++ [x]) b) :
    ∀ (xs pre : List α) init, Spec d w lane (xs.foldlM f init) fun b => I pre init → I (pre ++ xs) b
  | [], pre, init => by simp only [List.foldlM_nil, List.append_nil]; exact .pure id
  | x :: xs, pre, init => by
    rw [List.foldlM_cons]
    refine .bind (h pre x init) fun acc => ?_
    refine (Spec.foldlM_list I h xs (pre ++ [x]) acc).weaken fun b hb h0 hi => ?_
    rw [show pre ++ x :: xs = pre ++ [x] ++ xs by simp]
    exact hb (h0 hi)

theorem E_snoc_sum (l : Nat) (ts : List Lin) (v : Lin) : E d w l (sum (ts ++ [v])) = E d w l (sum ts) + E d w l v := by
  rw [E_sum hd, E_sum hd, List.map_append, List.foldl_append]
  rfl

/-- The value of the round-constant weight at bit `z`: the eleven moved places that theta's parity at `z` reads. -/
def KVal (d : Decode F) (w : Seg) (wr : Wiring) (l : Nat) (qs : List (Nat × Nat)) : F :=
  (qs.map fun q => Wt d w wr l q.1 * B6 d w wr l q.2).foldl (· + ·) 0

theorem constantWeights_spec (wr : Wiring) :
    Spec d w lane (constantWeights wr) fun out => out.length = 7 ∧ ∀ i, i < 7 → Own (at' out i) ∧
      ∀ l, On lane l → E d w l (at' out i) = KVal d w wr l ((reads (rcBits.getD i 0)).map moved) := by
  unfold constantWeights
  let Iin : List (Nat × Nat) → List Lin × Seen → Prop := fun pre acc =>
    SeenOk d w lane wr acc.2 ∧ (∀ t ∈ acc.1, Own t) ∧ ∀ l, On lane l → E d w l (sum acc.1) = KVal d w wr l pre
  let Iout : List Nat → List Lin × Seen → Prop := fun pre acc =>
    SeenOk d w lane wr acc.2 ∧ acc.1.length = pre.length ∧ ∀ i, i < pre.length → Own (at' acc.1 i) ∧
      ∀ l, On lane l → E d w l (at' acc.1 i) = KVal d w wr l ((reads (pre.getD i 0)).map moved)
  have inner : ∀ pre q (acc : List Lin × Seen), Spec d w lane ((fun (acc : List Lin × Seen) (q : Nat × Nat) => do
      let (v, c) ← readBit wr acc.2 q
      return (acc.1 ++ [v], c)) acc q) fun b => Iin pre acc → Iin (pre ++ [q]) b := by
    intro pre q acc
    refine .bind (readBit_spec hd wr acc.2 q) fun y => ?_
    obtain ⟨v, c'⟩ := y
    refine .pure fun hy hI => ?_
    obtain ⟨hS, ho, he⟩ := hI
    obtain ⟨hS', hv, ev⟩ := hy hS
    refine ⟨hS', fun t ht => ?_, fun l hl => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · exact ho t ht
      · rw [List.mem_singleton.1 ht]; exact hv
    · show E d w l (sum (acc.1 ++ [v])) = _
      rw [E_snoc_sum hd, he l hl, ev l hl]
      unfold KVal
      rw [List.map_append, List.foldl_append]
      rfl
  refine .bind (Spec.foldlM_list (d := d) (w := w) Iout (fun pre z acc => ?_) rcBits [] ([], {})) fun x => ?_
  · obtain ⟨out, c⟩ := acc
    refine .bind (Spec.foldlM_list (d := d) (w := w) Iin (fun pre' q acc' => ?_) ((reads z).map moved) [] ([], c))
      fun y => ?_
    · obtain ⟨ts, c1⟩ := acc'
      exact inner pre' q (ts, c1)
    · obtain ⟨ts, c'⟩ := y
      refine .pure fun hy hI => ?_
      obtain ⟨hS, hlen, hout⟩ := hI
      have hlen' : out.length = pre.length := hlen
      obtain ⟨hS', ho, he⟩ := hy ⟨hS, fun t ht => (by simp at ht), fun l _ => E_zero hd l⟩
      refine ⟨hS', by simp [hlen'], fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      show Own (at' (out ++ [sum ts]) i) ∧ ∀ l, On lane l → E d w l (at' (out ++ [sum ts]) i) = _
      rw [at'_snoc]
      by_cases e : i < out.length
      · rw [if_pos e, getD_snoc_lt _ _ _ _ (by omega)]
        exact hout i (by omega)
      · rw [if_neg e, if_pos (by omega)]
        obtain rfl : i = pre.length := by omega
        refine ⟨own_sum hd ts ho, fun l hl => ?_⟩
        rw [he l hl, getD_snoc_len, List.nil_append]
  · obtain ⟨out, c⟩ := x
    refine .pure fun h => ?_
    obtain ⟨_, hlen, hout⟩ := h ⟨⟨fun z e h => (by simp at h), fun q v h => (by simp at h)⟩, rfl, fun i hi => (by simp at hi)⟩
    exact ⟨hlen, fun i hi => hout i hi⟩

/-! ## The rest of a layer -/

omit hd in
/-- A loop of rows. -/
theorem Spec.forIn_unit {α : Type} {f : α → B Unit} (P : α → Prop) (hf : ∀ x, Spec d w lane (f x) fun _ => P x) :
    ∀ xs : List α, Spec d w lane (forIn xs PUnit.unit fun x _ => do f x; Pure.pure (ForInStep.yield PUnit.unit))
      fun _ => ∀ x ∈ xs, P x
  | [] => by rw [List.forIn_nil]; exact .pure fun _ h => by cases h
  | x :: xs => by
    rw [List.forIn_cons]
    simp only [bind_assoc, pure_bind]
    refine .bind (hf x) fun _ => (Spec.forIn_unit P hf xs).weaken fun _ hxs hx y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hxs y hy

theorem E_slotAt (l s : Nat) (hl : 1 ≤ l) : E d w l (slotAt s (-1)) = E d w (l - 1) (slot s) := by
  have e : slotAt s (-1) = { terms := [{ slot := s, lane := .shift (-1) }] } := rfl
  rw [e, E_eq, E_eq]
  simp only [slot, terms, List.foldr_cons, List.foldr_nil, Term.eval, LaneRef.resolve]
  rw [show ((l : Int) + -1).toNat = l - 1 by omega]

theorem E_back (l s : Nat) (hl : kbLane0 ≤ l) :
    E d w l (shift (-(kbLane0 : Int)) (slot s)) = E d w (l - kbLane0) (slot s) :=
  E_shift hd l (l - kbLane0) _ (by unfold kbLane0 at hl ⊢; omega) (slot s) (own_slot s)

theorem E_sum_table (l n : Nat) (vs : List Lin) (h : vs.length = n) :
    E d w l (sum vs) = S n fun i => E d w l (at' vs i) := by
  rw [table_eq vs n h, E_sumS hd]
  exact S_congr fun i hi => by rw [← table_eq vs n h]

/-- **The rest of a layer**, on the `KB` lane `l` of layer `l - 17`: `s` generates the field, the product polynomial at `s`,
`F`, the next claim's packing weights and value (with the round constant's term), and the projection of the product
polynomial against the incoming claim, the one of lane `l - 1`. -/
theorem layerB_spec (wr : Wiring) (hnz : cell d 9 w 0 aNz = 1) :
    Spec d w kbLane0 (layerB wr) fun _ => ∀ l, On kbLane0 l →
      let sl := fun s => E d w l (slot s)
      let κ := S 24 fun c => if (Piop.KeccakRmfe.EMBED.foldl (· ^^^ ·) 0).testBit c then sl bS ^ c else 0
      let β := E d w (l - kbLane0) (slot aBeta)
      (sl bS + sl bS ^ 2 ^ 64) * sl bInv64 = 1 ∧
      (sl bS + sl bS ^ 2 ^ 160) * sl bInv160 = 1 ∧
      sl bUeval = (S 47 fun c => sl (bU + c) * sl bS ^ c) ∧
      sl bF = κ * sl bT + (κ + sl (bT + 1)) * sl (bT + 2) ∧
      (∀ i, i < 16 → sl (bMu + i) = S 24 fun c => if (Piop.KeccakRmfe.EMBED.getD i 0).testBit c then sl bS ^ c else 0) ∧
      sl bV = sl bT + β * sl (bT + 1) + β ^ 2 * sl (bT + 2) +
        κ * (S 7 fun i => sl (bRc + i) * KVal d w wr l ((reads (rcBits.getD i 0)).map moved)) ∧
      (S 16 fun i => E d w (l - 1) (slot (bMu + i)) *
        S 47 fun c => if (Piop.KeccakRmfe.PROJECT.getD i 0).testBit c then sl (bU + c) else 0) = E d w (l - 1) (slot bV) := by
  unfold layerB
  dsimp only
  refine .bind (mul_spec hd _ _) fun g64 => ?_
  refine .bind (mul_spec hd _ _) fun g160 => ?_
  refine .bind (powers_spec hd _ (own_slot _) rfl) fun pw => ?_
  refine .bind (horner_spec hd (slot bS) (fun c => slot (bU + c))) fun hh => ?_
  refine .bind (mul_spec hd _ _) fun fa => ?_
  refine .bind (mul_spec hd _ _) fun fb => ?_
  refine .bind (constantWeights_spec hd wr) fun k => ?_
  refine .bind (tabM_spec fun i => mul_spec hd _ _) fun rs => ?_
  refine .bind (mul_spec hd _ _) fun v1 => ?_
  refine .bind (mul_spec hd _ _) fun v2 => ?_
  refine .bind (mul_spec hd _ _) fun v3 => ?_
  refine .bind (tabM_spec fun i => mul_spec hd _ _) fun q => ?_
  refine .bind (Spec.forIn_unit _ (fun i => put_spec hd _ _) _) fun _ => ?_
  refine .bind (put_spec hd _ _) fun _ => .bind (put_spec hd _ _) fun _ => .bind (put_spec hd _ _) fun _ => ?_
  refine .bind (check_spec hd hnz _) fun _ => .bind (check_spec hd hnz _) fun _ => .bind (check_spec hd hnz _) fun _ => ?_
  refine .pure fun hc3 hc2 hc1 hpU hpF hpV hfor hq hv3 hv2 hv1 hrs hk hfb hfa hh hpw hg160 hg64 l hl => ?_
  have hl1 : 1 ≤ l := by have := hl.1; unfold kbLane0 at this; omega
  have c2 := hd.char2
  have one2 : (1 : F) + 1 = 0 := c2 1
  obtain ⟨_, h0, hpows⟩ := hpw
  have hp : ∀ b, 1 ≤ b → b < 24 → ∀ l, On kbLane0 l → E d w l (at' pw b) = E d w l (slot bS) ^ b :=
    fun b h1 h2 l hl => (hpows b h1 h2).2.2 l hl
  have emb := fun mask => embed_val hd pw (slot bS) h0 hp mask l hl
  have val : ∀ (v : Lin) (x : Nat → F), Val d w kbLane0 v x → E d w l v = x l := fun v x hv => hv.2.2 l hl
  have gen : ∀ (g : Lin) (k : Nat) (inv : Nat), (Val d w kbLane0 g fun l =>
      E d w l (slot bS + frob k (slot bS)) * E d w l (slot inv)) → (∀ l, On kbLane0 l → E d w l (g + unit) = 0) →
      (E d w l (slot bS) + E d w l (slot bS) ^ 2 ^ k) * E d w l (slot inv) = 1 := by
    intro g k inv hg hc
    have e := hc l hl
    rw [E_add hd, E_unit hd, val _ _ hg, E_add hd, E_frob hd l k _ rfl] at e
    grind
  refine ⟨gen _ 64 bInv64 hg64 hc1, gen _ 160 bInv160 hg160 hc2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpU l hl, hh l hl]
  · rw [hpF l hl, E_add hd, val _ _ hfa, val _ _ hfb, E_add hd, emb]
    rfl
  · intro i hi
    rw [hfor i (List.mem_range.2 hi) l hl, emb]
  · rw [hpV l hl, E_sum hd]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [val _ _ hv1, val _ _ hv2, val _ _ hv3, E_frob hd l 1 _ rfl, E_back hd l aBeta hl.1, E_sum_table hd l 7 rs hrs.1,
      emb, show bT + 0 = bT from rfl]
    rw [S_congr (n := 7) fun i hi => show E d w l (at' rs i) = E d w l (slot (bRc + i)) *
      KVal d w wr l ((reads (rcBits.getD i 0)).map moved) by rw [val _ _ (hrs.2 i hi), (hk.2 i hi).2 l hl]]
    grind
  · have e := hc3 l hl
    rw [E_add hd, E_slotAt hd l bV hl1, E_sum_table hd l 16 q hq.1] at e
    have : (S 16 fun i => E d w l (at' q i)) = S 16 fun i => E d w (l - 1) (slot (bMu + i)) *
        S 47 fun c => if (Piop.KeccakRmfe.PROJECT.getD i 0).testBit c then E d w l (slot (bU + c)) else 0 := by
      refine S_congr fun i hi => ?_
      rw [val _ _ (hq.2 i hi), E_slotAt hd l _ hl1, E_sum hd, List.map_map, sum_filter]
      rfl
    rw [← this]
    grind

/-! ## Lane 31 -/

omit hd

/-- Every row of lane 31's list holds. -/
def EOk (d : Decode F) (w : Seg) (r : Array Row) : Prop := ∀ q ∈ r, q.Holds d 9 w

/-- On a table on which all rows hold that `m` leaves, the rows before `m` hold and `m` returned something with `P`. -/
def ESpec {α : Type} (d : Decode F) (w : Seg) (m : KeccakRows.E α) (P : α → Prop) : Prop :=
  ∀ r : Array Row, EOk d w (m r).2 → EOk d w r ∧ P (m r).1

theorem ESpec.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : ESpec d w (pure a : KeccakRows.E α) P :=
  fun _ ho => ⟨ho, h⟩

theorem ESpec.bind {α β : Type} {m : KeccakRows.E α} {f : α → KeccakRows.E β} {P : α → Prop} {Q : β → Prop}
    (hm : ESpec d w m P) (hf : ∀ a, ESpec d w (f a) fun b => P a → Q b) : ESpec d w (m >>= f) Q := by
  intro r ho
  have h2 := hf (m r).1 (m r).2 ho
  have h1 := hm r h2.1
  exact ⟨h1.1, h2.2 h1.2⟩

theorem ESpec.weaken {α : Type} {m : KeccakRows.E α} {P Q : α → Prop} (h : ESpec d w m P) (hq : ∀ a, P a → Q a) :
    ESpec d w m Q := fun r ho => ⟨(h r ho).1, hq _ (h r ho).2⟩

/-- A fold over a list whose step takes an invariant at the prefix done to one at the prefix one longer. -/
theorem ESpec.foldlM_list {α β : Type} {f : β → α → KeccakRows.E β} (I : List α → β → Prop)
    (h : ∀ pre x acc, ESpec d w (f acc x) fun b => I pre acc → I (pre ++ [x]) b) :
    ∀ (xs pre : List α) init, ESpec d w (xs.foldlM f init) fun b => I pre init → I (pre ++ xs) b
  | [], pre, init => by simp only [List.foldlM_nil, List.append_nil]; exact .pure id
  | x :: xs, pre, init => by
    rw [List.foldlM_cons]
    refine .bind (h pre x init) fun acc => ?_
    refine (ESpec.foldlM_list I h xs (pre ++ [x]) acc).weaken fun b hb h0 hi => ?_
    rw [show pre ++ x :: xs = pre ++ [x] ++ xs by simp]
    exact hb (h0 hi)

/-- The value of a form on lane 31. -/
abbrev V (d : Decode F) (w : Seg) (a : Lin) : F := E d w boundary a

include hd

theorem emul_spec (x y : Lin) : ESpec d w (emul x y) fun v => V d w v = V d w x * V d w y := by
  intro r ho
  refine ⟨fun q hq => ho q (Array.mem_push_of_mem _ hq), ?_⟩
  have e := ho _ Array.mem_push_self boundary (Nat.le_refl _) (show boundary < boundary + 1 by unfold boundary; omega)
  have := hd.char2 (V d w (slot (r.filter fun q => q.a ≠ zero).size))
  change E d w boundary x * E d w boundary y + E d w boundary (slot _) = 0 at e
  change E d w boundary (slot _) = _
  grind

theorem echeck_spec (id : Nat) (v : Lin) : ESpec d w (echeck id v) fun _ => V d w (read id) = V d w v := by
  intro r ho
  refine ⟨fun q hq => ho q (Array.mem_push_of_mem _ hq), ?_⟩
  have e := ho _ Array.mem_push_self boundary (Nat.le_refl _) (show boundary < boundary + 1 by unfold boundary; omega)
  change E d w boundary zero * E d w boundary zero + E d w boundary (read id + v) = 0 at e
  rw [E_zero hd, E_add hd] at e
  have := hd.char2 (V d w v)
  change E d w boundary (read id) = E d w boundary v
  grind

/-- The product of a list's values. -/
def prodV (d : Decode F) (w : Seg) (xs : List Lin) : F := (xs.map (V d w)).foldl (· * ·) 1

theorem eprod_spec (xs : List Lin) : ESpec d w (eprod xs) fun v => V d w v = prodV d w xs := by
  cases xs with
  | nil => exact .pure (E_unit hd boundary)
  | cons x xs =>
    unfold eprod
    refine (ESpec.foldlM_list (d := d) (w := w) (fun pre acc => V d w acc = prodV d w (x :: pre)) (fun pre y acc => ?_)
      xs [] x).weaken fun v h => h (by simp only [prodV, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]; grind)
    refine (emul_spec hd acc y).weaken fun v hv hI => ?_
    rw [hv, hI]
    simp only [prodV, List.map_cons, List.map_append, List.foldl_cons, List.foldl_append, List.map_nil, List.foldl_nil]

omit hd in
theorem ESpec.mapM_at {g : Lin → KeccakRows.E Lin} (f : Lin → F) (hg : ∀ x, ESpec d w (g x) fun y => V d w y = f x) :
    ∀ xs : List Lin, ESpec d w (xs.mapM g) fun ys => ys.length = xs.length ∧ ∀ i, i < xs.length → V d w (at' ys i) = f (at' xs i)
  | [] => by rw [List.mapM_nil]; exact .pure ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs => by
    rw [List.mapM_cons]
    refine .bind (hg x) fun y => .bind (ESpec.mapM_at f hg xs) fun ys => .pure fun hys hy => ⟨by simp [hys.1], fun i hi => ?_⟩
    cases i with
    | zero => exact hy
    | succ i => exact hys.2 i (by simp at hi; omega)

omit hd in
theorem ESpec.forIn_unit {α : Type} {f : α → KeccakRows.E Unit} (P : α → Prop) (hf : ∀ x, ESpec d w (f x) fun _ => P x) :
    ∀ xs : List α, ESpec d w (forIn xs PUnit.unit fun x _ => do f x; Pure.pure (ForInStep.yield PUnit.unit))
      fun _ => ∀ x ∈ xs, P x
  | [] => by rw [List.forIn_nil]; exact .pure fun _ h => by cases h
  | x :: xs => by
    rw [List.forIn_cons]
    simp only [bind_assoc, pure_bind]
    refine .bind (hf x) fun _ => (ESpec.forIn_unit P hf xs).weaken fun _ hxs hx y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hxs y hy

omit hd in
theorem at'_zip_map (a b : List Lin) (g : Lin × Lin → Lin) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    at' ((a.zip b).map g) i = g (at' a i, at' b i) := by
  have hz : i < (a.zip b).length := by simp; omega
  simp only [at', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hz, List.getElem_zip,
    Option.map_some, Option.getD_some, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]

omit hd in
theorem eqT_one (y : F) : eqT [y] 0 = 1 + y ∧ eqT [y] 1 = y := by
  constructor <;> simp [eqT] <;> grind

/-- One halving of a table by `t`: entry `i` is `f(2i) + (f(2i) + f(2i+1)) t`. -/
def halveV (t : F) (f : List F) : List F :=
  (List.range (f.length / 2)).map fun i => f.getD (2 * i) 0 + (f.getD (2 * i) 0 + f.getD (2 * i + 1) 0) * t

omit hd in
theorem ESpec.mapM_eq {α : Type} {g : α → KeccakRows.E Lin} (val : α → F) (hg : ∀ x, ESpec d w (g x) fun y => V d w y = val x) :
    ∀ xs : List α, ESpec d w (xs.mapM g) fun ys => ys.map (V d w) = xs.map val
  | [] => by rw [List.mapM_nil]; exact .pure rfl
  | x :: xs => by
    rw [List.mapM_cons]
    exact .bind (hg x) fun y => .bind (ESpec.mapM_eq val hg xs) fun ys => .pure fun hys hy => by simp [hys, hy]

theorem V_add (a b : Lin) : V d w (a + b) = V d w a + V d w b := E_add hd boundary a b

theorem V_at' (l : List Lin) (i : Nat) : V d w (at' l i) = (l.map (V d w)).getD i 0 := by
  unfold at'
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => exact E_zero hd boundary
  | some v => rfl

omit hd in
theorem at'_append (a b : List Lin) (i : Nat) : at' (a ++ b) i = if i < a.length then at' a i else at' b (i - a.length) := by
  unfold at'
  by_cases h : i < a.length
  · rw [if_pos h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]

theorem ends31_spec :
    ESpec d w ends31 fun _ =>
      let r := fun i => V d w (read (r0 + i))
      let x := fun i => V d w (read (ka 0 (aX + i)))
      (∀ i, i < 16 → V d w (read (ka 16 (bMu + i))) = eqT [r 11, r 12, r 13, r 14] i) ∧
      V d w (read (ka 16 bV)) = V d w (read topValue) +
        (((rcBits.filter fun z => (rc 23).toNat.testBit z).map fun z =>
          prodV d w ((List.range 11).map fun i => place (read (r0 + i)) i z)).foldl (· + ·) 0) ∧
      V d w (read ((pos 0 + 11) * 8)) = ((([(0, 10), (1024, 9), (1536, 6)] : List (Nat × Nat)).map fun bf =>
          prodV d w ((List.range bf.2).map fun i => unit + read (r0 + i) + read (ka 0 (aX + i))) *
          (((List.range 11).drop bf.2).map fun i =>
            V d w (place (read (r0 + i)) i bf.1) * V d w (place (read (ka 0 (aX + i))) i bf.1)).foldl (· * ·) 1).foldl
          (· + ·) 0) * V d w (read (kb 0 bF)) ∧
      V d w (read (kb 12 bF)) = ((List.range 4).foldl (fun f b => halveV (V d w (read ((input + 11 + b) * 8 + 3))) f)
          ((List.range 16).map fun i => V d w (read (kb 11 (bMu + i))))).getD 0 0 * V d w (read inputValue) := by
  unfold ends31
  dsimp only
  let g := fun b => V d w (read (r0 + (11 + b)))
  refine .bind (ESpec.foldlM_list (d := d) (w := w) (fun pre mu => mu.length = 2 ^ pre.length ∧
      ∀ i, i < 2 ^ pre.length → V d w (at' mu i) = eqT (pre.map g) i) (fun pre b mu => ?_) (List.range 4) [] [unit])
    fun mu => ?_
  · refine .bind (ESpec.mapM_eq (fun m => V d w m * g b) (fun m => emul_spec hd m _) mu) fun hi => .pure fun hhi hI => ?_
    obtain ⟨hl, hv⟩ := hI
    have hlen : hi.length = mu.length := by simpa using congrArg List.length hhi
    have vhi : ∀ i, i < mu.length → V d w (at' hi i) = V d w (at' mu i) * g b := fun i hi' => by
      rw [V_at' hd, V_at' hd, hhi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
    have h2 : 2 ^ (pre ++ [b]).length = 2 ^ pre.length + 2 ^ pre.length := by simp [Nat.pow_succ]; omega
    refine ⟨by simp only [List.length_append, List.length_map, List.length_zip, hlen, Nat.min_self, hl, List.length_cons,
      List.length_nil, Nat.pow_succ]; omega, fun i hi' => ?_⟩
    rw [h2] at hi'
    rw [List.map_append, eqT_append, List.length_map, at'_append]
    simp only [List.length_map, List.length_zip, hlen, Nat.min_self, List.map_cons, List.map_nil]
    by_cases e : i < 2 ^ pre.length
    · rw [if_pos (by omega), at'_zip_map _ _ _ _ (by omega) (by omega), Nat.mod_eq_of_lt e, Nat.div_eq_of_lt e]
      show V d w (at' mu i + at' hi i) = _
      rw [V_add hd, hv i e, vhi i (by omega), (eqT_one (g b)).1]
      grind
    · rw [if_neg (by omega), vhi _ (by omega), hv _ (by omega),
        Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), (eqT_one (g b)).2, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
      rw [show i - mu.length = i - 2 ^ pre.length by rw [hl]]
  refine .bind (ESpec.forIn_unit _ (fun i => echeck_spec hd _ _) _) fun _ => ?_
  let gz := fun z => prodV d w ((List.range 11).map fun i => place (read (r0 + i)) i z)
  refine .bind (ESpec.foldlM_list (d := d) (w := w) (fun pre top => V d w top = V d w (read topValue) +
      ((pre.map gz).foldl (· + ·) 0)) (fun pre z top => ?_) _ [] (read topValue)) fun top => ?_
  · refine .bind (eprod_spec hd _) fun p => .pure fun hp hI => ?_
    rw [V_add hd, hI, hp, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    grind
  refine .bind (echeck_spec hd _ _) fun _ => ?_
  let hv := fun (base i : Nat) => V d w (place (read (r0 + i)) i base) * V d w (place (read (ka 0 (aX + i))) i base)
  let wp := fun (bf : Nat × Nat) => prodV d w ((List.range bf.2).map fun i => unit + read (r0 + i) + read (ka 0 (aX + i))) *
    ((((List.range 11).drop bf.2).map (hv bf.1)).foldl (· * ·) 1)
  refine .bind (ESpec.foldlM_list (d := d) (w := w) (fun pre wv => V d w wv = (pre.map wp).foldl (· + ·) 0)
      (fun pre bf wv => ?_) _ [] zero) fun wv => ?_
  · obtain ⟨base, free⟩ := bf
    refine .bind (eprod_spec hd _) fun p0 => ?_
    refine .bind (ESpec.foldlM_list (d := d) (w := w) (fun pre' part => V d w part = V d w p0 * ((pre'.map (hv base)).foldl
        (· * ·) 1)) (fun pre' i part => ?_) _ [] p0) fun part => .pure fun hpart hp0 hI => ?_
    · refine .bind (emul_spec hd _ _) fun e1 => .bind (emul_spec hd _ _) fun e2 => .pure fun he2 he1 hI' => ?_
      rw [he2, he1, hI', List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hv]
      grind
    have e := hpart (by simp only [List.map_nil, List.foldl_nil]; grind)
    simp only [V_add hd, hI, e, hp0, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, List.nil_append, wp]
  refine .bind (emul_spec hd _ _) fun topEnd => ?_
  refine .bind (echeck_spec hd _ _) fun _ => ?_
  let tb := fun b => V d w (read ((input + 11 + b) * 8 + 3))
  let F0 := (List.range 16).map fun i => V d w (read (kb 11 (bMu + i)))
  refine .bind (ESpec.foldlM_list (d := d) (w := w) (fun pre f => f.map (V d w) = pre.foldl (fun g b => halveV (tb b) g) F0)
      (fun pre b f => ?_) _ [] _) fun folded => ?_
  · refine (ESpec.mapM_eq (fun i => V d w (at' f (2 * i)) + (V d w (at' f (2 * i)) + V d w (at' f (2 * i + 1))) * tb b)
      ?_ _).weaken fun f' hf hI => ?_
    · intro i
      exact .bind (emul_spec hd _ _) fun p => .pure fun hp => by simp only [V_add hd, hp, tb]
    rw [hf, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hI]
    unfold halveV
    rw [List.length_map]
    refine List.map_congr_left fun i _ => ?_
    rw [V_at' hd, V_at' hd]
  refine .bind (emul_spec hd _ _) fun factor => ?_
  refine .bind (echeck_spec hd _ _) fun _ => .pure ?_
  intro hcF hfac hfold hcE hte hw hcV htop hfor hmu
  have mu1 := hmu ⟨rfl, fun j hj => by
    obtain rfl : j = 0 := by simpa using hj
    exact E_unit hd boundary⟩
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [hfor i (List.mem_range.2 hi), mu1.2 i (by simpa using hi)]
    rfl
  · rw [hcV, htop (by simp only [List.map_nil, List.foldl_nil]; grind)]
    rfl
  · rw [hcE, hte, hw (E_zero hd boundary)]
    rfl
  · rw [hcF, hfac, V_at' hd, hfold (by simp [F0, List.map_map])]
    rfl

/-! ## The first region, and the constants -/

theorem E_slot (l s : Nat) : E d w l (slot s) = cell d 9 w l s := by
  rw [E_eq]
  have h0 : Limbs.eval d {} = 0 := hd.zero
  simp only [slot, terms, List.foldr_cons, List.foldr_nil, Term.eval, LaneRef.resolve, hd.frob, h0, Nat.pow_zero]
  rw [show cell d 9 w l s ^ 1 = cell d 9 w l s by rw [Semiring.pow_succ, Semiring.pow_zero]; grind]
  grind

/-- **The first region**: the weight of `wiring_spec`, and its row that is layer `l + 1`'s final sum-check check. -/
theorem layerA_spec (hnz : cell d 9 w 0 aNz = 1) :
    Spec d w 0 layerA fun wr => ∀ l, On 0 l →
      let X := fun i => E d w l (slot (aX + i))
      let U := fun i => E d w l (slot (aUX + i))
      (E d w l wr.w = S 25 (fun b => weights X (E d w l (slot aBeta)) b * lanes X U (piSrc b)) ∧
      (∀ i, i < 8 → Own (at' wr.lo i) ∧ E d w l (at' wr.lo i) = eqT [X 0, X 1, X 2] i) ∧
      (∀ i, i < 8 → Own (at' wr.hi i) ∧ E d w l (at' wr.hi i) = eqT [X 3, X 4, X 5] i) ∧
      ∀ b, b < 25 → Own (at' wr.lanes b) ∧ E d w l (at' wr.lanes b) = weights X (E d w l (slot aBeta)) b) ∧
      E d w l (slot aEnd) = E d w l wr.w * E d w (l + (kbLane0 + 1)) (slot bF) := by
  unfold layerA
  refine .bind (wiring_spec hd _ _ _ (fun _ => own_slot _) (fun _ => own_slot _) rfl) fun wr =>
    .bind (mul_spec hd _ _) fun f => .bind (check_spec hd hnz _) fun _ => .pure fun hc hf hw l hl => ⟨hw l hl, ?_⟩
  have e := hc l hl
  have ef := hf.2.2 l hl
  dsimp only at ef
  have es : E d w l (slotAt bF (kbLane0 + 1)) = E d w (l + (kbLane0 + 1)) (slot bF) := by
    have : slotAt bF (kbLane0 + 1) = { terms := [{ slot := bF, lane := .shift (kbLane0 + 1) }] } := rfl
    rw [this, E_eq, E_eq]
    simp only [slot, terms, List.foldr_cons, List.foldr_nil, Term.eval, LaneRef.resolve]
    rw [show ((l : Int) + ((kbLane0 : Int) + 1)).toNat = l + (kbLane0 + 1) by omega]
  rw [E_add hd, ef, es] at e
  have := hd.char2 (E d w l (slot aEnd))
  grind

/-- **The constants**: the switch of the checks is one, and the round-constant slots of layer `l` hold the bits of the
round constant of layer `l + 1` (none after the last). -/
theorem constants_spec (h : ∀ q ∈ constants, q.Holds d 9 w) :
    cell d 9 w 0 aNz = 1 ∧ ∀ l, l < layers → ∀ i, i < 7 → E d w (kbLane0 + l) (slot (bRc + i)) =
      if l < 11 ∧ (rc (22 - l)).toNat.testBit (rcBits.getD i 0) then 1 else 0 := by
  have z0 : ∀ l, E d w l ({} : Lin) = 0 := E_zero hd
  refine ⟨?_, fun l hl i hi => ?_⟩
  · have e := h _ List.mem_cons_self 0 (Nat.le_refl _) (by decide)
    change E d w 0 {} * E d w 0 {} + E d w 0 (slot aNz + unit) = 0 at e
    rw [z0, E_add hd, E_unit hd, E_slot hd] at e
    have := hd.char2 (cell d 9 w 0 aNz)
    grind
  · have mem : ({ start := kbLane0 + l, count := 1, c := slot (bRc + i) + (if l < 11 ∧ (rc (22 - l)).toNat.testBit
        (rcBits.getD i 0) then unit else zero) } : Row) ∈ constants :=
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩)
    have e := h _ mem (kbLane0 + l) (Nat.le_refl _) (show kbLane0 + l < kbLane0 + l + 1 by omega)
    change E d w _ {} * E d w _ {} + E d w _ (slot (bRc + i) + _) = 0 at e
    rw [z0, E_add hd] at e
    have := hd.char2 (E d w (kbLane0 + l) (slot (bRc + i)))
    split at e
    · rw [E_unit hd] at e; rw [if_pos (by assumption)]; grind
    · rw [E_zero hd] at e; rw [if_neg (by assumption)]; grind

#assert_std_axioms mul_spec copy_spec put_spec check_spec eq3_spec eq25_spec karatsuba_spec rot_split E_frob E_shift wiring_spec
  powers_spec horner_spec embed_val readBit_spec constantWeights_spec layerB_spec emul_spec echeck_spec
  eprod_spec ends31_spec E_slot layerA_spec constants_spec

end Dsig.Sheetpan.KeccakRowsSound
