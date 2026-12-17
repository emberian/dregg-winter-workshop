import Dsig.Sheetpan.GatesSound
import Dsig.Compiler.Trace

/-!
# `Dsig.Sheetpan.TraceRows`: a straight-line program as rows over the slots of `main`

`Dsig.Compiler.Trace` turns a compiled verifier definition into a program of
inputs, products, sums and Frobenius powers. `rowsOf` writes it as rows over
the slots of `main`, in the form of `Dsig.Sheetpan.Gates` (`dst = a * b + c`,
lane 0, every term a whole slot), with terms that may read a slot under
Frobenius squarings (`Term.frob`):

* each register has a form (`Form`): a list of terms, each a slot and a number
  `k` of squarings, and whether the constant one is added; its value is
  `Σ X(s)^(2^k) (+ 1)` (`fval`);
* an input is the slot the caller lays it out in (`inp`), the constants are
  forms with no slot;
* a sum is the concatenation of its operands' forms (no row), until the form
  would have more than `maxT` terms: then one row `0 · 0 + f + dst = 0`
  writes it to a fresh slot `dst` (`fgate`);
* a product is one row `fa · fb + dst = 0` into a fresh slot; a difference is
  a sum (characteristic two);
* `frob j a` is no row at all: `a`'s form with `j` more squarings on every
  term (`Form.frobBy`), which is the same value because `x ↦ x^(2^j)` is a
  ring map in characteristic two (`fval_frobBy`).

Fresh slots are `n0, n0 + 1, ...`; the row count is the number of products
plus the sums written out. `checkRows st regs` adds one row `0 · 0 + f = 0`
per asserted register (`fcheck`).

`rows_spec`: on any table on which the rows hold, with each input's slot
holding the input's value, every register's form is the value replaying the
program gives that register. `checkRows_spec`: on any table on which the
check rows hold, every asserted register's form is zero; with `rows_spec`,
every asserted register replays to zero (`asserts_zero`). Over any
commutative ring of characteristic two with a lawful word reading
(`Decode.Lawful`) that reads `(1, 0, 0, 0, 0)` as one; the slot allocation
needs no hypothesis (distinct fresh slots are what make the rows
satisfiable, not what makes them sound).
-/

namespace Dsig.Sheetpan.TraceRows

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates Dsig.Sheetpan.GatesSound
open Dsig.Compiler.Trace

set_option autoImplicit false

/-- A register's value as terms of `main` (a slot and its squarings) and the constant one. -/
abbrev Form := List (Nat × Nat) × Bool

def Form.zero : Form := ([], false)

/-- Slot `s` of `main` under `k` squarings. -/
def fT (s k : Nat) : TTerm := { slot := .lit (s % 512), frob := .lit k, lane := .fixed (.lit (s / 512)) }

/-- The form as a row's affine form, in canonical order. -/
def Form.lin (f : Form) : TLin :=
  { terms := f.1.map (fun p => fT p.1 p.2), const := if f.2 then Gates.one else {}, sort := true }

/-- The sum of two forms (the constants add in characteristic two). -/
def addForm (a b : Form) : Form := (a.1 ++ b.1, a.2 != b.2)

/-- `j` more squarings on every term: the form of `x ^ (2 ^ j)`. -/
def Form.frobBy (j : Nat) (f : Form) : Form := (f.1.map fun p => (p.1, p.2 + j), f.2)

/-- `a · b + c + dst = 0`: slot `dst` is `a · b + c` (`Gates.gate` with squared terms). -/
def fgate (a b c : Form) (dst : Nat) : TRow :=
  { start := 0, count := 1, a := a.lin, b := b.lin, c := (addForm c ([(dst, 0)], false)).lin,
    dst := some (.lit c.1.length) }

/-- `a · b + c = 0`. -/
def fcheck (a b c : Form) : TRow := { start := 0, count := 1, a := a.lin, b := b.lin, c := c.lin }

/-- An input that sits in a slot (every leaf but the constants zero and one). -/
def isInput : Leaf → Bool
  | .zero => false
  | .one => false
  | _ => true

/-- The form of a leaf: a constant, or the slot `inp l` of an input. -/
def leafForm (inp : Leaf → Nat) (l : Leaf) : Form :=
  match l with
  | .zero => ([], false)
  | .one => ([], true)
  | _ => ([(inp l, 0)], false)

/-- The rows so far, each register's form, and the next fresh slot. -/
structure RSt where
  forms : Array Form
  rows : Array TRow
  next : Nat

/-- The rows of a sum (or difference) of registers `a` and `b`. -/
def sumRow (maxT : Nat) (st : RSt) (a b : Nat) : RSt :=
  let f := addForm (st.forms.getD a Form.zero) (st.forms.getD b Form.zero)
  if f.1.length ≤ maxT then { st with forms := st.forms.push f }
  else ⟨st.forms.push ([(st.next, 0)], false), st.rows.push (fgate Form.zero Form.zero f st.next), st.next + 1⟩

/-- One step's rows. A difference is a sum (characteristic two); a Frobenius power is no row. -/
def stepRow (inp : Leaf → Nat) (maxT : Nat) (st : RSt) : Step → RSt
  | .leaf l => { st with forms := st.forms.push (leafForm inp l) }
  | .op .mul a b =>
    ⟨st.forms.push ([(st.next, 0)], false),
      st.rows.push (fgate (st.forms.getD a Form.zero) (st.forms.getD b Form.zero) Form.zero st.next),
      st.next + 1⟩
  | .op .add a b => sumRow maxT st a b
  | .op .sub a b => sumRow maxT st a b
  | .frob j a => { st with forms := st.forms.push ((st.forms.getD a Form.zero).frobBy j) }

/-- The rows of a program, fresh slots from `n0`. -/
def rowsOf (inp : Leaf → Nat) (maxT n0 : Nat) (p : Array Step) : RSt :=
  p.foldl (stepRow inp maxT) ⟨#[], #[], n0⟩

/-- One check row per asserted register: its form is zero. -/
def checkRows (st : RSt) (regs : List Nat) : Array TRow :=
  (regs.map fun r => fcheck Form.zero Form.zero (st.forms.getD r Form.zero)).toArray

/-! ## Values -/

/-- The ring operations of `F` as the `CommRingOps` the programs are replayed in. -/
@[reducible] def lawful (F : Type) [CommRing F] : Dsig.Piop.LawfulCommRing F where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  sub := (· - ·)
  add_assoc := by intros; grind
  add_comm := by intros; grind
  zero_add := by intros; grind
  add_zero := by intros; grind
  add_left_neg := by intros; grind
  sub_eq_add_neg := by intros; grind
  mul_assoc := by intros; grind
  mul_comm := by intros; grind
  one_mul := by intros; grind
  mul_one := by intros; grind
  left_distrib := by intros; grind
  right_distrib := by intros; grind

variable {F : Type} [CommRing F] (d : Decode F) (w : Seg)

/-- The sum of a list of terms. -/
def termSum (xs : List (Nat × Nat)) : F := xs.foldr (fun p acc => X d w p.1 ^ (2 ^ p.2) + acc) 0

/-- A form's value. -/
def fval (f : Form) : F := termSum d w f.1 + if f.2 then 1 else 0

/-- A program's register values, in `F`'s own operations. -/
def vals (I : Interp F) (p : Array Step) : Array F := @replay F (lawful F) I p

/-- The leaves read from the slots `inp` lays them out in: the interpretation under which the
    input hypothesis of `rows_spec` holds by construction (`slotInterp_in`). -/
def slotInterp (inp : Leaf → Nat) : Interp F :=
  ⟨fun i => X d w (inp (.coord i)), fun tag e i => X d w (inp (.recv tag e i)),
    fun e => X d w (inp (.draw e)), fun k a b => X d w (inp (.cst k a b))⟩

theorem slotInterp_in (inp : Leaf → Nat) :
    ∀ l, isInput l = true → X d w (inp l) = @Leaf.eval F (lawful F) (slotInterp d w inp) l := by
  intro l hl; cases l <;> first | rfl | cases hl

variable {d w}

theorem termSum_append (xs ys : List (Nat × Nat)) :
    termSum d w (xs ++ ys) = termSum d w xs + termSum d w ys := by
  induction xs with
  | nil => simp [termSum]; grind
  | cons x xs ih => simp only [List.cons_append, termSum, List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem pow_add' (x : F) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, Semiring.pow_zero]; grind
  | n + 1 => by rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, pow_add' x m n]; grind

theorem pow_two_pow_succ (x : F) (k : Nat) : x ^ (2 ^ (k + 1)) = x ^ (2 ^ k) * x ^ (2 ^ k) := by
  rw [Nat.pow_succ, Nat.mul_two, pow_add']

/-- `fT s k` reads `X(s)^(2^k)`. -/
theorem fT_eval (hd : d.Lawful) (ps : List Nat) (s k : Nat) :
    Term.eval d 9 w 0 ((fT s k).inst ps []) = X d w s ^ (2 ^ k) := by
  simp only [fT, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, Ex.eval, X, Option.map]

theorem lin_val (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (ps : List Nat) (f : Form) :
    Lin.eval d 9 w 0 (f.lin.inst ps []) = fval d w f := by
  obtain ⟨xs, c⟩ := f
  simp only [Form.lin, TLin.inst, ite_true]
  rw [Lin.eval_canon d hd, fval]
  have hc : Limbs.eval d (if c = true then Gates.one else {}) = if c = true then 1 else 0 := by
    cases c
    · exact hd.zero
    · exact hone
  induction xs with
  | nil => simp only [List.map_nil, Lin.eval, List.foldr_nil, termSum, hc]; grind
  | cons x xs ih =>
    simp only [Lin.eval, List.map_cons, List.foldr_cons, termSum] at ih ⊢
    rw [ih, fT_eval hd]; grind

theorem addForm_val (hd : d.Lawful) (a b : Form) : fval d w (addForm a b) = fval d w a + fval d w b := by
  obtain ⟨xs, c⟩ := a
  obtain ⟨ys, c'⟩ := b
  simp only [addForm, fval, termSum_append]
  have := hd.char2 (1 : F)
  cases c <;> cases c' <;> simp <;> grind

theorem fval_zero : fval d w Form.zero = 0 := by
  unfold fval Form.zero termSum; simp only [List.foldr_nil]; grind

theorem fval_slot (n : Nat) : fval d w ([(n, 0)], false) = X d w n := by
  unfold fval termSum; simp only [List.foldr_cons, List.foldr_nil, Nat.pow_zero]
  rw [Semiring.pow_one]; grind

/-- One more squaring on every term squares the value. -/
theorem fval_frob1 (hd : d.Lawful) (f : Form) : fval d w (f.frobBy 1) = fval d w f * fval d w f := by
  obtain ⟨xs, c⟩ := f
  simp only [Form.frobBy, fval]
  have hc : ((if c = true then 1 else 0 : F)) = (if c = true then 1 else 0) * (if c = true then 1 else 0) := by
    cases c <;> simp <;> grind
  suffices h : ∀ (xs : List (Nat × Nat)) (e : F),
      termSum d w (xs.map fun p => (p.1, p.2 + 1)) + e * e = (termSum d w xs + e) * (termSum d w xs + e) by
    have e := h xs (if c = true then 1 else 0)
    rw [← hc] at e; exact e
  intro xs
  induction xs with
  | nil => intro e; simp only [List.map_nil, termSum, List.foldr_nil]; grind
  | cons x xs ih =>
    intro e
    have h1 := ih (X d w x.1 ^ 2 ^ x.2 + e)
    simp only [List.map_cons, termSum, List.foldr_cons] at h1 ⊢
    rw [pow_two_pow_succ]
    have := hd.char2 (X d w x.1 ^ 2 ^ x.2 * e)
    grind

/-- **A Frobenius power is the form with more squarings.** -/
theorem fval_frobBy (hd : d.Lawful) : ∀ (j : Nat) (f : Form),
    fval d w (f.frobBy j) = @Dsig.BinField.sqIter F (lawful F).toCommRingOps (fval d w f) j
  | 0, f => by simp [Form.frobBy, Dsig.BinField.sqIter]
  | j + 1, f => by
    have e : f.frobBy (j + 1) = (f.frobBy 1).frobBy j := by
      simp only [Form.frobBy, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1 j]
    rw [e, fval_frobBy hd j, fval_frob1 hd]; rfl

/-- A satisfied `fgate` defines its destination. -/
theorem fgate_spec (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (ps : List Nat) (a b c : Form) (dst : Nat)
    (h : ((fgate a b c dst).inst ps []).Holds d 9 w) :
    X d w dst = fval d w a * fval d w b + fval d w c := by
  have row := h 0 (by simp [fgate, TRow.inst]) (by simp [fgate, TRow.inst])
  simp only [fgate, TRow.inst, lin_val hd hone, addForm_val hd, fval_slot] at row
  have := hd.char2 (fval d w a * fval d w b + fval d w c)
  grind

/-- A satisfied `fcheck`. -/
theorem fcheck_spec (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (ps : List Nat) (a b c : Form)
    (h : ((fcheck a b c).inst ps []).Holds d 9 w) :
    fval d w a * fval d w b + fval d w c = 0 := by
  have row := h 0 (by simp [fcheck, TRow.inst]) (by simp [fcheck, TRow.inst])
  simpa only [fcheck, TRow.inst, lin_val hd hone] using row

/-! ## Soundness -/

variable (ps : List Nat)

/-- The forms of `st` are the values `vs` on any table where a superset of its rows holds. -/
def Good (st : RSt) (vs : Array F) : Prop :=
  st.forms.size = vs.size ∧ ∀ R : List TRow, (∀ x ∈ st.rows.toList, x ∈ R) → AllHold (d := d) (w := w) (ps := ps) R →
    ∀ r, fval d w (st.forms.getD r Form.zero) = vs.getD r 0

theorem getD_push {α : Type} (xs : Array α) (x : α) (r : Nat) (dflt : α) :
    (xs.push x).getD r dflt = if r = xs.size then x else xs.getD r dflt := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem good_push (st : RSt) (vs : Array F) (f : Form) (v : F) (rows : Array TRow) (next : Nat)
    (hg : Good (d := d) (w := w) ps st vs) (hrows : ∀ x ∈ st.rows.toList, x ∈ rows.toList)
    (hv : ∀ R : List TRow, (∀ x ∈ rows.toList, x ∈ R) → AllHold (d := d) (w := w) (ps := ps) R → fval d w f = v) :
    Good (d := d) (w := w) ps ⟨st.forms.push f, rows, next⟩ (vs.push v) := by
  refine ⟨by simp [hg.1], fun R hR hA r => ?_⟩
  rw [getD_push, getD_push, ← hg.1]
  split
  · exact hv R hR hA
  · exact hg.2 R (fun x hx => hR x (hrows x hx)) hA r

variable (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT : Nat) (I : Interp F)
  (hin : ∀ l, isInput l = true → X d w (inp l) = @Leaf.eval F (lawful F) I l)
include hd hone hin

omit hd hone in
theorem leafForm_val (l : Leaf) : fval d w (leafForm inp l) = @Leaf.eval F (lawful F) I l := by
  cases l with
  | zero => exact fval_zero
  | one => unfold leafForm fval termSum; simp only [List.foldr_nil]; show _ = (1 : F); grind
  | coord i => simp only [leafForm]; rw [fval_slot, hin _ rfl]
  | recv tag e i => simp only [leafForm]; rw [fval_slot, hin _ rfl]
  | draw e => simp only [leafForm]; rw [fval_slot, hin _ rfl]
  | cst k a b => simp only [leafForm]; rw [fval_slot, hin _ rfl]

omit hin in
theorem sumRow_good (st : RSt) (vs : Array F) (a b : Nat) (v : F) (hg : Good (d := d) (w := w) ps st vs)
    (hv : v = vs.getD a 0 + vs.getD b 0) : Good (d := d) (w := w) ps (sumRow maxT st a b) (vs.push v) := by
  have old : ∀ R : List TRow, (∀ x ∈ st.rows.toList, x ∈ R) → AllHold (d := d) (w := w) (ps := ps) R →
      ∀ r, fval d w (st.forms.getD r Form.zero) = vs.getD r 0 := hg.2
  subst hv
  simp only [sumRow]
  split
  · exact good_push ps st vs _ _ st.rows st.next hg (fun _ h => h) (fun R hR hA => by
      rw [addForm_val hd, old R hR hA, old R hR hA])
  · refine good_push ps st vs _ _ _ _ hg (fun x h => by simp [h]) (fun R hR hA => ?_)
    have hrow := fgate_spec hd hone ps Form.zero Form.zero
      (addForm (st.forms.getD a Form.zero) (st.forms.getD b Form.zero)) st.next
      (hA _ (hR _ (by simp only [Array.toList_push, List.mem_append, List.mem_singleton, or_true])))
    rw [fval_slot, hrow, fval_zero, addForm_val hd,
      old R (fun x h => hR x (by simp [h])) hA, old R (fun x h => hR x (by simp [h])) hA]
    grind

theorem step_good (st : RSt) (vs : Array F) (s : Step) (hg : Good (d := d) (w := w) ps st vs) :
    Good (d := d) (w := w) ps (stepRow inp maxT st s) (vs.push (@Step.eval F (lawful F) I vs s)) := by
  have old : ∀ R : List TRow, (∀ x ∈ st.rows.toList, x ∈ R) → AllHold (d := d) (w := w) (ps := ps) R →
      ∀ r, fval d w (st.forms.getD r Form.zero) = vs.getD r 0 := hg.2
  cases s with
  | leaf l =>
    exact good_push ps st vs _ _ st.rows st.next hg (fun _ h => h)
      (fun _ _ _ => leafForm_val inp I hin l)
  | op o a b =>
    cases o with
    | add => exact sumRow_good ps hd hone maxT st vs a b _ hg rfl
    | sub =>
      refine sumRow_good ps hd hone maxT st vs a b _ hg ?_
      show vs.getD a 0 - vs.getD b 0 = _
      have := hd.char2 (vs.getD b 0)
      grind
    | mul =>
      refine good_push ps st vs _ _ _ _ hg (fun x h => by simp [h]) (fun R hR hA => ?_)
      have hrow := fgate_spec hd hone ps (st.forms.getD a Form.zero) (st.forms.getD b Form.zero) Form.zero
        st.next (hA _ (hR _ (by simp only [Array.toList_push, List.mem_append, List.mem_singleton, or_true])))
      rw [fval_slot, hrow, fval_zero, old R (fun x h => hR x (by simp [h])) hA,
        old R (fun x h => hR x (by simp [h])) hA]
      show _ = _ * _
      grind
  | frob j a =>
    exact good_push ps st vs _ _ st.rows st.next hg (fun _ h => h) (fun R hR hA => by
      rw [fval_frobBy hd, old R hR hA]; rfl)

theorem foldl_good : ∀ (L : List Step) (st : RSt) (vs : Array F), Good (d := d) (w := w) ps st vs →
    Good (d := d) (w := w) ps (L.foldl (stepRow inp maxT) st)
      (L.foldl (fun vs s => vs.push (@Step.eval F (lawful F) I vs s)) vs)
  | [], _, _, h => h
  | s :: L, st, vs, h => foldl_good L _ _ (step_good ps hd hone inp maxT I hin st vs s h)

/-- **The rows compute the program.** On a table on which every row of `rowsOf inp maxT n0 p`
    holds and the slot `inp l` of each input holds its value under `I`, the form of every register
    is the value replaying `p` gives it. Hypotheses: `Decode.Lawful` and `d.ext 1 0 0 0 0 = 1` (the
    `BinExt320` reading of words), `hin` (the caller lays the inputs out). -/
theorem rows_spec (n0 : Nat) (p : Array Step)
    (h : AllHold (d := d) (w := w) (ps := ps) (rowsOf inp maxT n0 p).rows.toList) (r : Nat) :
    fval d w ((rowsOf inp maxT n0 p).forms.getD r Form.zero) = (vals I p).getD r 0 := by
  have g0 : Good (d := d) (w := w) ps ⟨#[], #[], n0⟩ (#[] : Array F) :=
    ⟨rfl, fun _ _ _ _ => by simp [fval_zero]⟩
  have g := foldl_good ps hd hone inp maxT I hin p.toList _ _ g0
  rw [Array.foldl_toList, Array.foldl_toList] at g
  exact g.2 _ (fun _ hx => hx) h r

omit hin in
/-- **Check rows.** On a table on which `checkRows st regs` holds, every asserted register's form
    is zero. -/
theorem checkRows_spec (st : RSt) (regs : List Nat)
    (h : AllHold (d := d) (w := w) (ps := ps) (checkRows st regs).toList) :
    ∀ r ∈ regs, fval d w (st.forms.getD r Form.zero) = 0 := by
  intro r hr
  have hrow := fcheck_spec hd hone ps Form.zero Form.zero _
    (h _ (by simp only [checkRows, List.toList_toArray, List.mem_map]; exact ⟨r, hr, rfl⟩))
  rw [fval_zero] at hrow
  grind

/-- **The asserted registers replay to zero.** On a table on which the rows of `rowsOf inp maxT n0
    p` and its check rows for `regs` hold and each input's slot holds its value under `I`, every
    register in `regs` replays to zero: the model's `assertZero` conditions hold at `I`. Hypotheses
    as `rows_spec`. -/
theorem asserts_zero (n0 : Nat) (p : Array Step) (regs : List Nat)
    (h : AllHold (d := d) (w := w) (ps := ps) (rowsOf inp maxT n0 p).rows.toList)
    (hc : AllHold (d := d) (w := w) (ps := ps) (checkRows (rowsOf inp maxT n0 p) regs).toList) :
    ∀ r ∈ regs, (vals I p).getD r 0 = 0 := fun r hr =>
  (rows_spec ps hd hone inp maxT I hin n0 p h r).symm.trans (checkRows_spec ps hd hone _ regs hc r hr)

end Dsig.Sheetpan.TraceRows

namespace Dsig.Sheetpan.TraceRows

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates Dsig.Sheetpan.GatesSound Dsig.Compiler.Trace

set_option autoImplicit false

section slots

variable {F : Type} [CommRing F] {d : Decode F} {w : Seg} (ps : List Nat) (hd : d.Lawful)
  (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat)
include hd hone

/-- `rows_spec` with the leaves read from their slots. -/
theorem rows_slots (p : Array Step)
    (h : AllHold (d := d) (w := w) (ps := ps) (rowsOf inp maxT n0 p).rows.toList) (r : Nat) :
    fval d w ((rowsOf inp maxT n0 p).forms.getD r Form.zero) = (vals (slotInterp d w inp) p).getD r 0 :=
  rows_spec ps hd hone inp maxT _ (slotInterp_in d w inp) n0 p h r

/-- `asserts_zero` with the leaves read from their slots. -/
theorem asserts_slots (p : Array Step) (regs : List Nat)
    (h : AllHold (d := d) (w := w) (ps := ps) (rowsOf inp maxT n0 p).rows.toList)
    (hc : AllHold (d := d) (w := w) (ps := ps) (checkRows (rowsOf inp maxT n0 p) regs).toList) :
    ∀ r ∈ regs, (vals (slotInterp d w inp) p).getD r 0 = 0 :=
  asserts_zero ps hd hone inp maxT _ (slotInterp_in d w inp) n0 p regs h hc

end slots

#assert_std_axioms rows_spec checkRows_spec asserts_zero fval_frobBy rows_slots asserts_slots

end Dsig.Sheetpan.TraceRows
