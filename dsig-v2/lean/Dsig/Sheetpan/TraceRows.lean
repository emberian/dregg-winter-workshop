import Dsig.Sheetpan.GatesSound
import Dsig.Compiler.Trace

/-!
# `Dsig.Sheetpan.TraceRows`: a straight-line program as rows over the slots of `main`

`Dsig.Compiler.Trace` turns a compiled verifier definition into a program of
inputs, products and sums. `rowsOf` writes it as `Dsig.Sheetpan.Gates` rows:

* each register has a form (`Form`): a list of slots and whether the constant
  one is added, its value the sum (`fval`);
* an input is the slot the caller lays it out in (`inp`), the constants are
  forms with no slot;
* a sum is the concatenation of its operands' forms (no row), until the form
  would have more than `maxT` slots: then one `gate 0 0 f dst` writes it to a
  fresh slot `dst`;
* a product is one `gate fa fb 0 dst` row into a fresh slot; a difference is
  a sum (characteristic two); `frob j a` is `j` squaring rows.

Fresh slots are `n0, n0 + 1, ...`; the row count is the number of products
plus the sums written out (`rowsOf_rows`, `rowsOf_next`).

`rows_spec`: on any table on which the rows hold, with each input's slot
holding the input's value, every register's form is the value replaying the
program gives that register. Over any commutative ring of characteristic two
with a lawful word reading (`Decode.Lawful`) that reads `(1, 0, 0, 0, 0)` as
one; the slot allocation needs no hypothesis (distinct fresh slots are what
make the rows satisfiable, not what makes them sound).
-/

namespace Dsig.Sheetpan.TraceRows

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates Dsig.Sheetpan.GatesSound
open Dsig.Compiler.Trace

set_option autoImplicit false

/-- A register's value as slots of `main` and the constant one. -/
abbrev Form := List Nat × Bool

def Form.zero : Form := ([], false)

/-- The form as a `Gates` form. -/
def Form.sl (f : Form) : SL := (f.1.map Ex.lit, if f.2 then Gates.one else {})

/-- The sum of two forms (the constants add in characteristic two). -/
def addForm (a b : Form) : Form := (a.1 ++ b.1, a.2 != b.2)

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
  | _ => ([inp l], false)

/-- The rows so far, each register's form, and the next fresh slot. -/
structure RSt where
  forms : Array Form
  rows : Array TRow
  next : Nat

/-- `j` squarings of `f`, one row and one fresh slot each, from slot `next`. -/
def sqRows (rows : Array TRow) (next : Nat) (f : Form) : Nat → Array TRow × Nat × Form
  | 0 => (rows, next, f)
  | j + 1 => sqRows (rows.push (gate f.sl f.sl (sl []) next)) (next + 1) ([next], false) j

/-- The rows of a sum (or difference) of registers `a` and `b`. -/
def sumRow (maxT : Nat) (st : RSt) (a b : Nat) : RSt :=
  let f := addForm (st.forms.getD a Form.zero) (st.forms.getD b Form.zero)
  if f.1.length ≤ maxT then { st with forms := st.forms.push f }
  else ⟨st.forms.push ([st.next], false), st.rows.push (gate (sl []) (sl []) f.sl st.next), st.next + 1⟩

/-- One step's rows. A difference is a sum (characteristic two). -/
def stepRow (inp : Leaf → Nat) (maxT : Nat) (st : RSt) : Step → RSt
  | .leaf l => { st with forms := st.forms.push (leafForm inp l) }
  | .op .mul a b =>
    ⟨st.forms.push ([st.next], false),
      st.rows.push (gate (st.forms.getD a Form.zero).sl (st.forms.getD b Form.zero).sl (sl []) st.next),
      st.next + 1⟩
  | .op .add a b => sumRow maxT st a b
  | .op .sub a b => sumRow maxT st a b
  | .frob j a =>
    let q := sqRows st.rows st.next (st.forms.getD a Form.zero) j
    ⟨st.forms.push q.2.2, q.1, q.2.1⟩

/-- The rows of a program, fresh slots from `n0`. -/
def rowsOf (inp : Leaf → Nat) (maxT n0 : Nat) (p : Array Step) : RSt :=
  p.foldl (stepRow inp maxT) ⟨#[], #[], n0⟩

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

/-- The sum of a list of slots. -/
def slotSum (xs : List Nat) : F := xs.foldr (fun i acc => X d w i + acc) 0

/-- A form's value. -/
def fval (f : Form) : F := slotSum d w f.1 + if f.2 then 1 else 0

/-- A program's register values, in `F`'s own operations. -/
def vals (I : Interp F) (p : Array Step) : Array F := @replay F (lawful F) I p

variable {d w}

theorem slotSum_append (xs ys : List Nat) : slotSum d w (xs ++ ys) = slotSum d w xs + slotSum d w ys := by
  induction xs with
  | nil => simp [slotSum]; grind
  | cons x xs ih => simp only [List.cons_append, slotSum, List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem sl_val (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (ps : List Nat) (f : Form) :
    val d w ps f.sl = fval d w f := by
  obtain ⟨xs, c⟩ := f
  rw [Form.sl, val_split, fval]
  congr 1
  · induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, slotSum] at ih ⊢; rw [ih]; rfl
  · cases c
    · exact T_zero hd
    · exact hone

theorem addForm_val (hd : d.Lawful) (a b : Form) : fval d w (addForm a b) = fval d w a + fval d w b := by
  obtain ⟨xs, c⟩ := a
  obtain ⟨ys, c'⟩ := b
  simp only [addForm, fval, slotSum_append]
  have := hd.char2 (1 : F)
  cases c <;> cases c' <;> simp <;> grind

theorem fval_zero : fval d w Form.zero = 0 := by
  unfold fval Form.zero slotSum; simp only [List.foldr_nil]; grind

theorem fval_slot (n : Nat) : fval d w ([n], false) = X d w n := by
  unfold fval slotSum; simp only [List.foldr_cons, List.foldr_nil]; grind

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

theorem sqRows_spec (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) : ∀ (j : Nat) (rows : Array TRow) (next : Nat)
    (f : Form), (∀ x ∈ rows.toList, x ∈ (sqRows rows next f j).1.toList) ∧
      ∀ R : List TRow, (∀ x ∈ (sqRows rows next f j).1.toList, x ∈ R) → AllHold (d := d) (w := w) (ps := ps) R →
        fval d w (sqRows rows next f j).2.2 = @Dsig.BinField.sqIter F (lawful F).toCommRingOps (fval d w f) j
  | 0, _, _, _ => ⟨fun _ h => h, fun _ _ _ => rfl⟩
  | j + 1, rows, next, f => by
    obtain ⟨ih1, ih2⟩ := sqRows_spec hd hone j (rows.push (gate f.sl f.sl (sl []) next)) (next + 1) ([next], false)
    refine ⟨fun x h => ih1 x (by simp [h]), fun R hR hA => ?_⟩
    have hrow := gate_spec (ps := ps) hd f.sl f.sl (sl []) next
      (hA _ (hR _ (ih1 _ (by simp only [Array.toList_push, List.mem_append, List.mem_singleton, or_true]))))
    rw [sqRows, ih2 R hR hA, fval_slot, hrow, val_nil hd, sl_val hd hone]
    show _ = @Dsig.BinField.sqIter F (lawful F).toCommRingOps (fval d w f * fval d w f) j
    congr 1
    grind

variable (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT : Nat) (I : Interp F)
  (hin : ∀ l, isInput l = true → X d w (inp l) = @Leaf.eval F (lawful F) I l)
include hd hone hin

omit hd hone in
theorem leafForm_val (l : Leaf) : fval d w (leafForm inp l) = @Leaf.eval F (lawful F) I l := by
  cases l with
  | zero => exact fval_zero
  | one => unfold leafForm fval slotSum; simp only [List.foldr_nil]; show _ = (1 : F); grind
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
    have hrow := gate_spec (ps := ps) hd (sl []) (sl [])
      (addForm (st.forms.getD a Form.zero) (st.forms.getD b Form.zero)).sl st.next
      (hA _ (hR _ (by simp only [Array.toList_push, List.mem_append, List.mem_singleton, or_true])))
    rw [fval_slot, hrow, val_nil hd, sl_val hd hone, addForm_val hd,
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
      have hrow := gate_spec (ps := ps) hd (st.forms.getD a Form.zero).sl (st.forms.getD b Form.zero).sl (sl [])
        st.next (hA _ (hR _ (by simp only [Array.toList_push, List.mem_append, List.mem_singleton, or_true])))
      rw [fval_slot, hrow, val_nil hd, sl_val hd hone, sl_val hd hone,
        old R (fun x h => hR x (by simp [h])) hA, old R (fun x h => hR x (by simp [h])) hA]
      show _ = _ * _
      grind
  | frob j a =>
    obtain ⟨h1, h2⟩ := sqRows_spec ps hd hone j st.rows st.next (st.forms.getD a Form.zero)
    exact good_push ps st vs _ _ _ _ hg h1 (fun R hR hA => by
      rw [h2 R hR hA, old R (fun x h => hR x (h1 x h)) hA]; rfl)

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

#assert_std_axioms rows_spec

end Dsig.Sheetpan.TraceRows
