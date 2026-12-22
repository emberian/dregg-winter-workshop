import PanZk.Zkvm.TransparentVm
import PanZk.Zkvm.BinExtVole
import Dsig.Sheetpan.Gen
import Dsig.Sheetpan.RegionSem
import Dsig.Tactics.StdAxioms

/-! # A transparent verifier program as rows of a `dsig-sheetpan` key

`TransparentRun.VOp` programs are verifiers written against a child's
duplex streams (`TransparentVm`). A SemVM book runs one as a compiled
region; this file runs one inside a `dsig-sheetpan` recursion step
instead, as a `Dsig.Sheetpan` piece: rows `A * B + C = 0` over the cells
of one scalar region, cell `c` being slot `c % 64` of lane `c / 64`.

* `lower prog` walks the program once. Every value is an affine form over
  cells (`Aff`). An input is a fresh cell. A constant is a form without
  cells. An affine step adds forms, scaling a form by a constant other than
  `0` and `1` through a row that defines a fresh cell, and a form of more
  than `maxTerms` cells is put in a fresh cell by a row of its own. A
  product of two forms with cells is a row defining a fresh cell. A check
  that a value is zero is a row with its form as `C`. A check that a stream
  word is a public word is kept for the schedule.
* `region prog` is the region of those rows and `tmpl prog` the template
  `lake exe transparent-sheetpan-emit` writes; `tmpl_piece` says the
  template denotes exactly that region.
* `schedule prog st` is the order in which the step's transcript replays
  the child's: absorb these cells, absorb this public word, draw into this
  cell, derived from the stream offsets and `St.calls` the way
  `TransparentVm.Cursor` made them.

**Soundness** (`lower_sound`, `region_sound`): if the rows hold on a
segment's words, every input cell holds the field value at its stream
offset, and every public word is the stream's word there, then the
program accepts the streams (`TransparentRun.accepts`). The input and word
hypotheses are what the step's transcript replay establishes; the rows are
what its sum-checks establish.

**What this file does not prove.**

* The input and word hypotheses (`hin`, `hw` of `region_sound`) are
  discharged by Rust: `dsig-sheetpan` `link_replay::LinkReplay::record`
  replays `schedule` on its transcript recorder. `schedule` is a definition
  with a decidable check (`tiles`: the absorbing steps take every absorbed
  word once, in order) and no theorem: nothing here says that a replay
  following it binds each input cell to the stream value `lower` gave it.
* The emitted programs lift their claims with every segment selector zero
  and one table width per shape (`TransparentSheetpanEmit`), so the exported
  points are not the child's past a segment's own coordinates;
  `LinkReplay::claims` takes the segment coordinates and re-lifts them by
  the child's layout in Rust. No theorem ties that re-lift to the claims the
  child's verifier returns.
* `accepts prog S` is where this file stops. That the pointer link's
  program accepting implies the lookup holds
  (`TransparentLinks.verify` has no theorem of its own) is a separate
  statement, owed with the link's round-by-round soundness. -/

namespace PanZk.Zkvm.TransparentSheetpan

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open Dsig.BinField Dsig.Sheetpan
open PanZk.Zkvm.BinExtVole (limbOf ext_coord coord binExt_add_self limbOf_ofWords_0 limbOf_ofWords_1
  limbOf_ofWords_2 limbOf_ofWords_3 limbOf_ofWords_4)

set_option autoImplicit false

/-! ## Cells and affine forms -/

/-- Cell `c`: slot `c % 64` of lane `c / 64`, read from any lane. -/
def cellTerm (c : Nat) : Term := { slot := c % 64, lane := .fixed (c / 64) }

/-- `const + Σ cells`. -/
structure Aff where
  cells : List Nat := []
  const : BinExt320 := 0

def Aff.cell (c : Nat) : Aff := { cells := [c] }
def Aff.ofConst (k : BinExt320) : Aff := { const := k }
def Aff.add (a b : Aff) : Aff := { cells := a.cells ++ b.cells, const := a.const + b.const }

/-- The five limbs of a field value. -/
def toLimbs (x : BinExt320) : Limbs :=
  ⟨(limbOf x 0).toUInt64, (limbOf x 1).toUInt64, (limbOf x 2).toUInt64, (limbOf x 3).toUInt64,
    (limbOf x 4).toUInt64⟩

/-- A form as the loader reads it: in canonical order. -/
def Aff.lin (a : Aff) : Lin := Lin.canon { terms := a.cells.map cellTerm, const := toLimbs a.const }

/-- A row on lane 0 that defines the cell of term `dst` of `c`. -/
def gate (a b c : Lin) (dst : Option Nat) : Row := { start := 0, count := 1, a, b, c, dst }

/-- `n := a * b`. -/
def mulRow (a b : Aff) (n : Nat) : Row := gate a.lin b.lin (Aff.cell n).lin (some 0)

/-- Forms longer than this are put in a cell of their own. -/
def maxTerms : Nat := 32

/-! ## The lowering -/

structure LSt where
  /-- The form of each value so far. -/
  forms : Array Aff := #[]
  /-- The next unused cell. -/
  next : Nat := 0
  rows : Array Row := #[]
  /-- `(cell, stream, offset)` of every input. -/
  inputs : Array (Nat × Nat × Nat) := #[]
  /-- `(stream, offset, word)` of every public-word check. -/
  words : Array (Nat × Nat × BitVec 64) := #[]
  deriving Inhabited

def LSt.form (st : LSt) (i : Nat) : Aff := st.forms.getD i {}

/-- `k · a`. -/
def LSt.scale (st : LSt) (a : Aff) (k : BinExt320) : Aff × LSt :=
  if k = 0 then ({}, st)
  else if k = 1 then (a, st)
  else if a.cells.isEmpty then (Aff.ofConst (k * a.const), st)
  else (Aff.cell st.next, { st with next := st.next + 1, rows := st.rows.push (mulRow a (Aff.ofConst k) st.next) })

/-- `a`, in a cell of its own when it has more than `maxTerms` cells. -/
def LSt.bound (st : LSt) (a : Aff) : Aff × LSt :=
  if a.cells.length ≤ maxTerms then (a, st)
  else
    let c := (a.add (Aff.cell st.next)).lin
    (Aff.cell st.next,
      { st with next := st.next + 1, rows := st.rows.push (gate {} {} c (some (c.terms.idxOf (cellTerm st.next)))) })

/-- `c + Σ κ_i · x_i`, the forms read from `src`. -/
def linFold (src : LSt) : Aff × LSt → List (Nat × BinExt320) → Aff × LSt
  | acc, [] => acc
  | acc, (i, k) :: ts =>
    let r := acc.2.scale (src.form i) k
    linFold src (acc.1.add r.1, r.2) ts

def LSt.push (st : LSt) (f : Aff) : LSt := { st with forms := st.forms.push f }

/-- The term of `c` that is the cell of an exports-stream input, if any: the
cell a check `given = v` (`TransparentVm.export1`) defines, which the
loader then writes from the rest of the row. The row's equation does not
depend on it. -/
def LSt.exportDst (st : LSt) (c : Lin) : Option Nat :=
  c.terms.findIdx? fun t => st.inputs.any fun (x, s, _) => s == 2 && cellTerm x == t

def LSt.step (st : LSt) : VOp bin320 → LSt
  | .input s off =>
    { st with next := st.next + 1, forms := st.forms.push (Aff.cell st.next),
              inputs := st.inputs.push (st.next, s, off) }
  | .const c => st.push (Aff.ofConst c)
  | .lin c ts =>
    let r := linFold st (Aff.ofConst c, st) ts
    let b := r.2.bound r.1
    b.2.push b.1
  | .mul a b =>
    if (st.form a).cells.isEmpty then
      let r := st.scale (st.form b) (st.form a).const
      r.2.push r.1
    else if (st.form b).cells.isEmpty then
      let r := st.scale (st.form a) (st.form b).const
      r.2.push r.1
    else
      { st with next := st.next + 1, rows := st.rows.push (mulRow (st.form a) (st.form b) st.next),
                forms := st.forms.push (Aff.cell st.next) }
  | .zero a => { st with rows := st.rows.push (gate {} {} (st.form a).lin (st.exportDst (st.form a).lin)) }
  | .word s off w => { st with words := st.words.push (s, off, w) }

def lower (prog : List (VOp bin320)) : LSt := prog.foldl LSt.step {}

/-! ## The meaning of a cell -/

/-- `dsig-sheetpan`'s reading of words: a slot's five low words are the
limbs, a single word a `GF(2^64)` element, `frob k` the `2^k`-th power. -/
def dec : Decode BinExt320 where
  ext a b c d e := BinExt320.ofWords a.toNat b.toNat c.toNat d.toNat e.toNat
  gf a := BinExt320.ofWords a.toNat 0 0 0 0
  frob k x := x ^ (2 ^ k)

theorem dec_lawful : dec.Lawful where
  zero := rfl
  frob _ _ := rfl
  char2 x := binExt_add_self x

/-- The value of cell `c` in segment words `w` (64 slots a lane). -/
def cellVal (w : Seg) (c : Nat) : BinExt320 := cell dec 6 w (c / 64) (c % 64)

def Aff.eval (w : Seg) (a : Aff) : BinExt320 := a.cells.foldr (fun c acc => cellVal w c + acc) a.const

theorem limbOf_lt (x : BinExt320) (l : Nat) : limbOf x l < 2 ^ 64 := (x.1.getD l Dsig.Piop.CommRingOps.zero).isLt

theorem ofWords_limbOf (x : BinExt320) :
    BinExt320.ofWords (limbOf x 0) (limbOf x 1) (limbOf x 2) (limbOf x 3) (limbOf x 4) = x := by
  apply ext_coord
  intro c hc
  unfold coord
  obtain h | h | h | h | h : c / 64 = 0 ∨ c / 64 = 1 ∨ c / 64 = 2 ∨ c / 64 = 3 ∨ c / 64 = 4 := by omega
  · rw [h, limbOf_ofWords_0, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_1, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_2, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_3, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_4, Nat.mod_eq_of_lt (limbOf_lt _ _)]

theorem toNat_toUInt64 (n : Nat) (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem toLimbs_eval (x : BinExt320) : (toLimbs x).eval dec = x := by
  simp only [Limbs.eval, toLimbs, dec, toNat_toUInt64 _ (limbOf_lt _ _)]
  exact ofWords_limbOf x

theorem pow_two_pow_zero (x : BinExt320) : x ^ (2 ^ 0) = x := by
  rw [Nat.pow_zero]; grind

theorem cellTerm_eval (w : Seg) (lane c : Nat) : (cellTerm c).eval dec 6 w lane = cellVal w c :=
  pow_two_pow_zero (cellVal w c)

theorem Aff.lin_eval (w : Seg) (lane : Nat) (a : Aff) : a.lin.eval dec 6 w lane = a.eval w := by
  rw [Aff.lin, Lin.eval_canon dec dec_lawful]
  simp only [Lin.eval, Aff.eval, toLimbs_eval]
  induction a.cells with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.foldr_cons, cellTerm_eval, ih]

theorem zero_lin_eval (w : Seg) (lane : Nat) : (({} : Lin)).eval dec 6 w lane = 0 := rfl

@[simp] theorem Aff.eval_cell (w : Seg) (c : Nat) : (Aff.cell c).eval w = cellVal w c := by
  show cellVal w c + 0 = cellVal w c
  grind

@[simp] theorem Aff.eval_ofConst (w : Seg) (k : BinExt320) : (Aff.ofConst k).eval w = k := rfl

@[simp] theorem Aff.eval_empty (w : Seg) : ({} : Aff).eval w = 0 := rfl

theorem foldr_add_const (w : Seg) (cs : List Nat) (k : BinExt320) :
    cs.foldr (fun c acc => cellVal w c + acc) k = cs.foldr (fun c acc => cellVal w c + acc) 0 + k := by
  induction cs with
  | nil => show k = 0 + k; grind
  | cons c cs ih => simp only [List.foldr_cons, ih]; grind

@[simp] theorem Aff.eval_add (w : Seg) (a b : Aff) : (a.add b).eval w = a.eval w + b.eval w := by
  simp only [Aff.eval, Aff.add, List.foldr_append]
  rw [foldr_add_const w a.cells (List.foldr _ _ b.cells), foldr_add_const w b.cells (a.const + b.const),
    foldr_add_const w a.cells a.const, foldr_add_const w b.cells b.const]
  grind

theorem Aff.eval_const_of_isEmpty (w : Seg) (a : Aff) (h : a.cells.isEmpty = true) : a.eval w = a.const := by
  cases a with
  | mk cells const => cases cells with
    | nil => rfl
    | cons _ _ => simp at h

/-- In characteristic two, `x + y = 0` says `x = y`. -/
theorem eq_of_add_eq_zero {x y : BinExt320} (h : x + y = 0) : x = y := by
  have hy : y + y = 0 := binExt_add_self y
  grind

/-- A row on lane 0 holds. -/
theorem gate_holds (w : Seg) (a b c : Lin) (dst : Option Nat) (h : (gate a b c dst).Holds dec 6 w) :
    a.eval dec 6 w 0 * b.eval dec 6 w 0 + c.eval dec 6 w 0 = 0 :=
  h 0 (Nat.le_refl 0) (by show 0 < 0 + 1; omega)

/-! ## Rows only grow -/

/-- Every row of `st` is a row of `st'`, every input and every word check too. -/
structure LSt.Le (st st' : LSt) : Prop where
  rows : ∀ r ∈ st.rows.toList, r ∈ st'.rows.toList
  inputs : ∀ x ∈ st.inputs.toList, x ∈ st'.inputs.toList
  words : ∀ x ∈ st.words.toList, x ∈ st'.words.toList

theorem LSt.Le.refl (st : LSt) : st.Le st := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem LSt.Le.trans {a b c : LSt} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨fun r h => h2.rows r (h1.rows r h), fun x h => h2.inputs x (h1.inputs x h), fun x h => h2.words x (h1.words x h)⟩

theorem mem_push {α : Type} (xs : Array α) (x y : α) (h : y ∈ xs.toList) : y ∈ (xs.push x).toList := by
  simp [Array.toList_push, h]

theorem push_mem {α : Type} (xs : Array α) (x : α) : x ∈ (xs.push x).toList := by
  simp [Array.toList_push]

theorem scale_le (st : LSt) (a : Aff) (k : BinExt320) : st.Le (st.scale a k).2 := by
  unfold LSt.scale
  split
  · exact LSt.Le.refl st
  split
  · exact LSt.Le.refl st
  split
  · exact LSt.Le.refl st
  · exact ⟨fun r h => mem_push _ _ _ h, fun _ h => h, fun _ h => h⟩

theorem bound_le (st : LSt) (a : Aff) : st.Le (st.bound a).2 := by
  unfold LSt.bound
  split
  · exact LSt.Le.refl st
  · exact ⟨fun r h => mem_push _ _ _ h, fun _ h => h, fun _ h => h⟩

theorem linFold_le (src : LSt) : ∀ (acc : Aff × LSt) (ts : List (Nat × BinExt320)), acc.2.Le (linFold src acc ts).2
  | _, [] => LSt.Le.refl _
  | acc, (i, k) :: ts =>
    (scale_le acc.2 (src.form i) k).trans
      (linFold_le src (acc.1.add (acc.2.scale (src.form i) k).1, (acc.2.scale (src.form i) k).2) ts)

theorem push_le (st : LSt) (f : Aff) : st.Le (st.push f) := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem step_le (st : LSt) (op : VOp bin320) : st.Le (st.step op) := by
  cases op with
  | input s off => exact ⟨fun _ h => h, fun x h => mem_push _ _ _ h, fun _ h => h⟩
  | const c => exact push_le st _
  | lin c ts =>
    simp only [LSt.step]
    exact (linFold_le st (Aff.ofConst c, st) ts).trans ((bound_le _ _).trans (push_le _ _))
  | mul a b =>
    simp only [LSt.step]
    split
    · exact (scale_le st _ _).trans (push_le _ _)
    split
    · exact (scale_le st _ _).trans (push_le _ _)
    · exact ⟨fun r h => mem_push _ _ _ h, fun _ h => h, fun _ h => h⟩
  | zero a => exact ⟨fun r h => mem_push _ _ _ h, fun _ h => h, fun _ h => h⟩
  | word s off w => exact ⟨fun _ h => h, fun _ h => h, fun x h => mem_push _ _ _ h⟩

theorem foldl_le : ∀ (prog : List (VOp bin320)) (st : LSt), st.Le (prog.foldl LSt.step st)
  | [], st => LSt.Le.refl st
  | op :: prog, st => (step_le st op).trans (foldl_le prog (st.step op))

/-! ## Simulation -/

/-- What the rows, inputs and words of a final state `fin` give on segment
words `w` and streams `S`. -/
structure Good (fin : LSt) (w : Seg) (S : Streams) : Prop where
  rows : ∀ r ∈ fin.rows.toList, r.Holds dec 6 w
  inputs : ∀ x ∈ fin.inputs.toList, cellVal w x.1 = extAt (F := bin320) S x.2.1 x.2.2
  words : ∀ x ∈ fin.words.toList, S x.1 x.2.1 = x.2.2

/-- Every form evaluates to the program's value, and every check so far held. -/
structure Inv (w : Seg) (st : LSt) (vs : VSt bin320) : Prop where
  ok : vs.ok = true
  len : st.forms.size = vs.regs.length
  val : ∀ i, (st.form i).eval w = vs.x i

theorem LSt.form_push (st : LSt) (f : Aff) (i : Nat) :
    (st.push f).form i = if i = st.forms.size then f else st.form i := by
  simp only [LSt.form, LSt.push, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> simp_all

theorem VSt.x_append (vs : VSt bin320) (v : BinExt320) (i : Nat) :
    ({ vs with regs := vs.regs ++ [v] } : VSt bin320).x i = if i = vs.regs.length then v else vs.x i := by
  simp only [VSt.x, List.getD_eq_getElem?_getD]
  by_cases hlt : i < vs.regs.length
  · rw [ite_eq_right (by omega), List.getElem?_append_left hlt]
  · rw [List.getElem?_append_right (by omega)]
    by_cases he : i = vs.regs.length
    · subst he; simp
    · rw [ite_eq_right he, List.getElem?_eq_none (by omega : vs.regs.length ≤ i)]
      simp only [List.getElem?_singleton]
      rw [ite_eq_right (by omega)]

theorem Inv.pushF {w : Seg} {st : LSt} {vs : VSt bin320} (h : Inv w st vs) (st' : LSt) (f : Aff)
    (hf' : st'.forms = st.forms.push f) (v : BinExt320) (hf : f.eval w = v) :
    Inv w st' { vs with regs := vs.regs ++ [v] } where
  ok := h.ok
  len := by simp [hf', h.len]
  val i := by
    have : st'.form i = (st.push f).form i := by simp only [LSt.form, LSt.push, hf']
    rw [this, LSt.form_push, VSt.x_append, h.len]
    split
    · exact hf
    · exact h.val i

theorem Inv.pushOf {w : Seg} {st : LSt} {vs : VSt bin320} (h : Inv w st vs) (st' : LSt) (f : Aff)
    (hfs : st'.forms = st.forms) {v : BinExt320} (hf : f.eval w = v) :
    Inv w (st'.push f) { vs with regs := vs.regs ++ [v] } :=
  h.pushF _ f (by simp only [LSt.push, hfs]) v hf

theorem scale_forms (st : LSt) (a : Aff) (k : BinExt320) : (st.scale a k).2.forms = st.forms := by
  unfold LSt.scale; split <;> (try split) <;> (try split) <;> rfl

theorem bound_forms (st : LSt) (a : Aff) : (st.bound a).2.forms = st.forms := by
  unfold LSt.bound; split <;> rfl

theorem linFold_forms (src : LSt) : ∀ (acc : Aff × LSt) (ts : List (Nat × BinExt320)),
    (linFold src acc ts).2.forms = acc.2.forms
  | _, [] => rfl
  | acc, (i, k) :: ts => by
    simp only [linFold]; rw [linFold_forms src _ ts]; exact scale_forms _ _ _

theorem scale_eval {fin : LSt} {w : Seg} {S : Streams} (hg : Good fin w S) (st : LSt) (a : Aff) (k : BinExt320)
    (hle : (st.scale a k).2.Le fin) : (st.scale a k).1.eval w = k * a.eval w := by
  by_cases h0 : k = 0
  · simp only [LSt.scale, h0, ↓reduceIte, Aff.eval_empty]; grind
  by_cases h1 : k = 1
  · simp only [LSt.scale, h1, ↓reduceIte]; grind
  by_cases he : a.cells.isEmpty = true
  · simp only [LSt.scale, h0, h1, he, ↓reduceIte, Aff.eval_ofConst, Aff.eval_const_of_isEmpty w a he]
  · simp only [LSt.scale, h0, h1, he, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have hr := gate_holds w _ _ _ _ (hg.rows _ (hle.rows _ (push_mem st.rows (mulRow a (Aff.ofConst k) st.next))))
    simp only [Aff.lin_eval, Aff.eval_cell, Aff.eval_ofConst] at hr
    rw [Aff.eval_cell, ← eq_of_add_eq_zero hr]
    grind

theorem bound_eval {fin : LSt} {w : Seg} {S : Streams} (hg : Good fin w S) (st : LSt) (a : Aff)
    (hle : (st.bound a).2.Le fin) : (st.bound a).1.eval w = a.eval w := by
  by_cases hm : a.cells.length ≤ maxTerms
  · simp only [LSt.bound, hm, ↓reduceIte]
  · simp only [LSt.bound, hm, ↓reduceIte] at hle ⊢
    have hr := gate_holds w _ _ _ _ (hg.rows _ (hle.rows _ (push_mem st.rows _)))
    simp only [zero_lin_eval, Aff.lin_eval, Aff.eval_add, Aff.eval_cell] at hr
    rw [Aff.eval_cell]
    have h2 : a.eval w + cellVal w st.next = 0 := by grind
    exact (eq_of_add_eq_zero h2).symm

theorem linFold_eval {fin : LSt} {w : Seg} {S : Streams} (hg : Good fin w S) (src : LSt) {vs : VSt bin320}
    (hsrc : ∀ i, (src.form i).eval w = vs.x i) :
    ∀ (acc : Aff × LSt) (accV : BinExt320) (ts : List (Nat × BinExt320)),
      (linFold src acc ts).2.Le fin → acc.1.eval w = accV →
      (linFold src acc ts).1.eval w = ts.foldl (fun acc t => acc + t.2 * vs.x t.1) accV
  | _, _, [], _, h => h
  | acc, accV, (i, k) :: ts, hle, h => by
    simp only [linFold, List.foldl_cons] at hle ⊢
    have hs := scale_eval hg acc.2 (src.form i) k
      ((linFold_le src (acc.1.add (acc.2.scale (src.form i) k).1, (acc.2.scale (src.form i) k).2) ts).trans hle)
    apply linFold_eval hg src hsrc _ _ ts hle
    simp only [Aff.eval_add, hs, h, hsrc i]

theorem step_inv {fin : LSt} {w : Seg} {S : Streams} (hg : Good fin w S) (st : LSt) (vs : VSt bin320) (op : VOp bin320)
    (hle : (st.step op).Le fin) (h : Inv w st vs) : Inv w (st.step op) (vstep S vs op) := by
  cases op with
  | input s off =>
    have hin := hg.inputs _ (hle.inputs _ (push_mem st.inputs (st.next, s, off)))
    exact h.pushF _ (Aff.cell st.next) rfl _ (by rw [Aff.eval_cell]; exact hin)
  | const c => exact h.pushF _ (Aff.ofConst c) rfl c rfl
  | lin c ts =>
    simp only [LSt.step] at hle ⊢
    have hb := (push_le _ _).trans hle
    have hl := (bound_le _ _).trans hb
    refine h.pushOf _ _ (by simp only [bound_forms, linFold_forms]) ?_
    rw [bound_eval hg _ _ hb]
    exact linFold_eval hg st h.val _ c ts hl rfl
  | mul a b =>
    by_cases ha : (st.form a).cells.isEmpty = true
    · simp only [LSt.step, ha, ↓reduceIte] at hle ⊢
      refine h.pushOf _ _ (scale_forms _ _ _) ?_
      rw [scale_eval hg _ _ _ ((push_le _ _).trans hle), ← Aff.eval_const_of_isEmpty w _ ha, h.val a, h.val b]
    by_cases hb : (st.form b).cells.isEmpty = true
    · simp only [LSt.step, ha, hb, ↓reduceIte] at hle ⊢
      refine h.pushOf _ _ (scale_forms _ _ _) ?_
      rw [scale_eval hg _ _ _ ((push_le _ _).trans hle), ← Aff.eval_const_of_isEmpty w _ hb, h.val a, h.val b]
      grind
    · simp only [LSt.step, ha, hb] at hle ⊢
      have hr := gate_holds w _ _ _ _
        (hg.rows _ (hle.rows _ (push_mem st.rows (mulRow (st.form a) (st.form b) st.next))))
      simp only [Aff.lin_eval, Aff.eval_cell] at hr
      refine h.pushF _ (Aff.cell st.next) rfl _ ?_
      rw [Aff.eval_cell, ← eq_of_add_eq_zero hr, h.val a, h.val b]
  | zero a =>
    have hr := gate_holds w _ _ _ _ (hg.rows _ (hle.rows _ (push_mem st.rows (gate {} {} (st.form a).lin (st.exportDst (st.form a).lin)))))
    simp only [zero_lin_eval, Aff.lin_eval] at hr
    refine ⟨?_, h.len, h.val⟩
    show (vs.ok && decide (vs.x a = 0)) = true
    rw [h.ok, ← h.val a]
    simp only [Bool.true_and, decide_eq_true_eq]
    grind
  | word s off wd =>
    have hw := hg.words _ (hle.words _ (push_mem st.words (s, off, wd)))
    refine ⟨?_, h.len, h.val⟩
    show (vs.ok && decide (S s off = wd)) = true
    rw [h.ok]
    simpa using hw

theorem foldl_inv {fin : LSt} {w : Seg} {S : Streams} (hg : Good fin w S) :
    ∀ (prog : List (VOp bin320)) (st : LSt) (vs : VSt bin320), (prog.foldl LSt.step st).Le fin → Inv w st vs →
      Inv w (prog.foldl LSt.step st) (prog.foldl (vstep S) vs)
  | [], _, _, _, h => h
  | op :: prog, st, vs, hle, h =>
    foldl_inv hg prog (st.step op) (vstep S vs op) hle
      (step_inv hg st vs op ((foldl_le prog _).trans hle) h)

/-- **Soundness of the lowering.** Rows that hold, input cells that hold
their stream values and public words that hold on the streams make the
program accept the streams. -/
theorem lower_sound (prog : List (VOp bin320)) (S : Streams) (w : Seg) (hg : Good (lower prog) w S) :
    accepts prog S := by
  have h := foldl_inv hg prog {} ⟨[], true⟩ (LSt.Le.refl _) ⟨rfl, rfl, fun i => by
    show ({} : Aff).eval w = ([] : List BinExt320).getD i 0
    rfl⟩
  exact h.ok

/-! ## The region and its template -/

/-- `⌈log₂ n⌉`. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Lanes of 64 cells holding every cell of the lowering. -/
def laneVars (st : LSt) : Nat := ceilLog2 ((st.next + 63) / 64)

/-- The scalar region of `prog`'s rows, piece-local segment `0`. -/
def region (prog : List (VOp bin320)) : Region :=
  let st := lower prog
  { seg := 0, laneVars := laneVars st, slotVars := 6, rows := st.rows.toList }

/-- A region that holds on `w`, with inputs and words that hold on `S`. -/
theorem region_sound (prog : List (VOp bin320)) (S : Streams) (w : Seg) (hr : (region prog).Holds dec w)
    (hin : ∀ x ∈ (lower prog).inputs.toList, cellVal w x.1 = extAt (F := bin320) S x.2.1 x.2.2)
    (hw : ∀ x ∈ (lower prog).words.toList, S x.1 x.2.1 = x.2.2) : accepts prog S :=
  lower_sound prog S w ⟨hr.1, hin, hw⟩

open Dsig.Sheetpan.Gen

def litLane : LaneRef → TLane
  | .same => .same
  | .shift d => .shift (.lit d.toNat) (.lit (-d).toNat)
  | .child d => .child (.lit d.toNat) (.lit (-d).toNat)
  | .stride4 d => .stride4 (.lit d.toNat) (.lit (-d).toNat)
  | .fixed l => .fixed (.lit l)

def litTerm (t : Term) : TTerm := { slot := .lit t.slot, frob := .lit t.frob, lane := litLane t.lane, gf := t.gf.map .lit }
def litLin (l : Lin) : TLin := { terms := l.terms.map litTerm, const := l.const }
def litRow (r : Row) : TRow :=
  { start := .lit r.start, count := .lit r.count, a := litLin r.a, b := litLin r.b, c := litLin r.c,
    dst := r.dst.map .lit }
/-- A list as a balanced tree of `Many.app`, so its nesting depth is
logarithmic in its length (the loader reads at most 64 levels). -/
def litMany {α : Type} (xs : List α) : Many α :=
  if xs.length ≤ 1 then xs.foldr (fun x _ => .one x) .nil
  else .app (litMany (xs.take (xs.length / 2))) (litMany (xs.drop (xs.length / 2)))
termination_by xs.length
decreasing_by all_goals simp; omega
def litRegion (r : Region) : TRegion :=
  { seg := .lit r.seg, laneVars := .lit r.laneVars, slotVars := .lit r.slotVars, packed := r.packed,
    minRowVars := .lit r.minRowVars, tailStart := .lit r.tailStart, tailEnd := r.tailEnd.map .lit,
    rows := litMany (r.rows.map litRow) }

theorem off_lit (ps env : List Nat) (d : Int) : off ps env (.lit d.toNat) (.lit (-d).toNat) = d := by
  simp only [off, Ex.eval]; omega

theorem litLane_inst (ps env : List Nat) (l : LaneRef) : (litLane l).inst ps env = l := by
  cases l <;> simp [litLane, TLane.inst, off_lit, Ex.eval]

theorem litTerm_inst (ps env : List Nat) (t : Term) : (litTerm t).inst ps env = t := by
  cases t with
  | mk slot frob lane gf =>
    cases gf <;> simp [litTerm, TTerm.inst, Ex.eval, litLane_inst]

theorem litLin_inst (ps env : List Nat) (l : Lin) : (litLin l).inst ps env = l := by
  cases l with
  | mk terms const =>
    simp only [litLin, TLin.inst, List.map_map, Bool.false_eq_true, ite_false]
    congr 1
    conv => rhs; rw [← List.map_id terms]
    exact List.map_congr_left fun t _ => litTerm_inst ps env t

theorem litRow_inst (ps env : List Nat) (r : Row) : (litRow r).inst ps env = r := by
  cases r with
  | mk start count a b c dst =>
    cases dst <;> simp [litRow, TRow.inst, Ex.eval, litLin_inst]

theorem litMany_eval {α β : Type} (inst : List Nat → List Nat → α → β) (ps env : List Nat)
    (xs : List α) : (litMany xs).eval inst ps env = xs.map (inst ps env) := by
  rw [litMany]
  split
  · next h =>
    match xs, h with
    | [], _ => rfl
    | [_], _ => rfl
  · rw [Many.eval, litMany_eval inst ps env (xs.take _), litMany_eval inst ps env (xs.drop _),
      ← List.map_append, List.take_append_drop]
termination_by xs.length
decreasing_by all_goals simp; omega

theorem litRegion_inst (ps env : List Nat) (r : Region) : (litRegion r).inst ps env = r := by
  cases r with
  | mk seg laneVars slotVars packed minRowVars tailStart tailEnd rows =>
    simp only [litRegion, TRegion.inst, Ex.eval, litMany_eval, List.map_map]
    congr 1
    · cases tailEnd <;> rfl
    · conv => rhs; rw [← List.map_id rows]
      exact List.map_congr_left fun t _ => litRow_inst ps env t

/-- The template the emitter writes for `prog`. -/
def tmpl (prog : List (VOp bin320)) : Tmpl := .one (.region (litRegion (region prog)))

/-- The emitted template denotes `prog`'s region and nothing else. -/
theorem tmpl_piece (prog : List (VOp bin320)) (ps : List Nat) : (tmpl prog).piece ps = ⟨[.region (region prog)]⟩ := by
  simp [tmpl, Tmpl.piece, Many.eval, TItem.inst, litRegion_inst]

/-! ## The transcript schedule -/

/-- One step of the transcript replay. -/
inductive Ev where
  /-- Absorb the field values of cells `cell .. cell + n - 1`, five words each. -/
  | absorb (cell n : Nat)
  /-- Absorb the public word `w`. -/
  | word (w : BitVec 64)
  /-- Draw a field value into `cell`. -/
  | draw (cell : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The program's transcript steps in its order, with the stream-0 offset
and word count of each absorbing one. An input's cell is its position among
the inputs (`lower` numbers its cells in program order, so this is the cell
it gets when it is the first thing a cell is made for). -/
def steps (prog : List (VOp bin320)) (cells : List Nat) : List (Option (Nat × Nat) × Ev) :=
  let rec go : List (VOp bin320) → List Nat → List (Option (Nat × Nat) × Ev)
    | [], _ => []
    | .input 0 off :: ops, c :: cs => (some (off, 5), .absorb c 1) :: go ops cs
    | .input 1 _ :: ops, c :: cs => (none, .draw c) :: go ops cs
    | .input _ _ :: ops, _ :: cs => go ops cs
    | .word 0 off w :: ops, cs => (some (off, 1), .word w) :: go ops cs
    | _ :: ops, cs => go ops cs
  go prog cells

/-- Put each pinned word `(offset, w)` before the first absorbing step past it. -/
def withPins : List (Nat × BitVec 64) → List (Option (Nat × Nat) × Ev) → List (Option (Nat × Nat) × Ev)
  | [], es => es
  | (o, w) :: ps, [] => (some (o, 1), .word w) :: withPins ps []
  | (o, w) :: ps, (some (off, n), e) :: es =>
    if o < off then (some (o, 1), .word w) :: withPins ps ((some (off, n), e) :: es)
    else (some (off, n), e) :: withPins ((o, w) :: ps) es
  | ps, (none, e) :: es => (none, e) :: withPins ps es

/-- Whether the absorbing steps take stream-0 words `pos .. n` in order, each
once. -/
def tiles : Nat → List (Option (Nat × Nat) × Ev) → Nat → Bool
  | pos, [], n => pos == n
  | pos, (some (off, len), _) :: rest, n => off == pos && tiles (pos + len) rest n
  | pos, (none, _) :: rest, n => tiles pos rest n

/-- Merge absorbs of consecutive cells. -/
def merge : List Ev → List Ev
  | .absorb a n :: .absorb b m :: rest =>
    if a + n = b then merge (.absorb a (n + m) :: rest) else .absorb a n :: merge (.absorb b m :: rest)
  | e :: rest => e :: merge rest
  | [] => []
termination_by l => l.length

/-- The schedule of `prog`, built by `TransparentVm` to the state `st`: its
transcript steps in program order, the pinned words placed by offset. None
when they do not take every absorbed word once in order, the program reads a
stream other than the three or checks a word outside stream 0, or it skips
export values. -/
def schedule (prog : List (VOp bin320)) (st : St bin320) : Option (List Ev) :=
  let l := lower prog
  let es := withPins (st.pins.mergeSort fun a b => decide (a.1 ≤ b.1)) (steps prog (l.inputs.toList.map (·.1)))
  if tiles 0 es st.cur.apos && st.consts.isEmpty && l.inputs.toList.all (·.2.1 < 3)
      && l.words.toList.all (·.1 == 0) then
    some (merge (es.map (·.2)))
  else none

/-- The cells of the exports stream, in order. -/
def exportCells (st : LSt) : List Nat :=
  ((st.inputs.toList.filterMap fun (c, s, off) => if s = 2 then some (off, c) else none).mergeSort
    fun a b => decide (a.1 ≤ b.1)).map (·.2)

#assert_std_axioms lower_sound region_sound tmpl_piece

end PanZk.Zkvm.TransparentSheetpan
