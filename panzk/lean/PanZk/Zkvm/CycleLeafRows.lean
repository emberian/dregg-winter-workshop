-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentSheetpan

/-! # Several verifier programs over one set of streams, as one region of a cycle key

`TransparentSheetpan.lower` makes the rows of one program and gives every input step a cell of its own. A leaf of the cycle
that checks a whole proof has all the programs of its verifier (`TransparentEmit.buildSteps`, and its opening's) over the same
four streams, and what one program hands the next is read by both. Here an input is committed once:

* `Atom`: a cell of the region's one lane as a field value, or one of its words as an element of `GF(2^64)`. A word that a
  program reads alone (a symbol of the opening's first fiber, a column) so costs a word and not a cell.
* What a program hands the next is a value of a stream that nothing else ties (`TransparentVm.export1`: `given = v`). Where `v` is
  one atom or a constant already, the given value *is* `v` (`hints`): no cell, and a check that says nothing any more is no row.
* `step place hint`: a program step. An input that was read before is the atom it was read from; one that `place` names is there;
  another takes the next cell. All else is as in `TransparentSheetpan.LSt.step`.
* `lowerAll place base progs`: the rows of every program, the cells from `base` on.

**`lowerAll_sound`**: rows that hold, on atoms that hold what the streams have at their places, make every program accept the
streams. Nothing is assumed of `place` or of which steps found an earlier input: each reuse is compared with the input it
names. What ties the atoms to the streams (the transcript, the trees' hashes, the lanes' columns) is the rest of the leaf
(`CycleLeafWires`). -/

namespace PanZk.Zkvm.CycleLeafRows

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentSheetpan (dec dec_lawful toLimbs toLimbs_eval pow_two_pow_zero eq_of_add_eq_zero mem_push push_mem maxTerms)
open Dsig.BinField Dsig.Sheetpan
open PanZk.Zkvm.BinExtVole (binExt_add_self)

set_option autoImplicit false

/-! ## Atoms and forms -/

/-- Slot `slot` of lane 0, or word `k` of it as an element of the base field. -/
structure Atom where
  slot : Nat
  gf : Option Nat := none
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The first of the segment's words that the atom is of. -/
def Atom.word (a : Atom) : Nat := 8 * a.slot + a.gf.getD 0

def Atom.term (a : Atom) : Term := { slot := a.slot, gf := a.gf }

structure Aff where
  atoms : List Atom := []
  const : BinExt320 := 0
  deriving Inhabited

def Aff.atom (a : Atom) : Aff := { atoms := [a] }
def Aff.ofConst (k : BinExt320) : Aff := { const := k }
def Aff.add (a b : Aff) : Aff := { atoms := a.atoms ++ b.atoms, const := a.const + b.const }
def Aff.lin (a : Aff) : Lin := Lin.canon { terms := a.atoms.map Atom.term, const := toLimbs a.const }

def gate (a b c : Lin) (dst : Option Nat) : Row := { start := 0, count := 1, a, b, c, dst }

/-- `c + n`, and the place of `n` in it. -/
def defRow (a b c : Aff) (n : Nat) : Row :=
  let l := (c.add (.atom ⟨n, none⟩)).lin
  gate a.lin b.lin l (some (l.terms.idxOf (Atom.term ⟨n, none⟩)))

/-! ## The lowering -/

/-- A value: a form and at most one product, which has no cell of its own yet. A product that is used once, in a sum that is
checked, is part of that check's row. -/
structure Form where
  aff : Aff := {}
  prod : Option (Aff × Aff) := none
  deriving Inhabited

def Form.of (a : Aff) : Form := ⟨a, none⟩

structure LSt where
  forms : Array Form := #[]
  next : Nat := 0
  rows : Array Row := #[]
  /-- `(form, stream, offset)` of every input: an atom, or what a program hands on. -/
  inputs : Array (Aff × Nat × Nat) := #[]
  /-- `(stream, offset, word)` of every public-word check. -/
  words : Array (Nat × Nat × BitVec 64) := #[]
  /-- Where in `inputs` a stream's offset is. A hint: each use is compared. -/
  seen : Std.HashMap (Nat × Nat) Nat := {}

def formOf (fs : Array Form) (i : Nat) : Form := fs.getD i {}
def LSt.form (st : LSt) (i : Nat) : Form := formOf st.forms i
def LSt.push (st : LSt) (f : Form) : LSt := { st with forms := st.forms.push f }

/-- `a * b + c` in a cell of its own. -/
def LSt.define (st : LSt) (a b c : Aff) : Aff × LSt :=
  (.atom ⟨st.next, none⟩, { st with next := st.next + 1, rows := st.rows.push (defRow a b c st.next) })

/-- The value without a product: in a cell of its own if it has one. -/
def LSt.plain (st : LSt) (f : Form) : Aff × LSt :=
  match f.prod with
  | none => (f.aff, st)
  | some (a, b) => st.define a b f.aff

def LSt.scale (st : LSt) (a : Aff) (k : BinExt320) : Aff × LSt :=
  if k = 0 then ({}, st)
  else if k = 1 then (a, st)
  else if a.atoms.isEmpty then (.ofConst (k * a.const), st)
  else st.define a (.ofConst k) {}

/-- Push a value: with its product if it is used once and is not long, or else in a cell. -/
def LSt.keep (once : Nat → Bool) (st : LSt) (f : Form) : LSt :=
  if f.aff.atoms.length ≤ maxTerms && (f.prod.isNone || once st.forms.size) then st.push f
  else match f.prod with
    | none => let r := st.define {} {} f.aff; r.2.push (.of r.1)
    | some (a, b) => let r := st.define a b f.aff; r.2.push (.of r.1)

/-- `acc + Σ κ_i · x_i`, the forms read from `src`. It has the forms alone and not the state, whose rows grow meanwhile and would be
copied at each step if it held them too. -/
def linFold (src : Array Form) : Form × LSt → List (Nat × BinExt320) → Form × LSt
  | acc, [] => acc
  | acc, (i, k) :: ts =>
    let f := formOf src i
    if acc.1.prod.isNone && decide (k = 1) then linFold src (⟨acc.1.aff.add f.aff, f.prod⟩, acc.2) ts
    else
      let p := acc.2.plain f
      let r := p.2.scale p.1 k
      linFold src (⟨acc.1.aff.add r.1, acc.1.prod⟩, r.2) ts

/-- Whether a value handed on may stand for the given one: one atom, or a constant. -/
def Form.simple (f : Form) : Bool := f.prod.isNone && (f.aff.atoms.isEmpty || (f.aff.atoms.length == 1 && decide (f.aff.const = 0)))

/-- What a new input is given, and the cells it takes: a value handed on, or where `place` puts it, or the next cell. -/
def LSt.given (place : Nat → Nat → Option Atom) (hint : Nat → Option Nat) (st : LSt) (s off : Nat) : Aff × Nat :=
  match (if s = 2 then hint off else none).map st.form with
  | some f => if f.simple then (f.aff, 0) else (.atom ⟨st.next, none⟩, 1)
  | none => match place s off with
    | some a => (.atom a, 0)
    | none => (.atom ⟨st.next, none⟩, 1)

def LSt.fresh (place : Nat → Nat → Option Atom) (hint : Nat → Option Nat) (st : LSt) (s off : Nat) : LSt :=
  let (f, cells) := st.given place hint s off
  { st with seen := st.seen.insert (s, off) st.inputs.size, inputs := st.inputs.push (f, s, off)
            forms := st.forms.push (.of f), next := st.next + cells }

/-- What input `i` of `st` was given, if it is of the offset `off` of stream `s`. -/
def LSt.earlier (st : LSt) (s off : Nat) : Option Aff :=
  match st.seen[(s, off)]? with
  | none => none
  | some i => match st.inputs[i]? with
    | some x => if x.2.1 = s ∧ x.2.2 = off then some x.1 else none
    | none => none

/-- The check that a value is zero, unless it is the empty form. -/
def LSt.zero (st : LSt) (f : Form) : LSt :=
  let l := f.aff.lin
  match f.prod with
  | some (a, b) => { st with rows := st.rows.push (gate a.lin b.lin l none) }
  | none => if l.terms.isEmpty && decide (f.aff.const = 0) then st else { st with rows := st.rows.push (gate {} {} l none) }

/-- What the lowering of a program is told of it, and trusts nothing of: the given values that are handed on, and the values that are
used once. -/
structure Hints where
  hand : Nat → Option Nat := fun _ => none
  once : Nat → Bool := fun _ => false

def LSt.step (place : Nat → Nat → Option Atom) (hint : Hints) (st : LSt) : VOp bin320 → LSt
  | .input s off => match st.earlier s off with
    | some a => st.push (.of a)
    | none => st.fresh place hint.hand s off
  | .const c => st.push (.of (.ofConst c))
  | .lin c ts =>
    let r := linFold st.forms (.of (.ofConst c), st) ts
    r.2.keep hint.once r.1
  | .mul a b =>
    -- Both are read before the state changes, so that it is held once and its rows are not copied.
    let fa := st.form a
    let fb := st.form b
    let x := st.plain fa
    let y := x.2.plain fb
    if x.1.atoms.isEmpty then let r := y.2.scale y.1 x.1.const; r.2.push (.of r.1)
    else if y.1.atoms.isEmpty then let r := y.2.scale x.1 y.1.const; r.2.push (.of r.1)
    else y.2.keep hint.once ⟨{}, some (x.1, y.1)⟩
  | .zero a => st.zero (st.form a)
  | .word s off w => { st with words := st.words.push (s, off, w) }

/-- The offsets of stream 2 that `prog` hands a value on at, each with the value: `given = v` as `TransparentVm.export1` writes it. -/
def handed (prog : List (VOp bin320)) : Std.HashMap Nat Nat :=
  let rec go : List (VOp bin320) → Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
    | .input 2 off :: .lin c [(a, j), (v, k)] :: .zero z :: ops, r, m =>
      go ops (r + 2) (if a = r ∧ z = r + 1 ∧ v < r ∧ c = 0 ∧ j = 1 ∧ k = 1 then m.insert off v else m)
    | .zero _ :: ops, r, m => go ops r m
    | .word .. :: ops, r, m => go ops r m
    | _ :: ops, r, m => go ops (r + 1) m
    | [], _, m => m
  go prog 0 {}

/-- How often each value of `prog` is used. -/
def uses (prog : List (VOp bin320)) : Array Nat :=
  prog.foldl (fun n op => match op with
    | .lin _ ts => ts.foldl (fun n t => n.modify t.1 (· + 1)) n
    | .mul a b => (n.modify a (· + 1)).modify b (· + 1)
    | .zero a => n.modify a (· + 1)
    | _ => n) (Array.replicate prog.length 0)

def hintsOf (prog : List (VOp bin320)) : Hints :=
  let h := handed prog
  let n := uses prog
  { hand := (h[·]?), once := fun i => n.getD i 0 ≤ 1 }

/-- One program after the ones before it: its values start again, the cells and inputs go on. -/
def LSt.prog (place : Nat → Nat → Option Atom) (st : LSt) (prog : List (VOp bin320)) : LSt :=
  let h := hintsOf prog
  prog.foldl (LSt.step place h) { st with forms := #[] }

def lowerAll (place : Nat → Nat → Option Atom) (base : Nat) (progs : List (List (VOp bin320))) : LSt :=
  progs.foldl (LSt.prog place) { next := base }

/-- The cells that each program adds to those before it, where nothing has a place of its own. For the emitter's report. -/
def cellsOf (progs : List (List (VOp bin320))) : List Nat :=
  (progs.foldl (fun (acc : LSt × List Nat) p => let st := acc.1.prog (fun _ _ => none) p; (st, (st.next - acc.1.next) :: acc.2)) ({}, [])).2.reverse

/-! ## The meaning of an atom -/

/-- What an atom holds in segment words `w`, of a lane of `2^n` slots. -/
def Atom.val (n : Nat) (w : Seg) (a : Atom) : BinExt320 := a.term.eval dec n w 0

def Aff.eval (n : Nat) (w : Seg) (a : Aff) : BinExt320 := a.atoms.foldr (fun c acc => c.val n w + acc) a.const

variable {n : Nat}

theorem Aff.lin_eval (w : Seg) (a : Aff) : a.lin.eval dec n w 0 = a.eval n w := by
  rw [Aff.lin, Lin.eval_canon dec dec_lawful]
  simp only [Lin.eval, Aff.eval, toLimbs_eval]
  induction a.atoms with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.foldr_cons, ih]; rfl

@[simp] theorem Aff.eval_atom (w : Seg) (c : Atom) : (Aff.atom c).eval n w = c.val n w := by
  show c.val n w + 0 = c.val n w
  grind

@[simp] theorem Aff.eval_ofConst (w : Seg) (k : BinExt320) : (Aff.ofConst k).eval n w = k := rfl
@[simp] theorem Aff.eval_empty (w : Seg) : ({} : Aff).eval n w = 0 := rfl

theorem foldr_add_const (w : Seg) (cs : List Atom) (k : BinExt320) :
    cs.foldr (fun c acc => c.val n w + acc) k = cs.foldr (fun c acc => c.val n w + acc) 0 + k := by
  induction cs with
  | nil => show k = 0 + k; grind
  | cons c cs ih => simp only [List.foldr_cons, ih]; grind

@[simp] theorem Aff.eval_add (w : Seg) (a b : Aff) : (a.add b).eval n w = a.eval n w + b.eval n w := by
  simp only [Aff.eval, Aff.add, List.foldr_append]
  rw [foldr_add_const w a.atoms (List.foldr _ _ b.atoms), foldr_add_const w b.atoms (a.const + b.const),
    foldr_add_const w a.atoms a.const, foldr_add_const w b.atoms b.const]
  grind

theorem Aff.eval_const_of_isEmpty (w : Seg) (a : Aff) (h : a.atoms.isEmpty = true) : a.eval n w = a.const := by
  cases a with
  | mk atoms const => cases atoms with
    | nil => rfl
    | cons _ _ => simp at h

theorem gate_holds (w : Seg) (a b c : Lin) (dst : Option Nat) (h : (gate a b c dst).Holds dec n w) :
    a.eval dec n w 0 * b.eval dec n w 0 + c.eval dec n w 0 = 0 :=
  h 0 (Nat.le_refl 0) (by show 0 < 0 + 1; omega)

theorem defRow_holds (w : Seg) (a b c : Aff) (m : Nat) (h : (defRow a b c m).Holds dec n w) :
    Atom.val n w ⟨m, none⟩ = a.eval n w * b.eval n w + c.eval n w := by
  have hr := gate_holds w _ _ _ _ h
  simp only [Aff.lin_eval, Aff.eval_add, Aff.eval_atom] at hr
  have h2 : (a.eval n w * b.eval n w + c.eval n w) + Atom.val n w ⟨m, none⟩ = 0 := by grind
  exact (eq_of_add_eq_zero h2).symm

/-- What a value is. -/
def Form.eval (n : Nat) (w : Seg) (f : Form) : BinExt320 :=
  match f.prod with
  | none => f.aff.eval n w
  | some (a, b) => a.eval n w * b.eval n w + f.aff.eval n w

@[simp] theorem Form.eval_of (w : Seg) (a : Aff) : (Form.of a).eval n w = a.eval n w := rfl

/-! ## Rows only grow -/

structure LSt.Le (st st' : LSt) : Prop where
  rows : ∀ r ∈ st.rows.toList, r ∈ st'.rows.toList
  inputs : ∀ x ∈ st.inputs.toList, x ∈ st'.inputs.toList
  words : ∀ x ∈ st.words.toList, x ∈ st'.words.toList

theorem LSt.Le.refl (st : LSt) : st.Le st := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem LSt.Le.trans {a b c : LSt} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨fun r h => h2.rows r (h1.rows r h), fun x h => h2.inputs x (h1.inputs x h), fun x h => h2.words x (h1.words x h)⟩

theorem push_le (st : LSt) (f : Form) : st.Le (st.push f) := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem define_le (st : LSt) (a b c : Aff) : st.Le (st.define a b c).2 :=
  ⟨fun _ h => mem_push _ _ _ h, fun _ h => h, fun _ h => h⟩

theorem plain_le (st : LSt) (f : Form) : st.Le (st.plain f).2 := by
  unfold LSt.plain
  split
  · exact .refl st
  · exact define_le ..

theorem scale_le (st : LSt) (a : Aff) (k : BinExt320) : st.Le (st.scale a k).2 := by
  unfold LSt.scale
  split
  · exact .refl st
  split
  · exact .refl st
  split
  · exact .refl st
  · exact define_le ..

theorem keep_le (once : Nat → Bool) (st : LSt) (f : Form) : st.Le (st.keep once f) := by
  unfold LSt.keep
  split
  · exact push_le ..
  · split <;> exact (define_le ..).trans (push_le ..)

theorem linFold_le (src : Array Form) : ∀ (ts : List (Nat × BinExt320)) (acc : Form × LSt), acc.2.Le (linFold src acc ts).2
  | [], _ => .refl _
  | (i, k) :: ts, acc => by
    simp only [linFold]
    split
    · exact linFold_le src ts (⟨acc.1.aff.add (formOf src i).aff, (formOf src i).prod⟩, acc.2)
    · refine LSt.Le.trans ?_ (linFold_le src ts _)
      exact (plain_le ..).trans (scale_le ..)

variable {place : Nat → Nat → Option Atom} {hint : Hints}

theorem fresh_le (hand : Nat → Option Nat) (st : LSt) (s off : Nat) : st.Le (st.fresh place hand s off) := by
  exact ⟨fun _ h => h, fun _ h => mem_push _ _ _ h, fun _ h => h⟩

theorem zero_le (st : LSt) (f : Form) : st.Le (st.zero f) := by
  unfold LSt.zero
  split
  · exact ⟨fun r h => mem_push _ _ _ h, fun _ h => h, fun _ h => h⟩
  · dsimp only
    split
    · exact .refl st
    · exact ⟨fun r h => mem_push _ _ _ h, fun _ h => h, fun _ h => h⟩

theorem step_le (st : LSt) (op : VOp bin320) : st.Le (st.step place hint op) := by
  cases op with
  | input s off =>
    simp only [LSt.step]
    split
    · exact push_le ..
    · exact fresh_le ..
  | const c => exact push_le st _
  | lin c ts => exact (linFold_le st.forms ts (.of (.ofConst c), st)).trans (keep_le ..)
  | mul a b =>
    refine ((plain_le st (st.form a)).trans (plain_le (st.plain (st.form a)).2 (st.form b))).trans ?_
    simp only [LSt.step]
    split
    · exact (scale_le ..).trans (push_le ..)
    split
    · exact (scale_le ..).trans (push_le ..)
    · exact keep_le ..
  | zero a => exact zero_le ..
  | word s off w => exact ⟨fun _ h => h, fun _ h => h, fun x h => mem_push _ _ _ h⟩

theorem foldl_le : ∀ (prog : List (VOp bin320)) (st : LSt), st.Le (prog.foldl (LSt.step place hint) st)
  | [], st => .refl st
  | op :: prog, st => (step_le st op).trans (foldl_le prog (st.step place hint op))

theorem prog_le (prog : List (VOp bin320)) (st : LSt) : st.Le (st.prog place prog) :=
  LSt.Le.trans (b := { st with forms := #[] }) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ (foldl_le prog _)

theorem progs_le : ∀ (progs : List (List (VOp bin320))) (st : LSt), st.Le (progs.foldl (LSt.prog place) st)
  | [], st => .refl st
  | p :: ps, st => (prog_le p st).trans (progs_le ps (st.prog place p))

/-! ## Simulation -/

/-- The rows hold, every input's form has the stream's value, and the public words are the streams'. -/
structure Good (n : Nat) (fin : LSt) (w : Seg) (S : Streams) : Prop where
  rows : ∀ r ∈ fin.rows.toList, r.Holds dec n w
  inputs : ∀ x ∈ fin.inputs.toList, x.1.eval n w = extAt (F := bin320) S x.2.1 x.2.2
  words : ∀ x ∈ fin.words.toList, S x.1 x.2.1 = x.2.2

structure Inv (n : Nat) (w : Seg) (st : LSt) (vs : VSt bin320) : Prop where
  ok : vs.ok = true
  len : st.forms.size = vs.regs.length
  val : ∀ i, (st.form i).eval n w = vs.x i

theorem form_push (st st' : LSt) (f : Form) (h : st'.forms = st.forms.push f) (i : Nat) :
    st'.form i = if i = st.forms.size then f else st.form i := by
  simp only [LSt.form, formOf, h, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> simp_all

theorem Inv.pushF {w : Seg} {st : LSt} {vs : VSt bin320} (h : Inv n w st vs) (st' : LSt) (f : Form)
    (hf' : st'.forms = st.forms.push f) (v : BinExt320) (hf : f.eval n w = v) :
    Inv n w st' { vs with regs := vs.regs ++ [v] } where
  ok := h.ok
  len := by simp [hf', h.len]
  val i := by
    rw [form_push st st' f hf', TransparentSheetpan.VSt.x_append, h.len]
    split
    · exact hf
    · exact h.val i

theorem Inv.pushOf {w : Seg} {st : LSt} {vs : VSt bin320} (h : Inv n w st vs) (st' : LSt) (f : Form)
    (hfs : st'.forms = st.forms) {v : BinExt320} (hf : f.eval n w = v) :
    Inv n w (st'.push f) { vs with regs := vs.regs ++ [v] } :=
  h.pushF _ f (by simp only [LSt.push, hfs]) v hf

theorem plain_forms (st : LSt) (f : Form) : (st.plain f).2.forms = st.forms := by
  unfold LSt.plain; split <;> rfl

theorem scale_forms (st : LSt) (a : Aff) (k : BinExt320) : (st.scale a k).2.forms = st.forms := by
  unfold LSt.scale; split <;> (try split) <;> (try split) <;> rfl

theorem linFold_forms (src : Array Form) : ∀ (ts : List (Nat × BinExt320)) (acc : Form × LSt),
    (linFold src acc ts).2.forms = acc.2.forms
  | [], _ => rfl
  | (i, k) :: ts, acc => by
    simp only [linFold]
    split
    · exact linFold_forms src ts _
    · rw [linFold_forms src ts _]; exact (scale_forms ..).trans (plain_forms ..)

theorem define_eval {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) (st : LSt) (a b c : Aff)
    (hle : (st.define a b c).2.Le fin) :
    (st.define a b c).1.eval n w = a.eval n w * b.eval n w + c.eval n w := by
  show (Aff.atom _).eval n w = _
  rw [Aff.eval_atom]
  exact defRow_holds w a b c st.next (hg.rows _ (hle.rows _ (push_mem st.rows _)))

theorem plain_eval {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) (st : LSt) (f : Form)
    (hle : (st.plain f).2.Le fin) : (st.plain f).1.eval n w = f.eval n w := by
  obtain ⟨aff, prod⟩ := f
  cases prod with
  | none => rfl
  | some p => exact define_eval hg st p.1 p.2 aff hle

theorem scale_eval {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) (st : LSt) (a : Aff) (k : BinExt320)
    (hle : (st.scale a k).2.Le fin) : (st.scale a k).1.eval n w = k * a.eval n w := by
  by_cases h0 : k = 0
  · simp only [LSt.scale, h0, ↓reduceIte, Aff.eval_empty]; grind
  by_cases h1 : k = 1
  · simp only [LSt.scale, h1, ↓reduceIte]; grind
  by_cases he : a.atoms.isEmpty = true
  · simp only [LSt.scale, h0, h1, he, ↓reduceIte, Aff.eval_ofConst, Aff.eval_const_of_isEmpty w a he]
  · simp only [LSt.scale, h0, h1, he, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    rw [define_eval hg _ _ _ _ hle, Aff.eval_ofConst, Aff.eval_empty]
    grind

/-- A value that is kept is pushed with its value. -/
theorem keep_push {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) (once : Nat → Bool) (st : LSt) (f : Form)
    (hle : (st.keep once f).Le fin) : ∃ g, (st.keep once f).forms = st.forms.push g ∧ g.eval n w = f.eval n w := by
  obtain ⟨aff, prod⟩ := f
  unfold LSt.keep at hle ⊢
  split at hle
  next h => rw [ite_eq_left h]; exact ⟨_, rfl, rfl⟩
  next h =>
    rw [ite_eq_right h]
    cases prod with
    | none =>
      refine ⟨.of (st.define {} {} aff).1, rfl, ?_⟩
      rw [Form.eval_of, define_eval hg _ _ _ _ ((push_le _ _).trans hle), Aff.eval_empty]
      show _ = aff.eval n w
      grind
    | some p => exact ⟨.of (st.define p.1 p.2 aff).1, rfl, define_eval hg _ _ _ _ ((push_le _ _).trans hle)⟩

theorem linFold_eval {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) (src : Array Form) {vs : VSt bin320}
    (hsrc : ∀ i, (formOf src i).eval n w = vs.x i) :
    ∀ (ts : List (Nat × BinExt320)) (acc : Form × LSt) (accV : BinExt320),
      (linFold src acc ts).2.Le fin → acc.1.eval n w = accV →
      (linFold src acc ts).1.eval n w = ts.foldl (fun acc t => acc + t.2 * vs.x t.1) accV
  | [], _, _, _, h => h
  | (i, k) :: ts, acc, accV, hle, h => by
    have hi := hsrc i
    simp only [linFold, List.foldl_cons] at hle ⊢
    split at hle
    next hc =>
      rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
      refine linFold_eval hg src hsrc ts _ _ hle ?_
      obtain ⟨hp, rfl⟩ := hc
      have ha : acc.1.aff.eval n w = accV := by rw [← h, Form.eval, hp]
      cases hq : (formOf src i).prod with
      | none =>
        simp only [Form.eval, hq] at hi ⊢
        rw [Aff.eval_add, ha, hi]; grind
      | some p =>
        simp only [Form.eval, hq] at hi ⊢
        rw [Aff.eval_add, ha, ← hi]; grind
    next hc =>
      rw [ite_eq_right hc]
      have h2 := (linFold_le src ts _).trans hle
      have hs := scale_eval hg _ (acc.2.plain (formOf src i)).1 k h2
      have hp := plain_eval hg acc.2 (formOf src i) ((scale_le ..).trans h2)
      refine linFold_eval hg src hsrc ts _ _ hle ?_
      rw [hp, hi] at hs
      cases hq : acc.1.prod with
      | none =>
        simp only [Form.eval, hq] at h ⊢
        rw [Aff.eval_add, hs, h]
      | some p =>
        simp only [Form.eval, hq] at h ⊢
        rw [Aff.eval_add, hs, ← h]; grind

/-- An earlier input is one of the state's, of the same place. -/
theorem earlier_mem (st : LSt) (s off : Nat) (a : Aff) (h : st.earlier s off = some a) :
    (a, s, off) ∈ st.inputs.toList := by
  unfold LSt.earlier at h
  split at h
  · cases h
  next i _ =>
    split at h
    next x hx =>
      split at h
      next he =>
        cases h
        obtain ⟨rfl, rfl⟩ := he
        exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx)
      · cases h
    · cases h

/-- Whatever a new input is given, its form is that, and it is an input of the state. -/
theorem fresh_input (hand : Nat → Option Nat) (st : LSt) (s off : Nat) :
    ∃ f, (st.fresh place hand s off).forms = st.forms.push (.of f) ∧ (f, s, off) ∈ (st.fresh place hand s off).inputs.toList := by
  exact ⟨_, rfl, push_mem st.inputs _⟩

theorem zero_forms (st : LSt) (f : Form) : (st.zero f).forms = st.forms := by
  unfold LSt.zero
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem zero_eval {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) (st : LSt) (f : Form)
    (hle : (st.zero f).Le fin) : f.eval n w = 0 := by
  obtain ⟨aff, prod⟩ := f
  have h0 : ({} : Lin).eval dec n w 0 = 0 := rfl
  unfold LSt.zero at hle
  cases prod with
  | some p =>
    have hr := gate_holds w _ _ _ _ (hg.rows _ (hle.rows _ (push_mem st.rows (gate p.1.lin p.2.lin aff.lin none))))
    simp only [Aff.lin_eval] at hr
    exact hr
  | none =>
    show aff.eval n w = 0
    simp only at hle
    split at hle
    next he =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at he
      rw [← Aff.lin_eval]
      have hc : aff.lin.const = toLimbs aff.const := rfl
      simp only [Lin.eval, he.1, List.foldr_nil, hc, toLimbs_eval, he.2]
    next =>
      have hr := gate_holds w _ _ _ _ (hg.rows _ (hle.rows _ (push_mem st.rows (gate {} {} aff.lin none))))
      simp only [h0, Aff.lin_eval] at hr
      grind

theorem step_inv {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) (st : LSt) (vs : VSt bin320) (op : VOp bin320)
    (hle : (st.step place hint op).Le fin) (h : Inv n w st vs) : Inv n w (st.step place hint op) (vstep S vs op) := by
  cases op with
  | input s off =>
    cases ha : st.earlier s off with
    | some a =>
      simp only [LSt.step, ha] at hle ⊢
      exact h.pushOf st _ rfl (hg.inputs _ (hle.inputs _ (earlier_mem st s off a ha)))
    | none =>
      simp only [LSt.step, ha] at hle ⊢
      obtain ⟨f, hf, hm⟩ := fresh_input (place := place) hint.hand st s off
      exact h.pushF _ (.of f) hf _ (hg.inputs _ (hle.inputs _ hm))
  | const c => exact h.pushF _ (.of (.ofConst c)) rfl c rfl
  | lin c ts =>
    simp only [LSt.step] at hle ⊢
    obtain ⟨g, hf, he⟩ := keep_push hg hint.once _ _ hle
    refine h.pushF _ g (by rw [hf, linFold_forms]) _ (he.trans ?_)
    exact linFold_eval hg st.forms h.val ts _ c ((keep_le ..).trans hle) rfl
  | mul a b =>
    simp only [LSt.step] at hle ⊢
    have key : ∀ (x : Aff × LSt) (y : Aff × LSt), x = st.plain (st.form a) → y = x.2.plain (st.form b) → y.2.Le fin →
        x.1.eval n w = vs.x a ∧ y.1.eval n w = vs.x b ∧ y.2.forms = st.forms := by
      rintro x y rfl rfl hy
      exact ⟨(plain_eval hg _ _ ((plain_le ..).trans hy)).trans (h.val a), (plain_eval hg _ _ hy).trans (h.val b),
        (plain_forms ..).trans (plain_forms ..)⟩
    generalize hx : st.plain (st.form a) = x at hle ⊢
    generalize hy : x.2.plain (st.form b) = y at hle ⊢
    by_cases ha : x.1.atoms.isEmpty = true
    · simp only [ha, ↓reduceIte] at hle ⊢
      have hs := (push_le _ _).trans hle
      obtain ⟨ea, eb, ef⟩ := key x y hx.symm hy.symm ((scale_le ..).trans hs)
      refine h.pushOf _ _ ((scale_forms _ _ _).trans ef) ?_
      rw [Form.eval_of, scale_eval hg _ _ _ hs, ← Aff.eval_const_of_isEmpty w _ ha, ea, eb]
    by_cases hb : y.1.atoms.isEmpty = true
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      have hs := (push_le _ _).trans hle
      obtain ⟨ea, eb, ef⟩ := key x y hx.symm hy.symm ((scale_le ..).trans hs)
      refine h.pushOf _ _ ((scale_forms _ _ _).trans ef) ?_
      rw [Form.eval_of, scale_eval hg _ _ _ hs, ← Aff.eval_const_of_isEmpty w _ hb, ea, eb]
      grind
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      obtain ⟨ea, eb, ef⟩ := key x y hx.symm hy.symm ((keep_le ..).trans hle)
      obtain ⟨g, hf, he⟩ := keep_push hg hint.once _ _ hle
      refine h.pushF _ g (by rw [hf, ef]) _ (he.trans ?_)
      show x.1.eval n w * y.1.eval n w + ({} : Aff).eval n w = _
      rw [ea, eb, Aff.eval_empty]; grind
  | zero a =>
    have hv : vs.x a = 0 := (h.val a).symm.trans (zero_eval hg st _ hle)
    have hf : (st.step place hint (.zero a)).forms = st.forms := zero_forms ..
    refine ⟨?_, by rw [hf]; exact h.len, fun i => by
      show (formOf (st.step place hint (.zero a)).forms i).eval n w = _
      rw [hf]; exact h.val i⟩
    show (vs.ok && decide (vs.x a = 0)) = true
    rw [h.ok, hv]; simp
  | word s off wd =>
    have hw := hg.words _ (hle.words _ (push_mem st.words (s, off, wd)))
    refine ⟨?_, h.len, h.val⟩
    show (vs.ok && decide (S s off = wd)) = true
    rw [h.ok]
    simpa using hw

theorem foldl_inv {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) :
    ∀ (prog : List (VOp bin320)) (st : LSt) (vs : VSt bin320), (prog.foldl (LSt.step place hint) st).Le fin → Inv n w st vs →
      Inv n w (prog.foldl (LSt.step place hint) st) (prog.foldl (vstep S) vs)
  | [], _, _, _, h => h
  | op :: prog, st, vs, hle, h =>
    foldl_inv hg prog (st.step place hint op) (vstep S vs op) hle
      (step_inv hg st vs op ((foldl_le prog _).trans hle) h)

theorem progs_accept {fin : LSt} {w : Seg} {S : Streams} (hg : Good n fin w S) :
    ∀ (progs : List (List (VOp bin320))) (st : LSt), (progs.foldl (LSt.prog place) st).Le fin → ∀ p ∈ progs, accepts p S
  | p :: ps, st, hle, q, hq => by
    have hp : (st.prog place p).Le fin := (progs_le ps _).trans hle
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (foldl_inv hg q _ ⟨[], true⟩ hp ⟨rfl, rfl, fun i => by
        show ((#[] : Array Form).getD i {}).eval n w = ([] : List BinExt320).getD i 0
        rfl⟩).ok
    · exact progs_accept hg ps _ hle q hq

/-- **Soundness of the lowering of several programs**: rows that hold, atoms that hold their streams' values and public words
that are the streams' make every program accept the streams. -/
theorem lowerAll_sound (place : Nat → Nat → Option Atom) (base : Nat) (progs : List (List (VOp bin320))) (S : Streams)
    (w : Seg) (hg : Good n (lowerAll place base progs) w S) : ∀ p ∈ progs, accepts p S :=
  progs_accept hg progs _ (.refl _)

/-- The rows, over one lane of `2^n` slots. No slot has a word that has to be zero: a slot holds a value's five words, or
eight words of their own. -/
def region (n : Nat) (st : LSt) : Region := { seg := 0, laneVars := 0, slotVars := n, tailEnd := some 0, rows := st.rows.toList }

theorem region_sound (place : Nat → Nat → Option Atom) (base : Nat) (progs : List (List (VOp bin320))) (S : Streams)
    (w : Seg) (hr : (region n (lowerAll place base progs)).Holds dec w)
    (hin : ∀ x ∈ (lowerAll place base progs).inputs.toList, x.1.eval n w = extAt (F := bin320) S x.2.1 x.2.2)
    (hw : ∀ x ∈ (lowerAll place base progs).words.toList, S x.1 x.2.1 = x.2.2) : ∀ p ∈ progs, accepts p S :=
  lowerAll_sound place base progs S w ⟨hr.1, hin, hw⟩

#assert_std_axioms lowerAll_sound region_sound

end PanZk.Zkvm.CycleLeafRows
