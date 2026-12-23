import Dsig.Piop.Core
import Std.Data.HashSet.Lemmas

/-! # `Dsig.Hypergraph.Ir`: the open-hypergraph circuit IR of `dsig-hypergraph`

The relation the hypergraph provers of `crates/dsig-hypergraph` check, as data:

* `WSort`, `Op`, `QTerm` mirror the Rust `Sort`, `Op`, `QTerm` of
  `crates/dsig-hypergraph/src/open_hypergraph.rs` constructor for constructor; `Op.arity`,
  `Op.payloadLen`, `Op.payloadAt`, `Op.sourceSort` mirror the methods of the same names, and
  `Op.terms` mirrors `Op::for_each_term` term for term and in the same order (the zero
  coefficients `MatVec` and `RankOneUpdate` skip are skipped here too).
* `Hg` is the flat CSR form, field for field: `wires`, `ops`, `sOffsets`/`sWires`,
  `tOffsets`/`tWires`, `inputs`, `outputs`, `params`. `Hg.edgeList` reads it back as one
  `Edge` per hyperedge.
* `Holds g v` is the relation: every non-`Lookup` edge's target `k` carries the sum of the
  monomials of port `k` (`portVal`), the polynomial identity `prove_optic_adjoint` checks layer
  by layer; a `Lookup` edge reads its public table at an in-range index. The adjoint prover
  checks only the polynomial edges and refuses a graph with a `Lookup`
  (`HgError::Unsupported`); lookups are proved by the Shout argument of
  `optic_shout::prove_optic_with_shout`, which cuts them out of the polynomial part.
* `Hg.evalWires` is the reference evaluator, edge by edge in list order. For an `ordered` graph
  (inputs distinct, every source defined before its edge, every target driven once) it is sound
  (`evalWires_holds`), the only satisfying assignment on the driven wires (`evalWires_unique`),
  and it succeeds whenever a satisfying assignment exists (`evalWires_complete`).
* `Net` is a netlist (edges with their own payloads) and `Net.toHg` its CSR image;
  `toHg_edgeList` shows the CSR accessors recover the netlist edges, so a generator can be
  reasoned about as a list of edges (`holds_toHg_iff`, `ordered_toHg_iff`).

`Hg.wf` mirrors the structural checks of Rust `OpenHypergraph::validate` plus the `u32` bounds of
the Rust field types; it is checked by the emitter (`lean/Main.lean`), not proved per generator.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

inductive WSort where
  | field
  | index
  deriving DecidableEq, Repr

/-- Mirrors Rust `Op`; `off` is the Rust `at` (a payload offset into `params`). -/
inductive Op where
  | const (c : Fp61)
  | add
  | scale (c : Fp61)
  | mul
  | matVec (rows cols off : Nat)
  | varMatVec (rows cols : Nat) (transpose : Bool)
  | outer (rows cols : Nat)
  | rankOneUpdate (d : Nat) (alpha : Fp61)
  | lookup (len off : Nat)
  | gateIndex
  deriving DecidableEq, Repr

namespace Op

/-- `(sources, targets)`. -/
def arity : Op → Nat × Nat
  | .const _ => (0, 1)
  | .add | .mul | .gateIndex => (2, 1)
  | .scale _ => (1, 1)
  | .matVec r c _ => (c, r)
  | .varMatVec r c t => if t then (r * c + r, c) else (r * c + c, r)
  | .outer r c => (r + c, r * c)
  | .rankOneUpdate d _ => (d * d + 2 * d, d * d)
  | .lookup _ _ => (1, 1)

def payloadLen : Op → Nat
  | .matVec r c _ => r * c
  | .lookup len _ => len
  | _ => 0

def payloadAt : Op → Nat
  | .matVec _ _ o | .lookup _ o => o
  | _ => 0

/-- The same operation with its payload at `o`. -/
def withAt (o : Nat) : Op → Op
  | .matVec r c _ => .matVec r c o
  | .lookup len _ => .lookup len o
  | op => op

def sourceSort : Op → WSort
  | .lookup _ _ => .index
  | _ => .field

/-- Expected sort of source port `i` (`Op::source_sort`). -/
def sourceSortAt (op : Op) (i : Nat) : WSort :=
  match op with
  | .lookup _ _ => .index
  | .gateIndex => if i = 0 then .field else .index
  | _ => .field

/-- Expected sort of every target port (`Op::target_sort`). -/
def targetSort : Op → WSort
  | .gateIndex => .index
  | _ => .field

def isQuadratic : Op → Bool
  | .lookup _ _ => false
  | _ => true

theorem payloadLen_withAt (o : Nat) (op : Op) : (op.withAt o).payloadLen = op.payloadLen := by
  cases op <;> rfl

theorem arity_withAt (o : Nat) (op : Op) : (op.withAt o).arity = op.arity := by
  cases op <;> rfl

theorem payloadAt_withAt_of_pos (o : Nat) (op : Op) (h : 0 < op.payloadLen) :
    (op.withAt o).payloadAt = o := by
  cases op <;> simp_all [payloadLen, withAt, payloadAt]

end Op

/-- One monomial of an output port as a polynomial in the source ports (Rust `QTerm`). -/
inductive QTerm where
  | const (c : Fp61)
  | lin (c : Fp61) (a : Nat)
  | bil (c : Fp61) (a b : Nat)
  deriving DecidableEq, Repr

/-- `Op::for_each_term` as a list of `(target port, monomial)`, in the Rust emission order.
`Lookup` has none (Rust panics; `Lookup` is not a polynomial and `edgeOk` treats it apart). -/
def Op.terms (op : Op) (pl : List Fp61) : List (Nat × QTerm) :=
  match op with
  | .const c => [(0, .const c)]
  | .add => [(0, .lin Fp61.one 0), (0, .lin Fp61.one 1)]
  | .scale c => [(0, .lin c 0)]
  | .mul | .gateIndex => [(0, .bil Fp61.one 0 1)]
  | .matVec r c _ =>
    (List.range r).flatMap fun i => (List.range c).flatMap fun j =>
      let m := pl.getD (i * c + j) Fp61.zero
      if m = Fp61.zero then [] else [(i, .lin m j)]
  | .varMatVec r c t =>
    (List.range r).flatMap fun i => (List.range c).map fun j =>
      if t then (j, .bil Fp61.one (i * c + j) (r * c + i))
      else (i, .bil Fp61.one (i * c + j) (r * c + j))
  | .outer r c =>
    (List.range r).flatMap fun i => (List.range c).map fun j =>
      (i * c + j, .bil Fp61.one i (r + j))
  | .rankOneUpdate d alpha =>
    (List.range d).flatMap fun i => (List.range d).flatMap fun j =>
      (if alpha = Fp61.zero then [] else [(i * d + j, .lin alpha (i * d + j))]) ++
        [(i * d + j, .bil Fp61.one (d * d + i) (d * d + d + j))]
  | .lookup _ _ => []

def QTerm.val (ins : List Fp61) : QTerm → Fp61
  | .const c => c
  | .lin c a => Fp61.mul c (ins.getD a Fp61.zero)
  | .bil c a b => Fp61.mul c (Fp61.mul (ins.getD a Fp61.zero) (ins.getD b Fp61.zero))

/-- The value of target port `k`: the sum of its monomials. -/
def portVal (ts : List (Nat × QTerm)) (ins : List Fp61) (k : Nat) : Fp61 :=
  ts.foldr (fun pt acc => if pt.1 = k then Fp61.add (pt.2.val ins) acc else acc) Fp61.zero

/-- One hyperedge with its payload. -/
structure Edge where
  op : Op
  pl : List Fp61
  srcs : List Nat
  tgts : List Nat
  deriving DecidableEq, Repr

abbrev Assign := Nat → Fp61

/-- `some len` for a `Lookup` of a `len`-entry table. -/
def Op.lookupLen? : Op → Option Nat
  | .lookup len _ => some len
  | _ => none

/-- A `Lookup` edge: one source, one target, the source an in-range index, the target the
table entry. -/
def lookupOk (len : Nat) (ed : Edge) (v : Assign) : Bool :=
  ed.srcs.length == 1 && ed.tgts.length == 1 && ed.pl.length == len &&
  decide ((v (ed.srcs.getD 0 0)).val < len) &&
  decide (v (ed.tgts.getD 0 0) = ed.pl.getD (v (ed.srcs.getD 0 0)).val Fp61.zero)

/-- A polynomial edge: the arity, and every target port carries the sum of its monomials. -/
def polyOk (ed : Edge) (v : Assign) : Bool :=
  ed.srcs.length == ed.op.arity.1 && ed.tgts.length == ed.op.arity.2 &&
  (List.range ed.tgts.length).all fun k =>
    decide (v (ed.tgts.getD k 0) = portVal (ed.op.terms ed.pl) (ed.srcs.map v) k)

/-- The edge relation on a wire assignment. -/
def edgeOk (ed : Edge) (v : Assign) : Bool :=
  match ed.op.lookupLen? with
  | some len => lookupOk len ed v
  | none => polyOk ed v

/-! ## The CSR form -/

def slice {α : Type} (xs : List α) (lo hi : Nat) : List α := (xs.drop lo).take (hi - lo)

/-- Mirrors Rust `OpenHypergraph`, field for field. -/
structure Hg where
  wires : List WSort
  ops : List Op
  sOffsets : List Nat
  sWires : List Nat
  tOffsets : List Nat
  tWires : List Nat
  inputs : List Nat
  outputs : List Nat
  params : List Fp61
  deriving DecidableEq, Repr

namespace Hg

def srcs (g : Hg) (e : Nat) : List Nat := slice g.sWires (g.sOffsets.getD e 0) (g.sOffsets.getD (e + 1) 0)
def tgts (g : Hg) (e : Nat) : List Nat := slice g.tWires (g.tOffsets.getD e 0) (g.tOffsets.getD (e + 1) 0)

def payload (g : Hg) (op : Op) : List Fp61 := slice g.params op.payloadAt (op.payloadAt + op.payloadLen)

def edgeList (g : Hg) : List Edge :=
  (List.range g.ops.length).zipWith (fun e op => ⟨op, g.payload op, g.srcs e, g.tgts e⟩) g.ops

/-- The relation: every edge holds. -/
def Holds (g : Hg) (v : Assign) : Prop := ∀ ed ∈ g.edgeList, edgeOk ed v = true

private def csrOk (ne nw : Nat) (off ws : List Nat) : Bool :=
  off.length == ne + 1 && off.head? == some 0 &&
  (List.range ne).all (fun e => decide (off.getD e 0 ≤ off.getD (e + 1) 0)) &&
  off.getD ne 0 == ws.length && ws.all (· < nw)

private def u32 (n : Nat) : Bool := decide (n < 2 ^ 32)

private def opBounded : Op → Bool
  | .const _ | .add | .scale _ | .mul | .gateIndex => true
  | .matVec r c o => u32 r && u32 c && u32 o && u32 (r * c)
  | .varMatVec r c _ => u32 r && u32 c && u32 (r * c + r + c)
  | .outer r c => u32 r && u32 c && u32 (r * c + r + c)
  | .rankOneUpdate d _ => u32 d && u32 (d * d + 2 * d)
  | .lookup len o => u32 len && u32 o

/-- Rust `OpenHypergraph::validate`: CSR shape, ids in range, arities, payload ranges, sorts;
plus the `u32` bounds of the Rust field types. -/
def wf (g : Hg) : Bool :=
  let ne := g.ops.length
  let nw := g.wires.length
  u32 nw && u32 ne && csrOk ne nw g.sOffsets g.sWires && csrOk ne nw g.tOffsets g.tWires &&
  u32 g.sWires.length && u32 g.tWires.length && u32 g.params.length &&
  (g.inputs ++ g.outputs).all (· < nw) &&
  (List.range ne).all fun e =>
    let op := g.ops.getD e .add
    opBounded op &&
    (g.srcs e).length == op.arity.1 && (g.tgts e).length == op.arity.2 &&
    decide (op.payloadAt + op.payloadLen ≤ g.params.length) &&
    (g.srcs e).zipIdx.all (fun (w, i) => g.wires.getD w WSort.field == op.sourceSortAt i) &&
    (g.tgts e).all (fun w => g.wires.getD w WSort.index == op.targetSort)

/-- `wf` over arrays: the compiled `wf` (`wf_eq_arr`). The list form indexes `ops`, `wires` and
the CSR offsets by position, which is quadratic in the size of the graph. -/
def csrOkArr (ne nw : Nat) (off : Array Nat) (ws : List Nat) : Bool :=
  off.size == ne + 1 && off.toList.head? == some 0 &&
  (List.range ne).all (fun e => decide (off.getD e 0 ≤ off.getD (e + 1) 0)) &&
  off.getD ne 0 == ws.length && ws.all (· < nw)

def wfArr (g : Hg) : Bool :=
  let ne := g.ops.length
  let nw := g.wires.length
  let wa := g.wires.toArray
  let oa := g.ops.toArray
  let so := g.sOffsets.toArray
  let sw := g.sWires.toArray
  let to := g.tOffsets.toArray
  let tw := g.tWires.toArray
  let np := g.params.length
  u32 nw && u32 ne && csrOkArr ne nw so g.sWires && csrOkArr ne nw to g.tWires &&
  u32 g.sWires.length && u32 g.tWires.length && u32 np &&
  (g.inputs ++ g.outputs).all (· < nw) &&
  (List.range ne).all fun e =>
    let op := oa.getD e .add
    let ss := (sw.extract (so.getD e 0) (so.getD (e + 1) 0)).toList
    let ts := (tw.extract (to.getD e 0) (to.getD (e + 1) 0)).toList
    opBounded op &&
    ss.length == op.arity.1 && ts.length == op.arity.2 &&
    decide (op.payloadAt + op.payloadLen ≤ np) &&
    ss.zipIdx.all (fun (w, i) => wa.getD w WSort.field == op.sourceSortAt i) &&
    ts.all (fun w => wa.getD w WSort.index == op.targetSort)

@[csimp] theorem wf_eq_arr : @wf = @wfArr := by
  funext g
  simp only [wf, wfArr, csrOk, csrOkArr, srcs, tgts, slice, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, Array.toList_extract, List.size_toArray,
    List.getElem?_toArray, List.toList_toArray]

/-- `edgeList` with the CSR arrays indexed directly: the compiled `edgeList` (`edgeList_eq_arr`). The
list form walks to each edge's offset from the start. -/
def edgeListArr (g : Hg) : List Edge :=
  let so := g.sOffsets.toArray
  let sw := g.sWires.toArray
  let to := g.tOffsets.toArray
  let tw := g.tWires.toArray
  let pa := g.params.toArray
  (List.range g.ops.length).zipWith (fun e op =>
    ⟨op, (pa.extract op.payloadAt (op.payloadAt + op.payloadLen)).toList,
      (sw.extract (so.getD e 0) (so.getD (e + 1) 0)).toList,
      (tw.extract (to.getD e 0) (to.getD (e + 1) 0)).toList⟩) g.ops

@[csimp] theorem edgeList_eq_arr : @edgeList = @edgeListArr := by
  funext g
  simp only [edgeList, edgeListArr, payload, srcs, tgts, slice, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, Array.toList_extract, List.getElem?_toArray, List.toList_toArray]

end Hg

/-! ## Order and the evaluator -/

/-- `decide l.Nodup` with a hash set: the compiled check of large wire lists (`nodupHash_eq`). -/
def nodupH : List Nat → Std.HashSet Nat → Bool
  | [], _ => true
  | x :: xs, h => !h.contains x && nodupH xs (h.insert x)

private theorem all_ne_and (x : Nat) (p : Nat → Bool) : ∀ xs : List Nat,
    (xs.all fun y => !x == y && p y) = (!decide (x ∈ xs) && xs.all p)
  | [] => by simp
  | y :: ys => by
    rw [List.all_cons, List.all_cons, all_ne_and x p ys]
    have hm : decide (x ∈ y :: ys) = ((x == y) || decide (x ∈ ys)) := by
      by_cases h : x = y <;> simp [h]
    rw [hm]
    cases (x == y) <;> cases decide (x ∈ ys) <;> cases p y <;> cases ys.all p <;> rfl

theorem nodupH_spec : ∀ (l : List Nat) (h : Std.HashSet Nat),
    nodupH l h = (decide l.Nodup && l.all fun x => !h.contains x)
  | [], _ => by simp [nodupH]
  | x :: xs, h => by
    rw [nodupH, nodupH_spec xs]
    simp only [Std.HashSet.contains_insert, Bool.not_or, all_ne_and, List.nodup_cons, List.all_cons]
    by_cases hx : h.contains x <;> by_cases hm : x ∈ xs <;> by_cases hn : xs.Nodup <;> simp [hx, hm, hn]

def nodupHash (l : List Nat) : Bool := nodupH l ∅

theorem nodupHash_eq (l : List Nat) : nodupHash l = decide l.Nodup := by
  simp [nodupHash, nodupH_spec]

/-- Every source is defined before its edge, every target is fresh and driven once. -/
def orderedFrom : List Edge → List Nat → Bool
  | [], _ => true
  | ed :: es, d =>
    ed.srcs.all (· ∈ d) && ed.tgts.all (· ∉ d) && decide ed.tgts.Nodup &&
    orderedFrom es (ed.tgts ++ d)

/-- `orderedFrom` with the defined wires in a hash set; the compiled `orderedFrom`
(`orderedFrom_eq_hash`), so emission checks large netlists in linear time. -/
def orderedFromH : List Edge → Std.HashSet Nat → Bool
  | [], _ => true
  | ed :: es, h =>
    ed.srcs.all (fun w => h.contains w) && ed.tgts.all (fun w => !h.contains w) && nodupHash ed.tgts &&
    orderedFromH es (h.insertMany ed.tgts)

theorem orderedFromH_spec : ∀ (es : List Edge) (d : List Nat) (h : Std.HashSet Nat),
    (∀ w, h.contains w = d.contains w) → orderedFromH es h = orderedFrom es d
  | [], _, _, _ => rfl
  | ed :: es, d, h, hh => by
    simp only [orderedFromH, orderedFrom]
    rw [orderedFromH_spec es (ed.tgts ++ d) _ (fun w => by
      rw [Std.HashSet.contains_insertMany_list, hh, List.contains_append, Bool.or_comm])]
    simp [hh, nodupHash_eq]

def orderedFromHash (es : List Edge) (d : List Nat) : Bool := orderedFromH es (Std.HashSet.ofList d)

@[csimp] theorem orderedFrom_eq_hash : @orderedFrom = @orderedFromHash := by
  funext es d
  exact (orderedFromH_spec es d _ fun w => Std.HashSet.contains_ofList).symm

/-- The wires defined after the edges, from `d`. -/
def definedAfter : List Edge → List Nat → List Nat
  | [], d => d
  | ed :: es, d => definedAfter es (ed.tgts ++ d)

def update (v : Assign) (w : Nat) (a : Fp61) : Assign := fun u => if u = w then a else v u

def writeAll : Assign → List Nat → List Fp61 → Assign
  | v, w :: ws, a :: as => writeAll (update v w a) ws as
  | v, _, _ => v

/-- The target values of one edge from its source values, or `none` (an out-of-range lookup or
a shape mismatch). -/
def outVals (ed : Edge) (ins : List Fp61) : Option (List Fp61) :=
  match ed.op.lookupLen? with
  | some len =>
    if ed.srcs.length = 1 ∧ ed.tgts.length = 1 ∧ ed.pl.length = len then
      if (ins.getD 0 Fp61.zero).val < len then some [ed.pl.getD (ins.getD 0 Fp61.zero).val Fp61.zero]
      else none
    else none
  | none =>
    if ed.srcs.length = ed.op.arity.1 ∧ ed.tgts.length = ed.op.arity.2 then
      some ((List.range ed.tgts.length).map (portVal (ed.op.terms ed.pl) ins))
    else none

def evalEdges : List Edge → Assign → Option Assign
  | [], v => some v
  | ed :: es, v =>
    match outVals ed (ed.srcs.map v) with
    | some outs => evalEdges es (writeAll v ed.tgts outs)
    | none => none

/-- Like `outVals`, but totalizes out-of-range `Lookup` reads to `0` (matching
`Dsig.Compiler.PanCatenaWeld` and Rust `emit_box`). -/
def outValsTotal (ed : Edge) (ins : List Fp61) : Option (List Fp61) :=
  match ed.op.lookupLen? with
  | some len =>
    if ed.srcs.length = 1 ∧ ed.tgts.length = 1 ∧ ed.pl.length = len then
      let idx := (ins.getD 0 Fp61.zero).val
      some [if idx < len then ed.pl.getD idx Fp61.zero else Fp61.zero]
    else none
  | none => outVals ed ins

def evalEdgesTotal : List Edge → Assign → Option Assign
  | [], v => some v
  | ed :: es, v =>
    match outValsTotal ed (ed.srcs.map v) with
    | some outs => evalEdgesTotal es (writeAll v ed.tgts outs)
    | none => none

theorem outVals_eq_total {ed : Edge} {ins outs : List Fp61} (h : outVals ed ins = some outs) :
    outValsTotal ed ins = some outs := by
  unfold outValsTotal
  cases hlk : ed.op.lookupLen? with
  | none => exact h
  | some len =>
    simp only [outVals, hlk] at h
    by_cases hsh : ed.srcs.length = 1 ∧ ed.tgts.length = 1 ∧ ed.pl.length = len
    · simp only [hsh] at h ⊢
      by_cases hlt : (ins.getD 0 Fp61.zero).val < len
      · simp only [hlt, ↓reduceIte] at h ⊢; exact h
      · simp only [hlt, ↓reduceIte] at h; cases h
    · simp only [hsh, ↓reduceIte] at h; cases h

theorem evalEdges_eq_total : ∀ (es : List Edge) (v u : Assign),
    evalEdges es v = some u → evalEdgesTotal es v = some u
  | [], v, u, h => by simpa [evalEdges, evalEdgesTotal] using h
  | ed :: es, v, u, h => by
    simp only [evalEdges] at h
    cases ho : outVals ed (ed.srcs.map v) with
    | none => rw [ho] at h; cases h
    | some outs =>
      rw [ho] at h
      simp only [evalEdgesTotal, outVals_eq_total ho]
      exact evalEdges_eq_total es _ u h

namespace Hg

/-- The inputs are distinct, the edges are in order, and every wire is an input or a target. -/
def ordered (g : Hg) : Bool :=
  decide g.inputs.Nodup && orderedFrom g.edgeList g.inputs &&
  (List.range g.wires.length).all (· ∈ definedAfter g.edgeList g.inputs)

/-- `ordered` with the edge list and the set of defined wires computed once: the compiled `ordered`
(`ordered_eq_hash`). -/
def orderedHash (g : Hg) : Bool :=
  let es := g.edgeList
  let ds := Std.HashSet.ofList (definedAfter es g.inputs)
  nodupHash g.inputs && orderedFrom es g.inputs && (List.range g.wires.length).all (fun w => ds.contains w)

@[csimp] theorem ordered_eq_hash : @ordered = @orderedHash := by
  funext g
  simp [ordered, orderedHash, nodupHash_eq, Std.HashSet.contains_ofList]

def defined (g : Hg) : List Nat := definedAfter g.edgeList g.inputs

/-- The value of every wire on inputs `x`. -/
def evalWires (g : Hg) (x : List Fp61) : Option Assign :=
  if x.length = g.inputs.length then evalEdges g.edgeList (writeAll (fun _ => Fp61.zero) g.inputs x)
  else none

def eval (g : Hg) (x : List Fp61) : Option (List Fp61) :=
  (g.evalWires x).map fun v => g.outputs.map v

end Hg

/-! ## Lemmas on `writeAll` -/

theorem getD_of_lt {α : Type} (l : List α) (d : α) {k : Nat} (h : k < l.length) : l.getD k d = l[k] := by
  simp [List.getD, h]

theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_of_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

theorem writeAll_not_mem : ∀ (v : Assign) (ws : List Nat) (as : List Fp61) (u : Nat),
    u ∉ ws → writeAll v ws as u = v u
  | _, [], _, _, _ => by simp [writeAll]
  | _, _ :: _, [], _, _ => by simp [writeAll]
  | v, w :: ws, a :: as, u, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [writeAll]
    rw [writeAll_not_mem _ ws as u h.2]
    simp [update, h.1]

theorem writeAll_getElem : ∀ (v : Assign) (ws : List Nat) (as : List Fp61),
    ws.Nodup → ∀ (hl : as.length = ws.length) (k : Nat) (hk : k < ws.length),
    writeAll v ws as ws[k] = as[k]'(by omega)
  | _, [], _, _, _, _, hk => absurd hk (by simp)
  | _, _ :: _, [], _, h, _, _ => by simp at h
  | v, w :: ws, a :: as, hnd, hl, k, hk => by
    rw [List.nodup_cons] at hnd
    have hl' : as.length = ws.length := by simpa using hl
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, writeAll]
      rw [writeAll_not_mem _ ws as w hnd.1]
      simp [update]
    | succ k =>
      simp only [List.getElem_cons_succ, writeAll]
      exact writeAll_getElem _ ws as hnd.2 hl' k (by simp at hk; omega)

theorem outVals_length {ed : Edge} {ins outs : List Fp61} (h : outVals ed ins = some outs) :
    outs.length = ed.tgts.length := by
  unfold outVals at h
  cases hc : ed.op.lookupLen? with
  | some len =>
    simp only [hc] at h
    split at h
    · rename_i hsz
      split at h
      · cases h; simp [hsz.2.1]
      · cases h
    · cases h
  | none =>
    simp only [hc] at h
    split at h
    · cases h; simp
    · cases h

theorem getD_map_zero {l : List Nat} {v : Assign} (h : 0 < l.length) :
    (l.map v).getD 0 Fp61.zero = v (l.getD 0 0) := by
  cases l with
  | nil => simp at h
  | cons a l => simp

theorem writeAll_getD (v : Assign) (ws : List Nat) (as : List Fp61) (hnd : ws.Nodup)
    (hl : as.length = ws.length) {k : Nat} (hk : k < ws.length) :
    writeAll v ws as (ws.getD k 0) = as.getD k Fp61.zero := by
  rw [getD_of_lt _ _ hk, getD_of_lt _ _ (by omega)]
  exact writeAll_getElem v ws as hnd hl k hk

/-- The step lemma shared by soundness, uniqueness and completeness: if `outVals` of an edge on
the sources' values `v` is `outs`, then an assignment `u` that agrees with `v` on the sources
satisfies the edge iff it carries `outs` on the targets. -/
theorem edgeOk_iff_outVals {ed : Edge} {v u : Assign} {outs : List Fp61}
    (h : outVals ed (ed.srcs.map v) = some outs) (hsrc : ed.srcs.map u = ed.srcs.map v) :
    edgeOk ed u = true ↔ ∀ k < ed.tgts.length, u (ed.tgts.getD k 0) = outs.getD k Fp61.zero := by
  unfold outVals at h
  unfold edgeOk
  cases hc : ed.op.lookupLen? with
  | some len =>
    simp only [hc] at h ⊢
    split at h
    · rename_i hsz
      split at h
      · rename_i hi
        cases h
        have hs0 : u (ed.srcs.getD 0 0) = v (ed.srcs.getD 0 0) := by
          rw [← getD_map_zero (l := ed.srcs) (v := u) (by omega),
            ← getD_map_zero (l := ed.srcs) (v := v) (by omega), hsrc]
        rw [getD_map_zero (l := ed.srcs) (v := v) (by omega)] at hi ⊢
        have hL : lookupOk len ed u =
            decide (u (ed.tgts.getD 0 0) = ed.pl.getD (v (ed.srcs.getD 0 0)).val Fp61.zero) := by
          unfold lookupOk
          rw [hs0]
          simp only [hsz.1, hsz.2.1, hsz.2.2, beq_self_eq_true, Bool.true_and, hi, decide_true]
        rw [hL]
        simp only [decide_eq_true_eq]
        constructor
        · intro h0 k hk
          obtain rfl : k = 0 := by omega
          rw [h0]; rfl
        · intro hT
          rw [hT 0 (by omega)]; rfl
      · cases h
    · cases h
  | none =>
    simp only [hc] at h ⊢
    split at h
    · rename_i hsz
      cases h
      simp only [polyOk, hsz.1, hsz.2, beq_self_eq_true, Bool.true_and, List.all_eq_true,
        List.mem_range, decide_eq_true_eq, hsrc]
      constructor
      · intro hT k hk
        rw [hT k hk, getD_of_lt _ _ (by simp; exact hk), List.getElem_map, List.getElem_range]
      · intro hT k hk
        rw [hT k hk, getD_of_lt _ _ (by simp; exact hk), List.getElem_map, List.getElem_range]
    · cases h

/-- Running the edge's `outVals` from source values `u` succeeds when `u` satisfies the edge. -/
theorem outVals_of_edgeOk {ed : Edge} {u : Assign} (h : edgeOk ed u = true) :
    ∃ outs, outVals ed (ed.srcs.map u) = some outs := by
  unfold edgeOk at h
  unfold outVals
  cases hc : ed.op.lookupLen? with
  | some len =>
    simp only [hc, lookupOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h0⟩, h3⟩, _⟩ := h
    rw [ite_of_pos ⟨h1, h2, h0⟩, getD_map_zero (by omega), ite_of_pos h3]
    exact ⟨_, rfl⟩
  | none =>
    simp only [hc, polyOk, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [ite_of_pos h.1]
    exact ⟨_, rfl⟩

/-! ## Soundness, uniqueness and completeness of the evaluator -/

/-- Edges evaluated from `v` on defined wires `d`: every edge holds at the result, and the
result keeps `v` on `d`. -/
theorem evalEdges_sound : ∀ (es : List Edge) (d : List Nat) (v v' : Assign),
    orderedFrom es d = true → evalEdges es v = some v' →
    (∀ ed ∈ es, edgeOk ed v' = true) ∧ (∀ w ∈ d, v' w = v w)
  | [], _, v, v', _, h => by
    simp only [evalEdges, Option.some.injEq] at h
    subst h; simp
  | ed :: es, d, v, v', ho, h => by
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hs, ht⟩, hnd⟩, hrest⟩ := ho
    simp only [evalEdges] at h
    split at h
    · rename_i outs hout
      have hlen := outVals_length hout
      obtain ⟨hall, hkeep⟩ := evalEdges_sound es _ _ v' hrest h
      have hkeepd : ∀ w ∈ d, v' w = v w := by
        intro w hw
        rw [hkeep w (List.mem_append_right _ hw)]
        exact writeAll_not_mem v ed.tgts outs w (fun hm => ht w hm hw)
      refine ⟨?_, hkeepd⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · have hsrc : e.srcs.map v' = e.srcs.map v :=
          List.map_congr_left fun w hw => hkeepd w (hs w hw)
        refine (edgeOk_iff_outVals hout hsrc).mpr fun k hk => ?_
        rw [hkeep _ (List.mem_append_left _ (by rw [getD_of_lt _ _ hk]; exact List.getElem_mem hk))]
        exact writeAll_getD v e.tgts outs hnd hlen hk
      · exact hall e he
    · cases h

/-- One edge: an assignment that satisfies it and agrees with `v` on `d` agrees with the
written assignment on `tgts ++ d`. -/
theorem step_agree {ed : Edge} {d : List Nat} {v u : Assign} {outs : List Fp61}
    (hs : ∀ w ∈ ed.srcs, w ∈ d) (ht : ∀ w ∈ ed.tgts, w ∉ d) (hnd : ed.tgts.Nodup)
    (hout : outVals ed (ed.srcs.map v) = some outs) (hed : edgeOk ed u = true)
    (hd : ∀ w ∈ d, u w = v w) : ∀ w ∈ ed.tgts ++ d, u w = writeAll v ed.tgts outs w := by
  have hlen := outVals_length hout
  have hsrc : ed.srcs.map u = ed.srcs.map v := List.map_congr_left fun w hw => hd w (hs w hw)
  have hT := (edgeOk_iff_outVals hout hsrc).mp hed
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rw [← getD_of_lt _ 0 hk, writeAll_getD v ed.tgts outs hnd hlen hk, hT k hk]
  · rw [hd w hw]
    exact (writeAll_not_mem v ed.tgts outs w (fun hm => ht w hm hw)).symm

/-- Any assignment on which the edges hold and which agrees with `v` on `d` agrees with the
evaluator on every wire defined after the edges. -/
theorem evalEdges_unique : ∀ (es : List Edge) (d : List Nat) (v v' u : Assign),
    orderedFrom es d = true → evalEdges es v = some v' →
    (∀ ed ∈ es, edgeOk ed u = true) → (∀ w ∈ d, u w = v w) →
    ∀ w ∈ definedAfter es d, u w = v' w
  | [], d, v, v', u, _, h, _, hd => by
    simp only [evalEdges, Option.some.injEq] at h
    subst h; simpa [definedAfter] using hd
  | ed :: es, d, v, v', u, ho, h, hu, hd => by
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hs, ht⟩, hnd⟩, hrest⟩ := ho
    simp only [evalEdges] at h
    split at h
    · rename_i outs hout
      exact evalEdges_unique es _ _ v' u hrest h (fun e he => hu e (List.mem_cons_of_mem _ he))
        (step_agree hs ht hnd hout (hu ed (List.mem_cons_self ..)) hd)
    · cases h

/-- If some assignment that agrees with `v` on `d` satisfies the edges, the evaluator succeeds. -/
theorem evalEdges_complete : ∀ (es : List Edge) (d : List Nat) (v u : Assign),
    orderedFrom es d = true → (∀ ed ∈ es, edgeOk ed u = true) → (∀ w ∈ d, u w = v w) →
    ∃ v', evalEdges es v = some v'
  | [], _, v, _, _, _, _ => ⟨v, rfl⟩
  | ed :: es, d, v, u, ho, hu, hd => by
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hs, ht⟩, hnd⟩, hrest⟩ := ho
    have hed := hu ed (List.mem_cons_self ..)
    have hsrc : ed.srcs.map u = ed.srcs.map v := List.map_congr_left fun w hw => hd w (hs w hw)
    obtain ⟨outs, hout⟩ := outVals_of_edgeOk hed
    rw [hsrc] at hout
    obtain ⟨v', hv'⟩ := evalEdges_complete es _ _ u hrest
      (fun e he => hu e (List.mem_cons_of_mem _ he)) (step_agree hs ht hnd hout hed hd)
    exact ⟨v', by simp [evalEdges, hout, hv']⟩

theorem writeAll_inputs (ws : List Nat) (xs : List Fp61) (hnd : ws.Nodup) (hl : xs.length = ws.length) :
    ∀ (k : Nat) (hk : k < ws.length), writeAll (fun _ => Fp61.zero) ws xs ws[k] = xs[k]'(by omega) :=
  writeAll_getElem _ ws xs hnd hl

/-- **Evaluator soundness.** On an ordered graph the evaluator's assignment carries the inputs
and satisfies every edge. -/
theorem evalWires_holds {g : Hg} {x : List Fp61} {v : Assign} (hord : g.ordered = true)
    (h : g.evalWires x = some v) :
    g.Holds v ∧ ∃ hl : x.length = g.inputs.length,
      ∀ (k : Nat) (hk : k < g.inputs.length), v g.inputs[k] = x[k]'(by omega) := by
  unfold Hg.evalWires at h
  split at h
  · rename_i hl
    unfold Hg.ordered at hord
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
    obtain ⟨⟨hnd, ho⟩, _⟩ := hord
    obtain ⟨hall, hkeep⟩ := evalEdges_sound _ _ _ _ ho h
    refine ⟨hall, hl, fun k hk => ?_⟩
    rw [hkeep _ (List.getElem_mem hk)]
    exact writeAll_inputs _ _ hnd hl k hk
  · cases h

/-- **Uniqueness.** On an ordered graph every assignment that satisfies the relation and carries
the inputs is the evaluator's, on every wire (an ordered graph drives every wire). -/
theorem evalWires_unique {g : Hg} {x : List Fp61} {v u : Assign} (hord : g.ordered = true)
    (h : g.evalWires x = some v) (hu : g.Holds u)
    (hin : ∀ (k : Nat) (hk : k < g.inputs.length) (hx : k < x.length), u g.inputs[k] = x[k]) :
    ∀ w < g.wires.length, u w = v w := by
  unfold Hg.evalWires at h
  split at h
  · rename_i hl
    unfold Hg.ordered at hord
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hord
    obtain ⟨⟨hnd, ho⟩, hdrv⟩ := hord
    intro w hw
    refine evalEdges_unique _ _ _ _ u ho h hu ?_ w (hdrv w hw)
    intro w' hw'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw'
    rw [writeAll_inputs _ _ hnd hl k hk]
    exact hin k hk (by omega)
  · cases h

/-- **Completeness.** On an ordered graph, if some assignment satisfies the relation and carries
inputs `x`, the evaluator succeeds on `x`. -/
theorem evalWires_complete {g : Hg} {x : List Fp61} {u : Assign} (hord : g.ordered = true)
    (hl : x.length = g.inputs.length) (hu : g.Holds u)
    (hin : ∀ (k : Nat) (hk : k < g.inputs.length), u g.inputs[k] = x[k]'(by omega)) :
    ∃ v, g.evalWires x = some v := by
  unfold Hg.ordered at hord
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
  obtain ⟨⟨hnd, ho⟩, _⟩ := hord
  unfold Hg.evalWires
  rw [ite_of_pos hl]
  refine evalEdges_complete _ _ _ u ho hu ?_
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  rw [writeAll_inputs _ _ hnd hl k hk]
  exact hin k hk

end Dsig.Hypergraph
