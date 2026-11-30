import Dsig.Ir.UnifiedSatAndDcbor
import Std.Data.HashMap.Lemmas

/-! # `Dsig.Ir.SatFast`: a compiled `checkSatBool` that runs on the shipped descriptors

`checkSatBool` reads a column by `List.find?` over the table's columns on every cell, and its
LogUp, LinMem and range-bound checks recompute a weighted count over every entry for every
entry, so it is quadratic in the rows. That is fine for `decide` on small fixtures and hopeless
on a `2^18`-row table. `checkSatBool_eq_fast` is a `csimp` equality: code compiled with this
module imported runs `checkSatBoolFast`, which

* finds each table once per constraint in a hash map built once (`tableMap_get`),
* resolves column names through a hash map built once per table (`colMap_get`), and
* replaces every `tupleWeightSum` and `List.count` by a lookup in a hash map built once per
  constraint (`weightMap_getD`, `countMap_getD`).

Proofs, and code that does not import this module, keep `checkSatBool`.
-/
namespace Dsig.Ir

open Dsig.Piop

set_option autoImplicit false

instance instHashableFp61 : Hashable Fp61 := ⟨fun a => hash a.val⟩

instance instLawfulHashableFp61 : LawfulHashable Fp61 where
  hash_eq a b h := by rw [eq_of_beq h]

/-! ## Column and table lookup -/

/-- The first column of each name, keyed by name. -/
def colMap (cs : List EmitColumn) : Std.HashMap String EmitColumn :=
  cs.foldr (fun c m => m.insert c.name c) {}

theorem colMap_get (cs : List EmitColumn) (n : String) :
    (colMap cs)[n]? = cs.find? (fun c => c.name == n) := by
  induction cs with
  | nil => simp [colMap]
  | cons c cs ih =>
    simp only [colMap, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, ih]
    by_cases h : c.name = n <;> simp [h]

/-- The first table of each name, with its column map. -/
def tableMap (ts : List EmitTable) : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn) :=
  ts.foldr (fun t m => m.insert t.name (t, colMap t.columns)) {}

theorem tableMap_get (ts : List EmitTable) (n : String) :
    (tableMap ts)[n]? = (ts.find? (fun t => t.name == n)).map (fun t => (t, colMap t.columns)) := by
  induction ts with
  | nil => simp [tableMap]
  | cons t ts ih =>
    simp only [tableMap, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, ih]
    by_cases h : t.name = n <;> simp [h]

/-- `evalEmitColAt` with the column found in `cm` instead of by `List.find?`. -/
def evalColFast {d : CanonicalDescriptor} (cm : Std.HashMap String EmitColumn)
    (pub : PublicAssign d) (w : WitnessAssign d) (t : EmitTable) (r : Nat) (colName : String) : Fp61 :=
  match cm[colName]? with
  | some (.committed n) => w t.name n r
  | some (.pubCol n) => pub t.name n r
  | some (.preprocessedIndex _) => Fp61.ofNat r
  | some (.preprocessedValues _ vs) => Fp61.ofNat (vs[r]?.getD 0)
  | none => Fp61.ofNat 0

theorem evalColFast_eq {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (r : Nat) :
    evalColFast (colMap t.columns) pub w t r = evalEmitColAt pub w t r := by
  funext n
  simp only [evalColFast, colMap_get]
  rfl

/-! ## Weighted counts in a hash map -/

/-- `tupleWeightSum es` at every tuple, in one pass. -/
def weightMap (es : List (Fp61 × List Fp61)) : Std.HashMap (List Fp61) Fp61 :=
  es.foldr (fun e m => m.insert e.2 (CommRingOps.add e.1 (m.getD e.2 (Fp61.ofNat 0)))) {}

theorem ofNat_zero_add (a : Fp61) : CommRingOps.add (Fp61.ofNat 0) a = a :=
  Fp61.ext (by simp [CommRingOps.add, Fp61.add, Fp61.ofNat, Nat.mod_eq_of_lt a.isLt])

theorem weightMap_getD (es : List (Fp61 × List Fp61)) (tup : List Fp61) :
    (weightMap es).getD tup (Fp61.ofNat 0) = tupleWeightSum es tup := by
  induction es with
  | nil => simp [weightMap, tupleWeightSum]
  | cons e es ih =>
    obtain ⟨wt, t⟩ := e
    simp only [weightMap, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert, tupleWeightSum]
    by_cases h : t = tup
    · subst h; simp [ih]
    · have hb : (t == tup) = false := by simpa using h
      simp only [hb, ih, Bool.false_eq_true, ↓reduceIte, ofNat_zero_add]

/-- `List.count` at every element, in one pass. -/
def countMap (l : List (List Fp61)) : Std.HashMap (List Fp61) Nat :=
  l.foldr (fun x m => m.insert x (m.getD x 0 + 1)) {}

theorem countMap_getD (l : List (List Fp61)) (tup : List Fp61) :
    (countMap l).getD tup 0 = l.count tup := by
  induction l with
  | nil => simp [countMap]
  | cons x l ih =>
    simp only [countMap, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert, List.count_cons]
    by_cases h : x = tup
    · subst h; simp [ih]
    · have hb : (x == tup) = false := by simpa using h
      simp [hb, ih]

/-! ## The four constraint kinds -/

def polyGateSatFast {d : CanonicalDescriptor}
    (tm : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn))
    (pub : PublicAssign d) (w : WitnessAssign d) (g : EmitPolyGate) : Bool :=
  match tm[g.table]? with
  | none => false
  | some (t, cm) =>
    (List.range (1 <<< t.logRows)).all fun r =>
      evalEmitExpr (evalColFast cm pub w t r) g.expr == Fp61.ofNat 0

theorem polyGateSatFast_eq (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (g : EmitPolyGate) : polyGateSatFast (tableMap d.tables) pub w g = polyGateSat d pub w g := by
  simp only [polyGateSatFast, polyGateSat, tableMap_get]
  generalize d.tables.find? (fun t => t.name == g.table) = o
  rcases o with _ | t
  · rfl
  · simp only [Option.map_some, evalColFast_eq]

def pullSourceEntriesFast {d : CanonicalDescriptor}
    (tm : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn))
    (pub : PublicAssign d) (w : WitnessAssign d) (s : EmitPullSource) :
    Option (List (Fp61 × List Fp61)) :=
  tm[s.table]?.map fun (src, cs) =>
    (List.range (1 <<< src.logRows)).map fun r =>
      let env := evalColFast cs pub w src r
      (evalEmitExpr env s.selector, evalEmitTuple env s.tuple)

theorem pullSourceEntriesFast_eq (d : CanonicalDescriptor) (pub : PublicAssign d)
    (w : WitnessAssign d) (s : EmitPullSource) :
    pullSourceEntriesFast (tableMap d.tables) pub w s = pullSourceEntries d pub w s := by
  simp only [pullSourceEntriesFast, pullSourceEntries, tableMap_get]
  generalize d.tables.find? (fun t => t.name == s.table) = o
  rcases o with _ | src
  · rfl
  · simp only [Option.map_some, evalColFast_eq]

def pullSourcesEntriesFast {d : CanonicalDescriptor}
    (tm : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn))
    (pub : PublicAssign d) (w : WitnessAssign d) :
    List EmitPullSource → Option (List (Fp61 × List Fp61))
  | [] => some []
  | s :: ss =>
    match pullSourceEntriesFast tm pub w s, pullSourcesEntriesFast tm pub w ss with
    | some e, some es => some (e ++ es)
    | _, _ => none

theorem pullSourcesEntriesFast_eq (d : CanonicalDescriptor) (pub : PublicAssign d)
    (w : WitnessAssign d) (ss : List EmitPullSource) :
    pullSourcesEntriesFast (tableMap d.tables) pub w ss = pullSourcesEntries d pub w ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [pullSourcesEntriesFast, pullSourcesEntries_cons, pullSourceEntriesFast_eq, ih]
    rfl

def logupPullSatFast {d : CanonicalDescriptor}
    (tm : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn))
    (pub : PublicAssign d) (w : WitnessAssign d) (p : EmitLogUpPull) : Bool :=
  match pullSourcesEntriesFast tm pub w p.sources, tm[p.target]? with
  | some srcEntries, some (tgt, ct) =>
    let tgtEntries := (List.range (1 <<< tgt.logRows)).map fun j =>
      let env := evalColFast ct pub w tgt j
      (evalEmitExpr env (.col p.multiplicity), evalEmitTuple env p.targetTuple)
    let ms := weightMap srcEntries
    let mt := weightMap tgtEntries
    srcEntries.all (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) &&
    (srcEntries ++ tgtEntries).all (fun (_, tup) =>
      ms.getD tup (Fp61.ofNat 0) == mt.getD tup (Fp61.ofNat 0))
  | _, _ => false

theorem logupPullSatFast_eq (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (p : EmitLogUpPull) : logupPullSatFast (tableMap d.tables) pub w p = logupPullSat d pub w p := by
  simp only [logupPullSatFast, logupPullSat, tableMap_get, pullSourcesEntriesFast_eq]
  generalize pullSourcesEntries d pub w p.sources = o1
  generalize d.tables.find? (fun t => t.name == p.target) = o2
  rcases o1 with _ | srcEntries <;> rcases o2 with _ | tgt
  · rfl
  · rfl
  · rfl
  · simp only [Option.map_some, evalColFast_eq, weightMap_getD]

def linmemTermCollectFast {d : CanonicalDescriptor}
    (tm : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn))
    (pub : PublicAssign d) (w : WitnessAssign d) (term : EmitLinMemTerm) : Option (List (List Fp61)) :=
  match tm[term.table]? with
  | none => none
  | some (t, cm) =>
    let rows := List.range (1 <<< t.logRows)
    if rows.all (fun r =>
        let wt := evalEmitExpr (evalColFast cm pub w t r) term.multiplicity
        wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) then
      some ((rows.filter (fun r =>
        evalEmitExpr (evalColFast cm pub w t r) term.multiplicity == Fp61.ofNat 1)).map
        (fun r => evalEmitTuple (evalColFast cm pub w t r) term.tuple))
    else none

theorem linmemTermCollectFast_eq (d : CanonicalDescriptor) (pub : PublicAssign d)
    (w : WitnessAssign d) (term : EmitLinMemTerm) :
    linmemTermCollectFast (tableMap d.tables) pub w term = linmemTermCollect d pub w term := by
  simp only [linmemTermCollectFast, linmemTermCollect, tableMap_get]
  generalize d.tables.find? (fun t => t.name == term.table) = o
  rcases o with _ | t
  · rfl
  · simp only [Option.map_some, evalColFast_eq]

def collectLinMemOpFast {d : CanonicalDescriptor}
    (tm : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn))
    (pub : PublicAssign d) (w : WitnessAssign d) (wantOp : String) :
    List EmitLinMemTerm → Option (List (List Fp61))
  | [] => some []
  | term :: rest =>
    match linmemTermCollectFast tm pub w term, collectLinMemOpFast tm pub w wantOp rest with
    | some tups, some restTups =>
      if term.op == wantOp then some (tups ++ restTups) else some restTups
    | _, _ => none

theorem collectLinMemOpFast_eq (d : CanonicalDescriptor) (pub : PublicAssign d)
    (w : WitnessAssign d) (wantOp : String) (terms : List EmitLinMemTerm) :
    collectLinMemOpFast (tableMap d.tables) pub w wantOp terms = collectLinMemOp d pub w wantOp terms := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    simp only [collectLinMemOpFast, collectLinMemOp, linmemTermCollectFast_eq, ih]
    rfl

def linmemBusSatFast {d : CanonicalDescriptor}
    (tm : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn))
    (pub : PublicAssign d) (w : WitnessAssign d) (b : EmitLinMemBus) : Bool :=
  b.terms.all (fun tm => tm.op == "push" || tm.op == "pop") &&
  match collectLinMemOpFast tm pub w "push" b.terms, collectLinMemOpFast tm pub w "pop" b.terms with
  | some pushes, some pops =>
    let cpush := countMap pushes
    let cpop := countMap pops
    (pushes ++ pops).all (fun tup => decide (cpush.getD tup 0 = cpop.getD tup 0))
  | _, _ => false

theorem linmemBusSatFast_eq (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (b : EmitLinMemBus) : linmemBusSatFast (tableMap d.tables) pub w b = linmemBusSat d pub w b := by
  simp only [linmemBusSatFast, linmemBusSat, collectLinMemOpFast_eq]
  generalize collectLinMemOp d pub w "push" b.terms = o1
  generalize collectLinMemOp d pub w "pop" b.terms = o2
  rcases o1 with _ | pushes <;> rcases o2 with _ | pops
  · rfl
  · rfl
  · rfl
  · simp only [countMap_getD]

def beforeBoundSatFast {d : CanonicalDescriptor}
    (tm : Std.HashMap String (EmitTable × Std.HashMap String EmitColumn))
    (pub : PublicAssign d) (w : WitnessAssign d) (bb : EmitBeforeBound) : Bool :=
  match tm[bb.table]?, tm[bb.rangeTable]? with
  | some (src, cs), some (rng, cr) =>
    let srcEntries := (List.range (1 <<< src.logRows)).map fun r =>
      let env := evalColFast cs pub w src r
      let lo := evalEmitExpr env bb.lower
      let hi := evalEmitExpr env bb.upper
      (evalEmitExpr env bb.selector, [CommRingOps.sub (CommRingOps.sub hi lo) (Fp61.ofNat 1)])
    let tgtEntries := (List.range (1 <<< rng.logRows)).map fun j =>
      let env := evalColFast cr pub w rng j
      (evalEmitExpr env (.col bb.multiplicity), [evalEmitExpr env (.col bb.rangeColumn)])
    let ms := weightMap srcEntries
    let mt := weightMap tgtEntries
    srcEntries.all (fun (wt, _) => wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) &&
    (srcEntries ++ tgtEntries).all (fun (_, tup) =>
      ms.getD tup (Fp61.ofNat 0) == mt.getD tup (Fp61.ofNat 0))
  | _, _ => false

theorem beforeBoundSatFast_eq (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (bb : EmitBeforeBound) :
    beforeBoundSatFast (tableMap d.tables) pub w bb = beforeBoundSat d pub w bb := by
  simp only [beforeBoundSatFast, beforeBoundSat, tableMap_get]
  generalize d.tables.find? (fun t => t.name == bb.table) = o1
  generalize d.tables.find? (fun t => t.name == bb.rangeTable) = o2
  rcases o1 with _ | src <;> rcases o2 with _ | rng
  · rfl
  · rfl
  · rfl
  · simp only [Option.map_some, evalColFast_eq, weightMap_getD]

/-! ## The checker -/

def checkSatBoolFast (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) : Bool :=
  let tm := tableMap d.tables
  d.polyGates.all (polyGateSatFast tm pub w) &&
  d.logupPulls.all (logupPullSatFast tm pub w) &&
  d.linmemBuses.all (linmemBusSatFast tm pub w) &&
  d.beforeBounds.all (beforeBoundSatFast tm pub w)

@[csimp] theorem checkSatBool_eq_fast : @checkSatBool = @checkSatBoolFast := by
  funext d pub w
  simp only [checkSatBool, checkSatBoolFast,
    show polyGateSatFast (tableMap d.tables) pub w = polyGateSat d pub w from
      funext (polyGateSatFast_eq d pub w),
    show logupPullSatFast (tableMap d.tables) pub w = logupPullSat d pub w from
      funext (logupPullSatFast_eq d pub w),
    show linmemBusSatFast (tableMap d.tables) pub w = linmemBusSat d pub w from
      funext (linmemBusSatFast_eq d pub w),
    show beforeBoundSatFast (tableMap d.tables) pub w = beforeBoundSat d pub w from
      funext (beforeBoundSatFast_eq d pub w)]

end Dsig.Ir
