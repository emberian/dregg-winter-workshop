import Dsig.Compiler.RegionDescriptor.WordDescriptor

/-! # `Dsig.Compiler.RegionDescriptor.WordCells` — witnesses of a word descriptor from row cells

A witness of `wDescriptor c` is fixed by the value `cells r col` of every data column `col` on
every row `r` of `w`: `wColumnsOf c cells` lists those columns together with the multiplicity
columns they determine (how often each row of `w` is named as an operand, and how often each
value of `r` occurs in each range-checked column), and `witnessOfCols` reads such a list as a
`TableAssignment`. The lemmas here hold for every `cells`:

* `wZ_data`: a data cell reads back as itself over the integers;
* `wRange_complete`: a range pull holds when its column stays below `65536`;
* `wWire_complete`: an operand pull holds when the operand limbs are the limbs of the row the
  operand names;
* `polyGateSat_of_emod`: a gate holds when its integer value is `0` modulo `p61` on every row.

The honest witness (`WordWitness`) and the mutant assignments of the teeth are both instances. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Ir.IntReflect
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- Column `xs` as multiplicities: how many entries equal each row index below `n`. -/
def tallyCol (n : Nat) (xs : List Nat) : List Nat :=
  let t := tally n xs
  (List.range n).map fun r => t[r]?.getD 0

theorem tallyCol_getD (n : Nat) (xs : List Nat) (j : Nat) (hj : j < n) :
    (tallyCol n xs).getD j 0 = xs.count j := by
  simp [tallyCol, List.getD_eq_getElem?_getD, hj, tally_get n xs j hj]

/-- Column `col` of `w` as a list, one entry per row. -/
def cellCol (c : WCircuit) (cells : Nat → String → Nat) (col : String) : List Nat :=
  (List.range (wRows c)).map fun r => cells r col

/-- Every committed column of the witness with data cells `cells`, as `(table, column, values)`. -/
def wColumnsOf (c : WCircuit) (cells : Nat → String → Nat) : List (String × String × List Nat) :=
  wDataCols.map (fun col => ("w", col, cellCol c cells col)) ++
  [("w", "mx", tallyCol (wRows c) (wColVals c wxi)),
    ("w", "my", tallyCol (wRows c) (wColVals c wyi)),
    ("w", "mz", tallyCol (wRows c) (wColVals c wzi))] ++
  wRangeCols.map (fun p => ("r", p.2.2, tallyCol 65536 (cellCol c cells p.2.1)))

/-- A list of columns read as an assignment; a column not in the list is `0`. -/
def witnessOfCols (cols : List (String × String × List Nat)) : TableAssignment := fun t col r =>
  match cols.find? (fun e => e.1 == t && e.2.1 == col) with
  | some e => Fp61.ofNat (e.2.2.getD r 0)
  | none => Fp61.ofNat 0

theorem find?_beq_self {s : String} : ∀ {l : List String}, s ∈ l → l.find? (fun x => x == s) = some s
  | a :: l, h => by
    by_cases ha : a = s
    · subst ha; simp
    · have h' : s ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      rw [List.find?_cons_of_neg (by simpa using ha)]
      exact find?_beq_self h'

theorem cellCol_getD (c : WCircuit) (cells : Nat → String → Nat) (col : String) (r : Nat)
    (hr : r < wRows c) : (cellCol c cells col).getD r 0 = cells r col := by
  simp [cellCol, List.getD_eq_getElem?_getD, hr]

theorem cellCol_count (c : WCircuit) (cells : Nat → String → Nat) (col : String) (j : Nat) :
    (cellCol c cells col).count j = ((List.range (wRows c)).filter fun i => cells i col == j).length := by
  rw [cellCol, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem rangeCols_data : ∀ p ∈ wRangeCols, p.2.1 ∈ wDataCols := by decide

theorem rangeCols_find : ∀ p ∈ wRangeCols, wRangeCols.find? (fun q => q.2.2 == p.2.2) = some p := by
  decide

theorem mem_ranged_data {col : String} (h : col ∈ wRanged) : col ∈ wDataCols := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact rangeCols_data p hp

section Cells

variable (c : WCircuit) (cells : Nat → String → Nat) (pub : TableAssignment)

local notation "W" => witnessOfCols (wColumnsOf c cells)
local notation "Z" => rowZ (d := wDescriptor c) pub W (wTable c)

theorem wCols_data {col : String} (hcol : col ∈ wDataCols) (r : Nat) (hr : r < wRows c) :
    W "w" col r = Fp61.ofNat (cells r col) := by
  have hf : (wColumnsOf c cells).find? (fun e => e.1 == "w" && e.2.1 == col) =
      some ("w", col, cellCol c cells col) := by
    unfold wColumnsOf
    rw [List.append_assoc, List.find?_append, List.find?_map]
    have : (wDataCols.find? ((fun e : String × String × List Nat => e.1 == "w" && e.2.1 == col) ∘
        fun col => ("w", col, cellCol c cells col))) = some col := by
      have h := find?_beq_self hcol
      rw [← h]
      congr 1
    rw [this]
    rfl
  unfold witnessOfCols
  rw [hf]
  exact congrArg Fp61.ofNat (cellCol_getD c cells col r hr)

theorem wFind_data {col : String} (hcol : col ∈ wDataCols) :
    (wTable c).columns.find? (fun x => x.name == col) = some (.committed col) := by
  show (wDataCols.map EmitColumn.committed ++ _).find? _ = _
  rw [List.find?_append, List.find?_map]
  have : (wDataCols.find? ((fun x : EmitColumn => x.name == col) ∘ EmitColumn.committed)) = some col := by
    rw [← find?_beq_self hcol]
    rfl
  rw [this]
  rfl

theorem wEval_data {col : String} (hcol : col ∈ wDataCols) (r : Nat) (hr : r < wRows c) :
    evalEmitColAt (d := wDescriptor c) pub W (wTable c) r col = Fp61.ofNat (cells r col) := by
  unfold evalEmitColAt
  rw [wFind_data c hcol]
  exact wCols_data c cells hcol r hr

/-- A data cell below `p61` reads back as itself. -/
theorem wZ_data {col : String} (hcol : col ∈ wDataCols) (r : Nat) (hr : r < wRows c)
    (hp : cells r col < p61) : Z r col = (cells r col : Nat) :=
  rowZ_of_ofNat (wEval_data c cells pub hcol r hr) hp

theorem wEval_rm (p : String × String × String) (hp : p ∈ wRangeCols) (j : Nat) :
    evalEmitColAt (d := wDescriptor c) pub W rTable j p.2.2 =
      Fp61.ofNat ((tallyCol 65536 (cellCol c cells p.2.1)).getD j 0) := by
  have hc : rTable.columns.find? (fun x => x.name == p.2.2) = some (.committed p.2.2) := by
    show (EmitColumn.preprocessedIndex "v" :: wRangeCols.map fun p => EmitColumn.committed p.2.2).find? _ = _
    rw [List.find?_cons_of_neg (by
      simp only [wRangeCols, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
      List.find?_map]
    have : wRangeCols.find? ((fun x : EmitColumn => x.name == p.2.2) ∘ fun p => EmitColumn.committed p.2.2) =
        some p := by
      rw [← rangeCols_find p hp]
      rfl
    rw [this]
    rfl
  have hf : (wColumnsOf c cells).find? (fun e => e.1 == "r" && e.2.1 == p.2.2) =
      some ("r", p.2.2, tallyCol 65536 (cellCol c cells p.2.1)) := by
    unfold wColumnsOf
    rw [List.find?_append, List.find?_append, List.find?_map, List.find?_map]
    have h1 : wDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == p.2.2) ∘
        fun col => ("w", col, cellCol c cells col)) = none := by
      rw [List.find?_eq_none]
      intro x _
      simp
    have h2 : wRangeCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == p.2.2) ∘
        fun p => ("r", p.2.2, tallyCol 65536 (cellCol c cells p.2.1))) = some p := by
      rw [← rangeCols_find p hp]
      congr 1
    rw [h1, h2]
    rfl
  unfold evalEmitColAt
  rw [hc]
  show W "r" p.2.2 j = _
  unfold witnessOfCols
  rw [hf]

/-- A range pull holds when its column stays below `65536`. -/
theorem wRange_complete (p : String × String × String) (hp : p ∈ wRangeCols)
    (hlt : ∀ r, r < wRows c → cells r p.2.1 < 65536) :
    logupPullSat (wDescriptor c) pub W (rangePull p.1 p.2.1 p.2.2) = true := by
  have hd := rangeCols_data p hp
  have hp61 : (65536 : Nat) < p61 := by decide
  let rawRows : List (List Fp61) := (List.range 65536).map fun j => [Fp61.ofNat j]
  have hlen : rawRows.length = 65536 := by simp [rawRows]
  have hraw : ∀ (j : Nat) (hj : j < rawRows.length), rawRows[j] = [Fp61.ofNat j] := by
    intro j hj; simp [rawRows]
  refine logupPullSat_complete_of_rawRows (p := rangePull p.1 p.2.1 p.2.2) rawRows (find_wTable c)
    (find_rTable c) ?_ ?_ ?_ ?_ ?_ ?_
  · refine nodup_map_inj_on _ List.nodup_range (fun a ha b hb h => ?_)
    exact fp61_ofNat_inj_lt (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) (List.head_eq_of_cons_eq h)
  · rw [hlen]; exact Nat.le_refl _
  · intro j hj
    rw [hraw j hj]
    rfl
  · intro j hj
    have hj6 : j < 65536 := hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hj6
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := wDescriptor c) pub W rTable j p.2.2 = _
    rw [wEval_rm c cells pub p hp j, tallyCol_getD _ _ j hj6, cellCol_count]
    refine congrArg (fun l : List Nat => Fp61.ofNat l.length) (List.filter_congr ?_)
    intro i hi
    have hi' := List.mem_range.mp hi
    have htup : evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W (wTable c) i)
        (rangePull p.1 p.2.1 p.2.2).sourceTuple = [Fp61.ofNat (cells i p.2.1)] := by
      show [evalEmitColAt (d := wDescriptor c) pub W (wTable c) i p.2.1] = _
      rw [wEval_data c cells pub hd i hi']
    have hsel : (evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub W (wTable c) i)
        (rangePull p.1 p.2.1 p.2.2).selector == Fp61.ofNat 1) = true := rfl
    rw [hsel, htup, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, List.cons.injEq, and_true]
    constructor
    · intro e; rw [e]
    · intro h
      exact fp61_ofNat_inj_lt (by have := hlt i hi'; omega) (by omega) h
  · intro r _; exact Or.inr rfl
  · intro r hr _
    show [evalEmitColAt (d := wDescriptor c) pub W (wTable c) r p.2.1] ∈ rawRows
    rw [wEval_data c cells pub hd r hr]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (hlt r hr), rfl⟩

theorem wO_data : ["o0", "o1", "o2", "o3"].all (· ∈ wDataCols) = true := by decide

/-- An operand pull holds when the operand limbs are the limbs of the row it names. -/
theorem wWire_complete (hfit : c.gates.length ≤ 2 ^ 24) (nm xi a0 a1 a2 a3 m : String)
    (f : Nat → Option WGate → Nat)
    (hxi : ∀ i, evalEmitColAt (d := wDescriptor c) pub W (wTable c) i xi =
      Fp61.ofNat ((wColVals c f)[i]?.getD 0))
    (hlt : ∀ r, r < wRows c → f r c.gates[r]? < wRows c)
    (ha : a0 ∈ wDataCols ∧ a1 ∈ wDataCols ∧ a2 ∈ wDataCols ∧ a3 ∈ wDataCols)
    (hcopy : ∀ i, i < wRows c →
      cells i a0 = cells (f i c.gates[i]?) "o0" ∧ cells i a1 = cells (f i c.gates[i]?) "o1" ∧
      cells i a2 = cells (f i c.gates[i]?) "o2" ∧ cells i a3 = cells (f i c.gates[i]?) "o3")
    (hm : ∀ j, evalEmitColAt (d := wDescriptor c) pub W (wTable c) j m =
      Fp61.ofNat ((tallyCol (wRows c) (wColVals c f)).getD j 0)) :
    logupPullSat (wDescriptor c) pub W (wirePull nm xi a0 a1 a2 a3 m) = true := by
  have hN := wRows_lt_p61 c hfit
  have o0 : "o0" ∈ wDataCols := by decide
  have o1 : "o1" ∈ wDataCols := by decide
  have o2 : "o2" ∈ wDataCols := by decide
  have o3 : "o3" ∈ wDataCols := by decide
  let row (j : Nat) : List Fp61 :=
    [Fp61.ofNat j, Fp61.ofNat (cells j "o0"), Fp61.ofNat (cells j "o1"), Fp61.ofNat (cells j "o2"),
      Fp61.ofNat (cells j "o3")]
  let rawRows : List (List Fp61) := (List.range (wRows c)).map row
  have hlen : rawRows.length = wRows c := by simp [rawRows]
  have hraw : ∀ (j : Nat) (hj : j < rawRows.length), rawRows[j] = row j := by
    intro j hj; simp [rawRows]
  have hsrcT : ∀ i, i < wRows c → evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W (wTable c) i)
      (wirePull nm xi a0 a1 a2 a3 m).sourceTuple = row (f i c.gates[i]?) := by
    intro i hi
    obtain ⟨e0, e1, e2, e3⟩ := hcopy i hi
    show [evalEmitColAt (d := wDescriptor c) pub W (wTable c) i xi,
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i a0,
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i a1,
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i a2,
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i a3] = _
    rw [hxi i, wColVals_get c i f hi, wEval_data c cells pub ha.1 i hi,
      wEval_data c cells pub ha.2.1 i hi, wEval_data c cells pub ha.2.2.1 i hi,
      wEval_data c cells pub ha.2.2.2 i hi, e0, e1, e2, e3]
  refine logupPullSat_complete_of_rawRows (p := wirePull nm xi a0 a1 a2 a3 m) rawRows (find_wTable c)
    (find_wTable c) ?_ ?_ ?_ ?_ ?_ ?_
  · refine nodup_map_inj_on _ List.nodup_range (fun a ha b hb h => ?_)
    exact fp61_ofNat_inj_lt (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) (List.head_eq_of_cons_eq h)
  · rw [hlen]; exact Nat.le_refl _
  · intro j hj
    have hjN : j < wRows c := by rw [← hlen]; exact hj
    rw [hraw j hj]
    show [evalEmitColAt (d := wDescriptor c) pub W (wTable c) j "idx",
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) j "o0",
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) j "o1",
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) j "o2",
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) j "o3"] = _
    rw [wEval_data c cells pub o0 j hjN, wEval_data c cells pub o1 j hjN,
      wEval_data c cells pub o2 j hjN, wEval_data c cells pub o3 j hjN]
    rfl
  · intro j hj
    have hjN : j < wRows c := hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hjN
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := wDescriptor c) pub W (wTable c) j m = _
    rw [hm j, tallyCol_getD _ _ j hjN, count_wColVals]
    refine congrArg (fun l : List Nat => Fp61.ofNat l.length) (List.filter_congr ?_)
    intro i hi
    have hi' := List.mem_range.mp hi
    have hsel : (evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub W (wTable c) i)
        (wirePull nm xi a0 a1 a2 a3 m).selector == Fp61.ofNat 1) = true := rfl
    rw [hsel, hsrcT i hi', Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, row, List.cons.injEq]
    constructor
    · intro e; rw [e]; simp
    · intro h
      exact fp61_ofNat_inj_lt (by have := hlt i hi'; omega) (by omega) h.1
  · intro r _; exact Or.inr rfl
  · intro r hr _
    rw [hsrcT r hr]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (hlt r hr), rfl⟩

/-- The three operand pulls hold when every operand copy is the wire it names. -/
theorem wWires_complete (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (hcopy : ∀ i, i < wRows c →
      (cells i "x0" = cells (wxi i c.gates[i]?) "o0" ∧ cells i "x1" = cells (wxi i c.gates[i]?) "o1" ∧
        cells i "x2" = cells (wxi i c.gates[i]?) "o2" ∧ cells i "x3" = cells (wxi i c.gates[i]?) "o3") ∧
      (cells i "y0" = cells (wyi i c.gates[i]?) "o0" ∧ cells i "y1" = cells (wyi i c.gates[i]?) "o1" ∧
        cells i "y2" = cells (wyi i c.gates[i]?) "o2" ∧ cells i "y3" = cells (wyi i c.gates[i]?) "o3") ∧
      (cells i "z0" = cells (wzi i c.gates[i]?) "o0" ∧ cells i "z1" = cells (wzi i c.gates[i]?) "o1" ∧
        cells i "z2" = cells (wzi i c.gates[i]?) "o2" ∧ cells i "z3" = cells (wzi i c.gates[i]?) "o3")) :
    ∀ p ∈ wWirePulls, logupPullSat (wDescriptor c) pub W p = true := by
  have hx := fun r hr => wxi_lt c hwf r hr
  intro p hp
  simp only [wWirePulls, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact wWire_complete c cells pub hfit _ _ _ _ _ _ _ wxi (fun _ => rfl) (fun r hr => (hx r hr).1)
      (by decide) (fun i hi => (hcopy i hi).1) (fun _ => rfl)
  · exact wWire_complete c cells pub hfit _ _ _ _ _ _ _ wyi (fun _ => rfl) (fun r hr => (hx r hr).2.1)
      (by decide) (fun i hi => (hcopy i hi).2.1) (fun _ => rfl)
  · exact wWire_complete c cells pub hfit _ _ _ _ _ _ _ wzi (fun _ => rfl) (fun r hr => (hx r hr).2.2)
      (by decide) (fun i hi => (hcopy i hi).2.2) (fun _ => rfl)

/-- Every range pull holds when every range-checked column stays below `65536`. -/
theorem wRanges_complete (hlt : ∀ r, r < wRows c → ∀ col ∈ wRanged, cells r col < 65536) :
    ∀ p ∈ wRangeCols.map (fun p => rangePull p.1 p.2.1 p.2.2), logupPullSat (wDescriptor c) pub W p = true := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact wRange_complete c cells pub q hq (fun r hr => hlt r hr q.2.1 (List.mem_map_of_mem hq))

end Cells

theorem polyGateSat_of_emod {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {g : EmitPolyGate} {t : EmitTable}
    (ht : d.tables.find? (fun t => t.name == g.table) = some t)
    (h : ∀ r, r < 1 <<< t.logRows → evalZ (rowZ pub w t r) g.expr % (p61 : Int) = 0) :
    polyGateSat d pub w g = true := by
  unfold polyGateSat
  rw [ht]
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro r hr
  rw [evalEmitExpr_row, ofNat_eq_ofInt, ofInt_eq_iff, h r hr]
  rfl

end Dsig.Compiler.RegionDescriptor
