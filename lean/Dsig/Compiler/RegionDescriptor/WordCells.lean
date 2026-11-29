import Dsig.Compiler.RegionDescriptor.WordDescriptor

/-! # `Dsig.Compiler.RegionDescriptor.WordCells` — witnesses of a word descriptor from row cells

A witness of `wDescriptor c` is fixed by the value `cells r col` of every data column `col` on
every row `r` of `w`: `wColumnsOf c cells` lists those columns together with the multiplicity
columns they determine (how often each row of `w` is named as an operand, and how often each
value of `r` occurs in each range-checked column), and `witnessOfCols` reads such a list as a
`TableAssignment`. The lemmas here hold for every `cells`:

* `wZ_data`: a data cell reads back as itself over the integers;
* `rPull_complete`: a pull into `r` holds when every row of `w` names, by a key below `65536`,
  a row of `r` whose tuple is its own; the range, scaled and byte lookups are instances;
* `rGates_complete`: the gates of `r` hold, since its cells are fixed (`rCell`);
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

/-- The cells of row `j` of `r`: the sixteen bits of `j` and the `and` of its two bytes. -/
def rCell (j : Nat) : String → Nat
  | "b0" => j / 1 % 2
  | "b1" => j / 2 % 2
  | "b2" => j / 4 % 2
  | "b3" => j / 8 % 2
  | "b4" => j / 16 % 2
  | "b5" => j / 32 % 2
  | "b6" => j / 64 % 2
  | "b7" => j / 128 % 2
  | "b8" => j / 256 % 2
  | "b9" => j / 512 % 2
  | "b10" => j / 1024 % 2
  | "b11" => j / 2048 % 2
  | "b12" => j / 4096 % 2
  | "b13" => j / 8192 % 2
  | "b14" => j / 16384 % 2
  | "b15" => j / 32768 % 2
  | "an" => j % 256 &&& j / 256
  | _ => 0

/-- Column `col` of `r` as a list. -/
@[irreducible] def rCol (col : String) : List Nat := (List.range 65536).map fun j => rCell j col

/-- The multiplicity columns of `r`, each with the row of `r` that row `i` of `w` pulls. -/
def rMults (cells : Nat → String → Nat) : List (String × (Nat → Nat)) :=
  wRangeCols.map (fun p => (p.2.2, fun i => cells i p.2.1)) ++
  wScaledCols.map (fun p => (p.2.2, fun i => 16 * cells i p.2.1)) ++
  [("ml0", fun i => cells i "xb0" + 256 * cells i "yb0"),
    ("ml1", fun i => cells i "xb1" + 256 * cells i "yb1"),
    ("ml2", fun i => cells i "xb2" + 256 * cells i "yb2"),
    ("ml3", fun i => cells i "xb3" + 256 * cells i "yb3"),
    ("mh0", fun i => cells i "x0" / 256 + 256 * (cells i "y0" / 256)),
    ("mh1", fun i => cells i "x1" / 256 + 256 * (cells i "y1" / 256)),
    ("mh2", fun i => cells i "x2" / 256 + 256 * (cells i "y2" / 256)),
    ("mh3", fun i => cells i "x3" / 256 + 256 * (cells i "y3" / 256))]

/-- The keys of a multiplicity column, one per row of `w`. -/
def keyCol (c : WCircuit) (key : Nat → Nat) : List Nat := (List.range (wRows c)).map key

/-- Every committed column of the witness with data cells `cells`, as `(table, column, values)`. -/
def wColumnsOf (c : WCircuit) (cells : Nat → String → Nat) : List (String × String × List Nat) :=
  wDataCols.map (fun col => ("w", col, cellCol c cells col)) ++
  [("w", "mx", tallyCol (wRows c) (wColVals c wxi)),
    ("w", "my", tallyCol (wRows c) (wColVals c wyi)),
    ("w", "mz", tallyCol (wRows c) (wColVals c wzi))] ++
  rDataCols.map (fun col => ("r", col, rCol col)) ++
  (rMults cells).map (fun q => ("r", q.1, tallyCol 65536 (keyCol c q.2)))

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

theorem rCol_getD (col : String) (j : Nat) (hj : j < 65536) : (rCol col).getD j 0 = rCell j col := by
  unfold rCol
  simp [List.getD_eq_getElem?_getD, hj]

theorem keyCol_count (c : WCircuit) (key : Nat → Nat) (j : Nat) :
    (keyCol c key).count j = ((List.range (wRows c)).filter fun i => key i == j).length := by
  rw [keyCol, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem rangeCols_data : ∀ p ∈ wRangeCols, p.2.1 ∈ wDataCols := by decide

theorem mem_ranged_data {col : String} (h : col ∈ wRanged) : col ∈ wDataCols := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact rangeCols_data p hp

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

section Cells

variable (c : WCircuit) (cells : Nat → String → Nat) (pub : TableAssignment)

local notation "W" => witnessOfCols (wColumnsOf c cells)
local notation "Z" => rowZ (d := wDescriptor c) pub W (wTable c)

theorem wCols_data {col : String} (hcol : col ∈ wDataCols) (r : Nat) (hr : r < wRows c) :
    W "w" col r = Fp61.ofNat (cells r col) := by
  have hf : (wColumnsOf c cells).find? (fun e => e.1 == "w" && e.2.1 == col) =
      some ("w", col, cellCol c cells col) := by
    unfold wColumnsOf
    rw [List.append_assoc, List.append_assoc, List.find?_append, List.find?_map]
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

theorem rData_not_w : ∀ col ∈ rDataCols, col ∉ wDataCols := by decide

/-- A data cell of `r` is `rCell`. -/
theorem rEval_data {col : String} (hcol : col ∈ rDataCols) (j : Nat) (hj : j < 65536) :
    evalEmitColAt (d := wDescriptor c) pub W rTable j col = Fp61.ofNat (rCell j col) := by
  have hc : rTable.columns.find? (fun x => x.name == col) = some (.committed col) := by
    show (EmitColumn.preprocessedIndex "v" :: (rDataCols.map EmitColumn.committed ++ _)).find? _ = _
    rw [List.find?_cons_of_neg (by
      simp only [rDataCols, rBitCols, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hcol
      rcases hcol with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> decide), List.find?_append, List.find?_map]
    have : rDataCols.find? ((fun x : EmitColumn => x.name == col) ∘ EmitColumn.committed) = some col := by
      rw [← find?_beq_self hcol]
      rfl
    rw [this]
    rfl
  have hf : (wColumnsOf c cells).find? (fun e => e.1 == "r" && e.2.1 == col) =
      some ("r", col, rCol col) := by
    unfold wColumnsOf
    rw [List.find?_append, List.find?_append, List.find?_append, List.find?_map, List.find?_map]
    have h1 : wDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == col) ∘
        fun col => ("w", col, cellCol c cells col)) = none := by
      rw [List.find?_eq_none]
      intro x _
      simp
    have h2 : rDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == col) ∘
        fun col => ("r", col, rCol col)) = some col := by
      rw [← find?_beq_self hcol]
      congr 1
    rw [h1, h2]
    rfl
  unfold evalEmitColAt
  rw [hc]
  show W "r" col j = _
  unfold witnessOfCols
  rw [hf]
  show Fp61.ofNat ((rCol col).getD j 0) = _
  rw [rCol_getD col j hj]

theorem rCell_le (j : Nat) (hj : j < 65536) {col : String} (hcol : col ∈ rDataCols) : rCell j col ≤ 65535 := by
  simp only [rDataCols, rBitCols, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hcol
  rcases hcol with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp only [rCell] <;> first | omega | exact Nat.le_trans Nat.and_le_right (by omega)

theorem rZ_data {col : String} (hcol : col ∈ rDataCols) (j : Nat) (hj : j < 65536) :
    rowZ (d := wDescriptor c) pub W rTable j col = (rCell j col : Nat) :=
  rowZ_of_ofNat (rEval_data c cells pub hcol j hj)
    (Nat.lt_of_le_of_lt (rCell_le j hj hcol) (by decide))

theorem rMults_names (cells : Nat → String → Nat) :
    (rMults cells).map (·.1) = wRangeCols.map (·.2.2) ++ wScaledCols.map (·.2.2) ++ rAndMults := by
  simp [rMults, wRangeCols, wScaledCols, rAndMults]

/-- The multiplicity column of a pull into `r` counts the keys of the rows of `w`. -/
theorem rEval_mult (q : String × (Nat → Nat)) (hq : q ∈ rMults cells) (j : Nat) :
    evalEmitColAt (d := wDescriptor c) pub W rTable j q.1 =
      Fp61.ofNat ((tallyCol 65536 (keyCol c q.2)).getD j 0) := by
  have hnd : ((rMults cells).map (·.1)).Nodup := by rw [rMults_names]; decide
  have hn : q.1 ∈ wRangeCols.map (·.2.2) ++ wScaledCols.map (·.2.2) ++ rAndMults := by
    rw [← rMults_names cells]; exact List.mem_map_of_mem hq
  have hfq : (rMults cells).find? (fun q' => q'.1 == q.1) = some q := by
    rw [List.find?_eq_some_iff_append]
    obtain ⟨as, bs, hsplit⟩ := List.append_of_mem hq
    refine ⟨by simp, as, bs, hsplit, ?_⟩
    intro a ha
    rw [hsplit, List.map_append, List.map_cons] at hnd
    have := (List.nodup_append.mp hnd).2.2
    simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro he
    exact this _ (List.mem_map_of_mem ha) _ (List.mem_cons_self ..) he
  have hc : rTable.columns.find? (fun x => x.name == q.1) = some (.committed q.1) := by
    show (EmitColumn.preprocessedIndex "v" :: (rDataCols.map EmitColumn.committed ++
      wRangeCols.map (fun p => EmitColumn.committed p.2.2) ++ wScaledCols.map (fun p => EmitColumn.committed p.2.2) ++
      rAndMults.map EmitColumn.committed)).find? _ = _
    have hn' : q.1 ∈ rDataCols ++ (wRangeCols.map (·.2.2) ++ wScaledCols.map (·.2.2) ++ rAndMults) :=
      List.mem_append_right _ hn
    have hv : q.1 ≠ "v" := by
      intro h; rw [h] at hn; revert hn; decide
    rw [List.find?_cons_of_neg (by simp only [EmitColumn.name, beq_iff_eq]; exact Ne.symm hv)]
    have e : rDataCols.map EmitColumn.committed ++ wRangeCols.map (fun p => EmitColumn.committed p.2.2) ++
        wScaledCols.map (fun p => EmitColumn.committed p.2.2) ++ rAndMults.map EmitColumn.committed =
        (rDataCols ++ (wRangeCols.map (·.2.2) ++ wScaledCols.map (·.2.2) ++ rAndMults)).map EmitColumn.committed := by
      simp only [List.map_append, List.map_map, List.append_assoc]
      rfl
    rw [e, List.find?_map]
    have : (rDataCols ++ (wRangeCols.map (·.2.2) ++ wScaledCols.map (·.2.2) ++ rAndMults)).find?
        ((fun x : EmitColumn => x.name == q.1) ∘ EmitColumn.committed) = some q.1 := by
      rw [← find?_beq_self hn']
      rfl
    rw [this]
    rfl
  have hf : (wColumnsOf c cells).find? (fun e => e.1 == "r" && e.2.1 == q.1) =
      some ("r", q.1, tallyCol 65536 (keyCol c q.2)) := by
    unfold wColumnsOf
    rw [List.find?_append, List.find?_append, List.find?_append, List.find?_map, List.find?_map,
      List.find?_map]
    have h1 : wDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == q.1) ∘
        fun col => ("w", col, cellCol c cells col)) = none := by
      rw [List.find?_eq_none]
      intro x _
      simp
    have h2 : rDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == q.1) ∘
        fun col => ("r", col, rCol col)) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [Function.comp, Bool.and_eq_true, beq_iff_eq, true_and, not_true_eq_false]
      intro h
      subst h
      revert hn hx
      generalize q.1 = n
      intro hn hx
      revert hn
      revert n
      decide
    have h3 : (rMults cells).find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == q.1) ∘
        fun q => ("r", q.1, tallyCol 65536 (keyCol c q.2))) = some q := by
      rw [← hfq]
      congr 1
    have h0 : [("w", "mx", tallyCol (wRows c) (wColVals c wxi)), ("w", "my", tallyCol (wRows c) (wColVals c wyi)),
        ("w", "mz", tallyCol (wRows c) (wColVals c wzi))].find? (fun e => e.1 == "r" && e.2.1 == q.1) = none := by
      rfl
    rw [h1, h0, h2, h3]
    rfl
  unfold evalEmitColAt
  rw [hc]
  show W "r" q.1 j = _
  unfold witnessOfCols
  rw [hf]

/-- A pull from `w` into `r` holds when row `i` of `w` names, by the key `key i < 65536`, a row of
`r` whose target tuple `T (key i)` is the source tuple of row `i`, and `T` is injective. -/
theorem rPull_complete (p : EmitLogUpPull) (hsrc : p.source = "w") (htgt : p.target = "r")
    (hsel : p.selector = .const 1) (key : Nat → Nat) (hmult : (p.multiplicity, key) ∈ rMults cells)
    (T : Nat → List Fp61)
    (hT : ∀ j, j < 65536 → evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W rTable j) p.targetTuple = T j)
    (hinj : ∀ j, j < 65536 → ∀ j', j' < 65536 → T j = T j' → j = j')
    (hkey : ∀ i, i < wRows c → key i < 65536)
    (hS : ∀ i, i < wRows c →
      evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W (wTable c) i) p.sourceTuple = T (key i)) :
    logupPullSat (wDescriptor c) pub W p = true := by
  let rawRows : List (List Fp61) := (List.range 65536).map T
  have hlen : rawRows.length = 65536 := by simp [rawRows]
  have hraw : ∀ (j : Nat) (hj : j < rawRows.length), rawRows[j] = T j := by
    intro j hj; simp [rawRows]
  have hS' : (wDescriptor c).tables.find? (fun t => t.name == p.source) = some (wTable c) := by
    rw [hsrc]; exact find_wTable c
  have hT' : (wDescriptor c).tables.find? (fun t => t.name == p.target) = some rTable := by
    rw [htgt]; exact find_rTable c
  refine logupPullSat_complete_of_rawRows (p := p) rawRows hS' hT' ?_ ?_ ?_ ?_ ?_ ?_
  · refine nodup_map_inj_on _ List.nodup_range (fun a ha b hb h => ?_)
    exact hinj a (List.mem_range.mp ha) b (List.mem_range.mp hb) h
  · rw [hlen]; exact Nat.le_refl _
  · intro j hj
    rw [hraw j hj]
    exact hT j (by rw [hlen] at hj; exact hj)
  · intro j hj
    have hj6 : j < 65536 := hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hj6
    have hm := rEval_mult c cells pub _ hmult j
    simp only at hm
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := wDescriptor c) pub W rTable j p.multiplicity = _
    rw [hm, tallyCol_getD _ _ j hj6, keyCol_count]
    refine congrArg (fun l : List Nat => Fp61.ofNat l.length) (List.filter_congr ?_)
    intro i hi
    have hi' := List.mem_range.mp hi
    have hsel' : (evalEmitExpr (evalEmitColAt (d := wDescriptor c) pub W (wTable c) i) p.selector ==
        Fp61.ofNat 1) = true := by rw [hsel]; rfl
    rw [hsel', hS i hi', Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro e; rw [e]
    · intro h; exact hinj _ (hkey i hi') _ hj6 h
  · intro r _; rw [hsel]; exact Or.inr rfl
  · intro r hr _
    rw [hS r hr]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (hkey r hr), rfl⟩

theorem p65536 : (65536 : Nat) < p61 := by decide

/-- A range pull holds when its column stays below `65536`. -/
theorem wRange_complete (p : String × String × String) (hp : p ∈ wRangeCols)
    (hlt : ∀ r, r < wRows c → cells r p.2.1 < 65536) :
    logupPullSat (wDescriptor c) pub W (rangePull p.1 p.2.1 p.2.2) = true := by
  have hd := rangeCols_data p hp
  refine rPull_complete c cells pub _ rfl rfl rfl (fun i => cells i p.2.1)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun p => (p.2.2, fun i => cells i p.2.1)) hp)))
    (fun j => [Fp61.ofNat j]) (fun j hj => rfl) ?_ hlt ?_
  · intro j hj j' hj' h
    exact fp61_ofNat_inj_lt (Nat.lt_trans hj p65536) (Nat.lt_trans hj' p65536) (List.head_eq_of_cons_eq h)
  · intro i hi
    show [evalEmitColAt (d := wDescriptor c) pub W (wTable c) i p.2.1] = _
    rw [wEval_data c cells pub hd i hi]

/-- A scaled pull holds when its column stays below `4096`. -/
theorem wScaledP_complete (p : String × String × String) (hp : p ∈ wScaledCols)
    (hlt : ∀ r, r < wRows c → cells r p.2.1 < 4096) :
    logupPullSat (wDescriptor c) pub W (scaledPull p.1 p.2.1 p.2.2) = true := by
  have hd : p.2.1 ∈ wDataCols := by
    simp only [wScaledCols, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  refine rPull_complete c cells pub _ rfl rfl rfl (fun i => 16 * cells i p.2.1)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun p => (p.2.2, fun i => 16 * cells i p.2.1)) hp)))
    (fun j => [Fp61.ofNat j]) (fun j hj => rfl) ?_ (fun i hi => by have := hlt i hi; omega) ?_
  · intro j hj j' hj' h
    exact fp61_ofNat_inj_lt (Nat.lt_trans hj p65536) (Nat.lt_trans hj' p65536) (List.head_eq_of_cons_eq h)
  · intro i hi
    rw [evalEmitTuple_row]
    simp only [scaledPull, List.map, evalZ, evalZMul, Int.mul_one]
    rw [wZ_data c cells pub hd i hi (Nat.lt_trans (hlt i hi) (by decide)), ofNat_eq_ofInt]
    simp

/-- The target tuples of the byte lookups. -/
def andT (s : Nat) (j : Nat) : List Fp61 :=
  [Fp61.ofNat (s * (j % 256)), Fp61.ofNat (s * (j / 256)), Fp61.ofNat (j % 256 &&& j / 256)]

theorem andT_inj (s : Nat) (hs : s = 1 ∨ s = 256) (j : Nat) (hj : j < 65536) (j' : Nat) (hj' : j' < 65536)
    (h : andT s j = andT s j') : j = j' := by
  simp only [andT, List.cons.injEq] at h
  have hp : (16777216 : Nat) < p61 := by decide
  have e1 := fp61_ofNat_inj_lt (by rcases hs with rfl | rfl <;> omega) (by rcases hs with rfl | rfl <;> omega) h.1
  have e2 := fp61_ofNat_inj_lt (by rcases hs with rfl | rfl <;> omega) (by rcases hs with rfl | rfl <;> omega) h.2.1
  rcases hs with rfl | rfl <;> omega

theorem lo8_val (j : Nat) (hj : j < 65536) :
    evalZ (rowZ (d := wDescriptor c) pub W rTable j) lo8 = ((j % 256 : Nat) : Int) ∧
    evalZ (rowZ (d := wDescriptor c) pub W rTable j) hi8 = ((j / 256 : Nat) : Int) ∧
    rowZ (d := wDescriptor c) pub W rTable j "an" = ((j % 256 &&& j / 256 : Nat) : Int) := by
  have e0 := rZ_data c cells pub (col := "b0") (by decide) j hj
  have e1 := rZ_data c cells pub (col := "b1") (by decide) j hj
  have e2 := rZ_data c cells pub (col := "b2") (by decide) j hj
  have e3 := rZ_data c cells pub (col := "b3") (by decide) j hj
  have e4 := rZ_data c cells pub (col := "b4") (by decide) j hj
  have e5 := rZ_data c cells pub (col := "b5") (by decide) j hj
  have e6 := rZ_data c cells pub (col := "b6") (by decide) j hj
  have e7 := rZ_data c cells pub (col := "b7") (by decide) j hj
  have e8 := rZ_data c cells pub (col := "b8") (by decide) j hj
  have e9 := rZ_data c cells pub (col := "b9") (by decide) j hj
  have e10 := rZ_data c cells pub (col := "b10") (by decide) j hj
  have e11 := rZ_data c cells pub (col := "b11") (by decide) j hj
  have e12 := rZ_data c cells pub (col := "b12") (by decide) j hj
  have e13 := rZ_data c cells pub (col := "b13") (by decide) j hj
  have e14 := rZ_data c cells pub (col := "b14") (by decide) j hj
  have e15 := rZ_data c cells pub (col := "b15") (by decide) j hj
  have ea := rZ_data c cells pub (col := "an") (by decide) j hj
  simp only [rCell] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 ea
  refine ⟨?_, ?_, ea⟩
  · simp only [lo8, evalZ, evalZAdd, evalZMul, e0, e1, e2, e3, e4, e5, e6, e7]
    omega
  · simp only [hi8, evalZ, evalZAdd, evalZMul, e8, e9, e10, e11, e12, e13, e14, e15]
    omega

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


/-- The byte content a row of `w` must have for the two byte lookups of a limb pair. -/
def BytesOk (cells : Nat → String → Nat) (i : Nat) (x xb y yb alo ahi : String) : Prop :=
  cells i x < 65536 ∧ cells i y < 65536 ∧ cells i xb = cells i x % 256 ∧ cells i yb = cells i y % 256 ∧
    cells i alo = (cells i x % 256 &&& cells i y % 256) ∧ cells i ahi = (cells i x / 256 &&& cells i y / 256)

/-- The low byte lookup of a limb pair holds when the byte cells are the bytes of the limbs. -/
theorem wAndLo_complete (nm x xb y yb alo ahi ml : String)
    (hd : xb ∈ wDataCols ∧ yb ∈ wDataCols ∧ alo ∈ wDataCols)
    (hm : (ml, fun i => cells i xb + 256 * cells i yb) ∈ rMults cells)
    (hb : ∀ i, i < wRows c → BytesOk cells i x xb y yb alo ahi) :
    logupPullSat (wDescriptor c) pub W (andLoPull nm xb yb alo ml) = true := by
  refine rPull_complete c cells pub _ rfl rfl rfl _ hm (andT 1) ?_ (andT_inj 1 (Or.inl rfl))
    (fun i hi => by obtain ⟨h1, h2, h3, h4, -⟩ := hb i hi; omega) ?_
  · intro j hj
    obtain ⟨l1, l2, l3⟩ := lo8_val c cells pub j hj
    rw [evalEmitTuple_row]
    simp only [andLoPull, List.map, evalZ, l1, l2, l3, andT, Nat.one_mul, ← ofNat_eq_ofInt]
  · intro i hi
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hb i hi
    show [evalEmitColAt (d := wDescriptor c) pub W (wTable c) i xb,
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i yb,
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i alo] = _
    rw [wEval_data c cells pub hd.1 i hi, wEval_data c cells pub hd.2.1 i hi, wEval_data c cells pub hd.2.2 i hi]
    simp only [andT, Nat.one_mul]
    have e1 : (cells i xb + 256 * cells i yb) % 256 = cells i xb := by omega
    have e2 : (cells i xb + 256 * cells i yb) / 256 = cells i yb := by omega
    rw [e1, e2, h5, h3, h4]

/-- The high byte lookup of a limb pair holds when the byte cells are the bytes of the limbs. -/
theorem wAndHi_complete (nm x xb y yb alo ahi mh : String)
    (hd : x ∈ wDataCols ∧ xb ∈ wDataCols ∧ y ∈ wDataCols ∧ yb ∈ wDataCols ∧ ahi ∈ wDataCols)
    (hm : (mh, fun i => cells i x / 256 + 256 * (cells i y / 256)) ∈ rMults cells)
    (hb : ∀ i, i < wRows c → BytesOk cells i x xb y yb alo ahi) :
    logupPullSat (wDescriptor c) pub W (andHiPull nm x xb y yb ahi mh) = true := by
  refine rPull_complete c cells pub _ rfl rfl rfl _ hm (andT 256) ?_ (andT_inj 256 (Or.inr rfl))
    (fun i hi => by obtain ⟨h1, h2, -⟩ := hb i hi; omega) ?_
  · intro j hj
    obtain ⟨l1, l2, l3⟩ := lo8_val c cells pub j hj
    rw [evalEmitTuple_row]
    simp only [andHiPull, List.map, evalZ, evalZMul, Int.mul_one, l1, l2, l3, andT]
    simp only [← Int.natCast_mul, ← ofNat_eq_ofInt]
  · intro i hi
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := hb i hi
    have p0 : (16777216 : Nat) < p61 := by decide
    rw [evalEmitTuple_row]
    simp only [andHiPull, List.map, evalZ, wZ_data c cells pub hd.1 i hi (by omega),
      wZ_data c cells pub hd.2.1 i hi (by omega), wZ_data c cells pub hd.2.2.1 i hi (by omega),
      wZ_data c cells pub hd.2.2.2.1 i hi (by omega),
      wZ_data c cells pub hd.2.2.2.2 i hi (by rw [h6]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)),
      andT]
    have e1 : ((cells i x : Int) - (cells i xb : Int)) = ((256 * ((cells i x / 256 + 256 * (cells i y / 256)) % 256) : Nat) : Int) := by
      omega
    have e2 : ((cells i y : Int) - (cells i yb : Int)) = ((256 * ((cells i x / 256 + 256 * (cells i y / 256)) / 256) : Nat) : Int) := by
      omega
    have e3 : (cells i x / 256 + 256 * (cells i y / 256)) % 256 = cells i x / 256 := by omega
    have e4 : (cells i x / 256 + 256 * (cells i y / 256)) / 256 = cells i y / 256 := by omega
    rw [e1, e2, ← ofNat_eq_ofInt, ← ofNat_eq_ofInt, ← ofNat_eq_ofInt, e3, e4, h6]

set_option maxHeartbeats 4000000 in
/-- The gates of `r` hold: its cells are the bits of the row index and the `and` of its bytes. -/
theorem rGates_complete : ∀ g ∈ rGates, polyGateSat (wDescriptor c) pub W g = true := by
  intro g hg
  have ht : g.table = "r" := by
    simp only [rGates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> rfl
  refine polyGateSat_of_emod (t := rTable) (by rw [ht]; exact find_rTable c) (fun j hj => ?_)
  have hj' : j < 65536 := hj
  have e0 := rZ_data c cells pub (col := "b0") (by decide) j hj'
  have e1 := rZ_data c cells pub (col := "b1") (by decide) j hj'
  have e2 := rZ_data c cells pub (col := "b2") (by decide) j hj'
  have e3 := rZ_data c cells pub (col := "b3") (by decide) j hj'
  have e4 := rZ_data c cells pub (col := "b4") (by decide) j hj'
  have e5 := rZ_data c cells pub (col := "b5") (by decide) j hj'
  have e6 := rZ_data c cells pub (col := "b6") (by decide) j hj'
  have e7 := rZ_data c cells pub (col := "b7") (by decide) j hj'
  have e8 := rZ_data c cells pub (col := "b8") (by decide) j hj'
  have e9 := rZ_data c cells pub (col := "b9") (by decide) j hj'
  have e10 := rZ_data c cells pub (col := "b10") (by decide) j hj'
  have e11 := rZ_data c cells pub (col := "b11") (by decide) j hj'
  have e12 := rZ_data c cells pub (col := "b12") (by decide) j hj'
  have e13 := rZ_data c cells pub (col := "b13") (by decide) j hj'
  have e14 := rZ_data c cells pub (col := "b14") (by decide) j hj'
  have e15 := rZ_data c cells pub (col := "b15") (by decide) j hj'
  have ea := rZ_data c cells pub (col := "an") (by decide) j hj'
  simp only [rCell] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 ea
  simp only [rGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · simp only [gBoolB0, mkBoolGate, evalZ, evalZMul, e0]
    have : j / 1 % 2 = 0 ∨ j / 1 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB1, mkBoolGate, evalZ, evalZMul, e1]
    have : j / 2 % 2 = 0 ∨ j / 2 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB2, mkBoolGate, evalZ, evalZMul, e2]
    have : j / 4 % 2 = 0 ∨ j / 4 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB3, mkBoolGate, evalZ, evalZMul, e3]
    have : j / 8 % 2 = 0 ∨ j / 8 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB4, mkBoolGate, evalZ, evalZMul, e4]
    have : j / 16 % 2 = 0 ∨ j / 16 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB5, mkBoolGate, evalZ, evalZMul, e5]
    have : j / 32 % 2 = 0 ∨ j / 32 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB6, mkBoolGate, evalZ, evalZMul, e6]
    have : j / 64 % 2 = 0 ∨ j / 64 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB7, mkBoolGate, evalZ, evalZMul, e7]
    have : j / 128 % 2 = 0 ∨ j / 128 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB8, mkBoolGate, evalZ, evalZMul, e8]
    have : j / 256 % 2 = 0 ∨ j / 256 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB9, mkBoolGate, evalZ, evalZMul, e9]
    have : j / 512 % 2 = 0 ∨ j / 512 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB10, mkBoolGate, evalZ, evalZMul, e10]
    have : j / 1024 % 2 = 0 ∨ j / 1024 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB11, mkBoolGate, evalZ, evalZMul, e11]
    have : j / 2048 % 2 = 0 ∨ j / 2048 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB12, mkBoolGate, evalZ, evalZMul, e12]
    have : j / 4096 % 2 = 0 ∨ j / 4096 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB13, mkBoolGate, evalZ, evalZMul, e13]
    have : j / 8192 % 2 = 0 ∨ j / 8192 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB14, mkBoolGate, evalZ, evalZMul, e14]
    have : j / 16384 % 2 = 0 ∨ j / 16384 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [gBoolB15, mkBoolGate, evalZ, evalZMul, e15]
    have : j / 32768 % 2 = 0 ∨ j / 32768 % 2 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  · have hAB := and_bitsVal [j / 1 % 2, j / 2 % 2, j / 4 % 2, j / 8 % 2, j / 16 % 2, j / 32 % 2, j / 64 % 2, j / 128 % 2] [j / 256 % 2, j / 512 % 2, j / 1024 % 2, j / 2048 % 2, j / 4096 % 2, j / 8192 % 2, j / 16384 % 2, j / 32768 % 2] rfl
      (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with h | h | h | h | h | h | h | h <;> subst h <;> omega)
      (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with h | h | h | h | h | h | h | h <;> subst h <;> omega)
    have hA : bitsVal [j / 1 % 2, j / 2 % 2, j / 4 % 2, j / 8 % 2, j / 16 % 2, j / 32 % 2, j / 64 % 2, j / 128 % 2] = j % 256 := by simp only [bitsVal]; omega
    have hB : bitsVal [j / 256 % 2, j / 512 % 2, j / 1024 % 2, j / 2048 % 2, j / 4096 % 2, j / 8192 % 2, j / 16384 % 2, j / 32768 % 2] = j / 256 := by simp only [bitsVal]; omega
    rw [hA, hB] at hAB
    simp only [bitsVal, List.zipWith_cons_cons, List.zipWith_nil_left] at hAB
    simp only [gAndBits, andBits, evalZ, evalZAdd, evalZMul, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, ea, hAB,
      Int.mul_one, Int.add_zero, Int.natCast_add, Int.natCast_mul]
    rw [p61_cast]
    omega

/-- Every scaled pull holds when the high carry limbs stay below `4096`. -/
theorem wScaleds_complete (hlt : ∀ r, r < wRows c → ∀ col ∈ ["u1", "u3", "v1"], cells r col < 4096) :
    ∀ p ∈ wScaledCols.map (fun p => scaledPull p.1 p.2.1 p.2.2), logupPullSat (wDescriptor c) pub W p = true := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  refine wScaledP_complete c cells pub q hq (fun r hr => hlt r hr q.2.1 ?_)
  simp only [wScaledCols, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide

/-- Every byte lookup holds when the byte cells of every row are the bytes of its limbs. -/
theorem wAnds_complete
    (hb : ∀ i, i < wRows c → BytesOk cells i "x0" "xb0" "y0" "yb0" "a0" "a1" ∧
      BytesOk cells i "x1" "xb1" "y1" "yb1" "a2" "a3" ∧ BytesOk cells i "x2" "xb2" "y2" "yb2" "a4" "a5" ∧
      BytesOk cells i "x3" "xb3" "y3" "yb3" "a6" "a7") :
    ∀ p ∈ wAndPulls, logupPullSat (wDescriptor c) pub W p = true := by
  intro p hp
  simp only [wAndPulls, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wAndLo_complete c cells pub _ "x0" _ "y0" _ _ "a1" _ (by decide) (by simp [rMults]) (fun i hi => (hb i hi).1)
  · exact wAndLo_complete c cells pub _ "x1" _ "y1" _ _ "a3" _ (by decide) (by simp [rMults]) (fun i hi => (hb i hi).2.1)
  · exact wAndLo_complete c cells pub _ "x2" _ "y2" _ _ "a5" _ (by decide) (by simp [rMults]) (fun i hi => (hb i hi).2.2.1)
  · exact wAndLo_complete c cells pub _ "x3" _ "y3" _ _ "a7" _ (by decide) (by simp [rMults]) (fun i hi => (hb i hi).2.2.2)
  · exact wAndHi_complete c cells pub _ _ _ _ _ "a0" _ _ (by decide) (by simp [rMults]) (fun i hi => (hb i hi).1)
  · exact wAndHi_complete c cells pub _ _ _ _ _ "a2" _ _ (by decide) (by simp [rMults]) (fun i hi => (hb i hi).2.1)
  · exact wAndHi_complete c cells pub _ _ _ _ _ "a4" _ _ (by decide) (by simp [rMults]) (fun i hi => (hb i hi).2.2.1)
  · exact wAndHi_complete c cells pub _ _ _ _ _ "a6" _ _ (by decide) (by simp [rMults]) (fun i hi => (hb i hi).2.2.2)

end Cells

end Dsig.Compiler.RegionDescriptor
