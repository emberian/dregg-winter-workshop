import Dsig.Compiler.RegionDescriptor.WordDescriptor

/-! # `Dsig.Compiler.RegionDescriptor.WordCells` — witnesses of a word descriptor from row cells

A witness of `wDescriptor c` is fixed by the value `cells r col` of every data column `col` on
every row `r` of `w`: `wColumnsOf c cells` lists those columns together with the multiplicity
columns they determine (how often each row of `w` is named as an operand, how often each byte
occurs in each byte column of `w`, and how often each nibble pair occurs in each nibble lookup),
and `witnessOfCols` reads such a list as a `TableAssignment`. The 256-row tables `r` and `n` have
no data columns of their own: their index and values are preprocessed.

`extCells base` computes the byte and nibble columns of a row from its limb columns. The lemmas
here hold for every `cells`:

* `wZ_data`: a data cell reads back as itself over the integers;
* `tPull_complete`: a pull into `r` or `n` holds when every row of `w` names, by a key below
  `256`, a row whose tuple is its own; the byte, scaled and nibble lookups are instances;
* `wSplitGates_complete`, `wNibGates_complete`: the byte and nibble splits hold when the cells
  satisfy them as natural numbers;
* `wWire_complete`: an operand pull holds when the operand limbs are the limbs of the row the
  operand names;
* `polyGateSat_of_emod`: a gate holds when its integer value is `0` modulo `p61` on every row;
* `extCells_split`, `extCells_bytes`, `extCells_scaled`, `extCells_nibOk`, `extCells_nibSums`:
  the computed cells satisfy those hypotheses when the limbs are in range.

The honest witness (`WordWitness`) and the mutant assignments of the falsifiers are both instances. -/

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

/-- The multiplicity columns of `r`, each with the row of `r` that row `i` of `w` pulls: the byte
itself for a byte lookup, `16` times the high byte for a scaled lookup. -/
def rMults (cells : Nat → String → Nat) : List (String × (Nat → Nat)) :=
  wByteCols.map (fun b => ("m" ++ b, fun i => cells i b)) ++
    wScaled.map (fun col => ("s" ++ col, fun i => 16 * cells i (hiB col)))

/-- The multiplicity columns of `n`, each with the row `xn + 2^4 yn` of `n` that row `i` of `w`
pulls. -/
def nMults (cells : Nat → String → Nat) : List (String × (Nat → Nat)) :=
  wAndLimbs.flatMap fun L => nibs.map fun n =>
    ("mn" ++ L.1 ++ n, fun i => cells i (xnC L.1 n) + 16 * cells i (ynC L.1 n))

/-- The keys of a multiplicity column, one per row of `w`. -/
def keyCol (c : WCircuit) (key : Nat → Nat) : List Nat := (List.range (wRows c)).map key

/-- Every committed column of the witness with data cells `cells`, as `(table, column, values)`. -/
def wColumnsOf (c : WCircuit) (cells : Nat → String → Nat) : List (String × String × List Nat) :=
  wDataCols.map (fun col => ("w", col, cellCol c cells col)) ++
  [("w", "mx", tallyCol (wRows c) (wColVals c wxi)),
    ("w", "my", tallyCol (wRows c) (wColVals c wyi)),
    ("w", "mz", tallyCol (wRows c) (wColVals c wzi))] ++
  (rMults cells).map (fun q => ("r", q.1, tallyCol 256 (keyCol c q.2))) ++
  (nMults cells).map (fun q => ("n", q.1, tallyCol 256 (keyCol c q.2)))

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

theorem keyCol_count (c : WCircuit) (key : Nat → Nat) (j : Nat) :
    (keyCol c key).count j = ((List.range (wRows c)).filter fun i => key i == j).length := by
  rw [keyCol, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem ranged_data : ∀ col ∈ wRanged, col ∈ wDataCols := by decide

theorem bytes_data {b : String} (h : b ∈ wByteCols) : b ∈ wDataCols :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem andLimbs_data : ∀ L ∈ wAndLimbs, ("x" ++ L.1) ∈ wDataCols ∧ ("y" ++ L.1) ∈ wDataCols ∧
    L.2.1 ∈ wDataCols ∧ L.2.2 ∈ wDataCols ∧
    ∀ n ∈ nibs, xnC L.1 n ∈ wDataCols ∧ ynC L.1 n ∈ wDataCols ∧ anC L.1 n ∈ wDataCols := by
  decide

theorem rMults_names (cells : Nat → String → Nat) : (rMults cells).map (·.1) = rMultCols := by
  simp [rMults, rMultCols, Function.comp_def]

theorem nMults_names (cells : Nat → String → Nat) : (nMults cells).map (·.1) = nMultCols := by
  simp [nMults, nMultCols, List.map_flatMap, Function.comp_def]

theorem rMultCols_nodup : rMultCols.Nodup := by decide
theorem nMultCols_nodup : nMultCols.Nodup := by decide
theorem rMultCols_v : ∀ n ∈ rMultCols, n ≠ "v" := by decide
theorem nMultCols_pre : ∀ n ∈ nMultCols, n ≠ "v" ∧ n ≠ "nh" ∧ n ≠ "na" := by decide

/-- In a list of columns of one table made from named keys without repeats, the first column
named `q.1` is the one made from `q`. -/
theorem find?_tagged (t : String) (M : List (String × (Nat → Nat))) (f : (Nat → Nat) → List Nat)
    (hnd : (M.map (·.1)).Nodup) {q : String × (Nat → Nat)} (hq : q ∈ M) :
    (M.map fun q => (t, q.1, f q.2)).find? (fun e => e.1 == t && e.2.1 == q.1) = some (t, q.1, f q.2) := by
  rw [List.find?_map]
  have hfq : M.find? ((fun e : String × String × List Nat => e.1 == t && e.2.1 == q.1) ∘
      fun q => (t, q.1, f q.2)) = some q := by
    rw [List.find?_eq_some_iff_append]
    obtain ⟨as, bs, hsplit⟩ := List.append_of_mem hq
    refine ⟨by simp, as, bs, hsplit, ?_⟩
    intro a ha
    rw [hsplit, List.map_append, List.map_cons] at hnd
    have := (List.nodup_append.mp hnd).2.2
    have hne : a.1 ≠ q.1 := fun he => this _ (List.mem_map_of_mem ha) _ (List.mem_cons_self ..) he
    simp [hne]
  rw [hfq]
  rfl

/-! ## Byte and nibble cells from limb cells -/

/-- Nibble `n` of `v`, for `n` one of `"0" .. "3"`. -/
def nibOf (v : Nat) : String → Nat
  | "0" => v % 16
  | "1" => v / 16 % 16
  | "2" => v / 256 % 16
  | "3" => v / 4096 % 16
  | _ => 0

theorem nibOf_lt (v : Nat) (n : String) : nibOf v n < 16 := by
  unfold nibOf; split <;> omega

theorem nibOf_le (v : Nat) (n : String) : nibOf v n ≤ v := by
  unfold nibOf; split <;> omega

theorem nibOf_lo (v : Nat) : v % 256 = nibOf v "0" + 16 * nibOf v "1" := by
  simp only [nibOf]; omega

theorem nibOf_hi (v : Nat) (hv : v < 65536) : v / 256 = nibOf v "2" + 16 * nibOf v "3" := by
  simp only [nibOf]; omega

/-- The data cells of row `r` with the byte and nibble columns computed from the limb columns of
`base`: the two bytes of every range-checked limb, the nibbles of every limb of `x` and `y`, and
the `and` of every nibble pair. Every other column is `base`. -/
def extCells (base : Nat → String → Nat) (r : Nat) : String → Nat
  | "o0l" => base r "o0" % 256
  | "o0h" => base r "o0" / 256
  | "o1l" => base r "o1" % 256
  | "o1h" => base r "o1" / 256
  | "o2l" => base r "o2" % 256
  | "o2h" => base r "o2" / 256
  | "o3l" => base r "o3" % 256
  | "o3h" => base r "o3" / 256
  | "t0l" => base r "t0" % 256
  | "t0h" => base r "t0" / 256
  | "t1l" => base r "t1" % 256
  | "t1h" => base r "t1" / 256
  | "t2l" => base r "t2" % 256
  | "t2h" => base r "t2" / 256
  | "t3l" => base r "t3" % 256
  | "t3h" => base r "t3" / 256
  | "u0l" => base r "u0" % 256
  | "u0h" => base r "u0" / 256
  | "u1l" => base r "u1" % 256
  | "u1h" => base r "u1" / 256
  | "u2l" => base r "u2" % 256
  | "u2h" => base r "u2" / 256
  | "u3l" => base r "u3" % 256
  | "u3h" => base r "u3" / 256
  | "v0l" => base r "v0" % 256
  | "v0h" => base r "v0" / 256
  | "v1l" => base r "v1" % 256
  | "v1h" => base r "v1" / 256
  | "xn00" => nibOf (base r "x0") "0"
  | "yn00" => nibOf (base r "y0") "0"
  | "an00" => nibOf (base r "x0") "0" &&& nibOf (base r "y0") "0"
  | "xn01" => nibOf (base r "x0") "1"
  | "yn01" => nibOf (base r "y0") "1"
  | "an01" => nibOf (base r "x0") "1" &&& nibOf (base r "y0") "1"
  | "xn02" => nibOf (base r "x0") "2"
  | "yn02" => nibOf (base r "y0") "2"
  | "an02" => nibOf (base r "x0") "2" &&& nibOf (base r "y0") "2"
  | "xn03" => nibOf (base r "x0") "3"
  | "yn03" => nibOf (base r "y0") "3"
  | "an03" => nibOf (base r "x0") "3" &&& nibOf (base r "y0") "3"
  | "xn10" => nibOf (base r "x1") "0"
  | "yn10" => nibOf (base r "y1") "0"
  | "an10" => nibOf (base r "x1") "0" &&& nibOf (base r "y1") "0"
  | "xn11" => nibOf (base r "x1") "1"
  | "yn11" => nibOf (base r "y1") "1"
  | "an11" => nibOf (base r "x1") "1" &&& nibOf (base r "y1") "1"
  | "xn12" => nibOf (base r "x1") "2"
  | "yn12" => nibOf (base r "y1") "2"
  | "an12" => nibOf (base r "x1") "2" &&& nibOf (base r "y1") "2"
  | "xn13" => nibOf (base r "x1") "3"
  | "yn13" => nibOf (base r "y1") "3"
  | "an13" => nibOf (base r "x1") "3" &&& nibOf (base r "y1") "3"
  | "xn20" => nibOf (base r "x2") "0"
  | "yn20" => nibOf (base r "y2") "0"
  | "an20" => nibOf (base r "x2") "0" &&& nibOf (base r "y2") "0"
  | "xn21" => nibOf (base r "x2") "1"
  | "yn21" => nibOf (base r "y2") "1"
  | "an21" => nibOf (base r "x2") "1" &&& nibOf (base r "y2") "1"
  | "xn22" => nibOf (base r "x2") "2"
  | "yn22" => nibOf (base r "y2") "2"
  | "an22" => nibOf (base r "x2") "2" &&& nibOf (base r "y2") "2"
  | "xn23" => nibOf (base r "x2") "3"
  | "yn23" => nibOf (base r "y2") "3"
  | "an23" => nibOf (base r "x2") "3" &&& nibOf (base r "y2") "3"
  | "xn30" => nibOf (base r "x3") "0"
  | "yn30" => nibOf (base r "y3") "0"
  | "an30" => nibOf (base r "x3") "0" &&& nibOf (base r "y3") "0"
  | "xn31" => nibOf (base r "x3") "1"
  | "yn31" => nibOf (base r "y3") "1"
  | "an31" => nibOf (base r "x3") "1" &&& nibOf (base r "y3") "1"
  | "xn32" => nibOf (base r "x3") "2"
  | "yn32" => nibOf (base r "y3") "2"
  | "an32" => nibOf (base r "x3") "2" &&& nibOf (base r "y3") "2"
  | "xn33" => nibOf (base r "x3") "3"
  | "yn33" => nibOf (base r "y3") "3"
  | "an33" => nibOf (base r "x3") "3" &&& nibOf (base r "y3") "3"
  | col => base r col

theorem ranged_limb : ∀ col ∈ wRanged, col ∈ wLimbCols := by decide

theorem andLimbs_limb : ∀ L ∈ wAndLimbs, ("x" ++ L.1) ∈ wLimbCols ∧ ("y" ++ L.1) ∈ wLimbCols ∧
    L.2.1 ∈ wLimbCols ∧ L.2.2 ∈ wLimbCols := by
  decide

theorem extCells_limb (base : Nat → String → Nat) (r : Nat) :
    ∀ col ∈ wLimbCols, extCells base r col = base r col := by
  simp only [wLimbCols, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> rfl

theorem extCells_bytes_eq (base : Nat → String → Nat) (r : Nat) :
    ∀ col ∈ wRanged, extCells base r (loB col) = base r col % 256 ∧ extCells base r (hiB col) = base r col / 256 := by
  simp only [wRanged, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> rfl

theorem extCells_nib_eq (base : Nat → String → Nat) (r : Nat) :
    ∀ L ∈ wAndLimbs, ∀ n ∈ nibs, extCells base r (xnC L.1 n) = nibOf (base r ("x" ++ L.1)) n ∧
      extCells base r (ynC L.1 n) = nibOf (base r ("y" ++ L.1)) n ∧
      extCells base r (anC L.1 n) = (nibOf (base r ("x" ++ L.1)) n &&& nibOf (base r ("y" ++ L.1)) n) := by
  simp only [wAndLimbs, nibs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> rfl

/-- Every computed cell is at most some limb cell. -/
theorem extCells_lt (base : Nat → String → Nat) (r B : Nat) (h : ∀ col, base r col < B) (col : String) :
    extCells base r col < B := by
  unfold extCells
  split <;> first
    | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (h _)
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (h _)
    | exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left (nibOf_le _ _)) (h _)
    | exact Nat.lt_of_le_of_lt (nibOf_le _ _) (h _)
    | exact h _

/-- The nibble lookup of nibble `n` of limb pair `k` sees two nibbles and their `and`. -/
def NibOk (cells : Nat → String → Nat) (i : Nat) (k n : String) : Prop :=
  cells i (xnC k n) < 16 ∧ cells i (ynC k n) < 16 ∧ cells i (anC k n) = (cells i (xnC k n) &&& cells i (ynC k n))

/-- The nibble gates of limb pair `L`: the limbs of `x` and `y` are their nibbles and the byte
`and`s are the nibble `and`s. -/
def NibSums (cells : Nat → String → Nat) (i : Nat) (L : String × String × String) : Prop :=
  cells i ("x" ++ L.1) = cells i (xnC L.1 "0") + 16 * cells i (xnC L.1 "1") + 256 * cells i (xnC L.1 "2") +
      4096 * cells i (xnC L.1 "3") ∧
    cells i ("y" ++ L.1) = cells i (ynC L.1 "0") + 16 * cells i (ynC L.1 "1") + 256 * cells i (ynC L.1 "2") +
      4096 * cells i (ynC L.1 "3") ∧
    cells i L.2.1 = cells i (anC L.1 "0") + 16 * cells i (anC L.1 "1") ∧
    cells i L.2.2 = cells i (anC L.1 "2") + 16 * cells i (anC L.1 "3")

/-- The limbs of limb pair `L` of `x` and `y` are below `2^16` and its byte `and`s are the `and`s
of their bytes. -/
def LimbAndOk (base : Nat → String → Nat) (i : Nat) (L : String × String × String) : Prop :=
  base i ("x" ++ L.1) < 65536 ∧ base i ("y" ++ L.1) < 65536 ∧
    base i L.2.1 = (base i ("x" ++ L.1) % 256 &&& base i ("y" ++ L.1) % 256) ∧
    base i L.2.2 = (base i ("x" ++ L.1) / 256 &&& base i ("y" ++ L.1) / 256)

theorem extCells_split (base : Nat → String → Nat) (i : Nat) :
    ∀ col ∈ wRanged, extCells base i col = extCells base i (loB col) + 256 * extCells base i (hiB col) := by
  intro col h
  rw [extCells_limb base i col (ranged_limb col h), (extCells_bytes_eq base i col h).1,
    (extCells_bytes_eq base i col h).2]
  omega

theorem extCells_bytes (base : Nat → String → Nat) (i : Nat) (h : ∀ col ∈ wRanged, base i col < 65536) :
    ∀ b ∈ wByteCols, extCells base i b < 256 := by
  intro b hb
  obtain ⟨col, hcol, hb⟩ := List.mem_flatMap.mp hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have := h col hcol
  rcases hb with rfl | rfl
  · rw [(extCells_bytes_eq base i col hcol).1]; omega
  · rw [(extCells_bytes_eq base i col hcol).2]; omega

theorem extCells_scaled (base : Nat → String → Nat) (i : Nat) (h : ∀ col ∈ wScaled, base i col < 4096) :
    ∀ col ∈ wScaled, extCells base i (hiB col) < 16 := by
  intro col hcol
  rw [(extCells_bytes_eq base i col (wScaled_ranged col hcol)).2]
  have := h col hcol
  omega

theorem extCells_nibOk (base : Nat → String → Nat) (i : Nat) :
    ∀ L ∈ wAndLimbs, ∀ n ∈ nibs, NibOk (extCells base) i L.1 n := by
  intro L hL n hn
  obtain ⟨ex, ey, ea⟩ := extCells_nib_eq base i L hL n hn
  exact ⟨by rw [ex]; exact nibOf_lt _ _, by rw [ey]; exact nibOf_lt _ _, by rw [ea, ex, ey]⟩

theorem extCells_nibSums (base : Nat → String → Nat) (i : Nat) (h : ∀ L ∈ wAndLimbs, LimbAndOk base i L) :
    ∀ L ∈ wAndLimbs, NibSums (extCells base) i L := by
  intro L hL
  obtain ⟨hx, hy, hl, hh⟩ := h L hL
  obtain ⟨lx, ly, ll, lh⟩ := andLimbs_limb L hL
  have e := fun n hn => extCells_nib_eq base i L hL n hn
  obtain ⟨x0, y0, a0⟩ := e "0" (by decide)
  obtain ⟨x1, y1, a1⟩ := e "1" (by decide)
  obtain ⟨x2, y2, a2⟩ := e "2" (by decide)
  obtain ⟨x3, y3, a3⟩ := e "3" (by decide)
  have sx := nibOf_lo (base i ("x" ++ L.1))
  have sy := nibOf_lo (base i ("y" ++ L.1))
  have tx := nibOf_hi (base i ("x" ++ L.1)) hx
  have ty := nibOf_hi (base i ("y" ++ L.1)) hy
  have bl := nib_and _ _ (nibOf (base i ("x" ++ L.1)) "1") (nibOf (base i ("y" ++ L.1)) "1")
    (nibOf_lt (base i ("x" ++ L.1)) "0") (nibOf_lt (base i ("y" ++ L.1)) "0")
  have bh := nib_and _ _ (nibOf (base i ("x" ++ L.1)) "3") (nibOf (base i ("y" ++ L.1)) "3")
    (nibOf_lt (base i ("x" ++ L.1)) "2") (nibOf_lt (base i ("y" ++ L.1)) "2")
  rw [← sx, ← sy] at bl
  rw [← tx, ← ty] at bh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [extCells_limb base i _ lx, x0, x1, x2, x3]; simp only [nibOf]; omega
  · rw [extCells_limb base i _ ly, y0, y1, y2, y3]; simp only [nibOf]; omega
  · rw [extCells_limb base i _ ll, a0, a1, hl, bl]
  · rw [extCells_limb base i _ lh, a2, a3, hh, bh]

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

theorem witR_mult (q : String × (Nat → Nat)) (hq : q ∈ rMults cells) (j : Nat) :
    W "r" q.1 j = Fp61.ofNat ((tallyCol 256 (keyCol c q.2)).getD j 0) := by
  have hA : (wDataCols.map (fun col => ("w", col, cellCol c cells col))).find?
      (fun e => e.1 == "r" && e.2.1 == q.1) = none := by
    rw [List.find?_eq_none]; intro x hx
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp hx
    simp
  have hB : ([("w", "mx", tallyCol (wRows c) (wColVals c wxi)), ("w", "my", tallyCol (wRows c) (wColVals c wyi)),
      ("w", "mz", tallyCol (wRows c) (wColVals c wzi))] : List (String × String × List Nat)).find?
      (fun e => e.1 == "r" && e.2.1 == q.1) = none := rfl
  have hC := find?_tagged "r" (rMults cells) (fun k => tallyCol 256 (keyCol c k))
    (by rw [rMults_names]; exact rMultCols_nodup) hq
  unfold witnessOfCols wColumnsOf
  rw [List.find?_append, List.find?_append, List.find?_append, hA, hB, hC]
  rfl

theorem witN_mult (q : String × (Nat → Nat)) (hq : q ∈ nMults cells) (j : Nat) :
    W "n" q.1 j = Fp61.ofNat ((tallyCol 256 (keyCol c q.2)).getD j 0) := by
  have hA : (wDataCols.map (fun col => ("w", col, cellCol c cells col))).find?
      (fun e => e.1 == "n" && e.2.1 == q.1) = none := by
    rw [List.find?_eq_none]; intro x hx
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp hx
    simp
  have hB : ([("w", "mx", tallyCol (wRows c) (wColVals c wxi)), ("w", "my", tallyCol (wRows c) (wColVals c wyi)),
      ("w", "mz", tallyCol (wRows c) (wColVals c wzi))] : List (String × String × List Nat)).find?
      (fun e => e.1 == "n" && e.2.1 == q.1) = none := rfl
  have hC : ((rMults cells).map (fun q => ("r", q.1, tallyCol 256 (keyCol c q.2)))).find?
      (fun e => e.1 == "n" && e.2.1 == q.1) = none := by
    rw [List.find?_eq_none]; intro x hx
    obtain ⟨q', _, rfl⟩ := List.mem_map.mp hx
    simp
  have hD := find?_tagged "n" (nMults cells) (fun k => tallyCol 256 (keyCol c k))
    (by rw [nMults_names]; exact nMultCols_nodup) hq
  unfold witnessOfCols wColumnsOf
  rw [List.find?_append, List.find?_append, List.find?_append, hA, hB, hC, hD]
  rfl

/-- The multiplicity column of a pull into `r` counts the keys of the rows of `w`. -/
theorem rEval_mult (q : String × (Nat → Nat)) (hq : q ∈ rMults cells) (j : Nat) :
    evalEmitColAt (d := wDescriptor c) pub W rTable j q.1 =
      Fp61.ofNat ((tallyCol 256 (keyCol c q.2)).getD j 0) := by
  have hn : q.1 ∈ rMultCols := by rw [← rMults_names cells]; exact List.mem_map_of_mem hq
  have hc : rTable.columns.find? (fun x => x.name == q.1) = some (.committed q.1) := by
    show (EmitColumn.preprocessedIndex "v" :: rMultCols.map EmitColumn.committed).find? _ = _
    rw [List.find?_cons_of_neg (by simp only [EmitColumn.name, beq_iff_eq]; exact Ne.symm (rMultCols_v _ hn)),
      List.find?_map]
    rw [show rMultCols.find? ((fun x : EmitColumn => x.name == q.1) ∘ EmitColumn.committed) = some q.1 by
      rw [← find?_beq_self hn]; rfl]
    rfl
  unfold evalEmitColAt
  rw [hc]
  exact witR_mult c cells q hq j

/-- The multiplicity column of a pull into `n` counts the keys of the rows of `w`. -/
theorem nEval_mult (q : String × (Nat → Nat)) (hq : q ∈ nMults cells) (j : Nat) :
    evalEmitColAt (d := wDescriptor c) pub W nTable j q.1 =
      Fp61.ofNat ((tallyCol 256 (keyCol c q.2)).getD j 0) := by
  have hn : q.1 ∈ nMultCols := by rw [← nMults_names cells]; exact List.mem_map_of_mem hq
  obtain ⟨h1, h2, h3⟩ := nMultCols_pre _ hn
  have hc : nTable.columns.find? (fun x => x.name == q.1) = some (.committed q.1) := by
    show ([EmitColumn.preprocessedIndex "v", .preprocessedValues "nh" nhVals, .preprocessedValues "na" naVals] ++
      nMultCols.map EmitColumn.committed).find? _ = _
    rw [List.find?_append, List.find?_map]
    rw [show nMultCols.find? ((fun x : EmitColumn => x.name == q.1) ∘ EmitColumn.committed) = some q.1 by
      rw [← find?_beq_self hn]; rfl]
    simp [EmitColumn.name, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  unfold evalEmitColAt
  rw [hc]
  exact witN_mult c cells q hq j

theorem p256 : (256 : Nat) < p61 := by decide

/-- A pull from `w` into a 256-row table holds when row `i` of `w` names, by the key `key i < 256`,
a row of the table whose tuple `T (key i)` is the source tuple of row `i`, `T` is injective, and
the multiplicity column counts the keys. -/
theorem tPull_complete (p : EmitLogUpPull) (tbl : EmitTable) (hsrc : p.source = "w")
    (htgt : (wDescriptor c).tables.find? (fun t => t.name == p.target) = some tbl) (hlog : tbl.logRows = 8)
    (hsel : p.selector = .const 1) (key : Nat → Nat)
    (hm : ∀ j, j < 256 → evalEmitColAt (d := wDescriptor c) pub W tbl j p.multiplicity =
      Fp61.ofNat ((tallyCol 256 (keyCol c key)).getD j 0))
    (T : Nat → List Fp61)
    (hT : ∀ j, j < 256 → evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W tbl j) p.targetTuple = T j)
    (hinj : ∀ j, j < 256 → ∀ j', j' < 256 → T j = T j' → j = j')
    (hkey : ∀ i, i < wRows c → key i < 256)
    (hS : ∀ i, i < wRows c →
      evalEmitTuple (evalEmitColAt (d := wDescriptor c) pub W (wTable c) i) p.sourceTuple = T (key i))
    (hOne : p.extraSources = [] := by rfl) :
    logupPullSat (wDescriptor c) pub W p = true := by
  let rawRows : List (List Fp61) := (List.range 256).map T
  have hlen : rawRows.length = 256 := by simp [rawRows]
  have hraw : ∀ (j : Nat) (hj : j < rawRows.length), rawRows[j] = T j := by
    intro j hj; simp [rawRows]
  have h256 : 1 <<< tbl.logRows = 256 := by rw [hlog]; rfl
  have hS' : (wDescriptor c).tables.find? (fun t => t.name == p.source) = some (wTable c) := by
    rw [hsrc]; exact find_wTable c
  refine logupPullSat_complete_of_rawRows (p := p) rawRows hS' htgt ?_ ?_ ?_ ?_ ?_ ?_ hOne
  · refine nodup_map_inj_on _ List.nodup_range (fun a ha b hb h => ?_)
    exact hinj a (List.mem_range.mp ha) b (List.mem_range.mp hb) h
  · rw [hlen, h256]; exact Nat.le_refl _
  · intro j hj
    rw [hraw j hj]
    exact hT j (by rw [hlen] at hj; exact hj)
  · intro j hj
    have hj6 : j < 256 := by rw [h256] at hj; exact hj
    have hj' : j < rawRows.length := by rw [hlen]; exact hj6
    rw [dite_eq_left_of_eq_true (eq_true hj'), hraw j hj']
    show evalEmitColAt (d := wDescriptor c) pub W tbl j p.multiplicity = _
    rw [hm j hj6, tallyCol_getD _ _ j hj6, keyCol_count]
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

/-- A byte pull holds when its column stays below `256`. -/
theorem wBytePull_complete {b : String} (hb : b ∈ wByteCols) (hlt : ∀ i, i < wRows c → cells i b < 256) :
    logupPullSat (wDescriptor c) pub W (bytePull b) = true := by
  refine tPull_complete c cells pub (bytePull b) rTable rfl (find_rTable c) rfl rfl (fun i => cells i b)
    (fun j _ => rEval_mult c cells pub ("m" ++ b, fun i => cells i b)
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun b => ("m" ++ b, fun i => cells i b)) hb)) j)
    (fun j => [Fp61.ofNat j]) (fun j _ => rfl) ?_ hlt ?_
  · intro j hj j' hj' h
    exact fp61_ofNat_inj_lt (Nat.lt_trans hj p256) (Nat.lt_trans hj' p256) (List.head_eq_of_cons_eq h)
  · intro i hi
    show [evalEmitColAt (d := wDescriptor c) pub W (wTable c) i b] = _
    rw [wEval_data c cells pub (bytes_data hb) i hi]

/-- A scaled pull holds when the high byte of its limb stays below `16`. -/
theorem wScaledPull_complete {col : String} (hc : col ∈ wScaled)
    (hlt : ∀ i, i < wRows c → cells i (hiB col) < 16) :
    logupPullSat (wDescriptor c) pub W (scaledPull col) = true := by
  have hd : hiB col ∈ wDataCols := bytes_data (hiB_mem (wScaled_ranged col hc))
  refine tPull_complete c cells pub (scaledPull col) rTable rfl (find_rTable c) rfl rfl
    (fun i => 16 * cells i (hiB col))
    (fun j _ => rEval_mult c cells pub ("s" ++ col, fun i => 16 * cells i (hiB col))
      (List.mem_append_right _
        (List.mem_map_of_mem (f := fun col => ("s" ++ col, fun i => 16 * cells i (hiB col))) hc)) j)
    (fun j => [Fp61.ofNat j]) (fun j _ => rfl) ?_ (fun i hi => by have := hlt i hi; omega) ?_
  · intro j hj j' hj' h
    exact fp61_ofNat_inj_lt (Nat.lt_trans hj p256) (Nat.lt_trans hj' p256) (List.head_eq_of_cons_eq h)
  · intro i hi
    rw [evalEmitTuple_row]
    simp only [scaledPull, List.map, evalZ, evalZMul, Int.mul_one]
    rw [wZ_data c cells pub hd i hi (Nat.lt_trans (hlt i hi) (by decide)), ofNat_eq_ofInt]
    simp

/-- The target tuples of the nibble lookups. -/
def nibT (j : Nat) : List Fp61 :=
  [Fp61.ofNat (j % 16), Fp61.ofNat (j / 16), Fp61.ofNat (j % 16 &&& j / 16)]

theorem nibT_inj (j : Nat) (hj : j < 256) (j' : Nat) (hj' : j' < 256) (h : nibT j = nibT j') : j = j' := by
  simp only [nibT, List.cons.injEq] at h
  have l1 : j % 16 < p61 := Nat.lt_trans (Nat.lt_trans (Nat.mod_lt j (by decide)) (by decide)) p256
  have l2 : j' % 16 < p61 := Nat.lt_trans (Nat.lt_trans (Nat.mod_lt j' (by decide)) (by decide)) p256
  have e1 := fp61_ofNat_inj_lt l1 l2 h.1
  have e2 := fp61_ofNat_inj_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans hj p256))
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans hj' p256)) h.2.1
  omega

/-- A nibble lookup holds when its two nibble cells are nibbles and its `and` cell is their `and`. -/
theorem wNibPull_complete {L : String × String × String} (hL : L ∈ wAndLimbs) {n : String} (hn : n ∈ nibs)
    (h : ∀ i, i < wRows c → NibOk cells i L.1 n) :
    logupPullSat (wDescriptor c) pub W (nibPull L.1 n) = true := by
  obtain ⟨-, -, -, -, hd⟩ := andLimbs_data L hL
  obtain ⟨dx, dy, da⟩ := hd n hn
  have hm : ("mn" ++ L.1 ++ n, fun i => cells i (xnC L.1 n) + 16 * cells i (ynC L.1 n)) ∈ nMults cells :=
    List.mem_flatMap.mpr ⟨L, hL, List.mem_map_of_mem
      (f := fun n => ("mn" ++ L.1 ++ n, fun i => cells i (xnC L.1 n) + 16 * cells i (ynC L.1 n))) hn⟩
  refine tPull_complete c cells pub (nibPull L.1 n) nTable rfl (find_nTable c) rfl rfl _
    (fun j _ => nEval_mult c cells pub _ hm j) nibT ?_ nibT_inj ?_ ?_
  · intro j hj
    obtain ⟨ev, eh, ea⟩ := nRow c pub W j hj
    rw [evalEmitTuple_row]
    simp only [nibPull, List.map, evalZ, evalZMul, Int.mul_one, ev, eh, ea, nibT]
    have e : ((j : Nat) : Int) - ((16 : Nat) : Int) * ((j / 16 : Nat) : Int) = ((j % 16 : Nat) : Int) := by omega
    rw [e, ← ofNat_eq_ofInt, ← ofNat_eq_ofInt, ← ofNat_eq_ofInt]
  · intro i hi
    obtain ⟨h1, h2, -⟩ := h i hi
    show cells i (xnC L.1 n) + 16 * cells i (ynC L.1 n) < 256
    omega
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := h i hi
    show [evalEmitColAt (d := wDescriptor c) pub W (wTable c) i (xnC L.1 n),
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i (ynC L.1 n),
      evalEmitColAt (d := wDescriptor c) pub W (wTable c) i (anC L.1 n)] = _
    rw [wEval_data c cells pub dx i hi, wEval_data c cells pub dy i hi, wEval_data c cells pub da i hi]
    have e1 : (cells i (xnC L.1 n) + 16 * cells i (ynC L.1 n)) % 16 = cells i (xnC L.1 n) := by omega
    have e2 : (cells i (xnC L.1 n) + 16 * cells i (ynC L.1 n)) / 16 = cells i (ynC L.1 n) := by omega
    simp only [nibT, e1, e2, h3]

/-- Every data cell of every row is below `p61`, so it reads back as itself. -/
def CellsLt (c : WCircuit) (cells : Nat → String → Nat) : Prop :=
  ∀ i, i < wRows c → ∀ col ∈ wDataCols, cells i col < p61

/-- The byte split of limb `col` holds when the limb is its two byte cells on every row. -/
theorem wSplitGate_complete (hp : CellsLt c cells) {col : String} (hcol : col ∈ wRanged)
    (h : ∀ i, i < wRows c → cells i col = cells i (loB col) + 256 * cells i (hiB col)) :
    polyGateSat (wDescriptor c) pub W (splitGate col) = true := by
  refine polyGateSat_of_emod (t := wTable c) (find_wTable c) (fun i hi => ?_)
  have hi' : i < wRows c := hi
  have d0 := ranged_data col hcol
  have d1 := bytes_data (loB_mem hcol)
  have d2 := bytes_data (hiB_mem hcol)
  have e := h i hi'
  simp only [splitGate, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero,
    wZ_data c cells pub d0 i hi' (hp i hi' _ d0), wZ_data c cells pub d1 i hi' (hp i hi' _ d1),
    wZ_data c cells pub d2 i hi' (hp i hi' _ d2), e, Int.natCast_add, Int.natCast_mul]
  rw [p61_cast]
  omega

/-- The byte splits hold when every range-checked limb is its two byte cells. -/
theorem wSplitGates_complete (hp : CellsLt c cells)
    (h : ∀ i, i < wRows c → ∀ col ∈ wRanged, cells i col = cells i (loB col) + 256 * cells i (hiB col)) :
    ∀ g ∈ wSplitGates, polyGateSat (wDescriptor c) pub W g = true := by
  intro g hg
  obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hg
  exact wSplitGate_complete c cells pub hp hcol (fun i hi => h i hi col hcol)

/-- The nibble gates hold when the operand limbs and byte `and`s are their nibble cells. -/
theorem wNibGates_complete (hp : CellsLt c cells)
    (h : ∀ i, i < wRows c → ∀ L ∈ wAndLimbs, NibSums cells i L) :
    ∀ g ∈ wNibGates, polyGateSat (wDescriptor c) pub W g = true := by
  intro g hg
  obtain ⟨L, hL, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨dx, dy, dl, dh, dn⟩ := andLimbs_data L hL
  obtain ⟨x0, y0, a0⟩ := dn "0" (by decide)
  obtain ⟨x1, y1, a1⟩ := dn "1" (by decide)
  obtain ⟨x2, y2, a2⟩ := dn "2" (by decide)
  obtain ⟨x3, y3, a3⟩ := dn "3" (by decide)
  have hZ := fun i (hi : i < wRows c) col (hcol : col ∈ wDataCols) => wZ_data c cells pub hcol i hi (hp i hi _ hcol)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · refine polyGateSat_of_emod (t := wTable c) (find_wTable c) (fun i hi => ?_)
    have hi' : i < wRows c := hi
    obtain ⟨ex, -, -, -⟩ := h i hi' L hL
    simp only [nibXGate, nib4, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero, hZ i hi' _ dx,
      hZ i hi' _ x0, hZ i hi' _ x1, hZ i hi' _ x2, hZ i hi' _ x3, ex, Int.natCast_add, Int.natCast_mul]
    rw [p61_cast]
    omega
  · refine polyGateSat_of_emod (t := wTable c) (find_wTable c) (fun i hi => ?_)
    have hi' : i < wRows c := hi
    obtain ⟨-, ey, -, -⟩ := h i hi' L hL
    simp only [nibYGate, nib4, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero, hZ i hi' _ dy,
      hZ i hi' _ y0, hZ i hi' _ y1, hZ i hi' _ y2, hZ i hi' _ y3, ey, Int.natCast_add, Int.natCast_mul]
    rw [p61_cast]
    omega
  · refine polyGateSat_of_emod (t := wTable c) (find_wTable c) (fun i hi => ?_)
    have hi' : i < wRows c := hi
    obtain ⟨-, -, el, -⟩ := h i hi' L hL
    simp only [nibALoGate, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero, hZ i hi' _ dl,
      hZ i hi' _ a0, hZ i hi' _ a1, el, Int.natCast_add, Int.natCast_mul]
    rw [p61_cast]
    omega
  · refine polyGateSat_of_emod (t := wTable c) (find_wTable c) (fun i hi => ?_)
    have hi' : i < wRows c := hi
    obtain ⟨-, -, -, eh⟩ := h i hi' L hL
    simp only [nibAHiGate, evalZ, evalZAdd, evalZMul, Int.mul_one, Int.add_zero, hZ i hi' _ dh,
      hZ i hi' _ a2, hZ i hi' _ a3, eh, Int.natCast_add, Int.natCast_mul]
    rw [p61_cast]
    omega

/-- Every byte lookup holds when every byte cell stays below `256`. -/
theorem wBytePulls_complete (h : ∀ i, i < wRows c → ∀ b ∈ wByteCols, cells i b < 256) :
    ∀ p ∈ wBytePulls, logupPullSat (wDescriptor c) pub W p = true := by
  intro p hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  exact wBytePull_complete c cells pub hb (fun i hi => h i hi b hb)

/-- Every scaled lookup holds when the high byte of every scaled limb stays below `16`. -/
theorem wScaledPulls_complete (h : ∀ i, i < wRows c → ∀ col ∈ wScaled, cells i (hiB col) < 16) :
    ∀ p ∈ wScaledPulls, logupPullSat (wDescriptor c) pub W p = true := by
  intro p hp
  obtain ⟨col, hc, rfl⟩ := List.mem_map.mp hp
  exact wScaledPull_complete c cells pub hc (fun i hi => h i hi col hc)

/-- Every nibble lookup holds when every nibble triple is two nibbles and their `and`. -/
theorem wNibPulls_complete (h : ∀ i, i < wRows c → ∀ L ∈ wAndLimbs, ∀ n ∈ nibs, NibOk cells i L.1 n) :
    ∀ p ∈ wNibPulls, logupPullSat (wDescriptor c) pub W p = true := by
  intro p hp
  obtain ⟨L, hL, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
  exact wNibPull_complete c cells pub hL hn (fun i hi => h i hi L hL n hn)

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

end Cells

end Dsig.Compiler.RegionDescriptor
