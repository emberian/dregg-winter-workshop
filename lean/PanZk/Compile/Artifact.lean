import PanZk.Compile.Recognize
import PanZk.Compile.PortMap
import PanZk.Compile.PanCorrect
import PanZk.Compile.PanSafe
import PanZk.Compile.ProcCheck
import PanZk.Compile.FragCheck
import PanZk.Pancake.Check
import PanZk.Compile.CrepSem
import Dsig.Tooth
import Dsig.Compiler.RegionDescriptor.WordFixed

/-! # The artifacts `panzk-emit` writes, and what they are

`buildArtifact` and `buildPanArtifact` compute, for a `crep-eval` or `pan-eval` vector, the
descriptor bytes, pin, witness text and port map text that `panzk-emit` writes. Each runs a front
end (`crepFront`, `panFront`) that reads the vector into the objects the compiler's theorems are
about and checks the hypotheses of those theorems that are not theorems themselves, then
`regionArtifact` on the region.

`buildArtifact_spec` and `buildPanArtifact_spec` say what an emitted artifact is: the bytes are
the canonical encoding of `compileDescriptor` (`panDescriptor`) of the statement read from the
vector, they decode back to that descriptor, every hypothesis of `compile_sound` and
`compile_complete` (`pan_sound` and `pan_complete`) holds, and the witness file prints the public
columns `statementOf` (`panStatement`) is defined from together with the committed columns of
dsig's honest witness, which satisfies the descriptor. The witness file leaves out the columns
of table `r` that the row index fixes and writes the other columns of `r` sparse;
`fileWitness_eq` proves the assignment it describes is the honest witness on every cell. `emitted_sound` and `emitted_pan_sound`
then say what a satisfying witness for the decoded bytes proves about the program, and
`emitted_sound_decode` and `emitted_pan_sound_decode` say it for an arbitrary satisfying public
assignment, read through the port cells of the `.ports` file. For a `pan-eval` vector the front
end also checks `PanSafe` (`buildPanArtifact_safe`), and `emitted_pan_sound_strong` and
`emitted_pan_sound_decode_strong` say it with no panLang run assumed: the run returns.

The checks left in the builders guard the hypotheses: the loop bound and memory shape of the
recognised state, `wfB` (which decides `WF`), the row bound `2 ^ 24`, `Dcbor.WF` of the encoded
descriptor (the hypothesis of `decodeDescriptorBytes_encodeDescriptorBytes`), the decidable parts
of `PanReady`, `panSafeB` (which decides `PanSafe`), and that the run ends normally (or returns a single word). Schema validation and
the agreement of the unrolled semantics with the evaluator are theorems here and are not checked.
The comparisons with the vector's expected result and final state test the evaluator port, and
the size bound is the Rust loader's. -/

namespace PanZk.Compile

open PanZk.Pancake
open PanZk.Pancake.Compile (localisedProg progEvents progEids)
open Dsig.Ir
open Dsig.Emit
open Dsig.Compiler.RegionDescriptor
open Dsig.Compiler.PanCatenaWeld (Region)

set_option autoImplicit false

/-- The Rust loader's bound on descriptor bytes. -/
def maxDescriptorBytes : Nat := 1 <<< 20

structure Artifact where
  name : String
  cbor : ByteArray
  pin : String
  witness : String
  ports : String
  /-- The gate rows of table `w`. -/
  gates : Nat
  /-- The rows of table `w`, a power of two. -/
  rows : Nat

/-! ## The witness file

The witness file of a region run on `ins` to `outs` (`witnessText`) has a header line
`rows R gates G ports N`: table `w` has `R` rows, of which the first `G` hold gates, and there are
`N` input and `N` output port words. Then

* one line `public w <column> v…` for each public column `regionStatement` is defined from
  (`publicColumns`), every value in row order;
* for each committed column `regionWitness` is defined from (`regionWitnessColumns`), in that
  order, one line (`committedLines`):
  * a column of table `w`: `committed w <column> v…`, every value in row order (dense);
  * a column of table `r` that is not fixed: `committed r <column> sparse <row>:<value>…`, the
    rows whose value is not `0`, in increasing order; every other row is `0`;
  * a fixed column of `r` (`rFixedColumns`: `b0..b15` and `an`): no line. A loader rebuilds it
    from the row index, `b_k` on row `j` is bit `k` of `j` and `an` the `and` of the two bytes
    of `j`, on the `65536` rows of `r` (`fixedValue`), and refuses a file that supplies it.

`committedLines` is the list of committed lines `witnessText` renders (`renderLine`), and
`fileWitness` is the assignment a loader reads from such a list: a fixed column from the row
index, every other column from its line, `0` off a sparse line's entries and where no line names
the cell. `fileWitness_eq` proves it is `regionWitness` on every cell, so it satisfies the
statement (`fileWitness_sat`). The lines are in the form a strict loader may demand: no line for a
fixed column (`committedLines_not_fixed`), no column named twice (`committedLines_keys_nodup`),
and sparse rows strictly increasing, inside the column, with no `0` value
(`sparseFrom_canonical`). These are statements about the list of lines; that a parser reads the
rendered text back to that list is not proved here, and the Rust loader's tests check it on the
emitted files. -/

def renderColumn (name : String) (values : List Nat) : String :=
  values.foldl (fun acc v => acc ++ " " ++ toString v) name

/-- How a committed column is written: every value, or the rows whose value is not `0`. -/
inductive ColumnText where
  | dense (values : List Nat)
  | sparse (entries : List (Nat × Nat))

/-- The rows of `vs`, numbered from `start`, whose value is not `0`. -/
def sparseFrom (start : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | v :: vs => if v = 0 then sparseFrom (start + 1) vs else (start, v) :: sparseFrom (start + 1) vs

/-- The value a column line gives row `row`. -/
def ColumnText.value : ColumnText → Nat → Nat
  | .dense vs, row => vs.getD row 0
  | .sparse es, row => (es.lookup row).getD 0

/-- `t.col` is a fixed column of `r`: the file has no line for it. -/
def isFixedColumn (t col : String) : Bool := t == "r" && (rFixedColumns.lookup col).isSome

/-- The value a loader rebuilds for row `row` of the fixed column `col`. -/
def fixedValue (col : String) (row : Nat) : Nat :=
  match rFixedColumns.lookup col with
  | some f => if row < 65536 then f row else 0
  | none => 0

/-- Columns of `r` are written sparse, columns of `w` dense. -/
def columnText (t : String) (vs : List Nat) : ColumnText :=
  if t == "r" then .sparse (sparseFrom 0 vs) else .dense vs

/-- The committed lines of the witness file: every column of `regionWitnessColumns` that is not
fixed, in order. -/
def committedLines {a b : Nat} (region : Region a b) (ins : Fin a → Nat) :
    List (String × String × ColumnText) :=
  (regionWitnessColumns region ins).filterMap fun c =>
    if isFixedColumn c.1 c.2.1 then none else some (c.1, c.2.1, columnText c.1 c.2.2)

/-- The assignment a witness file describes: a fixed column from the row index, every other column
from its first line, and `0` where no line gives a value. -/
def fileWitness (lines : List (String × String × ColumnText)) : TableAssignment := fun t col row =>
  if isFixedColumn t col then Dsig.Piop.Fp61.ofNat (fixedValue col row)
  else
    match lines.find? (fun e => e.1 == t && e.2.1 == col) with
    | some e => Dsig.Piop.Fp61.ofNat (e.2.2.value row)
    | none => Dsig.Piop.Fp61.ofNat 0

def renderLine : String × String × ColumnText → String
  | (t, col, .dense vs) => renderColumn s!"committed {t} {col}" vs
  | (t, col, .sparse es) => es.foldl (fun acc e => acc ++ s!" {e.1}:{e.2}") s!"committed {t} {col} sparse"

/-- The witness file of a region run on `ins` to `outs` (the format is in the section doc). -/
def witnessText {n : Nat} (region : Region n n) (ins outs : Fin n → Nat) : String :=
  String.intercalate "\n"
    ([s!"rows {regionRows region} gates {(regionGatesW region).length} ports {n}"] ++
      (publicColumns region ins outs).map (fun c => renderColumn s!"public w {c.1}" c.2) ++
      (committedLines region ins).map renderLine) ++ "\n"

theorem sparseFrom_value (start : Nat) : ∀ (vs : List Nat) (row : Nat),
    ((sparseFrom start vs).lookup row).getD 0 = if start ≤ row then vs.getD (row - start) 0 else 0
  | [], row => by simp [sparseFrom]
  | v :: vs, row => by
    have ih := sparseFrom_value (start + 1) vs row
    by_cases hv : v = 0
    · simp only [sparseFrom, hv, ↓reduceIte] at ih ⊢
      rw [ih]
      by_cases h1 : start + 1 ≤ row
      · rw [ite_eq_left h1, ite_eq_left (by omega), show row - start = (row - (start + 1)) + 1 by omega]
        rfl
      · rw [ite_eq_right h1]
        by_cases h0 : start ≤ row
        · rw [ite_eq_left h0, show row - start = 0 by omega]; rfl
        · rw [ite_eq_right h0]
    · simp only [sparseFrom, hv, ↓reduceIte, List.lookup_cons]
      by_cases hr : row = start
      · subst hr; simp
      · rw [show (row == start) = false from beq_eq_false_iff_ne.mpr hr]
        simp only
        rw [ih]
        by_cases h1 : start + 1 ≤ row
        · rw [ite_eq_left h1, ite_eq_left (by omega), show row - start = (row - (start + 1)) + 1 by omega]
          rfl
        · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem columnText_value (t : String) (vs : List Nat) (row : Nat) :
    (columnText t vs).value row = vs.getD row 0 := by
  unfold columnText
  split
  · simp only [ColumnText.value, sparseFrom_value, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  · rfl

theorem find?_committedLines (t col : String) (hfix : isFixedColumn t col = false) :
    ∀ L : List (String × String × List Nat),
      (L.filterMap fun c => if isFixedColumn c.1 c.2.1 then none else some (c.1, c.2.1, columnText c.1 c.2.2)).find?
          (fun e => e.1 == t && e.2.1 == col) =
        (L.find? (fun e => e.1 == t && e.2.1 == col)).map fun c => (c.1, c.2.1, columnText c.1 c.2.2)
  | [] => rfl
  | c :: L => by
    have ih := find?_committedLines t col hfix L
    by_cases hc : isFixedColumn c.1 c.2.1 = true
    · have hq : (c.1 == t && c.2.1 == col) = false := by
        cases hq : (c.1 == t && c.2.1 == col)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at hq
          rw [hq.1, hq.2, hfix] at hc
          cases hc
      rw [List.filterMap_cons, ite_eq_left hc, List.find?_cons_of_neg (by simp [hq]), ih]
    · rw [List.filterMap_cons, ite_eq_right hc]
      by_cases hq : (c.1 == t && c.2.1 == col) = true
      · simp only [List.find?_cons, hq]
        rfl
      · simp only [List.find?_cons, Bool.not_eq_true] at hq ⊢
        simp only [hq]
        exact ih

/-- The rows of a sparse line are strictly increasing, inside the column, and hold no `0`. -/
theorem sparseFrom_canonical (start : Nat) : ∀ vs : List Nat,
    (sparseFrom start vs).Pairwise (fun x y => x.1 < y.1) ∧
      ∀ e ∈ sparseFrom start vs, start ≤ e.1 ∧ e.1 < start + vs.length ∧ e.2 ≠ 0
  | [] => by simp [sparseFrom]
  | v :: vs => by
    obtain ⟨ih1, ih2⟩ := sparseFrom_canonical (start + 1) vs
    have ih2' : ∀ e ∈ sparseFrom (start + 1) vs, start ≤ e.1 ∧ e.1 < start + (vs.length + 1) ∧ e.2 ≠ 0 :=
      fun e he => by have := ih2 e he; omega
    by_cases hv : v = 0
    · simp only [sparseFrom, hv, ↓reduceIte, List.length_cons]
      exact ⟨ih1, ih2'⟩
    · simp only [sparseFrom, hv, ↓reduceIte, List.length_cons, List.pairwise_cons, List.mem_cons,
        forall_eq_or_imp]
      exact ⟨⟨fun e he => by have := ih2 e he; omega, ih1⟩, ⟨Nat.le_refl _, by omega, hv⟩, ih2'⟩

/-- The table and column of a line. -/
def lineKey {α : Type} (e : String × String × α) : String × String := (e.1, e.2.1)

theorem wColumnsOf_keys (c : WCircuit) (cells : Nat → String → Nat) :
    (wColumnsOf c cells).map lineKey =
      wDataCols.map (fun col => ("w", col)) ++ [("w", "mx"), ("w", "my"), ("w", "mz")] ++
        rDataCols.map (fun col => ("r", col)) ++ ((rMults cells).map (·.1)).map (fun n => ("r", n)) := by
  simp [wColumnsOf, lineKey, Function.comp_def]

/-- No two committed columns of the honest witness have the same table and name. -/
theorem regionWitnessColumns_keys_nodup {a b : Nat} (region : Region a b) (ins : Fin a → Nat) :
    ((regionWitnessColumns region ins).map lineKey).Nodup := by
  show ((wColumnsOf _ _).map lineKey).Nodup
  rw [wColumnsOf_keys, rMults_names]
  decide

theorem committedLines_keys_sublist (L : List (String × String × List Nat)) :
    (L.filterMap fun c => if isFixedColumn c.1 c.2.1 then none else some (c.1, c.2.1, columnText c.1 c.2.2)).map
      lineKey |>.Sublist (L.map lineKey) := by
  induction L with
  | nil => exact List.Sublist.slnil
  | cons c L ih =>
    rw [List.filterMap_cons]
    by_cases hc : isFixedColumn c.1 c.2.1 = true
    · rw [ite_eq_left hc]
      exact ih.cons _
    · rw [ite_eq_right hc]
      exact ih.cons_cons _

/-- The committed lines name each column at most once. -/
theorem committedLines_keys_nodup {a b : Nat} (region : Region a b) (ins : Fin a → Nat) :
    ((committedLines region ins).map lineKey).Nodup :=
  (committedLines_keys_sublist _).nodup (regionWitnessColumns_keys_nodup region ins)

/-- The witness file has no line for a fixed column. -/
theorem committedLines_not_fixed {a b : Nat} (region : Region a b) (ins : Fin a → Nat) :
    ∀ e ∈ committedLines region ins, isFixedColumn e.1 e.2.1 = false := by
  intro e he
  obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp he
  by_cases hf : isFixedColumn c.1 c.2.1 = true
  · rw [ite_eq_left hf] at hc; cases hc
  · rw [ite_eq_right hf] at hc
    cases hc
    simpa using hf

/-- The assignment the witness file describes is the honest witness, on every cell. -/
theorem fileWitness_eq {a b : Nat} (region : Region a b) (ins : Fin a → Nat) :
    fileWitness (committedLines region ins) = regionWitness region ins := by
  funext t col row
  unfold fileWitness
  by_cases hfix : isFixedColumn t col = true
  · rw [ite_eq_left hfix]
    simp only [isFixedColumn, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hfix
    obtain ⟨rfl, f, hf⟩ := hfix
    rw [regionWitness_fixed region ins hf row]
    simp only [fixedValue, hf]
  · rw [ite_eq_right hfix]
    rw [committedLines, find?_committedLines t col (by simpa using hfix)]
    show _ = witnessOfCols (regionWitnessColumns region ins) t col row
    unfold witnessOfCols
    cases (regionWitnessColumns region ins).find? (fun e => e.1 == t && e.2.1 == col) with
    | none => rfl
    | some c => simp only [Option.map_some]; rw [columnText_value]

/-- The assignment the witness file describes satisfies the statement of `ins` and its outputs. -/
theorem fileWitness_sat {a b : Nat} (region : Region a b) (hr : region.IsWord)
    (hfit : regionCost region ≤ 2 ^ 24) (ins : Fin a → Nat) (hins : ∀ i, ins i < Dsig.Compiler.PanCatenaWeld.W64) :
    Sat (compileRegion region) (regionStatement region ins (region.eval ins))
      (fileWitness (committedLines region ins)) := by
  rw [fileWitness_eq]
  exact compileRegion_complete region hr hfit ins hins

/-- One line of the port map: direction, word index, what it is, then table, column and row of
each of its cells, the low half first. -/
def portLine (portName : Nat → String) (dir : String) (i : Nat)
    (cells : List (String × String × Nat)) : String :=
  s!"{dir} {i} {portName i} " ++
    String.intercalate " " (cells.map (fun c => s!"{c.1} {c.2.1} {c.2.2}"))

/-- The port map file: a line for each input word with its `regionInputCells`, then a line for
each output word with its `regionOutputCells` (`portsText_eq`). `statementOf_input` and
`statementOf_output` prove the statement holds the halves of each word there. The gate count
the output rows are computed from is computed once. -/
def portsText {n : Nat} (region : Region n n) (portName : Nat → String) : String :=
  let len := (regionGatesW region).length
  String.intercalate "\n"
    ((List.finRange n).map (fun i => portLine portName "in" i.val [("w", "plo", i.val), ("w", "phi", i.val)]) ++
      (List.finRange n).map (fun j =>
        portLine portName "out" j.val [("w", "plo", len - n + j.val), ("w", "phi", len - n + j.val)])) ++
    "\n"

theorem portsText_eq {n : Nat} (region : Region n n) (portName : Nat → String) :
    portsText region portName = String.intercalate "\n"
      ((List.finRange n).map (fun i => portLine portName "in" i.val (regionInputCells region i)) ++
        (List.finRange n).map (fun j =>
          portLine portName "out" j.val (regionOutputCells region j))) ++ "\n" :=
  rfl

/-- Descriptor, pin, witness and port map for a word region run on `ins` to `outs`. `portName`
names port word `i`. The callers prove the schema validity of the descriptor (`compile_valid`,
`pan_valid`) from the row bound checked here. -/
def regionArtifact {n : Nat} (name : String) (region : Region n n) (ins outs : Fin n → Nat)
    (portName : Nat → String) : Except String Artifact := do
  let cost := regionCost region
  if cost > 2 ^ 24 then throw s!"the program needs up to {cost} rows, over 2^24"
  let desc := compileRegion region
  -- The hypothesis of `decodeDescriptorBytes_encodeDescriptorBytes`.
  unless Dcbor.WF (encodeDescriptor desc) do throw "descriptor is not canonical CBOR"
  let (cbor, pin) := descriptorCborBytesAndPin desc
  if cbor.size > maxDescriptorBytes then
    throw s!"descriptor has {cbor.size} bytes, over the loader's {maxDescriptorBytes}"
  return { name, cbor, pin, witness := witnessText region ins outs,
           ports := portsText region portName, gates := (regionGatesW region).length,
           rows := regionRows region }

/-- Read a `crep-eval` vector as a fragment statement and state, with every loop bounded by the
initial clock, and check that its evaluation agrees with the vector and ends normally. -/
def crepFront (prog : Crep.Prog) (initial : CrepState) (expectedResult : Option CrepResult)
    (expectedFinal : CrepState) : Except String (FStmt × Word × MSt) := do
  let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
  let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
  unless p.wfB (layoutOf base sIn) do
    throw "program uses an undeclared variable or a shift of 64 or more"
  let (result, final) ← Crep.evaluate prog initial
  unless renderedCrepResult result == renderedCrepResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodeCrepState final) == Sexp.render (encodeCrepState expectedFinal) do
    throw "final state differs from the vector"
  unless result.isNone do
    throw s!"evaluation ends with {renderedCrepResult result}: there is no statement to prove"
  return (p, base, sIn)

def buildArtifact (name : String) (prog : Crep.Prog) (initial : CrepState)
    (expectedResult : Option CrepResult) (expectedFinal : CrepState) :
    Except String Artifact := do
  let (p, base, sIn) ← crepFront prog initial expectedResult expectedFinal
  let L := layoutOf base sIn
  let sOut := mexec L p true (accepted sIn)
  regionArtifact name (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut)) (portName L)

/-- Port names of an entry region: the state ports, then the returned word and its flags. -/
def portNameP (L : Layout) (i : Nat) : String :=
  if i < nPorts L then portName L i
  else match i - nPorts L with
    | 0 => "ret"
    | 1 => "rv"
    | 2 => "brk"
    | _ => "cnt"

/-- The layout of an entry body run on the memory of `m`. -/
def panLayout (body : Proc.Stmt) (base : Word) (m : MSt) : Layout :=
  ⟨body.slots, m.mem.length, base⟩

/-- The input state of an entry body: every variable slot `0`, the memory, clock and flag of
`m`, and no completion pending. -/
def panInput (body : Proc.Stmt) (m : MSt) : Proc.St :=
  ⟨{ m with vars := List.replicate body.slots 0 }, false, 0, false, false⟩

/-- Decides `PanReady.eshapes`: the exception names of the state and of the program agree. -/
def eshapesB (code : List (Name × Pan.Function)) (s : PanState) : Bool :=
  s.eshapes.all (fun e => (lookup e.1 (progEids code)).isSome) &&
    (progEids code).all (fun e => (lookup e.1 s.eshapes).isSome)

/-- Read a `pan-eval` vector `Call none f []` on a parameterless `f` as an entry body and a
memory state, check the decidable hypotheses of `pan_sound_strong`, `pan_sound` and
`pan_complete`, and check that
the panLang run agrees with the vector and returns a single word. -/
def panFront (prog : Pan.Prog) (initial : PanState) (expectedResult : Option PanResult)
    (expectedFinal : PanState) : Except String (Proc.Stmt × Word × MSt) := do
  let .Call none start [] := prog | throw "not a call of a parameterless entry function"
  unless initial.locals.isEmpty do throw "the entry call must start with no locals"
  unless initial.code.all (fun item => localisedProg item.2.body) do
    throw "a function body names a global variable"
  unless decide ((progEvents initial.code).length < 2 ^ 64) do
    throw "the program has 2^64 or more exception names"
  unless eshapesB initial.code initial do
    throw "the state's exception shapes do not name exactly the program's exceptions"
  unless Proc.panSafeB initial.code start do
    throw "the entry function fails the static check: a variable out of scope or at another shape, a non-word address, condition or operand, or a memory read the translation drops"
  let some body := Proc.panEntry initial.code start initial.clock
    | throw "entry function is not parameterless or is outside the compiled fragment"
  let some (base, m) := MSt.ofCrep (Proc.crepOf initial initial.code)
    | throw "memory is not word cells at consecutive word addresses, or the clock is not a word"
  let L := panLayout body base m
  unless body.wfB L [] do throw "body reads an undeclared slot or shifts by 64 or more"
  let (result, final) ← Pan.evaluate prog initial
  unless renderedPanResult result == renderedPanResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodePanState final) == Sexp.render (encodePanState expectedFinal) do
    throw "final state differs from the vector"
  let some (.Return v) := result
    | throw s!"panLang ends with {renderedPanResult result}: there is no statement to prove"
  let sOut := Proc.execEntry L body (panInput body m)
  unless decide ((Pan.flatten v).head? = some (.Word sOut.rv)) do
    throw "the entry function returns a value that is not a single word"
  return (body, base, m)

/-- A `pan-eval` vector: the statement `pan_sound` and `pan_complete` are about. The output
state is `execEntry` of the input state. -/
def buildPanArtifact (name : String) (prog : Pan.Prog) (initial : PanState)
    (expectedResult : Option PanResult) (expectedFinal : PanState) : Except String Artifact := do
  let (body, base, m) ← panFront prog initial expectedResult expectedFinal
  let L := panLayout body base m
  let sIn := panInput body m
  let sOut := Proc.execEntry L body sIn
  regionArtifact name (Proc.entryRegion L body) (Proc.encodeP L sIn) (Proc.encodeP L sOut)
    (portNameP L)

/-- Extract constant word arguments from a `panLang` entry call `Call none start argExps`. -/
def extractConstWords : List Pan.Exp → Option (List Word)
  | [] => some []
  | .Const w :: rest => (extractConstWords rest).map (w :: ·)
  | _ :: _ => none

theorem extractConstWords_spec : ∀ (es : List Pan.Exp) (ws : List Word),
    extractConstWords es = some ws → es = ws.map .Const
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [extractConstWords] at h
  | e :: rest, ws, h => by
    cases e with
    | Const w =>
      simp only [extractConstWords, Option.map_eq_some_iff] at h
      obtain ⟨ws', h', rfl⟩ := h
      rw [List.map_cons, extractConstWords_spec rest ws' h']
    | _ => simp [extractConstWords] at h

/-- Layout of a parameterized entry body with `args.length` word arguments. -/
def panLayoutParams (args : List Word) (body : Proc.Stmt) (base : Word) (m : MSt) : Layout :=
  ⟨max body.slots args.length, m.mem.length, base⟩

/-- Input state of a parameterized entry body: parameter slots `0..args.length-1` hold `args`,
remaining local slots hold `0`. -/
def panInputParams (args : List Word) (body : Proc.Stmt) (m : MSt) : Proc.St :=
  ⟨{ m with vars := args ++ List.replicate (max body.slots args.length - args.length) 0 },
    false, 0, false, false⟩

/-- Read a parameterized `pan-eval` vector `Call none f [Const w_0, ..., Const w_{k-1}]`, check the
decidable hypotheses of `pan_params_sound_strong` and `pan_params_complete`, and verify agreement
with `Pan.evaluate`. -/
def panFrontParams (prog : Pan.Prog) (initial : PanState) (expectedResult : Option PanResult)
    (expectedFinal : PanState) : Except String (List Nat × List Word × Proc.Stmt × Word × MSt) := do
  let .Call none start argExps := prog | throw "not an entry call"
  let some args := extractConstWords argExps | throw "entry arguments must be word constants"
  unless initial.locals.isEmpty do throw "the entry call must start with no locals"
  unless initial.code.all (fun item => localisedProg item.2.body) do
    throw "a function body names a global variable"
  unless decide ((progEvents initial.code).length < 2 ^ 64) do
    throw "the program has 2^64 or more exception names"
  unless eshapesB initial.code initial do
    throw "the state's exception shapes do not name exactly the program's exceptions"
  unless Proc.panSafeParamsB initial.code start args.length do
    throw "the parameterized entry function fails the static check"
  let some (params, body) := Proc.panEntryParams initial.code start initial.clock
    | throw "entry function is outside the compiled fragment"
  unless params == List.range args.length do
    throw "entry parameters do not match the word argument count"
  let some (base, m) := MSt.ofCrep (Proc.crepOf initial initial.code)
    | throw "memory is not word cells at consecutive word addresses, or the clock is not a word"
  let L := panLayoutParams args body base m
  unless body.wfB L params do throw "body reads an undeclared slot or shifts by 64 or more"
  let (result, final) ← Pan.evaluate prog initial
  unless renderedPanResult result == renderedPanResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodePanState final) == Sexp.render (encodePanState expectedFinal) do
    throw "final state differs from the vector"
  let some (.Return v) := result
    | throw s!"panLang ends with {renderedPanResult result}: there is no statement to prove"
  let sOut := Proc.execEntry L body (panInputParams args body m)
  unless decide ((Pan.flatten v).head? = some (.Word sOut.rv)) do
    throw "the entry function returns a value that is not a single word"
  return (params, args, body, base, m)

/-- Build a descriptor/pin/witness/ports artifact for a parameterized `pan-eval` vector
(`fn.params != []`). -/
def buildPanParamsArtifact (name : String) (prog : Pan.Prog) (initial : PanState)
    (expectedResult : Option PanResult) (expectedFinal : PanState) : Except String Artifact := do
  let (_, args, body, base, m) ← panFrontParams prog initial expectedResult expectedFinal
  let L := panLayoutParams args body base m
  let sIn := panInputParams args body m
  let sOut := Proc.execEntry L body sIn
  regionArtifact name (Proc.entryRegion L body) (Proc.encodeP L sIn) (Proc.encodeP L sOut)
    (portNameP L)


/-! ## What the artifacts are -/

theorem regionArtifact_spec {n : Nat} {name : String} {region : Region n n} {ins outs : Fin n → Nat}
    {portName : Nat → String} {a : Artifact}
    (h : regionArtifact name region ins outs portName = .ok a) :
    regionCost region ≤ 2 ^ 24 ∧ Dcbor.WF (encodeDescriptor (compileRegion region)) = true ∧
      a.cbor.data.toList = encodeDescriptorBytes (compileRegion region) ∧
      a.cbor.size ≤ maxDescriptorBytes ∧ a.pin = descriptorPin (compileRegion region) ∧
      a.witness = witnessText region ins outs ∧ a.ports = portsText region portName ∧
      a.name = name := by
  unfold regionArtifact at h
  by_cases hc : regionCost region > 2 ^ 24
  · simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  by_cases hw : Dcbor.WF (encodeDescriptor (compileRegion region)) = true
  · simp only [hc, hw, ite_false, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    simp only [ite_true] at h
    split at h
    · cases h
    rename_i hsize
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨Nat.le_of_not_gt hc, hw, ?_, Nat.le_of_not_gt hsize, rfl, rfl, rfl, rfl⟩
    simp [descriptorCborBytesAndPin]
  · simp [hc, hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem crepFront_spec {prog : Crep.Prog} {initial : CrepState} {er : Option CrepResult}
    {ef : CrepState} {p : FStmt} {base : Word} {sIn : MSt}
    (h : crepFront prog initial er ef = .ok (p, base, sIn)) :
    FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
      p.WF (layoutOf base sIn) ∧ ∃ final, Crep.evaluate prog initial = .ok (none, final) := by
  unfold crepFront at h
  cases hp : FStmt.ofCrep initial.clock prog with
  | none => simp [hp] at h
  | some p' =>
    cases hs : MSt.ofCrep initial with
    | none => simp [hp, hs] at h
    | some bs =>
      obtain ⟨base', sIn'⟩ := bs
      simp only [hp, hs] at h
      by_cases hw : FStmt.wfB (layoutOf base' sIn') p' = true
      · cases he : Crep.evaluate prog initial with
        | error e => simp [hw, he, bind, Except.bind] at h
        | ok rf =>
          obtain ⟨r, f⟩ := rf
          simp only [hw, he, ite_true, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] at h
          split at h
          · split at h
            · split at h
              · rename_i hn
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                cases r with
                | none => exact ⟨rfl, rfl, (FStmt.wfB_iff _ _).1 hw, f, rfl⟩
                | some _ => simp at hn
              · cases h
            · cases h
          · cases h
      · simp [hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem MSt.ofCrep_facts {cs : CrepState} {base : Word} {s : MSt}
    (h : MSt.ofCrep cs = some (base, s)) :
    cs.memaddrs = addrsFrom base s.mem.length ∧ cs.memory = memFrom base s.mem ∧
      cs.clock < 2 ^ 64 ∧ s.clock = BitVec.ofNat 64 cs.clock ∧ s.ok = true := by
  unfold MSt.ofCrep at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨_, h2, h3, h4⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h2, h3, h4, rfl, rfl⟩
  · cases h

/-- The statement of a run is the public columns the witness file prints, read row by row. -/
theorem statementOf_eq (L : Layout) (p : FStmt) (sIn sOut : MSt) :
    statementOf L p sIn sOut = fun _ col row =>
      match (publicColumns (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut))).lookup col with
      | some l => Dsig.Piop.Fp61.ofNat (l.getD row 0)
      | none => Dsig.Piop.Fp61.ofNat 0 :=
  rfl

/-- The statement of an entry run is the public columns the witness file prints. -/
theorem panStatement_eq (L : Layout) (body : Proc.Stmt) (sIn sOut : Proc.St) :
    Proc.panStatement L body sIn sOut = fun _ col row =>
      match (publicColumns (Proc.entryRegion L body) (Proc.encodeP L sIn)
          (Proc.encodeP L sOut)).lookup col with
      | some l => Dsig.Piop.Fp61.ofNat (l.getD row 0)
      | none => Dsig.Piop.Fp61.ofNat 0 :=
  rfl

theorem buildArtifact_spec {name : String} {prog : Crep.Prog} {initial : CrepState}
    {er : Option CrepResult} {ef : CrepState} {a : Artifact}
    (h : buildArtifact name prog initial er ef = .ok a) :
    ∃ (p : FStmt) (base : Word) (sIn sOut : MSt) (L : Layout),
      FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
      L = layoutOf base sIn ∧ sOut = mexec L p true (accepted sIn) ∧
      p.WF L ∧ p.BoundsWord ∧ p.Fits sIn.clock.toNat ∧ sIn.Shaped L ∧ sOut.Shaped L ∧
      compileCost L p ≤ 2 ^ 24 ∧ validateDescriptor (compileDescriptor L p) = .ok () ∧
      a.cbor.data.toList = encodeDescriptorBytes (compileDescriptor L p) ∧
      decodeDescriptorBytes a.cbor.data.toList = some (compileDescriptor L p) ∧
      a.cbor.size ≤ maxDescriptorBytes ∧ a.pin = descriptorPin (compileDescriptor L p) ∧
      Crep.evaluate prog initial = .ok (none, sOut.toCrep initial base) ∧
      Sat (compileDescriptor L p) (statementOf L p sIn sOut)
        (regionWitness (fragRegion L p) (inputWords L sIn)) ∧
      a.witness = witnessText (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut)) ∧
      a.ports = portsText (fragRegion L p) (portName L) ∧ a.name = name := by
  unfold buildArtifact at h
  cases hf : crepFront prog initial er ef with
  | error e => simp [hf, bind, Except.bind] at h
  | ok x =>
    obtain ⟨p, base, sIn⟩ := x
    simp only [hf, bind, Except.bind] at h
    obtain ⟨hp, hs, hwf, final, hev⟩ := crepFront_spec hf
    obtain ⟨hcost, hcbor, hbytes, hsize, hpin, hwit, hports, hname⟩ := regionArtifact_spec h
    obtain ⟨-, -, hclk, hclock, hok⟩ := MSt.ofCrep_facts hs
    have hclk' : sIn.clock.toNat = initial.clock := by
      rw [hclock, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclk]
    have hb : p.BoundsWord := FStmt.boundsWord_ofCrep hclk hp
    have hfits : p.Fits sIn.clock.toNat := FStmt.fits_ofCrep (Nat.le_of_eq hclk') hp
    have hin : (accepted sIn).Shaped (layoutOf base sIn) := ⟨rfl, rfl⟩
    have hev' : Crep.evaluate p.toCrep ((accepted sIn).toCrep initial (layoutOf base sIn).base) =
        .ok (none, final) := by
      rw [FStmt.toCrep_ofCrep _ prog p hp]
      exact (MSt.toCrep_ofCrep hs).symm ▸ hev
    have hokOut := mexec_complete (layoutOf base sIn) initial p (accepted sIn) hwf hin rfl hfits
      final hev'
    have hsound := mexec_sound (layoutOf base sIn) initial p (accepted sIn) hwf hin hokOut
    rw [FStmt.toCrep_ofCrep _ prog p hp] at hsound
    have hacc : accepted (mexec (layoutOf base sIn) p true (accepted sIn)) =
        mexec (layoutOf base sIn) p true (accepted sIn) := by
      cases hmx : mexec (layoutOf base sIn) p true (accepted sIn) with
      | mk vars mem clock ok =>
        have : ok = true := by simpa [hmx] using hokOut
        simp [accepted, this]
    have hsat : Sat (compileDescriptor (layoutOf base sIn) p)
        (statementOf (layoutOf base sIn) p sIn (mexec (layoutOf base sIn) p true (accepted sIn)))
        (regionWitness (fragRegion (layoutOf base sIn) p) (inputWords (layoutOf base sIn) sIn)) := by
      have hc := compileRegion_complete (fragRegion (layoutOf base sIn) p)
        (fragRegion_isWord _ p hwf hb) hcost (inputWords (layoutOf base sIn) sIn) (encode_lt _ _)
      rw [inputWords, fragRegion_eval _ p (accepted sIn) hin hwf hb] at hc
      simpa [statementOf, inputWords, compileDescriptor, hacc] using hc
    refine ⟨p, base, sIn, _, (layoutOf base sIn), hp, hs, rfl, rfl, hwf, hb, hfits, ⟨rfl, rfl⟩,
      mexec_shaped _ p true _ hin, hcost, compile_valid _ p hwf hb hcost, hbytes, ?_, hsize, hpin,
      ?_, hsat, hwit, hports, hname⟩
    · rw [hbytes]; exact decodeDescriptorBytes_encodeDescriptorBytes _ hcbor
    · change Crep.evaluate prog (sIn.toCrep initial base) = _ at hsound
      rwa [MSt.toCrep_ofCrep hs] at hsound

theorem lookup_isSome {β : Type} (k : Name) :
    ∀ l : List (Name × β), (lookup k l).isSome = true ↔ ∃ x ∈ l, x.1 = k
  | [] => by simp [lookup]
  | (k', v) :: rest => by
    by_cases hk : k = k'
    · subst hk; simp [lookup]
    · have hb : (k == k') = false := by simpa using hk
      simp only [lookup, hb, Bool.false_eq_true, ite_false, lookup_isSome k rest, List.mem_cons]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩
      · rintro ⟨x, hx | hx, rfl⟩
        · subst hx; exact absurd rfl hk
        · exact ⟨x, hx, rfl⟩

theorem eshapesB_spec {code : List (Name × Pan.Function)} {s : PanState}
    (h : eshapesB code s = true) :
    ∀ e, (lookup e s.eshapes).isSome ↔ (lookup e (progEids code)).isSome := by
  simp only [eshapesB, Bool.and_eq_true, List.all_eq_true] at h
  intro e
  rw [lookup_isSome, lookup_isSome]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (lookup_isSome _ _).1 (h.1 x hx)
  · rintro ⟨x, hx, rfl⟩; exact (lookup_isSome _ _).1 (h.2 x hx)

theorem panFront_spec {prog : Pan.Prog} {initial : PanState} {er : Option PanResult}
    {ef : PanState} {body : Proc.Stmt} {base : Word} {m : MSt}
    (h : panFront prog initial er ef = .ok (body, base, m)) :
    ∃ (start : Name) (v : Pan.Value) (final : PanState),
      prog = .Call none start [] ∧ Proc.PanReady initial.code initial ∧
      Proc.panEntry initial.code start initial.clock = some body ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      body.WF (panLayout body base m) [] ∧
      Pan.evaluate prog initial = .ok (some (.Return v), final) ∧
      (Pan.flatten v).head? =
        some (.Word (Proc.execEntry (panLayout body base m) body (panInput body m)).rv) ∧
      Proc.PanSafe initial.code start := by
  unfold panFront at h
  split at h
  · rename_i start
    by_cases h1 : initial.locals.isEmpty = true
    case neg => simp only [h1, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h1, ite_true] at h
    by_cases h2 : (initial.code.all fun item => localisedProg item.snd.body) = true
    case neg => simp only [h2, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h2, ite_true] at h
    by_cases h3 : decide ((progEvents initial.code).length < 2 ^ 64) = true
    case neg => simp only [h3, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h3, ite_true] at h
    by_cases h4 : eshapesB initial.code initial = true
    case neg => simp only [h4, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h4, ite_true] at h
    by_cases h4' : Proc.panSafeB initial.code start = true
    case neg => simp only [h4', Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h4', ite_true] at h
    cases he : Proc.panEntry initial.code start initial.clock with
    | none => simp [he, throw, throwThe, MonadExceptOf.throw] at h
    | some body' =>
    cases hs : MSt.ofCrep (Proc.crepOf initial initial.code) with
    | none => simp [he, hs, throw, throwThe, MonadExceptOf.throw] at h
    | some bm =>
    obtain ⟨base', m'⟩ := bm
    simp only [he, hs] at h
    by_cases hw : Proc.Stmt.wfB (panLayout body' base' m') [] body' = true
    case neg => simp [hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [hw, ite_true] at h
    cases hev : Pan.evaluate (Pan.Prog.Call none start []) initial with
    | error e => simp [hev, bind, Except.bind] at h
    | ok rf =>
    obtain ⟨r, f⟩ := rf
    simp only [hev, bind, Except.bind] at h
    by_cases h5 : (renderedPanResult r == renderedPanResult er) = true
    case neg => simp only [h5, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only [h5, ite_true] at h
    by_cases h6 : ((encodePanState f).render == (encodePanState ef).render) = true
    case neg => simp only [h6, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only [h6, ite_true] at h
    split at h
    · rename_i v
      by_cases h7 : decide ((Pan.flatten v).head? =
          some (WordLab.Word (Proc.execEntry (panLayout body' base' m') body' (panInput body' m')).rv)) = true
      case neg => simp only [h7, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      simp only [h7, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨start, v, f, rfl, ⟨rfl, by simpa using h1, by simpa using h2, by simpa using h3,
        eshapesB_spec h4⟩, he, rfl, (Proc.Stmt.wfB_iff _ _ _).1 hw, rfl, of_decide_eq_true h7,
        (Proc.panSafeB_iff _ _).1 h4'⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem buildPanArtifact_spec {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) :
    ∃ (start : Name) (body : Proc.Stmt) (base : Word) (m : MSt) (L : Layout) (sIn sOut : Proc.St),
      prog = .Call none start [] ∧ initial.clock < 2 ^ 64 ∧
      Proc.panEntry initial.code start initial.clock = some body ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      L = panLayout body base m ∧ sIn = panInput body m ∧ sOut = Proc.execEntry L body sIn ∧
      Proc.PanReady initial.code initial ∧ Proc.Holds L sIn initial ∧
      body.WF L [] ∧ body.BoundsWord ∧ sIn.m.clock.toNat = initial.clock ∧
      body.Fits sIn.m.clock.toNat ∧
      sIn.m.Shaped L ∧ sIn.run = true ∧ sIn.m.ok = true ∧ sOut.m.Shaped L ∧ sOut.m.ok = true ∧
      regionCost (Proc.entryRegion L body) ≤ 2 ^ 24 ∧
      validateDescriptor (Proc.panDescriptor L body) = .ok () ∧
      a.cbor.data.toList = encodeDescriptorBytes (Proc.panDescriptor L body) ∧
      decodeDescriptorBytes a.cbor.data.toList = some (Proc.panDescriptor L body) ∧
      a.cbor.size ≤ maxDescriptorBytes ∧ a.pin = descriptorPin (Proc.panDescriptor L body) ∧
      (∃ (v : Pan.Value) (final : PanState),
        Pan.evaluate prog initial = .ok (some (.Return v), final) ∧
        (Pan.flatten v).head? = some (.Word sOut.rv) ∧
        final.memaddrs = addrsFrom base sOut.m.mem.length ∧
        final.memory = memFrom base sOut.m.mem ∧ final.clock = sOut.m.clock.toNat) ∧
      Sat (Proc.panDescriptor L body) (Proc.panStatement L body sIn sOut)
        (regionWitness (Proc.entryRegion L body) (Proc.encodeP L sIn)) ∧
      a.witness = witnessText (Proc.entryRegion L body) (Proc.encodeP L sIn) (Proc.encodeP L sOut) ∧
      a.ports = portsText (Proc.entryRegion L body) (portNameP L) ∧ a.name = name := by
  unfold buildPanArtifact at h
  cases hf : panFront prog initial er ef with
  | error e => simp [hf, bind, Except.bind] at h
  | ok x =>
    obtain ⟨body, base, m⟩ := x
    simp only [hf, bind, Except.bind] at h
    obtain ⟨start, v, final, rfl, hready, he, hs, hwf, hev, hrv, -⟩ := panFront_spec hf
    obtain ⟨hcost, hcbor, hbytes, hsize, hpin, hwit, hports, hname⟩ := regionArtifact_spec h
    obtain ⟨hma, hmem, hclk, hclock, hok⟩ := MSt.ofCrep_facts hs
    have hclk' : (panInput body m).m.clock.toNat = initial.clock := by
      show m.clock.toNat = _
      rw [hclock, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclk]
      rfl
    have hb : body.BoundsWord := Proc.panEntry_boundsWord he hclk
    have hfits : body.Fits (panInput body m).m.clock.toNat := Proc.panEntry_fits he (Nat.le_of_eq hclk')
    have hin : (panInput body m).m.Shaped (panLayout body base m) := by
      simp [panInput, panLayout, MSt.Shaped]
    have hholds : Proc.Holds (panLayout body base m) (panInput body m) initial :=
      ⟨hma, hmem, hclk'.symm⟩
    obtain ⟨sOut', hout', hok', hsat', _, hfinal⟩ := Proc.pan_complete initial.code start
      initial.clock body he hclk (panLayout body base m) hwf hcost (panInput body m) hin rfl hok
      (Nat.le_of_eq hclk') initial hready hholds v final hev
    have hreg := compileRegion_sound (Proc.entryRegion (panLayout body base m) body)
      (Proc.entryRegion_isWord _ body hwf hb) hcost _ (Proc.encodeP_lt _ _) _ (Proc.encodeP_lt _ _)
      _ hsat'
    rw [Proc.entryRegion_eval _ body _ hin hwf hb] at hreg
    have heq := Proc.encodeP_inj hout' (Proc.execEntry_shaped _ body _ hin) hreg
    subst heq
    refine ⟨start, body, base, m, _, _, _, rfl, hclk, he, hs, rfl, rfl, rfl, hready, hholds, hwf, hb,
      hclk', hfits, hin, rfl, hok, hout', hok', hcost, Proc.pan_valid _ body hwf hb hcost, hbytes,
      ?_, hsize, hpin, ⟨v, final, hev, hrv, hfinal⟩, hsat', hwit, hports, hname⟩
    rw [hbytes]; exact decodeDescriptorBytes_encodeDescriptorBytes _ hcbor

/-- **What an emitted crepLang artifact proves.** The claim is about output states shaped for
the layout; `emitted_sound_decode` is the form for an arbitrary public assignment. The bytes `panzk-emit` writes for a
`crep-eval` vector decode to the descriptor of the program read from the vector, and a
satisfying witness for it, with the vector's initial state as public input and any state
`sOut` shaped for the program's layout as public output, exists only if the program evaluates from the initial state to `sOut`
and ends normally. -/
theorem emitted_sound {name : String} {prog : Crep.Prog} {initial : CrepState}
    {er : Option CrepResult} {ef : CrepState} {a : Artifact}
    (h : buildArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (p : FStmt) (base : Word) (sIn : MSt),
      FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
      d = compileDescriptor (layoutOf base sIn) p ∧
      ∀ (sOut : MSt) (wit : TableAssignment), sOut.Shaped (layoutOf base sIn) →
        Sat d (statementOf (layoutOf base sIn) p sIn sOut) wit →
        Crep.evaluate prog initial = .ok (none, sOut.toCrep initial base) := by
  obtain ⟨p, base, sIn, _, _, hp, hs, rfl, -, hwf, hb, -, -, -, hcost, -, -, hdec, -⟩ :=
    buildArtifact_spec h
  rw [hdec] at hd
  cases hd
  exact ⟨p, base, sIn, hp, hs, rfl, fun sOut wit hout hsat =>
    recognized_sound prog initial _ p base sIn sOut hp hs hwf hb hout hcost wit hsat⟩

/-- An artifact is emitted only for an entry function that passes the static check. -/
theorem buildPanArtifact_safe {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) :
    ∃ start, prog = .Call none start [] ∧ Proc.PanSafe initial.code start := by
  unfold buildPanArtifact at h
  cases hf : panFront prog initial er ef with
  | error e => simp [hf, bind, Except.bind] at h
  | ok x =>
    obtain ⟨start, -, -, rfl, -, -, -, -, -, -, hsafe⟩ := panFront_spec hf
    exact ⟨start, rfl, hsafe⟩

/-- **What an emitted panLang artifact proves (discharging `hev`/`hres` via `PanSafe` directly).**
The bytes `panzk-emit` writes for a `pan-eval` vector decode to the descriptor of the entry body
read from the vector, whose entry function passes the static check `PanSafe`, and a satisfying
witness for it, with the vector's input state as public input and any state `sOut` shaped for the
layout with `ok` set as public output, exists only if the panLang run of the entry call from every
ready state holding the input memory and clock returns, with `sOut`'s returned word (or a value
that is not one word, and `sOut.rv = 0`), memory and clock. No run is assumed to exist or not to
fail. -/
theorem emitted_pan_sound {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (start : Name) (body : Proc.Stmt) (base : Word) (m : MSt) (L : Layout) (sIn : Proc.St),
      prog = .Call none start [] ∧ Proc.panEntry initial.code start initial.clock = some body ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      L = panLayout body base m ∧ sIn = panInput body m ∧ d = Proc.panDescriptor L body ∧
      Proc.PanReady initial.code initial ∧ Proc.Holds L sIn initial ∧
      Proc.PanSafe initial.code start ∧
      ∀ (sOut : Proc.St) (wit : TableAssignment), sOut.m.Shaped L → sOut.m.ok = true →
        Sat d (Proc.panStatement L body sIn sOut) wit →
        ∀ (s : PanState), Proc.PanReady initial.code s → Proc.Holds L sIn s →
          ∃ v s1, Pan.evaluate prog s = .ok (some (.Return v), s1) ∧
            ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
              (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
            s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
            s1.memory = memFrom L.base sOut.m.mem ∧ s1.clock = sOut.m.clock.toNat := by
  obtain ⟨start', hstart, hsafe⟩ := buildPanArtifact_safe h
  obtain ⟨start, body, base, m, L, sIn, _, rfl, hclk, he, hs, hL, hsIn, -, hready, hholds, hwf, -,
    -, -, hin, hrun, -, -, -, hcost, -, -, hdec, -⟩ := buildPanArtifact_spec h
  simp only [Pan.Prog.Call.injEq, true_and, and_true] at hstart
  subst hstart
  rw [hdec] at hd
  cases hd
  refine ⟨start, body, base, m, L, sIn, rfl, he, hs, hL, hsIn, rfl, hready, hholds, hsafe, ?_⟩
  intro sOut wit hout hok hsat s hready' hholds'
  exact Proc.pan_sound_strong initial.code start initial.clock body he hclk L hwf hcost sIn sOut
    hin hrun hout hok wit hsat hsafe s hready' hholds'

/-- **What an emitted crepLang artifact proves, read through the port map.** For every public
assignment `pub` that some witness makes satisfy the decoded descriptor, the output words at the
output cells are the unrolled run of the program on the input words at the input cells: when those
are the words of a state `s`, the outputs are the words of `mexec` from `s`, and if its flag is set
crepLang evaluates the program from `s` to that state normally. No other assumption on `pub` is
needed; in particular the port cells need not be known to hold 32-bit halves. -/
theorem emitted_sound_decode {name : String} {prog : Crep.Prog} {initial : CrepState}
    {er : Option CrepResult} {ef : CrepState} {a : Artifact}
    (h : buildArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (p : FStmt) (base : Word) (sIn : MSt),
      FStmt.ofCrep initial.clock prog = some p ∧ MSt.ofCrep initial = some (base, sIn) ∧
      d = compileDescriptor (layoutOf base sIn) p ∧
      ∀ (pub wit : TableAssignment), Sat d pub wit →
        decodeOutputs (fragRegion (layoutOf base sIn) p) pub =
          (fragRegion (layoutOf base sIn) p).eval (decodeInputs (fragRegion (layoutOf base sIn) p) pub) ∧
        ∀ s : MSt, s.Shaped (layoutOf base sIn) →
          decodeInputs (fragRegion (layoutOf base sIn) p) pub = encode (layoutOf base sIn) s →
          decodeOutputs (fragRegion (layoutOf base sIn) p) pub =
              encode (layoutOf base sIn) (mexec (layoutOf base sIn) p true s) ∧
            ((mexec (layoutOf base sIn) p true s).ok = true →
              Crep.evaluate prog (s.toCrep initial base) =
                .ok (none, (mexec (layoutOf base sIn) p true s).toCrep initial base)) := by
  obtain ⟨p, base, sIn, _, _, hp, hs, rfl, -, hwf, hb, -, -, -, hcost, -, -, hdec, -⟩ :=
    buildArtifact_spec h
  rw [hdec] at hd
  cases hd
  refine ⟨p, base, sIn, hp, hs, rfl, fun pub wit hsat => ?_⟩
  have hdecode := compileRegion_sound_decode (fragRegion (layoutOf base sIn) p)
    (fragRegion_isWord _ p hwf hb) hcost pub wit hsat
  refine ⟨hdecode, fun s hsh hin => ⟨?_, fun hok => ?_⟩⟩
  · rw [hdecode, hin, fragRegion_eval _ p s hsh hwf hb]
  · have e := mexec_sound (layoutOf base sIn) initial p s hwf hsh hok
    rwa [FStmt.toCrep_ofCrep _ prog p hp] at e

/-- **What an emitted panLang artifact proves, read through the port map (discharging `hev`/`hres`
via `PanSafe` directly).** For every public assignment that some witness makes satisfy the decoded
descriptor, the output words at the output cells are the entry region's value on the input words at
the input cells; when those are the words of a running state `s`, the outputs are the words of
`execEntry` from `s`, and if its flag is set, the panLang run of the entry call from every ready
state holding `s` returns with that state's returned word, memory and clock. No run is assumed. -/
theorem emitted_pan_sound_decode {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (start : Name) (body : Proc.Stmt) (base : Word) (m : MSt) (L : Layout),
      prog = .Call none start [] ∧ Proc.panEntry initial.code start initial.clock = some body ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      L = panLayout body base m ∧ d = Proc.panDescriptor L body ∧
      Proc.PanSafe initial.code start ∧
      ∀ (pub wit : TableAssignment), Sat d pub wit →
        decodeOutputs (Proc.entryRegion L body) pub =
          (Proc.entryRegion L body).eval (decodeInputs (Proc.entryRegion L body) pub) ∧
        ∀ s : Proc.St, s.m.Shaped L → s.run = true →
          decodeInputs (Proc.entryRegion L body) pub = Proc.encodeP L s →
          decodeOutputs (Proc.entryRegion L body) pub = Proc.encodeP L (Proc.execEntry L body s) ∧
            ((Proc.execEntry L body s).m.ok = true →
              ∀ (ps : PanState), Proc.PanReady initial.code ps → Proc.Holds L s ps →
                ∃ v s1, Pan.evaluate prog ps = .ok (some (.Return v), s1) ∧
                  ((Pan.flatten v).head? = some (.Word (Proc.execEntry L body s).rv) ∨
                    (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ (Proc.execEntry L body s).rv = 0)) ∧
                  s1.memaddrs = addrsFrom L.base (Proc.execEntry L body s).m.mem.length ∧
                  s1.memory = memFrom L.base (Proc.execEntry L body s).m.mem ∧
                  s1.clock = (Proc.execEntry L body s).m.clock.toNat) := by
  obtain ⟨start', hstart, hsafe⟩ := buildPanArtifact_safe h
  obtain ⟨start, body, base, m, L, -, -, rfl, hclk, he, hs, hL, -, -, -, -, hwf, hb,
    -, -, -, -, -, -, -, hcost, -, -, hdec, -⟩ := buildPanArtifact_spec h
  simp only [Pan.Prog.Call.injEq, true_and, and_true] at hstart
  subst hstart
  rw [hdec] at hd
  cases hd
  refine ⟨start, body, base, m, L, rfl, he, hs, hL, rfl, hsafe, fun pub wit hsat => ?_⟩
  have hdecode := compileRegion_sound_decode (Proc.entryRegion L body)
    (Proc.entryRegion_isWord L body hwf hb) hcost pub wit hsat
  refine ⟨hdecode, fun s hsh hrun hin => ⟨?_, fun hok ps hready hholds => ?_⟩⟩
  · rw [hdecode, hin, Proc.entryRegion_eval L body s hsh hwf hb]
  · have hc := compileRegion_complete (Proc.entryRegion L body) (Proc.entryRegion_isWord L body hwf hb)
      hcost (Proc.encodeP L s) (Proc.encodeP_lt L s)
    rw [Proc.entryRegion_eval L body s hsh hwf hb] at hc
    exact Proc.pan_sound_strong initial.code start initial.clock body he hclk L hwf hcost s
      (Proc.execEntry L body s) hsh hrun (Proc.execEntry_shaped L body s hsh) hok _ hc hsafe ps
      hready hholds

/-- Alias of `emitted_pan_sound` kept for downstream compatibility. -/
abbrev emitted_pan_sound_strong {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :=
  emitted_pan_sound h hd

/-- Alias of `emitted_pan_sound_decode` kept for downstream compatibility. -/
abbrev emitted_pan_sound_decode_strong {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :=
  emitted_pan_sound_decode h hd

/-! ## Parameterized entry artifact specification and soundness -/

theorem panFrontParams_spec {prog : Pan.Prog} {initial : PanState} {er : Option PanResult}
    {ef : PanState} {params : List Nat} {args : List Word} {body : Proc.Stmt} {base : Word} {m : MSt}
    (h : panFrontParams prog initial er ef = .ok (params, args, body, base, m)) :
    ∃ (start : Name) (v : Pan.Value) (final : PanState),
      prog = .Call none start (args.map .Const) ∧ Proc.PanReady initial.code initial ∧
      Proc.panEntryParams initial.code start initial.clock = some (params, body) ∧
      params = List.range args.length ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      body.WF (panLayoutParams args body base m) params ∧
      Pan.evaluate prog initial = .ok (some (.Return v), final) ∧
      (Pan.flatten v).head? =
        some (.Word (Proc.execEntry (panLayoutParams args body base m) body (panInputParams args body m)).rv) ∧
      Proc.PanSafeParams initial.code start args.length := by
  unfold panFrontParams at h
  split at h
  · rename_i start argExps
    cases ha : extractConstWords argExps with
    | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at h
    | some args' =>
    simp only [ha] at h
    by_cases h1 : initial.locals.isEmpty = true
    case neg => simp only [h1, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h1, ite_true] at h
    by_cases h2 : (initial.code.all fun item => localisedProg item.snd.body) = true
    case neg => simp only [h2, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h2, ite_true] at h
    by_cases h3 : decide ((progEvents initial.code).length < 2 ^ 64) = true
    case neg => simp only [h3, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h3, ite_true] at h
    by_cases h4 : eshapesB initial.code initial = true
    case neg => simp only [h4, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h4, ite_true] at h
    by_cases h4' : Proc.panSafeParamsB initial.code start args'.length = true
    case neg => simp only [h4', Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h4', ite_true] at h
    cases he : Proc.panEntryParams initial.code start initial.clock with
    | none => simp [he, throw, throwThe, MonadExceptOf.throw] at h
    | some pb =>
    obtain ⟨params', body'⟩ := pb
    simp only [he] at h
    by_cases hpr : (params' == List.range args'.length) = true
    case neg => simp only [hpr, Bool.false_eq_true, ite_false] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [hpr, ite_true] at h
    cases hs : MSt.ofCrep (Proc.crepOf initial initial.code) with
    | none => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    | some bm =>
    obtain ⟨base', m'⟩ := bm
    simp only [hs] at h
    by_cases hw : Proc.Stmt.wfB (panLayoutParams args' body' base' m') params' body' = true
    case neg => simp [hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    simp only [hw, ite_true] at h
    cases hev : Pan.evaluate (Pan.Prog.Call none start argExps) initial with
    | error e => simp [hev, bind, Except.bind] at h
    | ok rf =>
    obtain ⟨r, f⟩ := rf
    simp only [hev, bind, Except.bind] at h
    by_cases h5 : (renderedPanResult r == renderedPanResult er) = true
    case neg => simp only [h5, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only [h5, ite_true] at h
    by_cases h6 : ((encodePanState f).render == (encodePanState ef).render) = true
    case neg => simp only [h6, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only [h6, ite_true] at h
    split at h
    · rename_i v
      by_cases h7 : decide ((Pan.flatten v).head? =
          some (WordLab.Word (Proc.execEntry (panLayoutParams args' body' base' m') body' (panInputParams args' body' m')).rv)) = true
      case neg => simp only [h7, Bool.false_eq_true, ite_false] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      simp only [h7, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      have hargEq := extractConstWords_spec argExps args' ha
      subst hargEq
      refine ⟨start, v, f, rfl, ⟨rfl, by simpa using h1, by simpa using h2, by simpa using h3,
        eshapesB_spec h4⟩, he, by simpa using hpr, rfl, (Proc.Stmt.wfB_iff _ _ _).1 hw, rfl,
        of_decide_eq_true h7, (Proc.panSafeParamsB_iff _ _ _).1 h4'⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **Soundness of an emitted parameterized `panLang` artifact (`fn.params != []`), discharging
`hev`/`hres` directly via `PanSafeParams`.** -/
theorem emitted_pan_params_sound {name : String} {prog : Pan.Prog} {initial : PanState}
    {er : Option PanResult} {ef : PanState} {a : Artifact}
    (h : buildPanParamsArtifact name prog initial er ef = .ok a) {d : CanonicalDescriptor}
    (hd : decodeDescriptorBytes a.cbor.data.toList = some d) :
    ∃ (start : Name) (params : List Nat) (args : List Word) (body : Proc.Stmt) (base : Word)
      (m : MSt) (L : Layout) (sIn : Proc.St),
      prog = .Call none start (args.map .Const) ∧
      Proc.panEntryParams initial.code start initial.clock = some (params, body) ∧
      MSt.ofCrep (Proc.crepOf initial initial.code) = some (base, m) ∧
      L = panLayoutParams args body base m ∧ sIn = panInputParams args body m ∧
      d = Proc.panDescriptor L body ∧
      Proc.PanReady initial.code initial ∧ Proc.HoldsParams L params args sIn initial ∧
      Proc.PanSafeParams initial.code start args.length ∧
      ∀ (sOut : Proc.St) (wit : TableAssignment), sOut.m.Shaped L → sOut.m.ok = true →
        Sat d (Proc.panStatement L body sIn sOut) wit →
        ∀ (s : PanState), Proc.PanReady initial.code s → Proc.HoldsParams L params args sIn s →
          ∃ v s1, Pan.evaluate prog s = .ok (some (.Return v), s1) ∧
            ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
              (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
            s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
            s1.memory = memFrom L.base sOut.m.mem ∧ s1.clock = sOut.m.clock.toNat := by
  unfold buildPanParamsArtifact at h
  cases hf : panFrontParams prog initial er ef with
  | error e => simp [hf, bind, Except.bind] at h
  | ok x =>
    obtain ⟨params, args, body, base, m⟩ := x
    simp only [hf, bind, Except.bind] at h
    obtain ⟨start, v, final, rfl, hready, he, hpr, hs, hwf, hev, hrv, hsafe⟩ := panFrontParams_spec hf
    obtain ⟨hcost, hcbor, hbytes, -, -, -, -, -⟩ := regionArtifact_spec h
    obtain ⟨hma, hmem, hclk, hclock, -⟩ := MSt.ofCrep_facts hs
    have hdec : decodeDescriptorBytes a.cbor.data.toList =
        some (Proc.panDescriptor (panLayoutParams args body base m) body) := by
      rw [hbytes]; exact decodeDescriptorBytes_encodeDescriptorBytes _ hcbor
    rw [hdec] at hd
    cases hd
    have hclk' : (panInputParams args body m).m.clock.toNat = initial.clock := by
      show m.clock.toNat = _
      rw [hclock, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclk]
      rfl
    have hin : (panInputParams args body m).m.Shaped (panLayoutParams args body base m) := by
      refine ⟨?_, rfl⟩
      simp only [panInputParams, panLayoutParams, List.length_append, List.length_replicate]
      omega
    have hholds : Proc.HoldsParams (panLayoutParams args body base m) params args
        (panInputParams args body m) initial := by
      refine ⟨⟨hma, hmem, hclk'.symm⟩, by rw [hpr, List.length_range], fun k hk => ?_⟩
      have hk' : k < args.length := by rw [hpr, List.length_range] at hk; exact hk
      have hp : params[k] = k := by simp [hpr]
      rw [hp]
      simp only [panInputParams, List.getD_eq_getElem?_getD, List.getElem?_append_left hk']
    refine ⟨start, params, args, body, base, m, panLayoutParams args body base m,
      panInputParams args body m, rfl, he, hs, rfl, rfl, rfl, hready, hholds, hsafe, ?_⟩
    intro sOut wit hout hok hsat s hready' hholds'
    exact Proc.pan_params_sound_strong initial.code start initial.clock params body he hclk
      (panLayoutParams args body base m) hwf hcost args (panInputParams args body m) sOut
      hin rfl hout hok wit hsat hsafe s hready' hholds'

/-! ## Teeth

Two mutated front ends, each accepted on a concrete vector where the real one gives the
hypothesis the mutant loses: `crepFrontPrevClock` reads loops with the bound `clock - 1`, so the
statement no longer fits the initial clock (`p.Fits sIn.clock.toNat` of `buildArtifact_spec`,
the hypothesis `compile_complete` needs), and `crepFrontNoWf` skips the `wfB` check, so it
accepts a program that names an undeclared variable on a branch the run does not take
(`p.WF L`, which every theorem needs). -/

/-- `crepFront` reading every loop with the bound `clock - 1`. -/
def crepFrontPrevClock (prog : Crep.Prog) (initial : CrepState)
    (expectedResult : Option CrepResult) (expectedFinal : CrepState) :
    Except String (FStmt × Word × MSt) := do
  let some p := FStmt.ofCrep (initial.clock - 1) prog | throw "program is outside the compiled fragment"
  let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
  unless p.wfB (layoutOf base sIn) do
    throw "program uses an undeclared variable or a shift of 64 or more"
  let (result, final) ← Crep.evaluate prog initial
  unless renderedCrepResult result == renderedCrepResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodeCrepState final) == Sexp.render (encodeCrepState expectedFinal) do
    throw "final state differs from the vector"
  unless result.isNone do
    throw s!"evaluation ends with {renderedCrepResult result}: there is no statement to prove"
  return (p, base, sIn)

/-- `crepFront` without the `wfB` check. -/
def crepFrontNoWf (prog : Crep.Prog) (initial : CrepState)
    (expectedResult : Option CrepResult) (expectedFinal : CrepState) :
    Except String (FStmt × Word × MSt) := do
  let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
  let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
  let (result, final) ← Crep.evaluate prog initial
  unless renderedCrepResult result == renderedCrepResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodeCrepState final) == Sexp.render (encodeCrepState expectedFinal) do
    throw "final state differs from the vector"
  unless result.isNone do
    throw s!"evaluation ends with {renderedCrepResult result}: there is no statement to prove"
  return (p, base, sIn)

/-- A crepLang state with no variables and no memory. -/
def toothState (clock : Nat) : CrepState :=
  { locals := [], globals := [], memaddrs := [], memory := [], sh_memaddrs := [], clock,
    be := false, base_addr := 0, top_addr := 0, code := [], ffi := 0, io_events := [] }

/-- `while 0 { }`. -/
def whileZero : Crep.Prog := .While (.Const 0) .Skip

/-- `if 0 { x7 := 0 }`: the branch is not taken, and `x7` is not declared. -/
def deadUndeclared : Crep.Prog := .If (.Const 0) (.Assign 7 (.Const 0)) .Skip

theorem toothState_ofCrep (clock : Nat) (h : clock < 2 ^ 64) :
    MSt.ofCrep (toothState clock) = some (0, ⟨[], [], BitVec.ofNat 64 clock, true⟩) := by
  simp [MSt.ofCrep, toothState, localsFrom, addrsFrom, memFrom, h]

#tooth tooth_prev_clock :
    crepFrontPrevClock whileZero (toothState 1) none (toothState 1) =
        .ok (.while 0 (.const 0) .skip, 0, ⟨[], [], 1, true⟩) ∧
      ¬ (FStmt.while 0 (.const 0) .skip).Fits (BitVec.ofNat 64 1).toNat ∧
      crepFront whileZero (toothState 1) none (toothState 1) =
        .ok (.while 1 (.const 0) .skip, 0, ⟨[], [], 1, true⟩) ∧
      (FStmt.while 1 (.const 0) .skip).Fits (BitVec.ofNat 64 1).toNat := by
  have hev : Crep.evaluate whileZero (toothState 1) = .ok (none, toothState 1) := by
    rw [whileZero, evaluate_while]; rfl
  have hs := toothState_ofCrep 1 (by decide)
  have hp1 : FStmt.ofCrep ((toothState 1).clock - 1) whileZero =
      some (.while 0 (.const 0) .skip) := rfl
  have hp : FStmt.ofCrep (toothState 1).clock whileZero = some (.while 1 (.const 0) .skip) := rfl
  refine ⟨?_, by simp [FStmt.Fits], ?_, by simp [FStmt.Fits]⟩
  · simp only [crepFrontPrevClock, hev, hp1, hs, beq_self_eq_true, ite_true,
      Option.isNone_none, bind, Except.bind, pure, Except.pure]
    rfl
  · simp only [crepFront, hev, hp, hs, beq_self_eq_true, ite_true,
      Option.isNone_none, bind, Except.bind, pure, Except.pure]
    rfl

#tooth tooth_no_wf :
    crepFrontNoWf deadUndeclared (toothState 0) none (toothState 0) =
        .ok (.ite (.const 0) (.assign 7 (.const 0)) .skip, 0, ⟨[], [], 0, true⟩) ∧
      ¬ (FStmt.ite (.const 0) (.assign 7 (.const 0)) .skip).WF (layoutOf 0 ⟨[], [], 0, true⟩) ∧
      ∃ e, crepFront deadUndeclared (toothState 0) none (toothState 0) = .error e := by
  have hev : Crep.evaluate deadUndeclared (toothState 0) = .ok (none, toothState 0) := by
    rw [deadUndeclared, evaluate_if]; exact evaluate_skip _
  have hs := toothState_ofCrep 0 (by decide)
  have hp : FStmt.ofCrep (toothState 0).clock deadUndeclared =
      some (.ite (.const 0) (.assign 7 (.const 0)) .skip) := rfl
  refine ⟨?_, by simp [FStmt.WF, FExp.WF, layoutOf],
    "program uses an undeclared variable or a shift of 64 or more", ?_⟩
  · simp only [crepFrontNoWf, hev, hp, hs, beq_self_eq_true, ite_true,
      Option.isNone_none, bind, Except.bind, pure, Except.pure]
    rfl
  · simp only [crepFront, hp, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ite_eq_right (by decide)

/-! ## Concrete machine-checked non-vacuity (`emitted_sound_inhabited`)

Proves without `native_decide` or `sorry` that `buildArtifact`, `buildPanArtifact`, and
`buildPanParamsArtifact` actually succeed (`.ok a`) with decodable canonical CBOR on real concrete
programs — witnessing non-vacuity of `emitted_sound`, `emitted_pan_sound`, and
`emitted_pan_params_sound`. -/

private def headLen (n : Nat) : Nat :=
  if n < 24 then 1
  else if n < 256 then 2
  else if n < 65536 then 3
  else if n < 4294967296 then 5
  else 9

private theorem be_length : ∀ k n, (Dcbor.be k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [Dcbor.be, be_length k n]

private theorem head_length (maj n : Nat) : (Dcbor.head maj n).length = headLen n := by
  unfold Dcbor.head headLen
  split
  · rfl
  · split
    · simp [be_length]
    · split
      · simp [be_length]
      · split <;> simp [be_length]

mutual
private def cborEncLen : Dcbor.Cbor → Nat
  | .uint n => headLen n
  | .nint n => headLen n
  | .bytes b => headLen b.length + b.length
  | .text b => headLen b.length + b.length
  | .array xs => headLen xs.length + cborEncLenL xs
  | .map kvs => headLen kvs.length + cborEncLenM kvs
private def cborEncLenL : List Dcbor.Cbor → Nat
  | [] => 0
  | x :: xs => cborEncLen x + cborEncLenL xs
private def cborEncLenM : List (Dcbor.Cbor × Dcbor.Cbor) → Nat
  | [] => 0
  | (k, v) :: r => cborEncLen k + (cborEncLen v + cborEncLenM r)
end

private theorem cborEncLen_eq : ∀ c : Dcbor.Cbor, (Dcbor.enc c).length = cborEncLen c
  | .uint n => head_length 0 n
  | .nint n => head_length 1 n
  | .bytes b => by simp [Dcbor.enc, cborEncLen, head_length]
  | .text b => by simp [Dcbor.enc, cborEncLen, head_length]
  | .array xs => by
    simp only [Dcbor.enc, cborEncLen, List.length_append, head_length]
    congr 1
    exact cborEncLenL_eq xs
  | .map kvs => by
    simp only [Dcbor.enc, cborEncLen, List.length_append, head_length]
    congr 1
    exact cborEncLenM_eq kvs
where
  cborEncLenL_eq : ∀ xs : List Dcbor.Cbor, (Dcbor.encL xs).length = cborEncLenL xs
    | [] => rfl
    | x :: xs => by
      simp only [Dcbor.encL, cborEncLenL, List.length_append]
      rw [cborEncLen_eq x, cborEncLenL_eq xs]
  cborEncLenM_eq : ∀ kvs : List (Dcbor.Cbor × Dcbor.Cbor), (Dcbor.encM kvs).length = cborEncLenM kvs
    | [] => rfl
    | (k, v) :: kvs => by
      simp only [Dcbor.encM, cborEncLenM, List.length_append]
      rw [cborEncLen_eq k, cborEncLen_eq v, cborEncLenM_eq kvs]

private theorem descriptorCbor_size_eq (d : CanonicalDescriptor) :
    (descriptorCborBytesAndPin d).1.size = cborEncLen (encodeDescriptor d) := by
  simp only [descriptorCborBytesAndPin, ByteArray.size, List.size_toArray, encodeDescriptorBytes]
  exact cborEncLen_eq (encodeDescriptor d)

theorem regionArtifact_ok {n : Nat} (name : String) (region : Region n n) (ins outs : Fin n → Nat)
    (portName : Nat → String)
    (hcost : regionCost region ≤ 2 ^ 24)
    (hwf : Dcbor.WF (encodeDescriptor (compileRegion region)) = true)
    (hsize : cborEncLen (encodeDescriptor (compileRegion region)) ≤ maxDescriptorBytes) :
    ∃ a, regionArtifact name region ins outs portName = .ok a := by
  unfold regionArtifact
  have h1 : ¬ (regionCost region > 2 ^ 24) := Nat.not_lt.mpr hcost
  have h2 : ¬ ((descriptorCborBytesAndPin (compileRegion region)).1.size > maxDescriptorBytes) := by
    rw [descriptorCbor_size_eq]; exact Nat.not_lt.mpr hsize
  simp only [h1, hwf, h2, ite_false, ite_true, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- Concrete crepLang vector: `x0 := 42` on `x0 = 35` → `x0 = 42`. -/
def nonVacCrepProg : Crep.Prog := .Assign 0 (.Const 42)
def nonVacCrepInit : CrepState := { toothState 0 with locals := [(0, .Word 35)] }
def nonVacCrepFinal : CrepState := { toothState 0 with locals := [(0, .Word 42)] }
private abbrev nonVacCrepLayout : Layout := layoutOf 0 ⟨[35], [], 0, true⟩
private abbrev nonVacCrepStmt : FStmt := .assign 0 (.const 42)
private abbrev nonVacCrepReg : Region (nPorts nonVacCrepLayout) (nPorts nonVacCrepLayout) :=
  fragRegion nonVacCrepLayout nonVacCrepStmt

private theorem nonVacCrep_cost : regionCost nonVacCrepReg ≤ 2 ^ 24 := by decide
private theorem nonVacCrep_wf : Dcbor.WF (encodeDescriptor (compileRegion nonVacCrepReg)) = true := by
  decide
private theorem nonVacCrep_size :
    cborEncLen (encodeDescriptor (compileRegion nonVacCrepReg)) ≤ maxDescriptorBytes := by
  decide

/-- **Non-vacuity of `emitted_sound`:** `buildArtifact` succeeds on a concrete crepLang
vector, its CBOR decodes back to the compiled descriptor, and `emitted_sound` applies with a
non-empty honest witness satisfying `Sat`. -/
theorem emitted_sound_inhabited :
    ∃ (a : Artifact) (d : CanonicalDescriptor),
      buildArtifact "nonvac-assign" nonVacCrepProg nonVacCrepInit none nonVacCrepFinal = .ok a ∧
      decodeDescriptorBytes a.cbor.data.toList = some d := by
  have hf : crepFront nonVacCrepProg nonVacCrepInit none nonVacCrepFinal =
      .ok (nonVacCrepStmt, 0, ⟨[35], [], 0, true⟩) := by
    have hev : Crep.evaluate nonVacCrepProg nonVacCrepInit = .ok (none, nonVacCrepFinal) := by
      simp [nonVacCrepProg, nonVacCrepInit, nonVacCrepFinal, Crep.evaluate, Crep.eval,
        lookup, Pancake.insert, toothState]
    have hs : MSt.ofCrep nonVacCrepInit = some (0, ⟨[35], [], 0, true⟩) := by
      simp [MSt.ofCrep, nonVacCrepInit, toothState, localsFrom, addrsFrom, memFrom, wordOf]
    have hp : FStmt.ofCrep nonVacCrepInit.clock nonVacCrepProg = some nonVacCrepStmt := rfl
    simp only [crepFront, hp, hs, hev, beq_self_eq_true, Option.isNone_none,
      bind, Except.bind, pure, Except.pure, ite_true]
    rfl
  let sIn : MSt := ⟨[35], [], 0, true⟩
  have hok := regionArtifact_ok "nonvac-assign" nonVacCrepReg (inputWords nonVacCrepLayout sIn)
    (encode nonVacCrepLayout (accepted (mexec nonVacCrepLayout nonVacCrepStmt true (accepted sIn))))
    (portName nonVacCrepLayout) nonVacCrep_cost nonVacCrep_wf nonVacCrep_size
  obtain ⟨a, ha⟩ := hok
  have hba : buildArtifact "nonvac-assign" nonVacCrepProg nonVacCrepInit none nonVacCrepFinal = .ok a := by
    simp only [buildArtifact, hf, bind, Except.bind]
    exact ha
  obtain ⟨_, hcbor, hbytes, -, -, -, -, -⟩ := regionArtifact_spec ha
  exact ⟨a, _, hba, by rw [hbytes]; exact decodeDescriptorBytes_encodeDescriptorBytes _ hcbor⟩

/-- Concrete parameterless panLang vector: `f() { return 42; }` with `clock = 1 → 0`. -/
def nonVacPanCode : List (Name × Pan.Function) :=
  [("f", ⟨[], .Return (.Const 42)⟩)]
def nonVacPanInit : PanState :=
  { locals := [], globals := [], memaddrs := [], memory := [], sh_memaddrs := [],
    clock := 1, be := false, base_addr := 0, top_addr := 0, code := nonVacPanCode,
    eshapes := [], ffi := 0, io_events := [] }
def nonVacPanFinal : PanState := { nonVacPanInit with clock := 0 }
def nonVacPanProg : Pan.Prog := .Call none "f" []
private def nonVacPanBody : Proc.Stmt := .ret (.const 42)
private def nonVacPanM : MSt := ⟨[], [], 1, true⟩
private abbrev nonVacPanL : Layout := panLayout nonVacPanBody 0 nonVacPanM
private abbrev nonVacPanReg : Region (Proc.nPortsP nonVacPanL) (Proc.nPortsP nonVacPanL) :=
  Proc.entryRegion nonVacPanL nonVacPanBody

private theorem nonVacPan_cost : regionCost nonVacPanReg ≤ 2 ^ 24 := by decide
set_option maxHeartbeats 1200000 in
private theorem nonVacPan_wf : Dcbor.WF (encodeDescriptor (compileRegion nonVacPanReg)) = true := by
  decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem nonVacPan_size :
    cborEncLen (encodeDescriptor (compileRegion nonVacPanReg)) ≤ maxDescriptorBytes := by
  decide

/-- **Non-vacuity of `emitted_pan_sound`:** `buildPanArtifact` succeeds on a concrete `panLang`
vector, its CBOR decodes back to `panDescriptor`, and `emitted_pan_sound` applies without assuming
any evaluation witness (`hev`/`hres`). -/
theorem emitted_pan_sound_inhabited :
    ∃ (a : Artifact) (d : CanonicalDescriptor),
      buildPanArtifact "nonvac-pan" nonVacPanProg nonVacPanInit
        (some (.Return (.Val (.Word 42)))) nonVacPanFinal = .ok a ∧
      decodeDescriptorBytes a.cbor.data.toList = some d := by
  have hfront : panFront nonVacPanProg nonVacPanInit
      (some (.Return (.Val (.Word 42)))) nonVacPanFinal = .ok (nonVacPanBody, 0, nonVacPanM) := by
    have hsafe : Proc.panSafeB nonVacPanInit.code "f" = true := by
      simp [Proc.panSafeB, nonVacPanInit, nonVacPanCode, lookup,
        PanZk.Pancake.Compile.safeProg, PanZk.Pancake.Compile.typeExp,
        allDistinct, Pan.sizeOfShape, Pan.shapeEq]
    have hentry : Proc.panEntry nonVacPanInit.code "f" nonVacPanInit.clock = some nonVacPanBody := by
      simp [Proc.panEntry, Proc.panEntryProg, nonVacPanInit, nonVacPanCode, nonVacPanBody,
        PanZk.Pancake.Compile.compileToCrep, PanZk.Pancake.Compile.compileFunction,
        PanZk.Pancake.Compile.makeVarMap, PanZk.Pancake.Compile.withShape,
        PanZk.Pancake.Compile.genList, Pan.sizeOfShape, PanZk.Pancake.Compile.compile,
        PanZk.Pancake.Compile.compileExp, PanZk.Pancake.Compile.cexpHeads,
        lookup, Proc.Stmt.ofCrep, FExp.ofCrep, PanZk.Pancake.Compile.expIds,
        PanZk.Pancake.Compile.nub]
    have hms : MSt.ofCrep (Proc.crepOf nonVacPanInit nonVacPanInit.code) = some (0, nonVacPanM) := by
      simp [MSt.ofCrep, Proc.crepOf, nonVacPanInit, localsFrom, addrsFrom, memFrom, nonVacPanM]
    have hev : Pan.evaluate (.Call none "f" []) nonVacPanInit =
        .ok (some (.Return (.Val (.Word 42))), nonVacPanFinal) := by
      simp [nonVacPanInit, nonVacPanFinal, nonVacPanCode, Pan.evaluate, Pan.evalList,
        Pan.eval, Pan.lookupCode, Pan.decClock, Pan.fixClock, allDistinct, lookup, Pan.emptyLocals,
        Pan.valWord, Pan.shapeOf, Pan.sizeOfShape, bind, Except.bind]
    have hwf : nonVacPanBody.wfB nonVacPanL [] = true := by decide
    have hlocEmpty : nonVacPanInit.locals.isEmpty = true := rfl
    have hloc : (nonVacPanInit.code.all fun item => localisedProg item.2.body) = true := by decide
    have hevLen : decide ((progEvents nonVacPanInit.code).length < 2 ^ 64) = true := by decide
    have hesh : eshapesB nonVacPanInit.code nonVacPanInit = true := by decide
    have hrv : decide ((Pan.flatten (.Val (.Word 42))).head? =
        some (.Word (Proc.execEntry nonVacPanL nonVacPanBody (panInput nonVacPanBody nonVacPanM)).rv)) = true := by
      simp [Pan.flatten, nonVacPanL, panLayout, panInput, nonVacPanBody, nonVacPanM,
        Proc.execEntry, Proc.exec, FExp.eval, Proc.St.run]
    simp only [panFront, nonVacPanProg, hlocEmpty, hloc, hevLen, hesh,
      hsafe, hentry, hms, hwf, hev, beq_self_eq_true, hrv, ite_true, bind, Except.bind, pure,
      Except.pure]
  let sIn := panInput nonVacPanBody nonVacPanM
  let sOut := Proc.execEntry nonVacPanL nonVacPanBody sIn
  have hok := regionArtifact_ok "nonvac-pan" nonVacPanReg (Proc.encodeP nonVacPanL sIn)
    (Proc.encodeP nonVacPanL sOut) (portNameP nonVacPanL) nonVacPan_cost nonVacPan_wf nonVacPan_size
  obtain ⟨a, ha⟩ := hok
  have hba : buildPanArtifact "nonvac-pan" nonVacPanProg nonVacPanInit
      (some (.Return (.Val (.Word 42)))) nonVacPanFinal = .ok a := by
    simp only [buildPanArtifact, hfront, bind, Except.bind]
    exact ha
  obtain ⟨_, hcbor, hbytes, -, -, -, -, -⟩ := regionArtifact_spec ha
  exact ⟨a, _, hba, by rw [hbytes]; exact decodeDescriptorBytes_encodeDescriptorBytes _ hcbor⟩

/-- Concrete parameterized panLang vector: `id1(x) { return x; }` called on `(42)` with `clock = 1 → 0`. -/
def nonVacParamsCode : List (Name × Pan.Function) :=
  [("id1", ⟨[⟨"x", .One⟩], .Return (.Var .Local "x")⟩)]
def nonVacParamsInit : PanState :=
  { nonVacPanInit with code := nonVacParamsCode }
def nonVacParamsFinal : PanState := { nonVacParamsInit with clock := 0 }
def nonVacParamsProg : Pan.Prog := .Call none "id1" [.Const 42]
private def nonVacParamsBody : Proc.Stmt := .ret (.var 0)
private def nonVacParamsArgs : List Word := [42]
private abbrev nonVacParamsL : Layout := panLayoutParams nonVacParamsArgs nonVacParamsBody 0 nonVacPanM
private abbrev nonVacParamsReg : Region (Proc.nPortsP nonVacParamsL) (Proc.nPortsP nonVacParamsL) :=
  Proc.entryRegion nonVacParamsL nonVacParamsBody

private theorem nonVacParams_cost : regionCost nonVacParamsReg ≤ 2 ^ 24 := by decide
set_option maxHeartbeats 1200000 in
private theorem nonVacParams_wf :
    Dcbor.WF (encodeDescriptor (compileRegion nonVacParamsReg)) = true := by
  decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem nonVacParams_size :
    cborEncLen (encodeDescriptor (compileRegion nonVacParamsReg)) ≤ maxDescriptorBytes := by
  decide

/-- **Non-vacuity of `emitted_pan_params_sound`:** `buildPanParamsArtifact` succeeds on a
parameterized `panLang` function (`id1(42) = 42`), with canonical decodable CBOR. -/
theorem emitted_pan_params_sound_inhabited :
    ∃ (a : Artifact) (d : CanonicalDescriptor),
      buildPanParamsArtifact "nonvac-id1" nonVacParamsProg nonVacParamsInit
        (some (.Return (.Val (.Word 42)))) nonVacParamsFinal = .ok a ∧
      decodeDescriptorBytes a.cbor.data.toList = some d := by
  have hfront : panFrontParams nonVacParamsProg nonVacParamsInit
      (some (.Return (.Val (.Word 42)))) nonVacParamsFinal =
      .ok ([0], nonVacParamsArgs, nonVacParamsBody, 0, nonVacPanM) := by
    have hsafe : Proc.panSafeParamsB nonVacParamsInit.code "id1" nonVacParamsArgs.length = true := by
      simp [Proc.panSafeParamsB, nonVacParamsInit, nonVacParamsCode, nonVacParamsArgs, lookup,
        PanZk.Pancake.Compile.safeProg, PanZk.Pancake.Compile.typeExp,
        allDistinct, Pan.sizeOfShape, Pan.shapeEq]
    have hentry : Proc.panEntryParams nonVacParamsInit.code "id1" nonVacParamsInit.clock =
        some ([0], nonVacParamsBody) := by
      simp [Proc.panEntryParams, Proc.panEntryProgParams, nonVacParamsInit, nonVacPanInit,
        nonVacParamsCode, nonVacParamsBody,
        PanZk.Pancake.Compile.compileToCrep, PanZk.Pancake.Compile.compileFunction,
        PanZk.Pancake.Compile.makeVarMap, PanZk.Pancake.Compile.withShape,
        PanZk.Pancake.Compile.genList, Pan.sizeOfShape, PanZk.Pancake.Compile.compile,
        PanZk.Pancake.Compile.compileExp,
        lookup, Proc.Stmt.ofCrep, FExp.ofCrep, PanZk.Pancake.Compile.expIds,
        PanZk.Pancake.Compile.nub]
    have hms : MSt.ofCrep (Proc.crepOf nonVacParamsInit nonVacParamsInit.code) = some (0, nonVacPanM) := by
      simp [MSt.ofCrep, Proc.crepOf, nonVacParamsInit, nonVacPanInit, localsFrom, addrsFrom, memFrom,
        nonVacPanM]
    have hev : Pan.evaluate (.Call none "id1" [.Const 42]) nonVacParamsInit =
        .ok (some (.Return (.Val (.Word 42))), nonVacParamsFinal) := by
      have hsh : Pan.shapeOf (Pan.Value.Val (WordLab.Word 42#64)) = Pan.Shape.One := by
        simp [Pan.shapeOf]
      have hsz : Pan.sizeOfShape Pan.Shape.One = 1 := by simp [Pan.sizeOfShape]
      have heq : Pan.shapeEq Pan.Shape.One Pan.Shape.One = true := by simp [Pan.shapeEq]
      have hlk : Pan.lookupCode nonVacParamsCode "id1" [Pan.Value.Val (WordLab.Word 42#64)] =
          some (.Return (.Var .Local "x"), [("x", Pan.Value.Val (WordLab.Word 42#64))]) := by
        simp [Pan.lookupCode, nonVacParamsCode, lookup, allDistinct, hsh, heq]
      simp [nonVacParamsInit, nonVacParamsFinal, nonVacPanInit, Pan.evaluate, Pan.evalList,
        Pan.eval, hlk, Pan.decClock, Pan.fixClock, Pan.emptyLocals, Pan.lookupKVar, lookup,
        Pan.valWord, hsh, hsz, bind, Except.bind]
    have hwf : nonVacParamsBody.wfB nonVacParamsL [0] = true := by decide
    have hlocEmpty : nonVacParamsInit.locals.isEmpty = true := rfl
    have hloc : (nonVacParamsInit.code.all fun item => localisedProg item.2.body) = true := by decide
    have hevLen : decide ((progEvents nonVacParamsInit.code).length < 2 ^ 64) = true := by decide
    have hesh : eshapesB nonVacParamsInit.code nonVacParamsInit = true := by decide
    have hpr : ([0] == List.range nonVacParamsArgs.length) = true := rfl
    have hrv : decide ((Pan.flatten (.Val (.Word 42))).head? =
        some (.Word (Proc.execEntry nonVacParamsL nonVacParamsBody
          (panInputParams nonVacParamsArgs nonVacParamsBody nonVacPanM)).rv)) = true := by
      simp [Pan.flatten, nonVacParamsL, panLayoutParams, panInputParams, nonVacParamsArgs,
        nonVacParamsBody, nonVacPanM, Proc.execEntry, Proc.exec, FExp.eval, Proc.St.run]
    have hargs : extractConstWords [.Const 42] = some nonVacParamsArgs := rfl
    simp only [panFrontParams, nonVacParamsProg, hargs, hlocEmpty, hloc, hevLen, hesh,
      hsafe, hentry, hpr, hms, hwf, hev, beq_self_eq_true, hrv, ite_true, bind, Except.bind, pure,
      Except.pure]
  let sIn := panInputParams nonVacParamsArgs nonVacParamsBody nonVacPanM
  let sOut := Proc.execEntry nonVacParamsL nonVacParamsBody sIn
  have hok := regionArtifact_ok "nonvac-id1" nonVacParamsReg (Proc.encodeP nonVacParamsL sIn)
    (Proc.encodeP nonVacParamsL sOut) (portNameP nonVacParamsL)
    nonVacParams_cost nonVacParams_wf nonVacParams_size
  obtain ⟨a, ha⟩ := hok
  have hba : buildPanParamsArtifact "nonvac-id1" nonVacParamsProg nonVacParamsInit
      (some (.Return (.Val (.Word 42)))) nonVacParamsFinal = .ok a := by
    simp only [buildPanParamsArtifact, hfront, bind, Except.bind]
    exact ha
  obtain ⟨_, hcbor, hbytes, -, -, -, -, -⟩ := regionArtifact_spec ha
  exact ⟨a, _, hba, by rw [hbytes]; exact decodeDescriptorBytes_encodeDescriptorBytes _ hcbor⟩

end PanZk.Compile
