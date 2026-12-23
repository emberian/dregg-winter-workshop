import Dsig.Hypergraph.WeldRegion
import Dsig.Tactics.StdAxioms

/-! # Usage and width grades for hypergraphs and regions

Each wire has a usage (0, 1 or many reads) and a width, an upper bound on its bits or `inf`.
`checkHgCoeffects` checks a hypergraph `Hg` and `checkRegionCoeffects` a `Weld.Region`;
`crates/dsig-hypergraph/src/coeffects.rs` is the Rust side and `dsigc check-coeffects` runs these.

* `checkHgCoeffects_sound`: in an accepted graph an input declared affine is read at most once, and
  every inferred width is within the budget (59 bits by default).
* `checkRegionCoeffects_sound`: the inferred widths of an accepted region's outputs are within the budget.
* What a width says about values is proved operation by operation: `edgeWidth_*_sound` over `Fp61` and
  `wordOutWidth_sound`, `shiftOutWidth_sound` over words. There is no such theorem yet for the matrix
  edges, or for a whole graph or region.

Usage counts the reads of a wire. A copy made by `embed`, by `scale 1`, or by an arm that returns its
argument is a new wire with its own count, so an affine input can still reach two places through one.
-/
namespace Dsig.Compiler.Coeffects

open Dsig.Piop
open Dsig.Hypergraph
open Dsig.Hypergraph.Weld

set_option autoImplicit false

/-! ## 1. Usage: 0, 1, many -/

/-- How often a wire is read. `add` is for reads side by side, `mul` for reads repeated. -/
inductive Usage where
  | zero
  | one
  | many
  deriving DecidableEq, Repr

namespace Usage

def add : Usage → Usage → Usage
  | .zero, u => u
  | u, .zero => u
  | .one, .one => .many
  | .many, _ => .many
  | _, .many => .many

def mul : Usage → Usage → Usage
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, u => u
  | u, .one => u
  | .many, .many => .many

/-- The larger of two: the usage of a value read by one of two arms. -/
def joinBranch : Usage → Usage → Usage
  | .zero, u => u
  | u, .zero => u
  | .one, .one => .one
  | .many, _ => .many
  | _, .many => .many

def le : Usage → Usage → Bool
  | .zero, _ => true
  | .one, .one => true
  | .one, .many => true
  | .many, .many => true
  | _, _ => false

/-- At most one read. -/
def isAffine (u : Usage) : Bool := le u .one

def fromCount : Nat → Usage
  | 0 => .zero
  | 1 => .one
  | _ + 2 => .many

theorem add_assoc (a b c : Usage) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_comm (a b : Usage) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem zero_add (a : Usage) : add .zero a = a := by
  cases a <;> rfl

theorem add_zero (a : Usage) : add a .zero = a := by
  cases a <;> rfl

theorem mul_assoc (a b c : Usage) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_comm (a b : Usage) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem one_mul (a : Usage) : mul .one a = a := by
  cases a <;> rfl

theorem mul_one (a : Usage) : mul a .one = a := by
  cases a <;> rfl

theorem zero_mul (a : Usage) : mul .zero a = .zero := by
  cases a <;> rfl

theorem mul_zero (a : Usage) : mul a .zero = .zero := by
  cases a <;> rfl

theorem left_distrib (a b c : Usage) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem right_distrib (a b c : Usage) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem le_refl (a : Usage) : le a a = true := by
  cases a <;> rfl

theorem le_trans {a b c : Usage} (h1 : le a b = true) (h2 : le b c = true) : le a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [le]

theorem le_antisymm {a b : Usage} (h1 : le a b = true) (h2 : le b a = true) : a = b := by
  cases a <;> cases b <;> simp_all [le]

theorem add_mono {a b c d : Usage} (h1 : le a b = true) (h2 : le c d = true) :
    le (add a c) (add b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [le, add]

theorem mul_mono {a b c d : Usage} (h1 : le a b = true) (h2 : le c d = true) :
    le (mul a c) (mul b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [le, mul]

theorem joinBranch_assoc (a b c : Usage) : joinBranch (joinBranch a b) c = joinBranch a (joinBranch b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem joinBranch_comm (a b : Usage) : joinBranch a b = joinBranch b a := by
  cases a <;> cases b <;> rfl

theorem joinBranch_idem (a : Usage) : joinBranch a a = a := by
  cases a <;> rfl

theorem joinBranch_le_iff {a b c : Usage} :
    le (joinBranch a b) c = true ↔ le a c = true ∧ le b c = true := by
  cases a <;> cases b <;> cases c <;> simp [joinBranch, le]

theorem fromCount_add (m n : Nat) : fromCount (m + n) = add (fromCount m) (fromCount n) := by
  match m, n with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, k + 2 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl
  | 1, k + 2 => rfl
  | j + 2, 0 => rfl
  | j + 2, 1 => rfl
  | j + 2, k + 2 =>
    have h : j + 2 + (k + 2) = (j + k + 2) + 2 := by omega
    rw [h]; rfl

theorem le_one_iff_nat (n : Nat) : le (fromCount n) .one = true ↔ n ≤ 1 := by
  match n with
  | 0 => simp [fromCount, le]
  | 1 => simp [fromCount, le]
  | k + 2 => simp [fromCount, le]

end Usage

/-! ## 2. Width: `max` and `+`, with `inf` -/

/-- At most `bits` bits, or no bound. -/
inductive WidthGrade where
  | finite (bits : Nat)
  | inf
  deriving DecidableEq, Repr

namespace WidthGrade

def zero : WidthGrade := .finite 0

/-- The larger of two. -/
def join : WidthGrade → WidthGrade → WidthGrade
  | .finite a, .finite b => .finite (max a b)
  | _, _ => .inf

/-- The sum, as for a product of two values. -/
def seq : WidthGrade → WidthGrade → WidthGrade
  | .finite a, .finite b => .finite (a + b)
  | _, _ => .inf

def le : WidthGrade → WidthGrade → Bool
  | .finite a, .finite b => decide (a ≤ b)
  | _, .inf => true
  | .inf, .finite _ => false

/-- The width is at most `budget`. -/
def within (budget : Nat) (w : WidthGrade) : Bool := le w (.finite budget)

theorem join_assoc (a b c : WidthGrade) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp [join, Nat.max_assoc]

theorem join_comm (a b : WidthGrade) : join a b = join b a := by
  cases a <;> cases b <;> simp [join, Nat.max_comm]

theorem join_idem (a : WidthGrade) : join a a = a := by
  cases a <;> simp [join]

theorem join_zero_left (a : WidthGrade) : join zero a = a := by
  cases a <;> simp [join, zero]

theorem join_zero_right (a : WidthGrade) : join a zero = a := by
  cases a <;> simp [join, zero]

theorem join_inf_left (a : WidthGrade) : join .inf a = .inf := by
  cases a <;> rfl

theorem join_inf_right (a : WidthGrade) : join a .inf = .inf := by
  cases a <;> rfl

theorem seq_assoc (a b c : WidthGrade) : seq (seq a b) c = seq a (seq b c) := by
  cases a <;> cases b <;> cases c <;> simp [seq, Nat.add_assoc]

theorem seq_comm (a b : WidthGrade) : seq a b = seq b a := by
  cases a <;> cases b <;> simp [seq, Nat.add_comm]

theorem seq_zero_left (a : WidthGrade) : seq zero a = a := by
  cases a <;> simp [seq, zero]

theorem seq_zero_right (a : WidthGrade) : seq a zero = a := by
  cases a <;> simp [seq, zero]

theorem seq_inf_left (a : WidthGrade) : seq .inf a = .inf := by
  cases a <;> rfl

theorem seq_inf_right (a : WidthGrade) : seq a .inf = .inf := by
  cases a <;> rfl

theorem left_distrib (a b c : WidthGrade) : seq a (join b c) = join (seq a b) (seq a c) := by
  cases a with
  | inf => cases b <;> cases c <;> rfl
  | finite x =>
    cases b with
    | inf => cases c <;> rfl
    | finite y =>
      cases c with
      | inf => rfl
      | finite z =>
        simp only [seq, join, WidthGrade.finite.injEq]
        omega

theorem right_distrib (a b c : WidthGrade) : seq (join a b) c = join (seq a c) (seq b c) := by
  rw [seq_comm, left_distrib, seq_comm c a, seq_comm c b]

theorem le_refl (a : WidthGrade) : le a a = true := by
  cases a <;> simp [le]

theorem le_trans {a b c : WidthGrade} (h1 : le a b = true) (h2 : le b c = true) : le a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [le] <;> omega

theorem le_antisymm {a b : WidthGrade} (h1 : le a b = true) (h2 : le b a = true) : a = b := by
  cases a <;> cases b <;> simp_all [le] <;> omega

theorem join_mono {a b c d : WidthGrade} (h1 : le a b = true) (h2 : le c d = true) :
    le (join a c) (join b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [le, join] <;> omega

theorem seq_mono {a b c d : WidthGrade} (h1 : le a b = true) (h2 : le c d = true) :
    le (seq a c) (seq b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [le, seq] <;> omega

theorem le_finite_iff {w : WidthGrade} {b : Nat} :
    le w (.finite b) = true ↔ ∃ k, w = .finite k ∧ k ≤ b := by
  cases w with
  | inf => simp [le]
  | finite k => simp [le]

end WidthGrade

/-! ## 3. Both together -/

/-- A usage and a width. -/
structure Coeffect where
  usage : Usage
  width : WidthGrade
  deriving DecidableEq, Repr

namespace Coeffect

def join (a b : Coeffect) : Coeffect :=
  ⟨Usage.add a.usage b.usage, WidthGrade.join a.width b.width⟩

def seq (a b : Coeffect) : Coeffect :=
  ⟨Usage.mul a.usage b.usage, WidthGrade.seq a.width b.width⟩

def le (a b : Coeffect) : Bool :=
  Usage.le a.usage b.usage && WidthGrade.le a.width b.width

def affine (bits : Nat) : Coeffect := ⟨.one, .finite bits⟩
def unrestricted (bits : Nat) : Coeffect := ⟨.many, .finite bits⟩
def affineField : Coeffect := ⟨.one, .inf⟩
def unrestrictedField : Coeffect := ⟨.many, .inf⟩

theorem join_assoc (a b c : Coeffect) : join (join a b) c = join a (join b c) := by
  cases a; cases b; cases c
  simp [join, Usage.add_assoc, WidthGrade.join_assoc]

theorem join_comm (a b : Coeffect) : join a b = join b a := by
  cases a; cases b
  simp [join, Usage.add_comm, WidthGrade.join_comm]

theorem seq_assoc (a b c : Coeffect) : seq (seq a b) c = seq a (seq b c) := by
  cases a; cases b; cases c
  simp [seq, Usage.mul_assoc, WidthGrade.seq_assoc]

theorem seq_comm (a b : Coeffect) : seq a b = seq b a := by
  cases a; cases b
  simp [seq, Usage.mul_comm, WidthGrade.seq_comm]

theorem left_distrib (a b c : Coeffect) : seq a (join b c) = join (seq a b) (seq a c) := by
  cases a; cases b; cases c
  simp [seq, join, Usage.left_distrib, WidthGrade.left_distrib]

theorem right_distrib (a b c : Coeffect) : seq (join a b) c = join (seq a c) (seq b c) := by
  cases a; cases b; cases c
  simp [seq, join, Usage.right_distrib, WidthGrade.right_distrib]

theorem le_refl (a : Coeffect) : le a a = true := by
  cases a; simp [le, Usage.le_refl, WidthGrade.le_refl]

theorem le_trans {a b c : Coeffect} (h1 : le a b = true) (h2 : le b c = true) : le a c = true := by
  cases a; cases b; cases c
  simp only [le, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨Usage.le_trans h1.1 h2.1, WidthGrade.le_trans h1.2 h2.2⟩

theorem le_antisymm {a b : Coeffect} (h1 : le a b = true) (h2 : le b a = true) : a = b := by
  cases a; cases b
  simp only [le, Bool.and_eq_true] at h1 h2
  rw [Usage.le_antisymm h1.1 h2.1, WidthGrade.le_antisymm h1.2 h2.2]

end Coeffect

/-! ## 4. Checking a hypergraph -/

/-- Why a graph or region is refused. -/
inductive CoeffectError where
  | malformedGraph (msg : String)
  | arityMismatch (expected found : Nat)
  | affineReuse (wire uses : Nat)
  | budgetExceeded (wire : Nat) (grade : WidthGrade) (budget : Nat)
  | portOutOfRange (msg : String)
  deriving DecidableEq, Repr

/-- The number of reads of wire `w`, by edges and as an output. -/
def fanout (g : Hg) (w : Nat) : Nat :=
  g.sWires.count w + g.outputs.count w

/-- The largest bit length of the constants. -/
def maxBitlen (xs : List Fp61) : Nat :=
  xs.foldl (fun acc c => max acc (bitlen c.val)) 0

/-- The largest width of the wires. -/
def maxWireWidth (ws : List Nat) (grades : Array WidthGrade) : WidthGrade :=
  ws.foldl (fun acc w => WidthGrade.join acc (grades.getD w .inf)) .zero

/-- The width of an edge's targets, from those of its sources. -/
def edgeOutWidth (op : Op) (pl : List Fp61) (srcs : List Nat) (grades : Array WidthGrade) : WidthGrade :=
  let g0 := grades.getD (srcs.getD 0 0) .inf
  let g1 := grades.getD (srcs.getD 1 0) .inf
  match op with
  | .const c => .finite (bitlen c.val)
  | .add => WidthGrade.seq (WidthGrade.join g0 g1) (.finite 1)
  | .scale c =>
    if c = Fp61.zero then .finite 0
    else WidthGrade.seq g0 (.finite (bitlen c.val))
  | .mul | .gateIndex => WidthGrade.seq g0 g1
  | .matVec _ c _ =>
    if c = 0 then .finite 0
    else WidthGrade.seq (WidthGrade.seq (maxWireWidth srcs grades) (.finite (maxBitlen pl))) (.finite (bitlen c))
  | .varMatVec r c t =>
    let matW := maxWireWidth (srcs.take (r * c)) grades
    let vecW := maxWireWidth (srcs.drop (r * c)) grades
    let inner := if t then r else c
    if inner = 0 then .finite 0
    else WidthGrade.seq (WidthGrade.seq matW vecW) (.finite (bitlen inner))
  | .outer r _ =>
    let aW := maxWireWidth (srcs.take r) grades
    let bW := maxWireWidth (srcs.drop r) grades
    WidthGrade.seq aW bW
  | .rankOneUpdate d alpha =>
    let sW := maxWireWidth (srcs.take (d * d)) grades
    let uW := maxWireWidth ((srcs.drop (d * d)).take d) grades
    let kW := maxWireWidth (srcs.drop (d * d + d)) grades
    let scaled := if alpha = Fp61.zero then WidthGrade.zero else WidthGrade.seq sW (.finite (bitlen alpha.val))
    WidthGrade.seq (WidthGrade.join scaled (WidthGrade.seq uW kW)) (.finite 1)
  | .lookup _ _ => .finite (maxBitlen pl)

/-- Every input is read no more often than declared. -/
def checkInputUsages (g : Hg) : List (Nat × Coeffect) → Except CoeffectError Unit
  | [] => .ok ()
  | (w, c) :: rest =>
    if Usage.le (Usage.fromCount (fanout g w)) c.usage then checkInputUsages g rest
    else .error (.affineReuse w (fanout g w))

/-- Every width is within the budget; `w` numbers the wires for the error. -/
def checkAllBudgets (budget : Nat) : Nat → List WidthGrade → Except CoeffectError Unit
  | _, [] => .ok ()
  | w, g :: gs =>
    if WidthGrade.within budget g then checkAllBudgets budget (w + 1) gs
    else .error (.budgetExceeded w g budget)

/-- Widths after the edges, in order. -/
def propagateWidths (grades : Array WidthGrade) : List Edge → Array WidthGrade
  | [] => grades
  | ed :: es =>
    let w := edgeOutWidth ed.op ed.pl ed.srcs grades
    let grades' := ed.tgts.foldl (fun arr t => if h : t < arr.size then arr.set t w h else arr) grades
    propagateWidths grades' es

/-- The declared widths of the inputs, 0 elsewhere. -/
def initWidthArr (g : Hg) (inputGrades : List Coeffect) : Array WidthGrade :=
  (g.inputs.zip inputGrades).foldl
    (fun arr (w, c) => if h : w < arr.size then arr.set w c.width h else arr)
    (Array.replicate g.wires.length WidthGrade.zero)

/-- Check a hypergraph that is well formed and ordered, with one declared grade per input: reads within the
declaration, widths within the budget. Returns the reads and width of every wire. -/
def checkHgCoeffects (g : Hg) (inputGrades : List Coeffect) (budget : Nat := maxBits) :
    Except CoeffectError (List Coeffect) := do
  if !g.wf then .error (.malformedGraph "hypergraph fails wf")
  if !g.ordered then .error (.malformedGraph "hypergraph is not topologically ordered")
  if inputGrades.length ≠ g.inputs.length then
    .error (.arityMismatch g.inputs.length inputGrades.length)
  checkInputUsages g (g.inputs.zip inputGrades)
  let widthList := (propagateWidths (initWidthArr g inputGrades) g.edgeList).toList
  checkAllBudgets budget 0 widthList
  let wireCoeffects := widthList.zipIdx.map fun (wg, w) =>
    ⟨Usage.fromCount (fanout g w), wg⟩
  pure wireCoeffects

/-! ### The compiled checker counts reads once

`fanout` walks all sources for one wire, and the checker asks for every wire. The compiled code looks
the counts up in a table built in one pass. -/

/-- How often each of the wires `0 .. n - 1` occurs in `ws`. -/
def useTable (n : Nat) (ws : List Nat) : Array Nat :=
  ws.foldl (fun a w => a.modify w (· + 1)) (Array.replicate n 0)

private theorem foldl_modify_getElem? (i : Nat) : ∀ (ws : List Nat) (a : Array Nat),
    (ws.foldl (fun a w => a.modify w (· + 1)) a)[i]? = a[i]?.map (· + ws.count i)
  | [], a => by simp
  | w :: ws, a => by
    rw [List.foldl_cons, foldl_modify_getElem? i ws, Array.getElem?_modify, List.count_cons]
    by_cases h : w = i
    · subst h
      cases a[w]? <;> simp <;> omega
    · simp [h]

/-- `fanout` through a table, falling back on the count for a wire outside it. -/
def fanoutOf (tbl : Array Nat) (g : Hg) (w : Nat) : Nat := tbl[w]?.getD (fanout g w)

private theorem fanoutOf_table (g : Hg) (n : Nat) :
    fanoutOf (useTable n (g.sWires ++ g.outputs)) g = fanout g := by
  funext w
  unfold fanoutOf useTable
  rw [foldl_modify_getElem?, Array.getElem?_replicate]
  split <;> simp [fanout]

private def checkInputUsagesBy (cnt : Nat → Nat) : List (Nat × Coeffect) → Except CoeffectError Unit
  | [] => .ok ()
  | (w, c) :: rest =>
    if Usage.le (Usage.fromCount (cnt w)) c.usage then checkInputUsagesBy cnt rest
    else .error (.affineReuse w (cnt w))

private theorem checkInputUsages_eq_by (g : Hg) :
    ∀ ps, checkInputUsages g ps = checkInputUsagesBy (fanout g) ps
  | [] => rfl
  | (w, c) :: rest => by
    simp only [checkInputUsages, checkInputUsagesBy, checkInputUsages_eq_by g rest]

private def checkHgCoeffectsTable (g : Hg) (inputGrades : List Coeffect) (budget : Nat := maxBits) :
    Except CoeffectError (List Coeffect) := do
  if !g.wf then .error (.malformedGraph "hypergraph fails wf")
  if !g.ordered then .error (.malformedGraph "hypergraph is not topologically ordered")
  if inputGrades.length ≠ g.inputs.length then
    .error (.arityMismatch g.inputs.length inputGrades.length)
  let tbl := useTable g.wires.length (g.sWires ++ g.outputs)
  checkInputUsagesBy (fanoutOf tbl g) (g.inputs.zip inputGrades)
  let widthList := (propagateWidths (initWidthArr g inputGrades) g.edgeList).toList
  checkAllBudgets budget 0 widthList
  let wireCoeffects := widthList.zipIdx.map fun (wg, w) =>
    ⟨Usage.fromCount (fanoutOf tbl g w), wg⟩
  pure wireCoeffects

@[csimp] private theorem checkHgCoeffects_eq_table : @checkHgCoeffects = @checkHgCoeffectsTable := by
  funext g inputGrades budget
  simp only [checkHgCoeffects, checkHgCoeffectsTable, fanoutOf_table, checkInputUsages_eq_by]

/-! ## 5. What an accepted graph guarantees -/

theorem checkInputUsages_ok (g : Hg) : ∀ (ps : List (Nat × Coeffect)),
    checkInputUsages g ps = .ok () →
    ∀ p ∈ ps, Usage.le (Usage.fromCount (fanout g p.1)) p.2.usage = true
  | [], _, _, hp => by cases hp
  | (w, c) :: rest, h, p, hp => by
    unfold checkInputUsages at h
    split at h
    · rename_i hu
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact hu
      · exact checkInputUsages_ok g rest h p hrest
    · cases h

theorem checkAllBudgets_ok (budget : Nat) : ∀ (k : Nat) (gs : List WidthGrade),
    checkAllBudgets budget k gs = .ok () →
    ∀ g ∈ gs, WidthGrade.within budget g = true
  | _, [], _, _, hg => by cases hg
  | k, g :: gs, h, x, hx => by
    unfold checkAllBudgets at h
    split at h
    · rename_i hw
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hw
      · exact checkAllBudgets_ok budget (k + 1) gs h x hrest
    · cases h

theorem propagateWidths_size : ∀ (es : List Edge) (arr : Array WidthGrade),
    (propagateWidths arr es).size = arr.size
  | [], arr => rfl
  | ed :: es, arr => by
    simp only [propagateWidths]
    rw [propagateWidths_size es]
    have hfold : ∀ (ts : List Nat) (a : Array WidthGrade),
        (ts.foldl (fun a t => if h : t < a.size then a.set t (edgeOutWidth ed.op ed.pl ed.srcs arr) h else a) a).size = a.size := by
      intro ts
      induction ts with
      | nil => intro a; rfl
      | cons t ts ih =>
        intro a
        simp only [List.foldl_cons]
        rw [ih]
        split <;> simp
    exact hfold ed.tgts arr

theorem initWidthArr_size (g : Hg) (inputGrades : List Coeffect) :
    (initWidthArr g inputGrades).size = g.wires.length := by
  unfold initWidthArr
  have hfold : ∀ (l : List (Nat × Coeffect)) (a : Array WidthGrade),
      (l.foldl (fun arr (w, c) => if h : w < arr.size then arr.set w c.width h else arr) a).size = a.size := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons p l ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih]
      split <;> simp
  rw [hfold]
  simp

theorem mem_fst_of_mem_zipIdx {α : Type} : ∀ (l : List α) (k : Nat) (x : α) (i : Nat),
    (x, i) ∈ l.zipIdx k → x ∈ l
  | [], _, _, _, h => by cases h
  | a :: as, k, x, i, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_fst_of_mem_zipIdx as (k + 1) x i hrest)

/-- If the checker accepts with `wireGrades`, there is one grade per wire, every input declared affine is read
at most once, and every inferred width is within `budget`. -/
theorem checkHgCoeffects_sound (g : Hg) (inputGrades : List Coeffect) (budget : Nat)
    (wireGrades : List Coeffect)
    (h : checkHgCoeffects g inputGrades budget = .ok wireGrades) :
    wireGrades.length = g.wires.length ∧
    (∀ (i : Nat) (hi : i < g.inputs.length) (hg : i < inputGrades.length),
      Usage.isAffine inputGrades[i].usage = true → fanout g g.inputs[i] ≤ 1) ∧
    (∀ c ∈ wireGrades, WidthGrade.within budget c.width = true) := by
  unfold checkHgCoeffects at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hu : checkInputUsages g (g.inputs.zip inputGrades) with
  | error e => rw [hu] at h; cases h
  | ok _ =>
    rw [hu] at h
    simp only at h
    cases hb : checkAllBudgets budget 0 (propagateWidths (initWidthArr g inputGrades) g.edgeList).toList with
    | error e => rw [hb] at h; cases h
    | ok _ =>
      rw [hb] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hsz : (propagateWidths (initWidthArr g inputGrades) g.edgeList).toList.length = g.wires.length := by
        rw [Array.length_toList, propagateWidths_size, initWidthArr_size]
      refine ⟨by simp [hsz], ?_, ?_⟩
      · intro i hi hig haff
        have hmem : (g.inputs[i], inputGrades[i]) ∈ g.inputs.zip inputGrades := by
          have hz : (g.inputs.zip inputGrades)[i]? = some (g.inputs[i], inputGrades[i]) := by
            rw [List.getElem?_zip_eq_some]
            exact ⟨List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hig⟩
          exact List.mem_of_getElem? hz
        have hle := checkInputUsages_ok g _ hu _ hmem
        have hle1 : Usage.le (Usage.fromCount (fanout g g.inputs[i])) .one = true :=
          Usage.le_trans hle haff
        exact (Usage.le_one_iff_nat _).mp hle1
      · intro c hc
        simp only [List.mem_map] at hc
        obtain ⟨⟨wg, w⟩, hmem, rfl⟩ := hc
        have hwg : wg ∈ (propagateWidths (initWidthArr g inputGrades) g.edgeList).toList :=
          mem_fst_of_mem_zipIdx _ 0 wg w hmem
        exact checkAllBudgets_ok budget 0 _ hb wg hwg

/-! ### Widths bound values

Each theorem takes sources below `2 ^` their widths and a target width of at most 59 bits, so that
nothing wraps modulo `p61 > 2 ^ 59`. -/

/-- An `add` edge. -/
theorem edgeWidth_add_sound (a b : Fp61) (ba bb : Nat)
    (ha : a.val < 2 ^ ba) (hb : b.val < 2 ^ bb) (h59 : max ba bb + 1 ≤ 59) :
    (Fp61.add a b).val < 2 ^ (max ba bb + 1) := by
  have h1 : a.val < 2 ^ max ba bb := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have h2 : b.val < 2 ^ max ba bb := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  have hsum : a.val + b.val < 2 ^ (max ba bb + 1) := by rw [Nat.pow_succ]; omega
  have hltp : 2 ^ (max ba bb + 1) ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) h59
  have hp : 2 ^ 59 < p61 := by decide
  rw [Fp61.add_val, Nat.mod_eq_of_lt (by omega)]
  exact hsum

/-- A `mul` or `gateIndex` edge. -/
theorem edgeWidth_mul_sound (a b : Fp61) (ba bb : Nat)
    (ha : a.val < 2 ^ ba) (hb : b.val < 2 ^ bb) (h59 : ba + bb ≤ 59) :
    (Fp61.mul a b).val < 2 ^ (ba + bb) := by
  have hprod : a.val * b.val < 2 ^ (ba + bb) := by rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hltp : 2 ^ (ba + bb) ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) h59
  have hp : 2 ^ 59 < p61 := by decide
  rw [Fp61.mul_val, Nat.mod_eq_of_lt (by omega)]
  exact hprod

theorem lt_two_pow_bitlen (c : Nat) : c < 2 ^ bitlen c := by
  unfold bitlen
  split
  · rename_i h
    subst h
    decide
  · exact Nat.lt_log2_self

/-- A `const` edge. -/
theorem edgeWidth_const_sound (c : Fp61) : c.val < 2 ^ bitlen c.val := lt_two_pow_bitlen c.val

/-- A `scale` edge. -/
theorem edgeWidth_scale_sound (c a : Fp61) (ba : Nat) (ha : a.val < 2 ^ ba)
    (h59 : ba + bitlen c.val ≤ 59) : (Fp61.mul c a).val < 2 ^ (ba + bitlen c.val) := by
  rw [Nat.add_comm] at h59 ⊢
  exact edgeWidth_mul_sound c a _ ba (lt_two_pow_bitlen c.val) ha h59

/-! ## 6. Checking a region -/

/-- The reads so far of each input and of each node output of a region. -/
structure PortUses where
  inp : Array Usage
  out : Array (Array Usage)

def PortUses.empty (nIn : Nat) (nodeOutLens : List Nat) : PortUses :=
  ⟨Array.replicate nIn .zero, (nodeOutLens.map fun k => Array.replicate k .zero).toArray⟩

/-- Add `delta` reads of a port; a port out of range is ignored. -/
def PortUses.addPort (u : PortUses) (p : Port) (delta : Usage) : PortUses :=
  match p with
  | .inp i => { u with inp := u.inp.modify i (Usage.add · delta) }
  | .out n k => { u with out := u.out.modify n (·.modify k (Usage.add · delta)) }

def PortUses.addPorts (u : PortUses) (ps : List Port) (deltas : List Usage) : PortUses :=
  (ps.zip deltas).foldl (fun acc (p, d) => acc.addPort p d) u

def PortUses.get (u : PortUses) : Port → Usage
  | .inp i => u.inp.getD i .zero
  | .out n k => (u.out.getD n #[]).getD k .zero

/-- The width of a port, given those of the inputs and of the earlier nodes' outputs. -/
def getPortWidth (inW : Array WidthGrade) (nodeW : Array (Array WidthGrade)) : Port → Except CoeffectError WidthGrade
  | .inp i => match inW[i]? with
    | some w => .ok w
    | none => .error (.portOutOfRange s!"input {i} out of range")
  | .out n k => match nodeW[n]? >>= (·[k]?) with
    | some w => .ok w
    | none => .error (.portOutOfRange s!"node output ({n}, {k}) out of range")

/-- The width of a word operation's result. For `sub` it is that of the first operand, which is right only
without a borrow, and for `div` and `rem` only for a nonzero divisor; the lowering of `WeldRegion`
constrains both. -/
def wordOutWidth (op : WOp) (wa wb : WidthGrade) : WidthGrade :=
  match op with
  | .bin .add => WidthGrade.seq (WidthGrade.join wa wb) (.finite 1)
  | .bin .sub => wa
  | .bin .mul => WidthGrade.seq wa wb
  | .bin .and =>
    match wa, wb with
    | .finite a, .finite b => .finite (min a b)
    | .finite a, .inf => .finite a
    | .inf, .finite b => .finite b
    | .inf, .inf => .inf
  | .bin .or | .bin .xor => WidthGrade.join wa wb
  | .cmp _ => .finite 1
  | .div => wa
  | .rem => wb

/-- The width of a shift by `k`. -/
def shiftOutWidth (op : PShift) (wa : WidthGrade) (k : Nat) : WidthGrade :=
  match op, wa with
  | .lsl, .finite b => .finite (b + k)
  | .lsl, .inf => .inf
  | .lsr, .finite b => .finite (b - k)
  | .asr, .finite b => .finite (b - k)
  | _, .inf => .inf

private theorem w64_eq : w64 = 2 ^ 64 := rfl

/-- Operands below `2 ^` their widths give a result below `2 ^` the width of `wordOutWidth`, if `sub` does
not borrow and a divisor is not zero. -/
theorem wordOutWidth_sound (op : WOp) (x y ba bb bo : Nat) (hx : x < 2 ^ ba) (hy : y < 2 ^ bb)
    (hx64 : x < w64) (hSub : op = .bin .sub → y ≤ x) (hDiv : op = .div ∨ op = .rem → y ≠ 0)
    (h : wordOutWidth op (.finite ba) (.finite bb) = .finite bo) : op.eval x y < 2 ^ bo := by
  have hmax1 : 2 ^ ba ≤ 2 ^ max ba bb := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have hmax2 : 2 ^ bb ≤ 2 ^ max ba bb := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  cases op with
  | bin b =>
    cases b <;> simp only [wordOutWidth, WidthGrade.seq, WidthGrade.join, WidthGrade.finite.injEq] at h <;>
      subst h <;> simp only [WOp.eval, PBin.eval]
    · refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
      rw [Nat.pow_succ]
      omega
    · have hle := hSub rfl
      rw [Nat.mod_eq_of_lt (show y < w64 by omega),
        show x + (w64 - y) = (x - y) + w64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hx hy
    · rcases Nat.le_total ba bb with hab | hab
      · rw [Nat.min_eq_left hab]
        exact Nat.lt_of_le_of_lt Nat.and_le_left hx
      · rw [Nat.min_eq_right hab]
        exact Nat.lt_of_le_of_lt Nat.and_le_right hy
    · exact Nat.or_lt_two_pow (by omega) (by omega)
    · exact Nat.xor_lt_two_pow (by omega) (by omega)
  | cmp c =>
    simp only [wordOutWidth, WidthGrade.finite.injEq] at h
    subst h
    simp only [WOp.eval, PCmp.eval]
    exact Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide)
  | div =>
    simp only [wordOutWidth, WidthGrade.finite.injEq] at h
    subst h
    simp only [WOp.eval, udiv, hDiv (.inl rfl), ↓reduceIte]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  | rem =>
    simp only [wordOutWidth, WidthGrade.finite.injEq] at h
    subst h
    have hy0 := hDiv (.inr rfl)
    simp only [WOp.eval, urem, hy0, ↓reduceIte]
    exact Nat.lt_trans (Nat.mod_lt _ (by omega)) hy

/-- The same for a shift by `k` of a word of at most 63 bits. -/
theorem shiftOutWidth_sound (op : PShift) (x k b bo : Nat) (hx : x < 2 ^ b) (hb : b ≤ 63)
    (h : shiftOutWidth op (.finite b) k = .finite bo) : op.eval x k < 2 ^ bo := by
  have hdiv : x / 2 ^ k < 2 ^ (b - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  cases op <;> simp only [shiftOutWidth, WidthGrade.finite.injEq] at h <;> subst h <;>
    simp only [PShift.eval]
  · refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
  · exact hdiv
  · have h63 : x < 2 ^ 63 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hb)
    simp only [h63, ↓reduceIte]
    exact hdiv

/-- Every declared input width is within the budget. -/
def checkInputsBudget (budget : Nat) : Nat → List Coeffect → Except CoeffectError Unit
  | _, [] => .ok ()
  | i, g :: gs =>
    if WidthGrade.within budget g.width then checkInputsBudget budget (i + 1) gs
    else .error (.budgetExceeded i g.width budget)

/-- The widths of the outputs, each within the budget, and the reads they add. -/
def checkOutsGo (budget : Nat) (inW : Array WidthGrade) (nodeW : Array (Array WidthGrade)) :
    List Port → PortUses → Except CoeffectError (List WidthGrade × PortUses)
  | [], uses => .ok ([], uses)
  | p :: ps, uses => do
    let w ← getPortWidth inW nodeW p
    if !WidthGrade.within budget w then .error (.budgetExceeded 0 w budget)
    let (ws, uses') ← checkOutsGo budget inW nodeW ps (uses.addPort p .one)
    .ok (w :: ws, uses')

/-- Every input is read no more often than declared. -/
def checkInUsesGo : Nat → List (Coeffect × Usage) → Except CoeffectError Unit
  | _, [] => .ok ()
  | i, (decl, used) :: rest =>
    if Usage.le used decl.usage then checkInUsesGo (i + 1) rest
    else .error (.affineReuse i (match used with | .zero => 0 | .one => 1 | .many => 2))

/-- The widths of a node's outputs are within the budget. -/
def checkNodeOutBudget (budget base : Nat) : Nat → List WidthGrade → Except CoeffectError Unit
  | _, [] => .ok ()
  | k, w :: ws =>
    if WidthGrade.within budget w then checkNodeOutBudget budget base (k + 1) ws
    else .error (.budgetExceeded (base * 64 + k) w budget)

/-- Check a loop body once per step, adding up the reads of its inputs. -/
def iterateCoeffects (f : List WidthGrade → Except CoeffectError (List Coeffect × List Usage)) :
    Nat → List WidthGrade → List Usage → Except CoeffectError (List WidthGrade × List Usage)
  | 0, curW, bodyUses => .ok (curW, bodyUses)
  | k + 1, curW, bodyUses => do
    let (o, u) ← f curW
    iterateCoeffects f k (o.map (·.width)) (List.zipWith Usage.add bodyUses u)

mutual
/-- The output grades of a region and the reads of its inputs. The two arms of a `gamma` count as the larger
of their reads, the steps of a `theta` as the sum. -/
def checkRegionGo (budget : Nat) : Region → List Coeffect → Except CoeffectError (List Coeffect × List Usage)
  | .mk tys nodes outs, inGrades => do
    if inGrades.length ≠ tys.length then
      .error (.arityMismatch tys.length inGrades.length)
    checkInputsBudget budget 0 inGrades
    let inW := (inGrades.map (·.width)).toArray
    let outLens := nodes.map fun n => (nodeTy n).length
    let (nodeW, uses0) ← checkNodesGo budget inW nodes #[] (PortUses.empty tys.length outLens)
    let (outW, uses) ← checkOutsGo budget inW nodeW outs uses0
    let inUses := uses.inp.toList
    checkInUsesGo 0 (inGrades.zip inUses)
    pure (outW.map (fun w => ⟨.many, w⟩), inUses)

def checkNodesGo (budget : Nat) (inW : Array WidthGrade) :
    List Node → Array (Array WidthGrade) → PortUses → Except CoeffectError (Array (Array WidthGrade) × PortUses)
  | [], nodeW, uses => .ok (nodeW, uses)
  | n :: ns, nodeW, uses => do
    let (ow, uses') ← checkNodeGo budget inW nodeW n uses
    checkNodeOutBudget budget nodeW.size 0 ow
    checkNodesGo budget inW ns (nodeW.push ow.toArray) uses'

def checkNodeGo (budget : Nat) (inW : Array WidthGrade) (nodeW : Array (Array WidthGrade)) :
    Node → PortUses → Except CoeffectError (List WidthGrade × PortUses)
  | .const c, uses => .ok ([.finite (bitlen c)], uses)
  | .word op a b, uses => do
    let wa ← getPortWidth inW nodeW a
    let wb ← getPortWidth inW nodeW b
    let uses' := (uses.addPort a .one).addPort b .one
    .ok ([wordOutWidth op wa wb], uses')
  | .shift op a k, uses => do
    let wa ← getPortWidth inW nodeW a
    .ok ([shiftOutWidth op wa k], uses.addPort a .one)
  | .embed a, uses => do
    let wa ← getPortWidth inW nodeW a
    .ok ([wa], uses.addPort a .one)
  | .narrow bits a, uses => do
    let _ ← getPortWidth inW nodeW a
    if bits > budget then .error (.budgetExceeded 0 (.finite bits) budget)
    else .ok ([.finite bits], uses.addPort a .one)
  | .gamma pred args t e, uses => do
    let _ ← getPortWidth inW nodeW pred
    let argW ← args.mapM (getPortWidth inW nodeW)
    let armGrades := argW.map fun w => (⟨.many, w⟩ : Coeffect)
    let (tOut, tUses) ← checkRegionGo budget t armGrades
    let (eOut, eUses) ← checkRegionGo budget e armGrades
    if tOut.length ≠ eOut.length then
      .error (.arityMismatch tOut.length eOut.length)
    let mergedUses := List.zipWith Usage.joinBranch tUses eUses
    let uses' := (uses.addPort pred .one).addPorts args mergedUses
    let mergedW := List.zipWith (fun a b => WidthGrade.join a.width b.width) tOut eOut
    .ok (mergedW, uses')
  | .theta trip args body, uses => do
    let argW ← args.mapM (getPortWidth inW nodeW)
    let (curW, bodyUses) ← iterateCoeffects
      (fun ws => checkRegionGo budget body (ws.map fun w => ⟨.many, w⟩))
      trip argW (List.replicate args.length .zero)
    let uses' := if trip == 0 then uses.addPorts args (List.replicate args.length .one)
                 else uses.addPorts args bodyUses
    .ok (curW, uses')
  | .box hg args, uses => do
    let argW ← args.mapM (getPortWidth inW nodeW)
    let boxGrades := argW.map fun w => (⟨.many, w⟩ : Coeffect)
    let wireGrades ← checkHgCoeffects hg.toHg boxGrades budget
    let argUses := hg.inputs.map fun w => Usage.fromCount (fanout hg.toHg w)
    let outW := hg.outputs.map fun w => (wireGrades.getD w ⟨.many, .inf⟩).width
    .ok (outW, uses.addPorts args argUses)
end

/-- Check a region against the declared grades of its inputs; returns the grades of its outputs. -/
def checkRegionCoeffects (r : Region) (inputGrades : List Coeffect) (budget : Nat := maxBits) :
    Except CoeffectError (List Coeffect) := do
  let (outs, _) ← checkRegionGo budget r inputGrades
  pure outs

theorem checkOutsGo_within (budget : Nat) (inW : Array WidthGrade) (nodeW : Array (Array WidthGrade)) :
    ∀ (ps : List Port) (uses uses' : PortUses) (ws : List WidthGrade),
    checkOutsGo budget inW nodeW ps uses = .ok (ws, uses') →
    ∀ w ∈ ws, WidthGrade.within budget w = true
  | [], _, _, ws, h, w, hw => by
    simp only [checkOutsGo, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; cases hw
  | p :: ps, uses, uses', ws, h, w, hw => by
    unfold checkOutsGo at h
    simp only [bind, Except.bind] at h
    cases hp : getPortWidth inW nodeW p with
    | error e => rw [hp] at h; cases h
    | ok wp =>
      rw [hp] at h
      cases hwt : WidthGrade.within budget wp with
      | true =>
        simp only [hwt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : checkOutsGo budget inW nodeW ps (uses.addPort p .one) with
        | error e => rw [hr] at h; cases h
        | ok res =>
          rw [hr] at h
          obtain ⟨ws', u'⟩ := res
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          rcases List.mem_cons.mp hw with rfl | hrest
          · exact hwt
          · exact checkOutsGo_within budget inW nodeW ps _ _ ws' hr w hrest
      | false =>
        simp only [hwt, Bool.not_false, ↓reduceIte] at h
        cases h

/-- The output widths of an accepted region are within `budget`. -/
theorem checkRegionCoeffects_sound (r : Region) (inputGrades : List Coeffect) (budget : Nat)
    (outGrades : List Coeffect)
    (h : checkRegionCoeffects r inputGrades budget = .ok outGrades) :
    ∀ c ∈ outGrades, WidthGrade.within budget c.width = true := by
  unfold checkRegionCoeffects at h
  simp only [bind, Except.bind] at h
  cases hgo : checkRegionGo budget r inputGrades with
  | error e => rw [hgo] at h; cases h
  | ok res =>
    rw [hgo] at h
    obtain ⟨outs', inUses⟩ := res
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases r with
    | mk tys nodes outs =>
      unfold checkRegionGo at hgo
      simp only [bind, Except.bind] at hgo
      by_cases hlen : inputGrades.length ≠ tys.length
      · simp [hlen] at hgo
      · simp only [hlen, ↓reduceIte] at hgo
        cases hi : checkInputsBudget budget 0 inputGrades with
        | error e => rw [hi] at hgo; cases hgo
        | ok _ =>
          rw [hi] at hgo; dsimp only at hgo
          cases hn : checkNodesGo budget (inputGrades.map (·.width)).toArray nodes #[]
              (PortUses.empty tys.length (nodes.map fun n => (nodeTy n).length)) with
          | error e => rw [hn] at hgo; cases hgo
          | ok nres =>
            rw [hn] at hgo; dsimp only at hgo
            obtain ⟨nodeW, uses0⟩ := nres
            cases ho : checkOutsGo budget (inputGrades.map (·.width)).toArray nodeW outs uses0 with
            | error e => rw [ho] at hgo; cases hgo
            | ok ores =>
              rw [ho] at hgo; dsimp only at hgo
              obtain ⟨outW, uses⟩ := ores
              cases hu : checkInUsesGo 0 (inputGrades.zip uses.inp.toList) with
              | error e => rw [hu] at hgo; cases hgo
              | ok _ =>
                rw [hu] at hgo
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hgo
                obtain ⟨rfl, _⟩ := hgo
                intro c hc
                simp only [List.mem_map] at hc
                obtain ⟨w, hw, rfl⟩ := hc
                exact checkOutsGo_within budget _ _ outs uses0 uses outW ho w hw

private def coeffErrOf {α : Type} : Except CoeffectError α → Option CoeffectError
  | .ok _ => none
  | .error e => some e

/-! ## 7. Examples -/

/-- `x + mask`. -/
private def hgAffineOk : Hg :=
  { wires := [.field, .field, .field],
    ops := [.add],
    sOffsets := [0, 2], sWires := [0, 1],
    tOffsets := [0, 1], tWires := [2],
    inputs := [0, 1], outputs := [2], params := [] }

/-- `(x + mask) + mask`. -/
private def hgAffineReuse : Hg :=
  { wires := [.field, .field, .field, .field],
    ops := [.add, .add],
    sOffsets := [0, 2, 4], sWires := [0, 1, 2, 1],
    tOffsets := [0, 1, 2], tWires := [2, 3],
    inputs := [0, 1], outputs := [3], params := [] }

/-- `mask * mask`. -/
private def hgSelfMul : Hg :=
  { wires := [.field, .field],
    ops := [.mul],
    sOffsets := [0, 2], sWires := [0, 0],
    tOffsets := [0, 1], tWires := [1],
    inputs := [0], outputs := [1], params := [] }

/-- `a * b`. -/
private def hgMul : Hg :=
  { wires := [.field, .field, .field],
    ops := [.mul],
    sOffsets := [0, 2], sWires := [0, 1],
    tOffsets := [0, 1], tWires := [2],
    inputs := [0, 1], outputs := [2], params := [] }

/-- An affine input is accepted when read once and refused when read twice, also by one edge. -/
example :
    coeffErrOf (checkHgCoeffects hgAffineOk [Coeffect.unrestricted 16, Coeffect.affine 16] 59) = none ∧
    coeffErrOf (checkHgCoeffects hgAffineReuse [Coeffect.unrestricted 16, Coeffect.affine 16] 59) =
      some (.affineReuse 1 2) ∧
    coeffErrOf (checkHgCoeffects hgSelfMul [Coeffect.affine 16] 59) =
      some (.affineReuse 0 2) := by
  decide +kernel

/-- A product of two 32-bit wires exceeds 59 bits; one of two 28-bit wires does not. -/
example :
    coeffErrOf (checkHgCoeffects hgMul [Coeffect.unrestricted 32, Coeffect.unrestricted 32] 59) =
      some (.budgetExceeded 2 (.finite 64) 59) ∧
    coeffErrOf (checkHgCoeffects hgMul [Coeffect.unrestricted 28, Coeffect.unrestricted 28] 59) = none := by
  decide +kernel

/-- A conditional whose arms each read input 2 once. -/
private def rGammaAffineOk : Region :=
  .mk [.word, .word, .word]
    [.gamma (.inp 0) [.inp 1, .inp 2]
      (.mk [.word, .word] [.word (.bin .add) (.inp 0) (.inp 1)] [.out 0 0])
      (.mk [.word, .word] [.word (.bin .xor) (.inp 0) (.inp 1)] [.out 0 0])]
    [.out 0 0]

/-- The same with one arm reading it twice. -/
private def rGammaAffineReuse : Region :=
  .mk [.word, .word, .word]
    [.gamma (.inp 0) [.inp 1, .inp 2]
      (.mk [.word, .word]
        [.word (.bin .add) (.inp 0) (.inp 1), .word (.bin .add) (.out 0 0) (.inp 1)]
        [.out 1 0])
      (.mk [.word, .word] [.word (.bin .xor) (.inp 0) (.inp 1)] [.out 0 0])]
    [.out 0 0]

/-- A loop of `trip` steps, each reading its second variable once. -/
private def rThetaAffine (trip : Nat) : Region :=
  .mk [.word, .word]
    [.theta trip [.inp 0, .inp 1]
      (.mk [.word, .word] [.word (.bin .add) (.inp 0) (.inp 1), .const 0] [.out 0 0, .out 1 0])]
    [.out 0 0]

/-- Reads in different arms count once, reads in one arm or in two steps of a loop add up. -/
example :
    coeffErrOf (checkRegionCoeffects rGammaAffineOk
        [Coeffect.unrestricted 1, Coeffect.unrestricted 16, Coeffect.affine 16] 59) = none ∧
    coeffErrOf (checkRegionCoeffects rGammaAffineReuse
        [Coeffect.unrestricted 1, Coeffect.unrestricted 16, Coeffect.affine 16] 59) =
      some (.affineReuse 2 2) ∧
    coeffErrOf (checkRegionCoeffects (rThetaAffine 1)
        [Coeffect.unrestricted 16, Coeffect.affine 16] 59) = none ∧
    coeffErrOf (checkRegionCoeffects (rThetaAffine 2)
        [Coeffect.unrestricted 16, Coeffect.affine 16] 59) =
      some (.affineReuse 1 2) := by
  decide +kernel

#assert_std_axioms checkHgCoeffects_sound checkRegionCoeffects_sound wordOutWidth_sound
  shiftOutWidth_sound edgeWidth_scale_sound

end Dsig.Compiler.Coeffects
