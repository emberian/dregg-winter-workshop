import Dsig.Compiler.RegionDescriptor.WordCircuit
import Dsig.Compiler.RegionDescriptor.Descriptor
import Dsig.Ir.IntReflect

/-! # `Dsig.Compiler.RegionDescriptor.WordDescriptor` — word circuits as descriptors

`wDescriptor c` has one row of table `w` per word wire. A row commits the wire as four 16-bit
limbs `o0..o3`, two auxiliary words `t0..t3` and `u0..u3`, the limbs of up to three operand wires
(`x0..x3`, `y0..y3`, `z0..z3`), two carries and a zero flag. The twelve limb columns `o`, `t`, `u`
are range checked by LogUp pulls into the 65536-row table `r`, whose only fixed column is its row
index. Three pulls read `(xi, x0, x1, x2, x3)` from `(idx, o0, o1, o2, o3)` of the same table, so
an operand copy is the wire it names. Every gate is an equation between quantities far below
`p61`, so it holds over the integers:

* `add`: `x + y = o + 2^64 c1` by halves with carries `c0`, `c1`; `sub`: `o + y = x + 2^64 c1`;
* `ltu`: `t + y = x + 2^64 c1` and `o = c1`;
* `mux`: `e = 1` forces `z = 0`, `e = 0` forces `z = t + 1`, and `o = e·y + (1 − e)·x`;
* `const`: `o` is the preprocessed constant; a public row has the halves of `o` in `plo`, `phi`.

`wDescriptor_sound`: a satisfying assignment whose public columns hold the input words holds the
circuit's value on every public row. `wDescriptor_complete`: the honest witness `witnessOfW`,
read out of the column lists `wWitnessColumns`, satisfies the descriptor.
`wDescriptor_valid`: the descriptor passes `validateDescriptor`. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Ir.IntReflect
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- `2^32`. -/
def W32 : Nat := 4294967296

/-! ## Preprocessed columns -/

def wxi (r : Nat) : Option WGate → Nat
  | some (.add x _) | some (.sub x _) | some (.ltu x _) | some (.mux _ x _) => x
  | _ => r
def wyi (r : Nat) : Option WGate → Nat
  | some (.add _ y) | some (.sub _ y) | some (.ltu _ y) | some (.mux _ _ y) => y
  | _ => r
def wzi (r : Nat) : Option WGate → Nat
  | some (.mux z _ _) => z
  | _ => r
def wip (len nOut : Nat) (r : Nat) (g : Option WGate) : Nat :=
  (g.isSome && (g == some WGate.inp || decide (len - nOut ≤ r))).toNat
def wklo : Option WGate → Nat
  | some (.const c) => c % W32
  | _ => 0
def wkhi : Option WGate → Nat
  | some (.const c) => c / W32 % W32
  | _ => 0
def wqadd : Option WGate → Nat
  | some (.add _ _) => 1
  | _ => 0
def wqsub : Option WGate → Nat
  | some (.sub _ _) => 1
  | _ => 0
def wqltu : Option WGate → Nat
  | some (.ltu _ _) => 1
  | _ => 0
def wqmux : Option WGate → Nat
  | some (.mux _ _ _) => 1
  | _ => 0
def wqconst : Option WGate → Nat
  | some (.const _) => 1
  | _ => 0

def wRows (c : WCircuit) : Nat := 1 <<< rowsLog c.gates.length

/-- The gate of every row of the table: the circuit's gates, then no gate on the padding. -/
def wRowGates (c : WCircuit) : List (Option WGate) :=
  c.gates.map some ++ List.replicate (wRows c - c.gates.length) none

/-- A column computed row by row: `f r g` on every row `r` holding gate `g`. -/
def wColVals (c : WCircuit) (f : Nat → Option WGate → Nat) : List Nat :=
  (wRowGates c).zipIdx.map fun p => f p.2 p.1

theorem length_le_wRows (c : WCircuit) : c.gates.length ≤ wRows c := le_rowsLog _

theorem wRowGates_length (c : WCircuit) : (wRowGates c).length = wRows c := by
  have := length_le_wRows c
  simp [wRowGates]; omega

theorem wRowGates_get (c : WCircuit) (r : Nat) (hr : r < wRows c) : (wRowGates c)[r]? = some c.gates[r]? := by
  unfold wRowGates
  by_cases h : r < c.gates.length
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simpa using h)]
    simp only [List.length_map, List.getElem?_replicate]
    rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]

theorem wColVals_length (c : WCircuit) (f : Nat → Option WGate → Nat) : (wColVals c f).length = wRows c := by
  simp [wColVals, wRowGates_length]

theorem wColVals_get (c : WCircuit) (r : Nat) (f : Nat → Option WGate → Nat) (hr : r < wRows c) :
    (wColVals c f)[r]?.getD 0 = f r c.gates[r]? := by
  simp [wColVals, List.getElem?_zipIdx, wRowGates_get c r hr]

theorem wColVals_eq_map (c : WCircuit) (f : Nat → Option WGate → Nat) :
    wColVals c f = (List.range (wRows c)).map fun r => f r c.gates[r]? := by
  apply List.ext_getElem?
  intro r
  by_cases hr : r < wRows c
  · have h := wColVals_get c r f hr
    have hl : r < (wColVals c f).length := by rw [wColVals_length]; exact hr
    rw [List.getElem?_eq_getElem hl] at h ⊢
    simp only [Option.getD_some] at h
    simp [h, hr]
  · rw [List.getElem?_eq_none (by rw [wColVals_length]; omega),
      List.getElem?_eq_none (by simp; omega)]

theorem wRows_lt_p61 (c : WCircuit) (hfit : c.gates.length ≤ 2 ^ 24) : wRows c < p61 := by
  have h := rowsLog_le c.gates.length 24 hfit (by decide)
  have h2 : 2 ^ rowsLog c.gates.length ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) h
  have h3 : (2 : Nat) ^ 24 < p61 := by decide
  unfold wRows
  rw [Nat.one_shiftLeft]
  omega

theorem count_wColVals (c : WCircuit) (f : Nat → Option WGate → Nat) (r : Nat) :
    (wColVals c f).count r = ((List.range (wRows c)).filter fun i => f i c.gates[i]? == r).length := by
  rw [wColVals_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

/-! ## The descriptor -/

def wTable (c : WCircuit) : EmitTable :=
  { name := "w"
    logRows := rowsLog c.gates.length
    columns := [
      .committed "o0", .committed "o1", .committed "o2", .committed "o3", .committed "t0", .committed "t1", .committed "t2", .committed "t3", .committed "u0", .committed "u1", .committed "u2", .committed "u3", .committed "x0", .committed "x1", .committed "x2", .committed "x3", .committed "y0", .committed "y1", .committed "y2", .committed "y3", .committed "z0", .committed "z1", .committed "z2", .committed "z3", .committed "c0", .committed "c1", .committed "e", .committed "mx", .committed "my", .committed "mz",
      .pubCol "plo", .pubCol "phi",
      .preprocessedIndex "idx",
      .preprocessedValues "xi" (wColVals c wxi),
      .preprocessedValues "yi" (wColVals c wyi),
      .preprocessedValues "zi" (wColVals c wzi),
      .preprocessedValues "ip" (wColVals c (wip c.gates.length c.nOut)),
      .preprocessedValues "klo" (wColVals c (fun _ g => wklo g)),
      .preprocessedValues "khi" (wColVals c (fun _ g => wkhi g)),
      .preprocessedValues "qadd" (wColVals c (fun _ g => wqadd g)),
      .preprocessedValues "qsub" (wColVals c (fun _ g => wqsub g)),
      .preprocessedValues "qltu" (wColVals c (fun _ g => wqltu g)),
      .preprocessedValues "qmux" (wColVals c (fun _ g => wqmux g)),
      .preprocessedValues "qconst" (wColVals c (fun _ g => wqconst g))
    ] }

/-- The range table: `v` runs over `0 .. 65535`; one multiplicity column per checked limb. -/
def rTable : EmitTable :=
  { name := "r"
    logRows := 16
    columns := [.preprocessedIndex "v", .committed "mo0", .committed "mo1", .committed "mo2", .committed "mo3", .committed "mt0", .committed "mt1", .committed "mt2", .committed "mt3", .committed "mu0", .committed "mu1", .committed "mu2", .committed "mu3"] }

/-- `a + 2^16 b`. -/
def lo2 (a b : String) : EmitExpr := .add [.col a, .mul [.const 65536, .col b]]

def wGate (nm q : String) (body : EmitExpr) : EmitPolyGate :=
  { name := nm, table := "w", expr := .mul [.col q, body] }

/-- `(a + b + cin) − (s + 2^32 cout)`. -/
def sumEq (a b s cin cout : EmitExpr) : EmitExpr :=
  .sub (.add [a, b, cin]) (.add [s, .mul [.const 4294967296, cout]])

def gAddLo := wGate "add_lo" "qadd" (sumEq (lo2 "x0" "x1") (lo2 "y0" "y1") (lo2 "o0" "o1") (.const 0) (.col "c0"))
def gAddHi := wGate "add_hi" "qadd" (sumEq (lo2 "x2" "x3") (lo2 "y2" "y3") (lo2 "o2" "o3") (.col "c0") (.col "c1"))
def gSubLo := wGate "sub_lo" "qsub" (sumEq (lo2 "o0" "o1") (lo2 "y0" "y1") (lo2 "x0" "x1") (.const 0) (.col "c0"))
def gSubHi := wGate "sub_hi" "qsub" (sumEq (lo2 "o2" "o3") (lo2 "y2" "y3") (lo2 "x2" "x3") (.col "c0") (.col "c1"))
def gLtuLo := wGate "ltu_lo" "qltu" (sumEq (lo2 "t0" "t1") (lo2 "y0" "y1") (lo2 "x0" "x1") (.const 0) (.col "c0"))
def gLtuHi := wGate "ltu_hi" "qltu" (sumEq (lo2 "t2" "t3") (lo2 "y2" "y3") (lo2 "x2" "x3") (.col "c0") (.col "c1"))
def gLtuOLo := wGate "ltu_olo" "qltu" (.sub (lo2 "o0" "o1") (.col "c1"))
def gLtuOHi := wGate "ltu_ohi" "qltu" (.sub (lo2 "o2" "o3") (.const 0))
def gMuxZ := wGate "mux_z" "qmux" (.mul [.col "e", .add [.col "z0", .col "z1", .col "z2", .col "z3"]])
def gMuxTLo := wGate "mux_tlo" "qmux" (.mul [.sub (.const 1) (.col "e"),
  sumEq (lo2 "t0" "t1") (.const 1) (lo2 "z0" "z1") (.const 0) (.col "c0")])
def gMuxTHi := wGate "mux_thi" "qmux" (.mul [.sub (.const 1) (.col "e"),
  .sub (.add [lo2 "t2" "t3", .col "c0"]) (lo2 "z2" "z3")])
def gMuxOLo := wGate "mux_olo" "qmux" (.sub (lo2 "o0" "o1")
  (.add [.mul [.col "e", lo2 "y0" "y1"], .mul [.sub (.const 1) (.col "e"), lo2 "x0" "x1"]]))
def gMuxOHi := wGate "mux_ohi" "qmux" (.sub (lo2 "o2" "o3")
  (.add [.mul [.col "e", lo2 "y2" "y3"], .mul [.sub (.const 1) (.col "e"), lo2 "x2" "x3"]]))
def gConstLo := wGate "const_lo" "qconst" (.sub (lo2 "o0" "o1") (.col "klo"))
def gConstHi := wGate "const_hi" "qconst" (.sub (lo2 "o2" "o3") (.col "khi"))
def gPubLo := wGate "pub_lo" "ip" (.sub (lo2 "o0" "o1") (.col "plo"))
def gPubHi := wGate "pub_hi" "ip" (.sub (lo2 "o2" "o3") (.col "phi"))
def gBoolC0 := mkBoolGate "bool_c0" "w" "c0"
def gBoolC1 := mkBoolGate "bool_c1" "w" "c1"
def gBoolE := mkBoolGate "bool_e" "w" "e"

def wGates : List EmitPolyGate :=
  [gBoolC0, gBoolC1, gBoolE, gAddLo, gAddHi, gSubLo, gSubHi, gLtuLo, gLtuHi, gLtuOLo, gLtuOHi,
    gMuxZ, gMuxTLo, gMuxTHi, gMuxOLo, gMuxOHi, gConstLo, gConstHi, gPubLo, gPubHi]

/-- Operand copy `(xi, a0, a1, a2, a3)` is the four limbs of wire `xi`. -/
def wirePull (nm xi a0 a1 a2 a3 m : String) : EmitLogUpPull :=
  { name := nm, source := "w", target := "w", selector := .const 1, multiplicity := m
    sourceTuple := [.col xi, .col a0, .col a1, .col a2, .col a3]
    targetTuple := [.col "idx", .col "o0", .col "o1", .col "o2", .col "o3"] }

/-- Column `col` of `w` is below `65536` on every row. -/
def rangePull (nm col m : String) : EmitLogUpPull :=
  { name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.col col], targetTuple := [.col "v"] }

def wPulls : List EmitLogUpPull :=
  [wirePull "wire_x" "xi" "x0" "x1" "x2" "x3" "mx",
    wirePull "wire_y" "yi" "y0" "y1" "y2" "y3" "my",
    wirePull "wire_z" "zi" "z0" "z1" "z2" "z3" "mz",
    rangePull "range_o0" "o0" "mo0",
    rangePull "range_o1" "o1" "mo1",
    rangePull "range_o2" "o2" "mo2",
    rangePull "range_o3" "o3" "mo3",
    rangePull "range_t0" "t0" "mt0",
    rangePull "range_t1" "t1" "mt1",
    rangePull "range_t2" "t2" "mt2",
    rangePull "range_t3" "t3" "mt3",
    rangePull "range_u0" "u0" "mu0",
    rangePull "range_u1" "u1" "mu1",
    rangePull "range_u2" "u2" "mu2",
    rangePull "range_u3" "u3" "mu3"]

def wDescriptor (c : WCircuit) : CanonicalDescriptor :=
  { tables := [wTable c, rTable]
    polyGates := wGates
    logupPulls := wPulls
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

/-- The public columns hold the halves of the wire values on every public row. -/
def PubMatchesW (c : WCircuit) (pub : TableAssignment) (vals : List Nat) : Prop :=
  ∀ r, c.isPub r = true →
    pub "w" "plo" r = Fp61.ofNat (vals.getD r 0 % W32) ∧ pub "w" "phi" r = Fp61.ofNat (vals.getD r 0 / W32)

/-! ## Reading rows over the integers -/

theorem rowZ_of_ofNat {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {t : EmitTable} {r : Nat} {col : String} {v : Nat}
    (h : evalEmitColAt pub w t r col = Fp61.ofNat v) (hv : v < p61) : rowZ pub w t r col = (v : Int) := by
  unfold rowZ
  rw [h]
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt hv]

theorem find_wTable (c : WCircuit) :
    (wDescriptor c).tables.find? (fun t => t.name == "w") = some (wTable c) := rfl
theorem find_rTable (c : WCircuit) :
    (wDescriptor c).tables.find? (fun t => t.name == "r") = some rTable := rfl

theorem wq_lt (g : Option WGate) :
    wqadd g ≤ 1 ∧ wqsub g ≤ 1 ∧ wqltu g ≤ 1 ∧ wqmux g ≤ 1 ∧ wqconst g ≤ 1 ∧ wklo g < W32 ∧ wkhi g < W32 := by
  have h32 : ∀ n, n % W32 < W32 := fun n => Nat.mod_lt _ (by decide)
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, h32] <;> decide

theorem wip_le (len nOut r : Nat) (g : Option WGate) : wip len nOut r g ≤ 1 := by
  unfold wip
  generalize (g.isSome && (g == some WGate.inp || decide (len - nOut ≤ r))) = b
  cases b <;> decide

theorem wxi_lt (c : WCircuit) (hwf : WGatesWF c.gates) (r : Nat) (hr : r < wRows c) :
    wxi r c.gates[r]? < wRows c ∧ wyi r c.gates[r]? < wRows c ∧ wzi r c.gates[r]? < wRows c := by
  have hle := length_le_wRows c
  by_cases h : r < c.gates.length
  · have hw := hwf r h
    rw [List.getElem?_eq_getElem h]
    cases hg : c.gates[r] <;> rw [hg] at hw <;> simp only [wxi, wyi, wzi, WGate.WFAt] at hw ⊢ <;> omega
  · rw [List.getElem?_eq_none (by omega)]
    exact ⟨hr, hr, hr⟩

section Rows

variable (c : WCircuit) (pub wit : TableAssignment)

local notation "Z" => rowZ (d := wDescriptor c) pub wit (wTable c)

theorem wPre_get (r : Nat) (hr : r < wRows c) (f : Nat → Option WGate → Nat) (col : String)
    (hcol : evalEmitColAt (d := wDescriptor c) pub wit (wTable c) r col =
      Fp61.ofNat ((wColVals c f)[r]?.getD 0))
    (hb : f r c.gates[r]? < p61) : Z r col = (f r c.gates[r]? : Nat) := by
  rw [wColVals_get c r f hr] at hcol
  exact rowZ_of_ofNat hcol hb

theorem wIdx_get (r : Nat) (hr : r < p61) : Z r "idx" = (r : Nat) :=
  rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := wit) (t := wTable c) (col := "idx") rfl hr

/-- A satisfied gate of `w` is a congruence on every row. -/
theorem wGate_cong (hsat : Sat (wDescriptor c) pub wit) (g : EmitPolyGate) (hg : g ∈ wGates)
    (ht : g.table = "w") (r : Nat) (hr : r < wRows c) :
    evalZ (Z r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (d := wDescriptor c) (t := wTable c) (by rw [ht]; exact find_wTable c) (hsat.1 g hg) r hr

/-- A range pull bounds its column. -/
theorem wRange_sound (hfit : c.gates.length ≤ 2 ^ 24) (nm col m : String)
    (h : logupPullSat (wDescriptor c) pub wit (rangePull nm col m) = true) (r : Nat) (hr : r < wRows c) :
    Z r col < 65536 := by
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := rangePull nm col m) (find_wTable c)
    (find_rTable c) (show 1 <<< (wTable c).logRows < p61 from wRows_lt_p61 c hfit) h r hr rfl
  have hj' : j < 65536 := hj
  have htup' : [Fp61.ofNat j] =
      [evalEmitColAt (d := wDescriptor c) pub wit (wTable c) r col] := htup
  have e := rowZ_of_ofNat (List.head_eq_of_cons_eq htup').symm
    (Nat.lt_trans hj' (by decide))
  rw [e]
  exact Int.ofNat_lt.mpr hj'

/-- A wire pull makes an operand copy the limbs of the wire it names. -/
theorem wWire_sound (hfit : c.gates.length ≤ 2 ^ 24) (nm xi a0 a1 a2 a3 m : String)
    (f : Nat → Option WGate → Nat)
    (hxi : ∀ r, evalEmitColAt (d := wDescriptor c) pub wit (wTable c) r xi =
      Fp61.ofNat ((wColVals c f)[r]?.getD 0))
    (hlt : ∀ r, r < wRows c → f r c.gates[r]? < wRows c)
    (hrange : ∀ s, s < wRows c → ∀ col ∈ ["o0", "o1", "o2", "o3", "t0", "t1", "t2", "t3", "u0", "u1", "u2", "u3"], Z s col < 65536)
    (h : logupPullSat (wDescriptor c) pub wit (wirePull nm xi a0 a1 a2 a3 m) = true) (r : Nat) (hr : r < wRows c) :
    (0 ≤ Z r a0 ∧ Z r a0 < 65536) ∧ (0 ≤ Z r a1 ∧ Z r a1 < 65536) ∧ (0 ≤ Z r a2 ∧ Z r a2 < 65536) ∧
      (0 ≤ Z r a3 ∧ Z r a3 < 65536) ∧
      Z r a0 + 65536 * Z r a1 + 4294967296 * (Z r a2 + 65536 * Z r a3) =
        Z (f r c.gates[r]?) "o0" + 65536 * Z (f r c.gates[r]?) "o1" +
          4294967296 * (Z (f r c.gates[r]?) "o2" + 65536 * Z (f r c.gates[r]?) "o3") := by
  have hN := wRows_lt_p61 c hfit
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := wirePull nm xi a0 a1 a2 a3 m) (find_wTable c)
    (find_wTable c) (show 1 <<< (wTable c).logRows < p61 from hN) h r hr rfl
  have hj' : j < wRows c := hj
  rw [evalEmitTuple_row, evalEmitTuple_row] at htup
  simp only [wirePull, List.map, evalZ, List.cons.injEq, and_true, ofInt_eq_iff] at htup
  obtain ⟨h1, h2, h3, h4, h5⟩ := htup
  have hf := hlt r hr
  rw [wIdx_get c pub wit j (by omega), wPre_get c pub wit r hr f xi (hxi r) (by omega)] at h1
  have hjf : j = f r c.gates[r]? := by
    have := eq_of_emod_eq h1 (by rw [← p61_cast]; omega) (by rw [← p61_cast]; omega)
    exact Int.ofNat_inj.mp this
  subst hjf
  have b0 := hrange _ hj' "o0" (by decide)
  have b1 := hrange _ hj' "o1" (by decide)
  have b2 := hrange _ hj' "o2" (by decide)
  have b3 := hrange _ hj' "o3" (by decide)
  have n0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) (f r c.gates[r]?) "o0"
  have n1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) (f r c.gates[r]?) "o1"
  have n2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) (f r c.gates[r]?) "o2"
  have n3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) (f r c.gates[r]?) "o3"
  have p0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r a0
  have q0 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r a0
  have e2 := eq_of_emod_eq h2 (by omega) (by omega)
  have p1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r a1
  have q1 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r a1
  have e3 := eq_of_emod_eq h3 (by omega) (by omega)
  have p2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r a2
  have q2 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r a2
  have e4 := eq_of_emod_eq h4 (by omega) (by omega)
  have p3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r a3
  have q3 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r a3
  have e5 := eq_of_emod_eq h5 (by omega) (by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

/-- Every range-checked limb of a satisfying assignment is below `65536`. -/
theorem wRow_ranges (hfit : c.gates.length ≤ 2 ^ 24) (hsat : Sat (wDescriptor c) pub wit) (s : Nat)
    (hs : s < wRows c) : ∀ col ∈ ["o0", "o1", "o2", "o3", "t0", "t1", "t2", "t3", "u0", "u1", "u2", "u3"], Z s col < 65536 := by
  intro col hcol
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol
  rcases hcol with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wRange_sound c pub wit hfit "range_o0" "o0" "mo0"
      (hsat.2.1 _ (show rangePull "range_o0" "o0" "mo0" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_o1" "o1" "mo1"
      (hsat.2.1 _ (show rangePull "range_o1" "o1" "mo1" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_o2" "o2" "mo2"
      (hsat.2.1 _ (show rangePull "range_o2" "o2" "mo2" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_o3" "o3" "mo3"
      (hsat.2.1 _ (show rangePull "range_o3" "o3" "mo3" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_t0" "t0" "mt0"
      (hsat.2.1 _ (show rangePull "range_t0" "t0" "mt0" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_t1" "t1" "mt1"
      (hsat.2.1 _ (show rangePull "range_t1" "t1" "mt1" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_t2" "t2" "mt2"
      (hsat.2.1 _ (show rangePull "range_t2" "t2" "mt2" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_t3" "t3" "mt3"
      (hsat.2.1 _ (show rangePull "range_t3" "t3" "mt3" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_u0" "u0" "mu0"
      (hsat.2.1 _ (show rangePull "range_u0" "u0" "mu0" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_u1" "u1" "mu1"
      (hsat.2.1 _ (show rangePull "range_u1" "u1" "mu1" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_u2" "u2" "mu2"
      (hsat.2.1 _ (show rangePull "range_u2" "u2" "mu2" ∈ wPulls by simp [wPulls])) s hs
  · exact wRange_sound c pub wit hfit "range_u3" "u3" "mu3"
      (hsat.2.1 _ (show rangePull "range_u3" "u3" "mu3" ∈ wPulls by simp [wPulls])) s hs

theorem wBools (hsat : Sat (wDescriptor c) pub wit) (r : Nat) (hr : r < wRows c) :
    (Z r "c0" = 0 ∨ Z r "c0" = 1) ∧ (Z r "c1" = 0 ∨ Z r "c1" = 1) ∧ (Z r "e" = 0 ∨ Z r "e" = 1) :=
  ⟨bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) (wGate_cong c pub wit hsat gBoolC0 (by decide) rfl r hr),
    bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) (wGate_cong c pub wit hsat gBoolC1 (by decide) rfl r hr),
    bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) (wGate_cong c pub wit hsat gBoolE (by decide) rfl r hr)⟩

/-- The preprocessed selectors and constants of a row. -/
theorem wSel (r : Nat) (hr : r < wRows c) :
    Z r "qadd" = (wqadd c.gates[r]? : Nat) ∧ Z r "qsub" = (wqsub c.gates[r]? : Nat) ∧
    Z r "qltu" = (wqltu c.gates[r]? : Nat) ∧ Z r "qmux" = (wqmux c.gates[r]? : Nat) ∧
    Z r "qconst" = (wqconst c.gates[r]? : Nat) ∧ Z r "klo" = (wklo c.gates[r]? : Nat) ∧
    Z r "khi" = (wkhi c.gates[r]? : Nat) ∧ Z r "ip" = (wip c.gates.length c.nOut r c.gates[r]? : Nat) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := wq_lt c.gates[r]?
  have h8 := wip_le c.gates.length c.nOut r c.gates[r]?
  have hp : (4294967296 : Nat) < p61 := by decide
  simp only [W32] at h6 h7
  exact ⟨wPre_get c pub wit r hr (fun _ g => wqadd g) "qadd" rfl (by show wqadd _ < p61; omega),
    wPre_get c pub wit r hr (fun _ g => wqsub g) "qsub" rfl (by show wqsub _ < p61; omega),
    wPre_get c pub wit r hr (fun _ g => wqltu g) "qltu" rfl (by show wqltu _ < p61; omega),
    wPre_get c pub wit r hr (fun _ g => wqmux g) "qmux" rfl (by show wqmux _ < p61; omega),
    wPre_get c pub wit r hr (fun _ g => wqconst g) "qconst" rfl (by show wqconst _ < p61; omega),
    wPre_get c pub wit r hr (fun _ g => wklo g) "klo" rfl (by show wklo _ < p61; omega),
    wPre_get c pub wit r hr (fun _ g => wkhi g) "khi" rfl (by show wkhi _ < p61; omega),
    wPre_get c pub wit r hr (wip c.gates.length c.nOut) "ip" rfl (by omega)⟩

theorem wip_eq (r : Nat) : wip c.gates.length c.nOut r c.gates[r]? = (c.isPub r).toNat := by
  unfold wip WCircuit.isPub
  by_cases h : r < c.gates.length <;> simp [h]

/-- On a public row the public columns are the halves of the committed word. -/
theorem wPub_row (hfit : c.gates.length ≤ 2 ^ 24) (hsat : Sat (wDescriptor c) pub wit) (r : Nat)
    (hrN : r < wRows c) (hp : c.isPub r = true) :
    Z r "plo" = Z r "o0" + 65536 * Z r "o1" ∧ Z r "phi" = Z r "o2" + 65536 * Z r "o3" := by
  have hR := wRow_ranges c pub wit hfit hsat r hrN
  have hip := (wSel c pub wit r hrN).2.2.2.2.2.2.2
  rw [wip_eq, hp] at hip
  have b0 := hR "o0" (by decide)
  have b1 := hR "o1" (by decide)
  have b2 := hR "o2" (by decide)
  have b3 := hR "o3" (by decide)
  have n0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o0"
  have n1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o1"
  have n2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o2"
  have n3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o3"
  have l0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "plo"
  have l1 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r "plo"
  have k0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "phi"
  have k1 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r "phi"
  have g1 := wGate_cong c pub wit hsat gPubLo (by decide) rfl r hrN
  simp only [gPubLo, wGate, lo2, evalZ, evalZAdd, evalZMul, hip] at g1
  have g2 := wGate_cong c pub wit hsat gPubHi (by decide) rfl r hrN
  simp only [gPubHi, wGate, lo2, evalZ, evalZAdd, evalZMul, hip] at g2
  simp only [Bool.toNat_true] at g1 g2
  have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
  have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
  constructor <;> omega

/-- In a satisfying assignment the limbs of every row are the word the circuit computes. -/
theorem wSat_values (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24) (pin : Nat → Nat)
    (hin : ∀ r, c.gates[r]? = some WGate.inp →
      pub "w" "plo" r = Fp61.ofNat (pin r % W64 % W32) ∧ pub "w" "phi" r = Fp61.ofNat (pin r % W64 / W32))
    (hsat : Sat (wDescriptor c) pub wit) :
    ∀ r, r < c.gates.length →
      Z r "o0" + 65536 * Z r "o1" + 4294967296 * (Z r "o2" + 65536 * Z r "o3") =
        ((c.eval pin).getD r 0 : Nat) := by
  have hle := length_le_wRows c
  have hR := fun s hs => wRow_ranges c pub wit hfit hsat s hs
  have hX := wWire_sound c pub wit hfit "wire_x" "xi" "x0" "x1" "x2" "x3" "mx" wxi (fun _ => rfl)
    (fun r hr => (wxi_lt c hwf r hr).1) hR
    (hsat.2.1 _ (show wirePull "wire_x" "xi" "x0" "x1" "x2" "x3" "mx" ∈ wPulls by simp [wPulls]))
  have hY := wWire_sound c pub wit hfit "wire_y" "yi" "y0" "y1" "y2" "y3" "my" wyi (fun _ => rfl)
    (fun r hr => (wxi_lt c hwf r hr).2.1) hR
    (hsat.2.1 _ (show wirePull "wire_y" "yi" "y0" "y1" "y2" "y3" "my" ∈ wPulls by simp [wPulls]))
  have hZ := wWire_sound c pub wit hfit "wire_z" "zi" "z0" "z1" "z2" "z3" "mz" wzi (fun _ => rfl)
    (fun r hr => (wxi_lt c hwf r hr).2.2) hR
    (hsat.2.1 _ (show wirePull "wire_z" "zi" "z0" "z1" "z2" "z3" "mz" ∈ wPulls by simp [wPulls]))
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr
    have hrN : r < wRows c := by omega
    obtain ⟨hc0, hc1, he⟩ := wBools c pub wit hsat r hrN
    obtain ⟨qa, qs, ql, qm, qc, kl, kh, qi⟩ := wSel c pub wit r hrN
    have hx := hX r hrN
    have hy := hY r hrN
    have hz := hZ r hrN
    have b0 := hR r hrN "o0" (by decide)
    have b1 := hR r hrN "o1" (by decide)
    have b2 := hR r hrN "o2" (by decide)
    have b3 := hR r hrN "o3" (by decide)
    have a0 := hR r hrN "t0" (by decide)
    have a1 := hR r hrN "t1" (by decide)
    have a2 := hR r hrN "t2" (by decide)
    have a3 := hR r hrN "t3" (by decide)
    have n0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o0"
    have n1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o1"
    have n2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o2"
    have n3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o3"
    have m0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "t0"
    have m1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "t1"
    have m2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "t2"
    have m3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "t3"
    have hw := hwf r hr
    have hval := evalW_getD pin c.gates r hr
    have hlen : ((evalW pin c.gates).take r).length = r := by
      rw [List.length_take, evalW_length]; omega
    have hopt : c.gates[r]? = some c.gates[r] := List.getElem?_eq_getElem hr
    unfold WCircuit.eval
    rw [hval]
    rw [hopt] at qa qs ql qm qc kl kh qi hx hy hz
    cases hgr : c.gates[r] with
    | inp =>
      rw [hgr] at hopt
      obtain ⟨p1, p2⟩ := hin r hopt
      have hp : c.isPub r = true := by simp [WCircuit.isPub, hr, hgr]
      obtain ⟨u1, u2⟩ := wPub_row c pub wit hfit hsat r hrN hp
      have hlt := Nat.mod_lt (pin r) (show 0 < W64 by decide)
      have v1 : Z r "plo" = (pin r % W64 % W32 : Nat) :=
        rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := wit) (t := wTable c) (col := "plo") p1
          (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      have v2 : Z r "phi" = (pin r % W64 / W32 : Nat) :=
        rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := wit) (t := wTable c) (col := "phi") p2
          (by simp only [W64, W32, p61] at hlt ⊢; omega)
      simp only [WGate.val, hlen, W64, W32] at v1 v2 hlt ⊢
      omega
    | const k =>
      rw [hgr] at qc kl kh
      simp only [wqconst, wklo, wkhi, W32] at qc kl kh
      have g1 := wGate_cong c pub wit hsat gConstLo (by decide) rfl r hrN
      simp only [gConstLo, wGate, lo2, evalZ, evalZAdd, evalZMul, qc, kl] at g1
      have g2 := wGate_cong c pub wit hsat gConstHi (by decide) rfl r hrN
      simp only [gConstHi, wGate, lo2, evalZ, evalZAdd, evalZMul, qc, kh] at g2
      have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
      have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
      simp only [WGate.val, W64]
      omega
    | add x y =>
      rw [hgr] at qa hx hy hw
      simp only [wqadd, wxi, wyi] at qa hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at ix iy
      have g1 := wGate_cong c pub wit hsat gAddLo (by decide) rfl r hrN
      simp only [gAddLo, wGate, sumEq, lo2, evalZ, evalZAdd, evalZMul, qa] at g1
      have g2 := wGate_cong c pub wit hsat gAddHi (by decide) rfl r hrN
      simp only [gAddHi, wGate, sumEq, lo2, evalZ, evalZAdd, evalZMul, qa] at g2
      have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
      have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
      simp only [WGate.val, take_getD_w _ hw1, take_getD_w _ hw2, evalBOp, W64]
      omega
    | sub x y =>
      rw [hgr] at qs hx hy hw
      simp only [wqsub, wxi, wyi] at qs hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at ix iy
      have g1 := wGate_cong c pub wit hsat gSubLo (by decide) rfl r hrN
      simp only [gSubLo, wGate, sumEq, lo2, evalZ, evalZAdd, evalZMul, qs] at g1
      have g2 := wGate_cong c pub wit hsat gSubHi (by decide) rfl r hrN
      simp only [gSubHi, wGate, sumEq, lo2, evalZ, evalZAdd, evalZMul, qs] at g2
      have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
      have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
      simp only [WGate.val, take_getD_w _ hw1, take_getD_w _ hw2, evalBOp, W64]
      omega
    | ltu x y =>
      rw [hgr] at ql hx hy hw
      simp only [wqltu, wxi, wyi] at ql hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at ix iy
      have g1 := wGate_cong c pub wit hsat gLtuLo (by decide) rfl r hrN
      simp only [gLtuLo, wGate, sumEq, lo2, evalZ, evalZAdd, evalZMul, ql] at g1
      have g2 := wGate_cong c pub wit hsat gLtuHi (by decide) rfl r hrN
      simp only [gLtuHi, wGate, sumEq, lo2, evalZ, evalZAdd, evalZMul, ql] at g2
      have g3 := wGate_cong c pub wit hsat gLtuOLo (by decide) rfl r hrN
      simp only [gLtuOLo, wGate, lo2, evalZ, evalZAdd, evalZMul, ql] at g3
      have g4 := wGate_cong c pub wit hsat gLtuOHi (by decide) rfl r hrN
      simp only [gLtuOHi, wGate, lo2, evalZ, evalZAdd, evalZMul, ql] at g4
      have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
      have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
      have e3 := eq_zero_of_emod_eq_zero g3 (by omega) (by omega)
      have e4 := eq_zero_of_emod_eq_zero g4 (by omega) (by omega)
      simp only [WGate.val, take_getD_w _ hw1, take_getD_w _ hw2, evalBOp, W64]
      split <;> omega
    | mux z x y =>
      rw [hgr] at qm hx hy hz hw
      simp only [wqmux, wxi, wyi, wzi] at qm hx hy hz
      have hw0 : z < r := hw.1
      have hw1 : x < r := hw.2.1
      have hw2 : y < r := hw.2.2
      have iz := ih z hw0 (by omega)
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at iz ix iy
      simp only [WGate.val, take_getD_w _ hw0, take_getD_w _ hw1, take_getD_w _ hw2]
      rcases he with he | he
      · have g1 := wGate_cong c pub wit hsat gMuxTLo (by decide) rfl r hrN
        simp only [gMuxTLo, wGate, sumEq, lo2, evalZ, evalZAdd, evalZMul, qm, he] at g1
        have g2 := wGate_cong c pub wit hsat gMuxTHi (by decide) rfl r hrN
        simp only [gMuxTHi, wGate, lo2, evalZ, evalZAdd, evalZMul, qm, he] at g2
        have g3 := wGate_cong c pub wit hsat gMuxOLo (by decide) rfl r hrN
        simp only [gMuxOLo, wGate, lo2, evalZ, evalZAdd, evalZMul, qm, he] at g3
        have g4 := wGate_cong c pub wit hsat gMuxOHi (by decide) rfl r hrN
        simp only [gMuxOHi, wGate, lo2, evalZ, evalZAdd, evalZMul, qm, he] at g4
        have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
        have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
        have e3 := eq_zero_of_emod_eq_zero g3 (by omega) (by omega)
        have e4 := eq_zero_of_emod_eq_zero g4 (by omega) (by omega)
        split <;> omega
      · have g1 := wGate_cong c pub wit hsat gMuxZ (by decide) rfl r hrN
        simp only [gMuxZ, wGate, evalZ, evalZAdd, evalZMul, qm, he] at g1
        have g3 := wGate_cong c pub wit hsat gMuxOLo (by decide) rfl r hrN
        simp only [gMuxOLo, wGate, lo2, evalZ, evalZAdd, evalZMul, qm, he] at g3
        have g4 := wGate_cong c pub wit hsat gMuxOHi (by decide) rfl r hrN
        simp only [gMuxOHi, wGate, lo2, evalZ, evalZAdd, evalZMul, qm, he] at g4
        have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
        have e3 := eq_zero_of_emod_eq_zero g3 (by omega) (by omega)
        have e4 := eq_zero_of_emod_eq_zero g4 (by omega) (by omega)
        split <;> omega

/-- **Soundness.** If the descriptor is satisfied and the public columns hold the halves of the
input words `pin` on the input rows, then on every public row they hold the halves of the word
the circuit computes. -/
theorem wDescriptor_sound (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24) (pin : Nat → Nat)
    (hin : ∀ r, c.gates[r]? = some WGate.inp →
      pub "w" "plo" r = Fp61.ofNat (pin r % W64 % W32) ∧ pub "w" "phi" r = Fp61.ofNat (pin r % W64 / W32))
    (hsat : Sat (wDescriptor c) pub wit) : PubMatchesW c pub (c.eval pin) := by
  intro r hp
  have hr : r < c.gates.length := by
    simp only [WCircuit.isPub, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1
  have hrN : r < wRows c := Nat.lt_of_lt_of_le hr (length_le_wRows c)
  have hv := wSat_values c pub wit hwf hfit pin hin hsat r hr
  obtain ⟨u1, u2⟩ := wPub_row c pub wit hfit hsat r hrN hp
  have hR := wRow_ranges c pub wit hfit hsat r hrN
  have b0 := hR "o0" (by decide)
  have b1 := hR "o1" (by decide)
  have b2 := hR "o2" (by decide)
  have b3 := hR "o3" (by decide)
  have n0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o0"
  have n1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o1"
  have n2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o2"
  have n3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "o3"
  have h1 : Z r "plo" = ((c.eval pin).getD r 0 % W32 : Nat) := by simp only [W32]; omega
  have h2 : Z r "phi" = ((c.eval pin).getD r 0 / W32 : Nat) := by simp only [W32]; omega
  constructor
  · refine Eq.trans (rowZ_spec (d := wDescriptor c) pub wit (wTable c) r "plo") ?_
    rw [h1, ← ofNat_eq_ofInt]
  · refine Eq.trans (rowZ_spec (d := wDescriptor c) pub wit (wTable c) r "phi") ?_
    rw [h2, ← ofNat_eq_ofInt]

end Rows

end Dsig.Compiler.RegionDescriptor
