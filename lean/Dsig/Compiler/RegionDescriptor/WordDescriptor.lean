import Dsig.Compiler.RegionDescriptor.WordCircuit
import Dsig.Compiler.RegionDescriptor.WordBits
import Dsig.Compiler.RegionDescriptor.Descriptor
import Dsig.Ir.IntReflect

/-! # `Dsig.Compiler.RegionDescriptor.WordDescriptor` — word circuits as descriptors

`wDescriptor c` has one row of table `w` per word wire. A row commits the wire as four 16-bit
limbs `o0..o3`, auxiliary words `t0..t3`, `u0..u3` and `v0 v1`, the limbs of up to three operand
wires (`x0..x3`, `y0..y3`, `z0..z3`), two carries `c0 c1`, a flag `e`, and for the bitwise
operations the low bytes `xb_k`, `yb_k` of the limbs of `x` and `y` and the `and` `a_(2k)`,
`a_(2k+1)` of each byte pair. Range pulls into the 65536-row table `r` bound the `o`, `t`, `u`,
`v` limbs below `2^16`; scaled pulls (`16 · col` in range) bound the high carry limbs `u1 u3 v1`
below `2^12`. Three pulls read `(xi, x0, x1, x2, x3)` from `(idx, o0, o1, o2, o3)` of `w`, so an
operand copy is the wire it names. Table `r` also carries sixteen committed bits `b0..b15` with
booleanity gates and their byte `and` `an`; eight byte lookups read `(xb, yb, a)` and
`(x − xb, y − yb, a)` against `(lo8, hi8, an)` and `(2^8 lo8, 2^8 hi8, an)`.

Every gate is an equation between quantities below `p61`, so it holds over the integers:

* `add`: `x + y = o + 2^64 c1` by halves with carries `c0`, `c1`; `sub`: `o + y = x + 2^64 c1`;
* `ltu`: `t + y = x + 2^64 c1` and `o = c1`;
* `mul`: `P0 = o_lo + 2^32 K1`, `P1 + K1 = o_hi + 2^32 K2` with the partial products `P_i` of the
  limbs and carries `K1 = u0 + 2^16 u1`, `K2 = u2 + 2^16 u3` below `2^28`, so `o = x·y mod 2^64`;
  `mulh`: the same with `t` as the low word, then `P2 + K2 = o_lo + 2^32 K3`, `P3 + K3 = o_hi`, so
  `x·y = t + 2^64 o`;
* `and`, `or`, `xor`: by halves, `o = A`, `o + A = x + y`, `o + 2A = x + y` where `A` is the
  `and` of `x` and `y` assembled from the byte lookups;
* `mux`: `e = 1` forces `z = 0`, `e = 0` forces `z = t + 1`, and `o = e·y + (1 − e)·x`;
* `const`: `o` is the preprocessed constant; a public row has the halves of `o` in `plo`, `phi`.

`wDescriptor_sound`: a satisfying assignment whose public columns hold the input words holds the
circuit's value on every public row. -/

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
  | some (.add x _) | some (.sub x _) | some (.ltu x _) | some (.mul x _) | some (.mulh x _) | some (.and x _) | some (.or x _) | some (.xor x _) | some (.mux _ x _) => x
  | _ => r
def wyi (r : Nat) : Option WGate → Nat
  | some (.add _ y) | some (.sub _ y) | some (.ltu _ y) | some (.mul _ y) | some (.mulh _ y) | some (.and _ y) | some (.or _ y) | some (.xor _ y) | some (.mux _ _ y) => y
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
def wqmul : Option WGate → Nat
  | some (.mul _ _) => 1
  | _ => 0
def wqmulh : Option WGate → Nat
  | some (.mulh _ _) => 1
  | _ => 0
def wqand : Option WGate → Nat
  | some (.and _ _) => 1
  | _ => 0
def wqor : Option WGate → Nat
  | some (.or _ _) => 1
  | _ => 0
def wqxor : Option WGate → Nat
  | some (.xor _ _) => 1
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

/-- The committed data columns of `w`: the limbs of the wire and of the auxiliary words `t`,
`u` and `v0 v1`, the limbs of the three operand copies, two carries and a flag, the low bytes of
the operand limbs of `x` and `y`, and the `and` of every byte pair of `x` and `y`. -/
def wDataCols : List String :=
  ["o0", "o1", "o2", "o3", "t0", "t1", "t2", "t3", "u0", "u1", "u2", "u3", "v0", "v1", "x0", "x1", "x2", "x3", "y0", "y1", "y2", "y3", "z0", "z1", "z2", "z3", "c0", "c1", "e", "xb0", "xb1", "xb2", "xb3", "yb0", "yb1", "yb2", "yb3", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"]

/-- The range-checked columns of `w`: `(pull, column, multiplicity column of r)`. -/
def wRangeCols : List (String × String × String) :=
  [("range_o0", "o0", "mo0"), ("range_o1", "o1", "mo1"), ("range_o2", "o2", "mo2"), ("range_o3", "o3", "mo3"), ("range_t0", "t0", "mt0"), ("range_t1", "t1", "mt1"), ("range_t2", "t2", "mt2"), ("range_t3", "t3", "mt3"), ("range_u0", "u0", "mu0"), ("range_u1", "u1", "mu1"), ("range_u2", "u2", "mu2"), ("range_u3", "u3", "mu3"), ("range_v0", "v0", "mv0"), ("range_v1", "v1", "mv1")]

/-- The names of the range-checked columns. -/
def wRanged : List String := wRangeCols.map (·.2.1)

/-- The columns checked below `2^12` (through `16 · col < 2^16`): the high limbs of the carries
of a product. -/
def wScaledCols : List (String × String × String) :=
  [("scaled_u1", "u1", "su1"), ("scaled_u3", "u3", "su3"), ("scaled_v1", "v1", "sv1")]

/-- The committed bit columns of `r`. -/
def rBitCols : List String := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "b8", "b9", "b10", "b11", "b12", "b13", "b14", "b15"]

/-- The committed data columns of `r`: sixteen bits and the `and` of its two bytes. -/
def rDataCols : List String := rBitCols ++ ["an"]

/-- The multiplicity columns of the byte lookups. -/
def rAndMults : List String := ["ml0", "ml1", "ml2", "ml3", "mh0", "mh1", "mh2", "mh3"]

def wTable (c : WCircuit) : EmitTable :=
  { name := "w"
    logRows := rowsLog c.gates.length
    columns := wDataCols.map .committed ++ [.committed "mx", .committed "my", .committed "mz",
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
      .preprocessedValues "qmul" (wColVals c (fun _ g => wqmul g)),
      .preprocessedValues "qmulh" (wColVals c (fun _ g => wqmulh g)),
      .preprocessedValues "qand" (wColVals c (fun _ g => wqand g)),
      .preprocessedValues "qor" (wColVals c (fun _ g => wqor g)),
      .preprocessedValues "qxor" (wColVals c (fun _ g => wqxor g)),
      .preprocessedValues "qmux" (wColVals c (fun _ g => wqmux g)),
      .preprocessedValues "qconst" (wColVals c (fun _ g => wqconst g))
    ] }

/-- The range and byte table: `v` runs over `0 .. 65535`; the bits `b0..b15` of a byte pair and
the `and` `an` of its bytes; one multiplicity column per checked column and per byte lookup. -/
def rTable : EmitTable :=
  { name := "r"
    logRows := 16
    columns := .preprocessedIndex "v" :: (rDataCols.map .committed ++ wRangeCols.map (fun p => .committed p.2.2) ++
      wScaledCols.map (fun p => .committed p.2.2) ++ rAndMults.map .committed) }

/-- `a + 2^16 b`. -/
def lo2 (a b : String) : EmitExpr := .add [.col a, .mul [.const 65536, .col b]]

def wGate (nm q : String) (body : EmitExpr) : EmitPolyGate :=
  { name := nm, table := "w", expr := .mul [.col q, body] }

/-- `(a + b + cin) − (s + 2^32 cout)`. -/
def sumEq (a b s cin cout : EmitExpr) : EmitExpr :=
  .sub (.add [a, b, cin]) (.add [s, .mul [.const 4294967296, cout]])

/-- `p − (s + 2^32 k)`. -/
def carryEq (p s k : EmitExpr) : EmitExpr := .sub p (.add [s, .mul [.const 4294967296, k]])

/-- The partial products of the limbs of `x` and `y` by weight: `P0` has weights `1, 2^16`,
`P1` weights `2^32, 2^48`, `P2` weights `2^64, 2^80`, `P3` weight `2^96`. -/
def mulP0 : EmitExpr := .add [.mul [.col "x0", .col "y0"], .mul [.const 65536, .add [.mul [.col "x0", .col "y1"], .mul [.col "x1", .col "y0"]]]]
def mulP1 : EmitExpr := .add [.add [.mul [.col "x0", .col "y2"], .mul [.col "x1", .col "y1"], .mul [.col "x2", .col "y0"]], .mul [.const 65536, .add [.mul [.col "x0", .col "y3"], .mul [.col "x1", .col "y2"], .mul [.col "x2", .col "y1"], .mul [.col "x3", .col "y0"]]]]
def mulP2 : EmitExpr := .add [.add [.mul [.col "x1", .col "y3"], .mul [.col "x2", .col "y2"], .mul [.col "x3", .col "y1"]], .mul [.const 65536, .add [.mul [.col "x2", .col "y3"], .mul [.col "x3", .col "y2"]]]]
def mulP3 : EmitExpr := .mul [.col "x3", .col "y3"]

/-- The low and high byte of a byte pair of `r`. -/
def lo8 : EmitExpr := .add [.col "b0", .mul [.const 2, .col "b1"], .mul [.const 4, .col "b2"], .mul [.const 8, .col "b3"], .mul [.const 16, .col "b4"], .mul [.const 32, .col "b5"], .mul [.const 64, .col "b6"], .mul [.const 128, .col "b7"]]
def hi8 : EmitExpr := .add [.col "b8", .mul [.const 2, .col "b9"], .mul [.const 4, .col "b10"], .mul [.const 8, .col "b11"], .mul [.const 16, .col "b12"], .mul [.const 32, .col "b13"], .mul [.const 64, .col "b14"], .mul [.const 128, .col "b15"]]
/-- The bitwise product of the two bytes. -/
def andBits : EmitExpr := .add [.mul [.col "b0", .col "b8"], .mul [.const 2, .col "b1", .col "b9"], .mul [.const 4, .col "b2", .col "b10"], .mul [.const 8, .col "b3", .col "b11"], .mul [.const 16, .col "b4", .col "b12"], .mul [.const 32, .col "b5", .col "b13"], .mul [.const 64, .col "b6", .col "b14"], .mul [.const 128, .col "b7", .col "b15"]]

/-- `a0 + 2^8 a1 + 2^16 (a2 + 2^8 a3)`: the `and` of a half of `x` and `y`. -/
def andHalf (a0 a1 a2 a3 : String) : EmitExpr :=
  .add [.col a0, .mul [.const 256, .col a1], .mul [.const 65536, .add [.col a2, .mul [.const 256, .col a3]]]]

def gAddLo := wGate "add_lo" "qadd" (sumEq (lo2 "x0" "x1") (lo2 "y0" "y1") (lo2 "o0" "o1") (.const 0) (.col "c0"))
def gAddHi := wGate "add_hi" "qadd" (sumEq (lo2 "x2" "x3") (lo2 "y2" "y3") (lo2 "o2" "o3") (.col "c0") (.col "c1"))
def gSubLo := wGate "sub_lo" "qsub" (sumEq (lo2 "o0" "o1") (lo2 "y0" "y1") (lo2 "x0" "x1") (.const 0) (.col "c0"))
def gSubHi := wGate "sub_hi" "qsub" (sumEq (lo2 "o2" "o3") (lo2 "y2" "y3") (lo2 "x2" "x3") (.col "c0") (.col "c1"))
def gLtuLo := wGate "ltu_lo" "qltu" (sumEq (lo2 "t0" "t1") (lo2 "y0" "y1") (lo2 "x0" "x1") (.const 0) (.col "c0"))
def gLtuHi := wGate "ltu_hi" "qltu" (sumEq (lo2 "t2" "t3") (lo2 "y2" "y3") (lo2 "x2" "x3") (.col "c0") (.col "c1"))
def gLtuOLo := wGate "ltu_olo" "qltu" (.sub (lo2 "o0" "o1") (.col "c1"))
def gLtuOHi := wGate "ltu_ohi" "qltu" (.sub (lo2 "o2" "o3") (.const 0))
def gMulLo := wGate "mul_lo" "qmul" (carryEq mulP0 (lo2 "o0" "o1") (lo2 "u0" "u1"))
def gMulHi := wGate "mul_hi" "qmul" (carryEq (.add [mulP1, lo2 "u0" "u1"]) (lo2 "o2" "o3") (lo2 "u2" "u3"))
def gMulhL0 := wGate "mulh_l0" "qmulh" (carryEq mulP0 (lo2 "t0" "t1") (lo2 "u0" "u1"))
def gMulhL1 := wGate "mulh_l1" "qmulh" (carryEq (.add [mulP1, lo2 "u0" "u1"]) (lo2 "t2" "t3") (lo2 "u2" "u3"))
def gMulhH0 := wGate "mulh_h0" "qmulh" (carryEq (.add [mulP2, lo2 "u2" "u3"]) (lo2 "o0" "o1") (lo2 "v0" "v1"))
def gMulhH1 := wGate "mulh_h1" "qmulh" (.sub (.add [mulP3, lo2 "v0" "v1"]) (lo2 "o2" "o3"))
def gAndLo := wGate "and_lo" "qand" (.sub (lo2 "o0" "o1") (andHalf "a0" "a1" "a2" "a3"))
def gAndHi := wGate "and_hi" "qand" (.sub (lo2 "o2" "o3") (andHalf "a4" "a5" "a6" "a7"))
def gOrLo := wGate "or_lo" "qor"
  (.sub (.add [lo2 "o0" "o1", andHalf "a0" "a1" "a2" "a3"]) (.add [lo2 "x0" "x1", lo2 "y0" "y1"]))
def gOrHi := wGate "or_hi" "qor"
  (.sub (.add [lo2 "o2" "o3", andHalf "a4" "a5" "a6" "a7"]) (.add [lo2 "x2" "x3", lo2 "y2" "y3"]))
def gXorLo := wGate "xor_lo" "qxor"
  (.sub (.add [lo2 "o0" "o1", .mul [.const 2, andHalf "a0" "a1" "a2" "a3"]]) (.add [lo2 "x0" "x1", lo2 "y0" "y1"]))
def gXorHi := wGate "xor_hi" "qxor"
  (.sub (.add [lo2 "o2" "o3", .mul [.const 2, andHalf "a4" "a5" "a6" "a7"]]) (.add [lo2 "x2" "x3", lo2 "y2" "y3"]))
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
def gBoolB0 := mkBoolGate "bool_b0" "r" "b0"
def gBoolB1 := mkBoolGate "bool_b1" "r" "b1"
def gBoolB2 := mkBoolGate "bool_b2" "r" "b2"
def gBoolB3 := mkBoolGate "bool_b3" "r" "b3"
def gBoolB4 := mkBoolGate "bool_b4" "r" "b4"
def gBoolB5 := mkBoolGate "bool_b5" "r" "b5"
def gBoolB6 := mkBoolGate "bool_b6" "r" "b6"
def gBoolB7 := mkBoolGate "bool_b7" "r" "b7"
def gBoolB8 := mkBoolGate "bool_b8" "r" "b8"
def gBoolB9 := mkBoolGate "bool_b9" "r" "b9"
def gBoolB10 := mkBoolGate "bool_b10" "r" "b10"
def gBoolB11 := mkBoolGate "bool_b11" "r" "b11"
def gBoolB12 := mkBoolGate "bool_b12" "r" "b12"
def gBoolB13 := mkBoolGate "bool_b13" "r" "b13"
def gBoolB14 := mkBoolGate "bool_b14" "r" "b14"
def gBoolB15 := mkBoolGate "bool_b15" "r" "b15"
/-- The `and` column of `r` is the bitwise product of its two bytes. -/
def gAndBits : EmitPolyGate := { name := "and_bits", table := "r", expr := .sub (.col "an") andBits }

/-- The gates of table `w`. -/
def wGatesW : List EmitPolyGate :=
  [gBoolC0, gBoolC1, gBoolE, gAddLo, gAddHi, gSubLo, gSubHi, gLtuLo, gLtuHi, gLtuOLo, gLtuOHi,
    gMulLo, gMulHi, gMulhL0, gMulhL1, gMulhH0, gMulhH1, gAndLo, gAndHi, gOrLo, gOrHi, gXorLo, gXorHi,
    gMuxZ, gMuxTLo, gMuxTHi, gMuxOLo, gMuxOHi, gConstLo, gConstHi, gPubLo, gPubHi]

/-- The gates of table `r`. -/
def rGates : List EmitPolyGate :=
  [gBoolB0, gBoolB1, gBoolB2, gBoolB3, gBoolB4, gBoolB5, gBoolB6, gBoolB7, gBoolB8, gBoolB9, gBoolB10, gBoolB11, gBoolB12, gBoolB13, gBoolB14, gBoolB15, gAndBits]

def wGates : List EmitPolyGate := wGatesW ++ rGates

/-- Operand copy `(xi, a0, a1, a2, a3)` is the four limbs of wire `xi`. -/
def wirePull (nm xi a0 a1 a2 a3 m : String) : EmitLogUpPull :=
  { name := nm, source := "w", target := "w", selector := .const 1, multiplicity := m
    sourceTuple := [.col xi, .col a0, .col a1, .col a2, .col a3]
    targetTuple := [.col "idx", .col "o0", .col "o1", .col "o2", .col "o3"] }

/-- Column `col` of `w` is below `65536` on every row. -/
def rangePull (nm col m : String) : EmitLogUpPull :=
  { name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.col col], targetTuple := [.col "v"] }

/-- `16 · col` is below `65536` on every row. -/
def scaledPull (nm col m : String) : EmitLogUpPull :=
  { name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.mul [.const 16, .col col]], targetTuple := [.col "v"] }

/-- `(xb, yb, a)` is a byte pair and its `and`. -/
def andLoPull (nm xb yb a m : String) : EmitLogUpPull :=
  { name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.col xb, .col yb, .col a], targetTuple := [lo8, hi8, .col "an"] }

/-- `(x − xb, y − yb, a)` is `2^8` times a byte pair, and the `and` of that pair. -/
def andHiPull (nm x xb y yb a m : String) : EmitLogUpPull :=
  { name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.sub (.col x) (.col xb), .sub (.col y) (.col yb), .col a]
    targetTuple := [.mul [.const 256, lo8], .mul [.const 256, hi8], .col "an"] }

/-- The three operand copies. -/
def wWirePulls : List EmitLogUpPull :=
  [wirePull "wire_x" "xi" "x0" "x1" "x2" "x3" "mx",
    wirePull "wire_y" "yi" "y0" "y1" "y2" "y3" "my",
    wirePull "wire_z" "zi" "z0" "z1" "z2" "z3" "mz"]

/-- The byte lookups of the four limb pairs of `x` and `y`. -/
def wAndPulls : List EmitLogUpPull :=
  [andLoPull "and_l0" "xb0" "yb0" "a0" "ml0", andLoPull "and_l1" "xb1" "yb1" "a2" "ml1", andLoPull "and_l2" "xb2" "yb2" "a4" "ml2", andLoPull "and_l3" "xb3" "yb3" "a6" "ml3",
    andHiPull "and_h0" "x0" "xb0" "y0" "yb0" "a1" "mh0", andHiPull "and_h1" "x1" "xb1" "y1" "yb1" "a3" "mh1", andHiPull "and_h2" "x2" "xb2" "y2" "yb2" "a5" "mh2", andHiPull "and_h3" "x3" "xb3" "y3" "yb3" "a7" "mh3"]

def wPulls : List EmitLogUpPull :=
  wWirePulls ++ wRangeCols.map (fun p => rangePull p.1 p.2.1 p.2.2) ++
    wScaledCols.map (fun p => scaledPull p.1 p.2.1 p.2.2) ++ wAndPulls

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

theorem wpre_lt_wklo (g : Option WGate) : wklo g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wklo] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wkhi (g : Option WGate) : wkhi g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wkhi] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqadd (g : Option WGate) : wqadd g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqadd] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqsub (g : Option WGate) : wqsub g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqsub] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqltu (g : Option WGate) : wqltu g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqltu] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqmux (g : Option WGate) : wqmux g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqmux] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqconst (g : Option WGate) : wqconst g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqconst] <;> first | decide | exact Nat.mod_lt _ (by decide)

theorem wpre_lt_wqmul (g : Option WGate) : wqmul g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqmul] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqmulh (g : Option WGate) : wqmulh g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqmulh] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqand (g : Option WGate) : wqand g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqand] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqor (g : Option WGate) : wqor g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqor] <;> first | decide | exact Nat.mod_lt _ (by decide)
theorem wpre_lt_wqxor (g : Option WGate) : wqxor g < 4294967296 := by
  rcases g with _ | g
  · decide
  · cases g <;> simp only [wqxor] <;> first | decide | exact Nat.mod_lt _ (by decide)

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
local notation "R" => rowZ (d := wDescriptor c) pub wit rTable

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

/-- A satisfied gate of `r` is a congruence on every row of `r`. -/
theorem rGate_cong (hsat : Sat (wDescriptor c) pub wit) (g : EmitPolyGate) (hg : g ∈ wGates)
    (ht : g.table = "r") (j : Nat) (hj : j < 65536) :
    evalZ (R j) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (d := wDescriptor c) (t := rTable) (by rw [ht]; exact find_rTable c) (hsat.1 g hg) j hj

/-- A scaled pull bounds a range-checked column below `2^12`. -/
theorem wScaled_sound (hfit : c.gates.length ≤ 2 ^ 24) (nm col m : String)
    (h : logupPullSat (wDescriptor c) pub wit (scaledPull nm col m) = true) (r : Nat) (hr : r < wRows c)
    (hc : Z r col < 65536) : Z r col < 4096 := by
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := scaledPull nm col m) (find_wTable c)
    (find_rTable c) (show 1 <<< (wTable c).logRows < p61 from wRows_lt_p61 c hfit) h r hr rfl
  have hj' : j < 65536 := hj
  rw [evalEmitTuple_row, evalEmitTuple_row] at htup
  simp only [scaledPull, List.map, evalZ, evalZMul, List.cons.injEq, and_true, ofInt_eq_iff] at htup
  have hv : R j "v" = (j : Nat) :=
    rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := wit) (t := rTable) (col := "v") rfl
      (Nat.lt_trans hj' (by decide))
  rw [hv] at htup
  have n0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r col
  have e := eq_of_emod_eq htup (by omega) (by omega)
  omega

set_option maxHeartbeats 1000000 in
/-- A row of `r` holds two bytes and their `and`. -/
theorem rRow_and (hsat : Sat (wDescriptor c) pub wit) (j : Nat) (hj : j < 65536) :
    ∃ A B : Nat, A < 256 ∧ B < 256 ∧ evalZ (R j) lo8 = (A : Int) ∧ evalZ (R j) hi8 = (B : Int) ∧
      R j "an" = ((A &&& B : Nat) : Int) := by
  obtain ⟨n0, hn0, e0⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b0" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB0 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n1, hn1, e1⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b1" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB1 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n2, hn2, e2⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b2" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB2 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n3, hn3, e3⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b3" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB3 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n4, hn4, e4⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b4" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB4 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n5, hn5, e5⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b5" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB5 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n6, hn6, e6⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b6" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB6 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n7, hn7, e7⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b7" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB7 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n8, hn8, e8⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b8" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB8 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n9, hn9, e9⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b9" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB9 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n10, hn10, e10⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b10" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB10 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n11, hn11, e11⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b11" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB11 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n12, hn12, e12⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b12" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB12 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n13, hn13, e13⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b13" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB13 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n14, hn14, e14⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b14" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB14 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨n15, hn15, e15⟩ : ∃ n : Nat, n ≤ 1 ∧ R j "b15" = n := by
    rcases bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
      (rGate_cong c pub wit hsat gBoolB15 (by decide) rfl j hj) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  have hA := bitsVal_lt [n0, n1, n2, n3, n4, n5, n6, n7] (by simp; omega)
  have hB := bitsVal_lt [n8, n9, n10, n11, n12, n13, n14, n15] (by simp; omega)
  have hAB := and_bitsVal [n0, n1, n2, n3, n4, n5, n6, n7] [n8, n9, n10, n11, n12, n13, n14, n15] rfl (by simp; omega) (by simp; omega)
  have m0 : n0 * n8 ≤ 1 := Nat.mul_le_mul hn0 hn8
  have m1 : n1 * n9 ≤ 1 := Nat.mul_le_mul hn1 hn9
  have m2 : n2 * n10 ≤ 1 := Nat.mul_le_mul hn2 hn10
  have m3 : n3 * n11 ≤ 1 := Nat.mul_le_mul hn3 hn11
  have m4 : n4 * n12 ≤ 1 := Nat.mul_le_mul hn4 hn12
  have m5 : n5 * n13 ≤ 1 := Nat.mul_le_mul hn5 hn13
  have m6 : n6 * n14 ≤ 1 := Nat.mul_le_mul hn6 hn14
  have m7 : n7 * n15 ≤ 1 := Nat.mul_le_mul hn7 hn15
  simp only [bitsVal, List.zipWith_cons_cons, List.zipWith_nil_left, List.length_cons, List.length_nil] at hA hB hAB
  refine ⟨_, _, hA, hB, ?_, ?_, ?_⟩
  · simp only [lo8, evalZ, evalZAdd, evalZMul, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
    omega
  · simp only [hi8, evalZ, evalZAdd, evalZMul, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
    omega
  · have g := rGate_cong c pub wit hsat gAndBits (by decide) rfl j hj
    simp only [gAndBits, andBits, evalZ, evalZAdd, evalZMul, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] at g
    have a0 := rowZ_nonneg (d := wDescriptor c) pub wit rTable j "an"
    have a1 := rowZ_lt (d := wDescriptor c) pub wit rTable j "an"
    simp only [Int.mul_one, Int.add_zero, ← Int.natCast_mul] at g
    have e := eq_zero_of_emod_eq_zero g (by omega) (by omega)
    rw [hAB]
    omega

/-- A low byte lookup: `(xb, yb, a)` is a byte pair and its `and`. -/
theorem wAndLo_sound (hfit : c.gates.length ≤ 2 ^ 24) (hsat : Sat (wDescriptor c) pub wit)
    (nm xb yb a m : String) (h : logupPullSat (wDescriptor c) pub wit (andLoPull nm xb yb a m) = true)
    (r : Nat) (hr : r < wRows c) :
    ∃ A B : Nat, A < 256 ∧ B < 256 ∧ Z r xb = (A : Int) ∧ Z r yb = (B : Int) ∧
      Z r a = ((A &&& B : Nat) : Int) := by
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := andLoPull nm xb yb a m) (find_wTable c)
    (find_rTable c) (show 1 <<< (wTable c).logRows < p61 from wRows_lt_p61 c hfit) h r hr rfl
  have hj' : j < 65536 := hj
  rw [evalEmitTuple_row, evalEmitTuple_row] at htup
  simp only [andLoPull, List.map, List.cons.injEq, and_true, ofInt_eq_iff] at htup
  obtain ⟨h1, h2, h3⟩ := htup
  obtain ⟨A, B, hA, hB, eA, eB, eN⟩ := rRow_and c pub wit hsat j hj'
  simp only [evalZ] at h1 h2 h3
  rw [eA] at h1
  rw [eB] at h2
  rw [eN] at h3
  have hn : A &&& B < 256 := Nat.and_lt_two_pow A (n := 8) hB
  have x0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r xb
  have x1 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r xb
  have y0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r yb
  have y1 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r yb
  have z0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r a
  have z1 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r a
  exact ⟨A, B, hA, hB, (eq_of_emod_eq h1 (by omega) (by omega)).symm,
    (eq_of_emod_eq h2 (by omega) (by omega)).symm, (eq_of_emod_eq h3 (by omega) (by omega)).symm⟩

/-- A high byte lookup: `(x − xb, y − yb, a)` is `2^8` times a byte pair, and its `and`. -/
theorem wAndHi_sound (hfit : c.gates.length ≤ 2 ^ 24) (hsat : Sat (wDescriptor c) pub wit)
    (nm x xb y yb a m : String) (h : logupPullSat (wDescriptor c) pub wit (andHiPull nm x xb y yb a m) = true)
    (r : Nat) (hr : r < wRows c) (hx : Z r x < 65536) (hy : Z r y < 65536) (hxb : Z r xb < 256)
    (hyb : Z r yb < 256) :
    ∃ C D : Nat, C < 256 ∧ D < 256 ∧ Z r x = Z r xb + 256 * (C : Int) ∧ Z r y = Z r yb + 256 * (D : Int) ∧
      Z r a = ((C &&& D : Nat) : Int) := by
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := andHiPull nm x xb y yb a m) (find_wTable c)
    (find_rTable c) (show 1 <<< (wTable c).logRows < p61 from wRows_lt_p61 c hfit) h r hr rfl
  have hj' : j < 65536 := hj
  rw [evalEmitTuple_row, evalEmitTuple_row] at htup
  simp only [andHiPull, List.map, List.cons.injEq, and_true, ofInt_eq_iff] at htup
  obtain ⟨h1, h2, h3⟩ := htup
  obtain ⟨C, D, hC, hD, eC, eD, eN⟩ := rRow_and c pub wit hsat j hj'
  simp only [evalZ, evalZMul, Int.mul_one] at h1 h2 h3
  rw [eC] at h1
  rw [eD] at h2
  rw [eN] at h3
  have hn : C &&& D < 256 := Nat.and_lt_two_pow C (n := 8) hD
  have x0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r x
  have xb0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r xb
  have y0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r y
  have yb0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r yb
  have z0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r a
  have z1 := rowZ_lt (d := wDescriptor c) pub wit (wTable c) r a
  have f1 := eq_of_emod_eq h1 (by omega) (by omega)
  have f2 := eq_of_emod_eq h2 (by omega) (by omega)
  exact ⟨C, D, hC, hD, by omega, by omega, (eq_of_emod_eq h3 (by omega) (by omega)).symm⟩

/-- A wire pull makes an operand copy the limbs of the wire it names. -/
theorem wWire_sound (hfit : c.gates.length ≤ 2 ^ 24) (nm xi a0 a1 a2 a3 m : String)
    (f : Nat → Option WGate → Nat)
    (hxi : ∀ r, evalEmitColAt (d := wDescriptor c) pub wit (wTable c) r xi =
      Fp61.ofNat ((wColVals c f)[r]?.getD 0))
    (hlt : ∀ r, r < wRows c → f r c.gates[r]? < wRows c)
    (hrange : ∀ s, s < wRows c → ∀ col ∈ wRanged, Z s col < 65536)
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
    (hs : s < wRows c) : ∀ col ∈ wRanged, Z s col < 65536 := by
  intro col hcol
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcol
  exact wRange_sound c pub wit hfit p.1 p.2.1 p.2.2
    (hsat.2.1 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem hp))))) s hs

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

/-- The selectors of the product and bitwise rows. -/
theorem wSel2 (r : Nat) (hr : r < wRows c) :
    Z r "qmul" = (wqmul c.gates[r]? : Nat) ∧ Z r "qmulh" = (wqmulh c.gates[r]? : Nat) ∧
    Z r "qand" = (wqand c.gates[r]? : Nat) ∧ Z r "qor" = (wqor c.gates[r]? : Nat) ∧
    Z r "qxor" = (wqxor c.gates[r]? : Nat) := by
  have hp : (4294967296 : Nat) < p61 := by decide
  exact ⟨wPre_get c pub wit r hr (fun _ g => wqmul g) "qmul" rfl (Nat.lt_trans (wpre_lt_wqmul _) hp),
    wPre_get c pub wit r hr (fun _ g => wqmulh g) "qmulh" rfl (Nat.lt_trans (wpre_lt_wqmulh _) hp),
    wPre_get c pub wit r hr (fun _ g => wqand g) "qand" rfl (Nat.lt_trans (wpre_lt_wqand _) hp),
    wPre_get c pub wit r hr (fun _ g => wqor g) "qor" rfl (Nat.lt_trans (wpre_lt_wqor _) hp),
    wPre_get c pub wit r hr (fun _ g => wqxor g) "qxor" rfl (Nat.lt_trans (wpre_lt_wqxor _) hp)⟩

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

/-- The byte lookups make `a_(2k) + 2^8 a_(2k+1)` the `and` of limb `k` of `x` and `y`. -/
theorem wAndRow (hfit : c.gates.length ≤ 2 ^ 24) (hsat : Sat (wDescriptor c) pub wit) (r : Nat)
    (hr : r < wRows c)
    (hx0 : 0 ≤ Z r "x0" ∧ Z r "x0" < 65536) (hy0 : 0 ≤ Z r "y0" ∧ Z r "y0" < 65536)
    (hx1 : 0 ≤ Z r "x1" ∧ Z r "x1" < 65536) (hy1 : 0 ≤ Z r "y1" ∧ Z r "y1" < 65536)
    (hx2 : 0 ≤ Z r "x2" ∧ Z r "x2" < 65536) (hy2 : 0 ≤ Z r "y2" ∧ Z r "y2" < 65536)
    (hx3 : 0 ≤ Z r "x3" ∧ Z r "x3" < 65536) (hy3 : 0 ≤ Z r "y3" ∧ Z r "y3" < 65536) :
      Z r "a0" + 256 * Z r "a1" = (((Z r "x0").toNat &&& (Z r "y0").toNat : Nat) : Int) ∧
      Z r "a2" + 256 * Z r "a3" = (((Z r "x1").toNat &&& (Z r "y1").toNat : Nat) : Int) ∧
      Z r "a4" + 256 * Z r "a5" = (((Z r "x2").toNat &&& (Z r "y2").toNat : Nat) : Int) ∧
      Z r "a6" + 256 * Z r "a7" = (((Z r "x3").toNat &&& (Z r "y3").toNat : Nat) : Int) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨A, B, hA, hB, eA, eB, eAB⟩ := wAndLo_sound c pub wit hfit hsat "and_l0" "xb0" "yb0" "a0" "ml0"
      (hsat.2.1 _ (by simp [wDescriptor, wPulls, wAndPulls])) r hr
    obtain ⟨C, D, hC, hD, eC, eD, eCD⟩ := wAndHi_sound c pub wit hfit hsat "and_h0" "x0" "xb0" "y0" "yb0" "a1" "mh0"
      (hsat.2.1 _ (by simp [wDescriptor, wPulls, wAndPulls])) r hr (by omega) (by omega) (by omega) (by omega)
    have L := limb_and A B C D hA hB
    have h1 : (Z r "x0").toNat = A + 256 * C := by omega
    have h2 : (Z r "y0").toNat = B + 256 * D := by omega
    rw [h1, h2, L, eAB, eCD]
    simp only [Int.natCast_add, Int.natCast_mul]
    rfl
  · obtain ⟨A, B, hA, hB, eA, eB, eAB⟩ := wAndLo_sound c pub wit hfit hsat "and_l1" "xb1" "yb1" "a2" "ml1"
      (hsat.2.1 _ (by simp [wDescriptor, wPulls, wAndPulls])) r hr
    obtain ⟨C, D, hC, hD, eC, eD, eCD⟩ := wAndHi_sound c pub wit hfit hsat "and_h1" "x1" "xb1" "y1" "yb1" "a3" "mh1"
      (hsat.2.1 _ (by simp [wDescriptor, wPulls, wAndPulls])) r hr (by omega) (by omega) (by omega) (by omega)
    have L := limb_and A B C D hA hB
    have h1 : (Z r "x1").toNat = A + 256 * C := by omega
    have h2 : (Z r "y1").toNat = B + 256 * D := by omega
    rw [h1, h2, L, eAB, eCD]
    simp only [Int.natCast_add, Int.natCast_mul]
    rfl
  · obtain ⟨A, B, hA, hB, eA, eB, eAB⟩ := wAndLo_sound c pub wit hfit hsat "and_l2" "xb2" "yb2" "a4" "ml2"
      (hsat.2.1 _ (by simp [wDescriptor, wPulls, wAndPulls])) r hr
    obtain ⟨C, D, hC, hD, eC, eD, eCD⟩ := wAndHi_sound c pub wit hfit hsat "and_h2" "x2" "xb2" "y2" "yb2" "a5" "mh2"
      (hsat.2.1 _ (by simp [wDescriptor, wPulls, wAndPulls])) r hr (by omega) (by omega) (by omega) (by omega)
    have L := limb_and A B C D hA hB
    have h1 : (Z r "x2").toNat = A + 256 * C := by omega
    have h2 : (Z r "y2").toNat = B + 256 * D := by omega
    rw [h1, h2, L, eAB, eCD]
    simp only [Int.natCast_add, Int.natCast_mul]
    rfl
  · obtain ⟨A, B, hA, hB, eA, eB, eAB⟩ := wAndLo_sound c pub wit hfit hsat "and_l3" "xb3" "yb3" "a6" "ml3"
      (hsat.2.1 _ (by simp [wDescriptor, wPulls, wAndPulls])) r hr
    obtain ⟨C, D, hC, hD, eC, eD, eCD⟩ := wAndHi_sound c pub wit hfit hsat "and_h3" "x3" "xb3" "y3" "yb3" "a7" "mh3"
      (hsat.2.1 _ (by simp [wDescriptor, wPulls, wAndPulls])) r hr (by omega) (by omega) (by omega) (by omega)
    have L := limb_and A B C D hA hB
    have h1 : (Z r "x3").toNat = A + 256 * C := by omega
    have h2 : (Z r "y3").toNat = B + 256 * D := by omega
    rw [h1, h2, L, eAB, eCD]
    simp only [Int.natCast_add, Int.natCast_mul]
    rfl

theorem pair_toNat (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + 65536 * b = ((a.toNat + 65536 * b.toNat : Nat) : Int) := by
  omega

/-- Four limbs in range summing to a word, read as natural numbers. -/
theorem toNat_limbs (v : Nat) (a0 a1 a2 a3 : Int) (h0 : 0 ≤ a0 ∧ a0 < 65536) (h1 : 0 ≤ a1 ∧ a1 < 65536)
    (h2 : 0 ≤ a2 ∧ a2 < 65536) (h3 : 0 ≤ a3 ∧ a3 < 65536)
    (h : a0 + 65536 * a1 + 4294967296 * (a2 + 65536 * a3) = (v : Int)) :
    v = a0.toNat + 65536 * a1.toNat + 4294967296 * (a2.toNat + 65536 * a3.toNat) ∧
      a0.toNat < 65536 ∧ a1.toNat < 65536 ∧ a2.toNat < 65536 ∧ a3.toNat < 65536 := by
  omega

set_option maxHeartbeats 1000000 in
/-- The `and` row: from its two gates and the byte lookups, the wire is `and` of its operands. -/
theorem bit_and_finish (E : String → Int) (vx vy X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Nat)
    (hq : E "qand" = ((1 : Nat) : Int)) (g1 : evalZ E gAndLo.expr % (p61 : Int) = 0)
    (g2 : evalZ E gAndHi.expr % (p61 : Int) = 0)
    (ho : ∀ col ∈ ["o0", "o1", "o2", "o3"], 0 ≤ E col ∧ E col < 65536)
    (ha : ∀ col ∈ ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"], 0 ≤ E col)
    (k0 : E "a0" + 256 * E "a1" = ((X0 &&& Y0 : Nat) : Int)) (k1 : E "a2" + 256 * E "a3" = ((X1 &&& Y1 : Nat) : Int))
    (k2 : E "a4" + 256 * E "a5" = ((X2 &&& Y2 : Nat) : Int)) (k3 : E "a6" + 256 * E "a7" = ((X3 &&& Y3 : Nat) : Int))
    (ex0 : E "x0" + 65536 * E "x1" = ((X0 + 65536 * X1 : Nat) : Int))
    (ex1 : E "x2" + 65536 * E "x3" = ((X2 + 65536 * X3 : Nat) : Int))
    (ey0 : E "y0" + 65536 * E "y1" = ((Y0 + 65536 * Y1 : Nat) : Int))
    (ey1 : E "y2" + 65536 * E "y3" = ((Y2 + 65536 * Y3 : Nat) : Int))
    (hvx : vx = X0 + 65536 * X1 + 4294967296 * (X2 + 65536 * X3))
    (hvy : vy = Y0 + 65536 * Y1 + 4294967296 * (Y2 + 65536 * Y3))
    (tx0 : X0 < 65536) (tx1 : X1 < 65536) (tx2 : X2 < 65536) (tx3 : X3 < 65536)
    (ty0 : Y0 < 65536) (ty1 : Y1 < 65536) (ty2 : Y2 < 65536) (ty3 : Y3 < 65536) :
    E "o0" + 65536 * E "o1" + 4294967296 * (E "o2" + 65536 * E "o3") = ((evalBOp .and vx vy : Nat) : Int) := by
  simp only [gAndLo, gAndHi, wGate, andHalf, lo2, evalZ, evalZAdd, evalZMul, hq, Int.mul_one, Int.add_zero] at g1 g2
  have o0 := ho "o0" (by decide)
  have o1 := ho "o1" (by decide)
  have o2 := ho "o2" (by decide)
  have o3 := ho "o3" (by decide)
  have a0 := ha "a0" (by decide)
  have a1 := ha "a1" (by decide)
  have a2 := ha "a2" (by decide)
  have a3 := ha "a3" (by decide)
  have a4 := ha "a4" (by decide)
  have a5 := ha "a5" (by decide)
  have a6 := ha "a6" (by decide)
  have a7 := ha "a7" (by decide)
  have la0 := and_lt_65536 X0 Y0 ty0
  have la1 := and_lt_65536 X1 Y1 ty1
  have la2 := and_lt_65536 X2 Y2 ty2
  have la3 := and_lt_65536 X3 Y3 ty3

  have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
  have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
  have L := limbs4_and X0 X1 X2 X3 Y0 Y1 Y2 Y3 tx0 tx1 tx2 ty0 ty1 ty2
  subst hvx hvy
  simp only [evalBOp, W64]
  omega

set_option maxHeartbeats 1000000 in
/-- The `or` row: from its two gates and the byte lookups, the wire is `or` of its operands. -/
theorem bit_or_finish (E : String → Int) (vx vy X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Nat)
    (hq : E "qor" = ((1 : Nat) : Int)) (g1 : evalZ E gOrLo.expr % (p61 : Int) = 0)
    (g2 : evalZ E gOrHi.expr % (p61 : Int) = 0)
    (ho : ∀ col ∈ ["o0", "o1", "o2", "o3"], 0 ≤ E col ∧ E col < 65536)
    (ha : ∀ col ∈ ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"], 0 ≤ E col)
    (k0 : E "a0" + 256 * E "a1" = ((X0 &&& Y0 : Nat) : Int)) (k1 : E "a2" + 256 * E "a3" = ((X1 &&& Y1 : Nat) : Int))
    (k2 : E "a4" + 256 * E "a5" = ((X2 &&& Y2 : Nat) : Int)) (k3 : E "a6" + 256 * E "a7" = ((X3 &&& Y3 : Nat) : Int))
    (ex0 : E "x0" + 65536 * E "x1" = ((X0 + 65536 * X1 : Nat) : Int))
    (ex1 : E "x2" + 65536 * E "x3" = ((X2 + 65536 * X3 : Nat) : Int))
    (ey0 : E "y0" + 65536 * E "y1" = ((Y0 + 65536 * Y1 : Nat) : Int))
    (ey1 : E "y2" + 65536 * E "y3" = ((Y2 + 65536 * Y3 : Nat) : Int))
    (hvx : vx = X0 + 65536 * X1 + 4294967296 * (X2 + 65536 * X3))
    (hvy : vy = Y0 + 65536 * Y1 + 4294967296 * (Y2 + 65536 * Y3))
    (tx0 : X0 < 65536) (tx1 : X1 < 65536) (tx2 : X2 < 65536) (tx3 : X3 < 65536)
    (ty0 : Y0 < 65536) (ty1 : Y1 < 65536) (ty2 : Y2 < 65536) (ty3 : Y3 < 65536) :
    E "o0" + 65536 * E "o1" + 4294967296 * (E "o2" + 65536 * E "o3") = ((evalBOp .or vx vy : Nat) : Int) := by
  simp only [gOrLo, gOrHi, wGate, andHalf, lo2, evalZ, evalZAdd, evalZMul, hq, Int.mul_one, Int.add_zero] at g1 g2
  have o0 := ho "o0" (by decide)
  have o1 := ho "o1" (by decide)
  have o2 := ho "o2" (by decide)
  have o3 := ho "o3" (by decide)
  have a0 := ha "a0" (by decide)
  have a1 := ha "a1" (by decide)
  have a2 := ha "a2" (by decide)
  have a3 := ha "a3" (by decide)
  have a4 := ha "a4" (by decide)
  have a5 := ha "a5" (by decide)
  have a6 := ha "a6" (by decide)
  have a7 := ha "a7" (by decide)
  have la0 := and_lt_65536 X0 Y0 ty0
  have la1 := and_lt_65536 X1 Y1 ty1
  have la2 := and_lt_65536 X2 Y2 ty2
  have la3 := and_lt_65536 X3 Y3 ty3
  have l0 := or_add_and X0 Y0
  have m0 := Nat.or_lt_two_pow (n := 16) tx0 ty0
  have l1 := or_add_and X1 Y1
  have m1 := Nat.or_lt_two_pow (n := 16) tx1 ty1
  have l2 := or_add_and X2 Y2
  have m2 := Nat.or_lt_two_pow (n := 16) tx2 ty2
  have l3 := or_add_and X3 Y3
  have m3 := Nat.or_lt_two_pow (n := 16) tx3 ty3
  have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
  have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
  have L := limbs4_or X0 X1 X2 X3 Y0 Y1 Y2 Y3 tx0 tx1 tx2 ty0 ty1 ty2
  subst hvx hvy
  simp only [evalBOp, W64]
  omega

set_option maxHeartbeats 1000000 in
/-- The `xor` row: from its two gates and the byte lookups, the wire is `xor` of its operands. -/
theorem bit_xor_finish (E : String → Int) (vx vy X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Nat)
    (hq : E "qxor" = ((1 : Nat) : Int)) (g1 : evalZ E gXorLo.expr % (p61 : Int) = 0)
    (g2 : evalZ E gXorHi.expr % (p61 : Int) = 0)
    (ho : ∀ col ∈ ["o0", "o1", "o2", "o3"], 0 ≤ E col ∧ E col < 65536)
    (ha : ∀ col ∈ ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"], 0 ≤ E col)
    (k0 : E "a0" + 256 * E "a1" = ((X0 &&& Y0 : Nat) : Int)) (k1 : E "a2" + 256 * E "a3" = ((X1 &&& Y1 : Nat) : Int))
    (k2 : E "a4" + 256 * E "a5" = ((X2 &&& Y2 : Nat) : Int)) (k3 : E "a6" + 256 * E "a7" = ((X3 &&& Y3 : Nat) : Int))
    (ex0 : E "x0" + 65536 * E "x1" = ((X0 + 65536 * X1 : Nat) : Int))
    (ex1 : E "x2" + 65536 * E "x3" = ((X2 + 65536 * X3 : Nat) : Int))
    (ey0 : E "y0" + 65536 * E "y1" = ((Y0 + 65536 * Y1 : Nat) : Int))
    (ey1 : E "y2" + 65536 * E "y3" = ((Y2 + 65536 * Y3 : Nat) : Int))
    (hvx : vx = X0 + 65536 * X1 + 4294967296 * (X2 + 65536 * X3))
    (hvy : vy = Y0 + 65536 * Y1 + 4294967296 * (Y2 + 65536 * Y3))
    (tx0 : X0 < 65536) (tx1 : X1 < 65536) (tx2 : X2 < 65536) (tx3 : X3 < 65536)
    (ty0 : Y0 < 65536) (ty1 : Y1 < 65536) (ty2 : Y2 < 65536) (ty3 : Y3 < 65536) :
    E "o0" + 65536 * E "o1" + 4294967296 * (E "o2" + 65536 * E "o3") = ((evalBOp .xor vx vy : Nat) : Int) := by
  simp only [gXorLo, gXorHi, wGate, andHalf, lo2, evalZ, evalZAdd, evalZMul, hq, Int.mul_one, Int.add_zero] at g1 g2
  have o0 := ho "o0" (by decide)
  have o1 := ho "o1" (by decide)
  have o2 := ho "o2" (by decide)
  have o3 := ho "o3" (by decide)
  have a0 := ha "a0" (by decide)
  have a1 := ha "a1" (by decide)
  have a2 := ha "a2" (by decide)
  have a3 := ha "a3" (by decide)
  have a4 := ha "a4" (by decide)
  have a5 := ha "a5" (by decide)
  have a6 := ha "a6" (by decide)
  have a7 := ha "a7" (by decide)
  have la0 := and_lt_65536 X0 Y0 ty0
  have la1 := and_lt_65536 X1 Y1 ty1
  have la2 := and_lt_65536 X2 Y2 ty2
  have la3 := and_lt_65536 X3 Y3 ty3
  have l0 := add_eq_xor_and X0 Y0
  have m0 := Nat.xor_lt_two_pow (n := 16) tx0 ty0
  have l1 := add_eq_xor_and X1 Y1
  have m1 := Nat.xor_lt_two_pow (n := 16) tx1 ty1
  have l2 := add_eq_xor_and X2 Y2
  have m2 := Nat.xor_lt_two_pow (n := 16) tx2 ty2
  have l3 := add_eq_xor_and X3 Y3
  have m3 := Nat.xor_lt_two_pow (n := 16) tx3 ty3
  have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
  have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
  have L := limbs4_xor X0 X1 X2 X3 Y0 Y1 Y2 Y3 tx0 tx1 tx2 ty0 ty1 ty2
  subst hvx hvy
  simp only [evalBOp, W64]
  omega

set_option maxHeartbeats 4000000 in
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
    (hsat.2.1 _ (show wirePull "wire_x" "xi" "x0" "x1" "x2" "x3" "mx" ∈ wPulls by simp [wPulls, wWirePulls]))
  have hY := wWire_sound c pub wit hfit "wire_y" "yi" "y0" "y1" "y2" "y3" "my" wyi (fun _ => rfl)
    (fun r hr => (wxi_lt c hwf r hr).2.1) hR
    (hsat.2.1 _ (show wirePull "wire_y" "yi" "y0" "y1" "y2" "y3" "my" ∈ wPulls by simp [wPulls, wWirePulls]))
  have hZ := wWire_sound c pub wit hfit "wire_z" "zi" "z0" "z1" "z2" "z3" "mz" wzi (fun _ => rfl)
    (fun r hr => (wxi_lt c hwf r hr).2.2) hR
    (hsat.2.1 _ (show wirePull "wire_z" "zi" "z0" "z1" "z2" "z3" "mz" ∈ wPulls by simp [wPulls, wWirePulls]))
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
    | mul x y =>
      have q2 := wSel2 c pub wit r hrN
      rw [hopt, hgr] at q2
      simp only [wqmul, wqmulh, wqand, wqor, wqxor] at q2
      rw [hgr] at hx hy hw
      simp only [wxi, wyi] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at ix iy
      have hbx := evalW_lt pin c.gates x
      have hby := evalW_lt pin c.gates y
      simp only [W64] at hbx hby
      obtain ⟨⟨x0a, x0b⟩, ⟨x1a, x1b⟩, ⟨x2a, x2b⟩, ⟨x3a, x3b⟩, xe⟩ := hx
      obtain ⟨⟨y0a, y0b⟩, ⟨y1a, y1b⟩, ⟨y2a, y2b⟩, ⟨y3a, y3b⟩, ye⟩ := hy
      have pr00 := limb_prod_bound _ _ x0a x0b y0a y0b
      have pr01 := limb_prod_bound _ _ x0a x0b y1a y1b
      have pr02 := limb_prod_bound _ _ x0a x0b y2a y2b
      have pr03 := limb_prod_bound _ _ x0a x0b y3a y3b
      have pr10 := limb_prod_bound _ _ x1a x1b y0a y0b
      have pr11 := limb_prod_bound _ _ x1a x1b y1a y1b
      have pr12 := limb_prod_bound _ _ x1a x1b y2a y2b
      have pr13 := limb_prod_bound _ _ x1a x1b y3a y3b
      have pr20 := limb_prod_bound _ _ x2a x2b y0a y0b
      have pr21 := limb_prod_bound _ _ x2a x2b y1a y1b
      have pr22 := limb_prod_bound _ _ x2a x2b y2a y2b
      have pr23 := limb_prod_bound _ _ x2a x2b y3a y3b
      have pr30 := limb_prod_bound _ _ x3a x3b y0a y0b
      have pr31 := limb_prod_bound _ _ x3a x3b y1a y1b
      have pr32 := limb_prod_bound _ _ x3a x3b y2a y2b
      have pr33 := limb_prod_bound _ _ x3a x3b y3a y3b
      have cu0 := hR r hrN "u0" (by decide)
      have nu0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "u0"
      have cu1 := hR r hrN "u1" (by decide)
      have nu1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "u1"
      have cu2 := hR r hrN "u2" (by decide)
      have nu2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "u2"
      have cu3 := hR r hrN "u3" (by decide)
      have nu3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "u3"
      have cv0 := hR r hrN "v0" (by decide)
      have nv0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "v0"
      have cv1 := hR r hrN "v1" (by decide)
      have nv1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "v1"
      have suu1 := wScaled_sound c pub wit hfit "scaled_u1" "u1" "su1"
        (hsat.2.1 _ (by simp [wDescriptor, wPulls, wScaledCols])) r hrN (by omega)
      have suu3 := wScaled_sound c pub wit hfit "scaled_u3" "u3" "su3"
        (hsat.2.1 _ (by simp [wDescriptor, wPulls, wScaledCols])) r hrN (by omega)
      have suv1 := wScaled_sound c pub wit hfit "scaled_v1" "v1" "sv1"
        (hsat.2.1 _ (by simp [wDescriptor, wPulls, wScaledCols])) r hrN (by omega)
      have g1 := wGate_cong c pub wit hsat gMulLo (by decide) rfl r hrN
      simp only [gMulLo, wGate, carryEq, mulP0, lo2, evalZ, evalZAdd, evalZMul, q2.1, q2.2.1, Int.mul_one,
        Int.add_zero] at g1
      have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
      have g2 := wGate_cong c pub wit hsat gMulHi (by decide) rfl r hrN
      simp only [gMulHi, wGate, carryEq, mulP1, lo2, evalZ, evalZAdd, evalZMul, q2.1, q2.2.1, Int.mul_one,
        Int.add_zero] at g2
      have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
      have M := mul_limbs _ _ _ _ _ _ _ _ _ _
        (show (((evalW pin c.gates).getD x 0 : Nat) : Int) =
          Z r "x0" + 65536 * Z r "x1" + 4294967296 * (Z r "x2" + 65536 * Z r "x3") by omega)
        (show (((evalW pin c.gates).getD y 0 : Nat) : Int) =
          Z r "y0" + 65536 * Z r "y1" + 4294967296 * (Z r "y2" + 65536 * Z r "y3") by omega)
      have hc := Int.natCast_mul ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0)
      simp only [WGate.val, take_getD_w _ hw1, take_getD_w _ hw2, evalBOp, W64]
      omega
    | mulh x y =>
      have q2 := wSel2 c pub wit r hrN
      rw [hopt, hgr] at q2
      simp only [wqmul, wqmulh, wqand, wqor, wqxor] at q2
      rw [hgr] at hx hy hw
      simp only [wxi, wyi] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at ix iy
      have hbx := evalW_lt pin c.gates x
      have hby := evalW_lt pin c.gates y
      simp only [W64] at hbx hby
      obtain ⟨⟨x0a, x0b⟩, ⟨x1a, x1b⟩, ⟨x2a, x2b⟩, ⟨x3a, x3b⟩, xe⟩ := hx
      obtain ⟨⟨y0a, y0b⟩, ⟨y1a, y1b⟩, ⟨y2a, y2b⟩, ⟨y3a, y3b⟩, ye⟩ := hy
      have pr00 := limb_prod_bound _ _ x0a x0b y0a y0b
      have pr01 := limb_prod_bound _ _ x0a x0b y1a y1b
      have pr02 := limb_prod_bound _ _ x0a x0b y2a y2b
      have pr03 := limb_prod_bound _ _ x0a x0b y3a y3b
      have pr10 := limb_prod_bound _ _ x1a x1b y0a y0b
      have pr11 := limb_prod_bound _ _ x1a x1b y1a y1b
      have pr12 := limb_prod_bound _ _ x1a x1b y2a y2b
      have pr13 := limb_prod_bound _ _ x1a x1b y3a y3b
      have pr20 := limb_prod_bound _ _ x2a x2b y0a y0b
      have pr21 := limb_prod_bound _ _ x2a x2b y1a y1b
      have pr22 := limb_prod_bound _ _ x2a x2b y2a y2b
      have pr23 := limb_prod_bound _ _ x2a x2b y3a y3b
      have pr30 := limb_prod_bound _ _ x3a x3b y0a y0b
      have pr31 := limb_prod_bound _ _ x3a x3b y1a y1b
      have pr32 := limb_prod_bound _ _ x3a x3b y2a y2b
      have pr33 := limb_prod_bound _ _ x3a x3b y3a y3b
      have cu0 := hR r hrN "u0" (by decide)
      have nu0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "u0"
      have cu1 := hR r hrN "u1" (by decide)
      have nu1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "u1"
      have cu2 := hR r hrN "u2" (by decide)
      have nu2 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "u2"
      have cu3 := hR r hrN "u3" (by decide)
      have nu3 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "u3"
      have cv0 := hR r hrN "v0" (by decide)
      have nv0 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "v0"
      have cv1 := hR r hrN "v1" (by decide)
      have nv1 := rowZ_nonneg (d := wDescriptor c) pub wit (wTable c) r "v1"
      have suu1 := wScaled_sound c pub wit hfit "scaled_u1" "u1" "su1"
        (hsat.2.1 _ (by simp [wDescriptor, wPulls, wScaledCols])) r hrN (by omega)
      have suu3 := wScaled_sound c pub wit hfit "scaled_u3" "u3" "su3"
        (hsat.2.1 _ (by simp [wDescriptor, wPulls, wScaledCols])) r hrN (by omega)
      have suv1 := wScaled_sound c pub wit hfit "scaled_v1" "v1" "sv1"
        (hsat.2.1 _ (by simp [wDescriptor, wPulls, wScaledCols])) r hrN (by omega)
      have g1 := wGate_cong c pub wit hsat gMulhL0 (by decide) rfl r hrN
      simp only [gMulhL0, wGate, carryEq, mulP0, lo2, evalZ, evalZAdd, evalZMul, q2.1, q2.2.1, Int.mul_one,
        Int.add_zero] at g1
      have e1 := eq_zero_of_emod_eq_zero g1 (by omega) (by omega)
      have g2 := wGate_cong c pub wit hsat gMulhL1 (by decide) rfl r hrN
      simp only [gMulhL1, wGate, carryEq, mulP1, lo2, evalZ, evalZAdd, evalZMul, q2.1, q2.2.1, Int.mul_one,
        Int.add_zero] at g2
      have e2 := eq_zero_of_emod_eq_zero g2 (by omega) (by omega)
      have g3 := wGate_cong c pub wit hsat gMulhH0 (by decide) rfl r hrN
      simp only [gMulhH0, wGate, carryEq, mulP2, lo2, evalZ, evalZAdd, evalZMul, q2.1, q2.2.1, Int.mul_one,
        Int.add_zero] at g3
      have e3 := eq_zero_of_emod_eq_zero g3 (by omega) (by omega)
      have g4 := wGate_cong c pub wit hsat gMulhH1 (by decide) rfl r hrN
      simp only [gMulhH1, wGate, carryEq, mulP3, lo2, evalZ, evalZAdd, evalZMul, q2.1, q2.2.1, Int.mul_one,
        Int.add_zero] at g4
      have e4 := eq_zero_of_emod_eq_zero g4 (by omega) (by omega)
      have M := mul_limbs _ _ _ _ _ _ _ _ _ _
        (show (((evalW pin c.gates).getD x 0 : Nat) : Int) =
          Z r "x0" + 65536 * Z r "x1" + 4294967296 * (Z r "x2" + 65536 * Z r "x3") by omega)
        (show (((evalW pin c.gates).getD y 0 : Nat) : Int) =
          Z r "y0" + 65536 * Z r "y1" + 4294967296 * (Z r "y2" + 65536 * Z r "y3") by omega)
      have hc := Int.natCast_mul ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0)
      simp only [WGate.val, take_getD_w _ hw1, take_getD_w _ hw2, mulHi, W64, Nat.mod_eq_of_lt hbx,
        Nat.mod_eq_of_lt hby]
      omega
    | and x y =>
      have q2 := wSel2 c pub wit r hrN
      rw [hopt, hgr] at q2
      simp only [wqmul, wqmulh, wqand, wqor, wqxor] at q2
      rw [hgr] at hx hy hw
      simp only [wxi, wyi] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at ix iy
      have hbx := evalW_lt pin c.gates x
      have hby := evalW_lt pin c.gates y
      simp only [W64] at hbx hby
      obtain ⟨⟨x0a, x0b⟩, ⟨x1a, x1b⟩, ⟨x2a, x2b⟩, ⟨x3a, x3b⟩, xe⟩ := hx
      obtain ⟨⟨y0a, y0b⟩, ⟨y1a, y1b⟩, ⟨y2a, y2b⟩, ⟨y3a, y3b⟩, ye⟩ := hy
      obtain ⟨k0, k1, k2, k3⟩ := wAndRow c pub wit hfit hsat r hrN ⟨x0a, x0b⟩ ⟨y0a, y0b⟩ ⟨x1a, x1b⟩ ⟨y1a, y1b⟩
        ⟨x2a, x2b⟩ ⟨y2a, y2b⟩ ⟨x3a, x3b⟩ ⟨y3a, y3b⟩
      obtain ⟨hvx, tx0, tx1, tx2, tx3⟩ := toNat_limbs _ _ _ _ _ ⟨x0a, x0b⟩ ⟨x1a, x1b⟩ ⟨x2a, x2b⟩ ⟨x3a, x3b⟩
        (xe.trans ix)
      obtain ⟨hvy, ty0, ty1, ty2, ty3⟩ := toNat_limbs _ _ _ _ _ ⟨y0a, y0b⟩ ⟨y1a, y1b⟩ ⟨y2a, y2b⟩ ⟨y3a, y3b⟩
        (ye.trans iy)
      simp only [WGate.val, take_getD_w _ hw1, take_getD_w _ hw2]
      exact bit_and_finish (Z r) _ _ (Z r "x0").toNat (Z r "x1").toNat (Z r "x2").toNat (Z r "x3").toNat
        (Z r "y0").toNat (Z r "y1").toNat (Z r "y2").toNat (Z r "y3").toNat q2.2.2.1
        (wGate_cong c pub wit hsat gAndLo (by decide) rfl r hrN) (wGate_cong c pub wit hsat gAndHi (by decide) rfl r hrN)
        (fun col h => ⟨rowZ_nonneg _ _ _ _ _, hR r hrN col (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> decide)⟩)
        (fun col _ => rowZ_nonneg _ _ _ _ _) k0 k1 k2 k3 (pair_toNat _ _ x0a x1a) (pair_toNat _ _ x2a x3a)
        (pair_toNat _ _ y0a y1a) (pair_toNat _ _ y2a y3a) hvx hvy
        tx0 tx1 tx2 tx3 ty0 ty1 ty2 ty3
    | or x y =>
      have q2 := wSel2 c pub wit r hrN
      rw [hopt, hgr] at q2
      simp only [wqmul, wqmulh, wqand, wqor, wqxor] at q2
      rw [hgr] at hx hy hw
      simp only [wxi, wyi] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at ix iy
      have hbx := evalW_lt pin c.gates x
      have hby := evalW_lt pin c.gates y
      simp only [W64] at hbx hby
      obtain ⟨⟨x0a, x0b⟩, ⟨x1a, x1b⟩, ⟨x2a, x2b⟩, ⟨x3a, x3b⟩, xe⟩ := hx
      obtain ⟨⟨y0a, y0b⟩, ⟨y1a, y1b⟩, ⟨y2a, y2b⟩, ⟨y3a, y3b⟩, ye⟩ := hy
      obtain ⟨k0, k1, k2, k3⟩ := wAndRow c pub wit hfit hsat r hrN ⟨x0a, x0b⟩ ⟨y0a, y0b⟩ ⟨x1a, x1b⟩ ⟨y1a, y1b⟩
        ⟨x2a, x2b⟩ ⟨y2a, y2b⟩ ⟨x3a, x3b⟩ ⟨y3a, y3b⟩
      obtain ⟨hvx, tx0, tx1, tx2, tx3⟩ := toNat_limbs _ _ _ _ _ ⟨x0a, x0b⟩ ⟨x1a, x1b⟩ ⟨x2a, x2b⟩ ⟨x3a, x3b⟩
        (xe.trans ix)
      obtain ⟨hvy, ty0, ty1, ty2, ty3⟩ := toNat_limbs _ _ _ _ _ ⟨y0a, y0b⟩ ⟨y1a, y1b⟩ ⟨y2a, y2b⟩ ⟨y3a, y3b⟩
        (ye.trans iy)
      simp only [WGate.val, take_getD_w _ hw1, take_getD_w _ hw2]
      exact bit_or_finish (Z r) _ _ (Z r "x0").toNat (Z r "x1").toNat (Z r "x2").toNat (Z r "x3").toNat
        (Z r "y0").toNat (Z r "y1").toNat (Z r "y2").toNat (Z r "y3").toNat q2.2.2.2.1
        (wGate_cong c pub wit hsat gOrLo (by decide) rfl r hrN) (wGate_cong c pub wit hsat gOrHi (by decide) rfl r hrN)
        (fun col h => ⟨rowZ_nonneg _ _ _ _ _, hR r hrN col (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> decide)⟩)
        (fun col _ => rowZ_nonneg _ _ _ _ _) k0 k1 k2 k3 (pair_toNat _ _ x0a x1a) (pair_toNat _ _ x2a x3a)
        (pair_toNat _ _ y0a y1a) (pair_toNat _ _ y2a y3a) hvx hvy
        tx0 tx1 tx2 tx3 ty0 ty1 ty2 ty3
    | xor x y =>
      have q2 := wSel2 c pub wit r hrN
      rw [hopt, hgr] at q2
      simp only [wqmul, wqmulh, wqand, wqor, wqxor] at q2
      rw [hgr] at hx hy hw
      simp only [wxi, wyi] at hx hy
      have hw1 : x < r := hw.1
      have hw2 : y < r := hw.2
      have ix := ih x hw1 (by omega)
      have iy := ih y hw2 (by omega)
      unfold WCircuit.eval at ix iy
      have hbx := evalW_lt pin c.gates x
      have hby := evalW_lt pin c.gates y
      simp only [W64] at hbx hby
      obtain ⟨⟨x0a, x0b⟩, ⟨x1a, x1b⟩, ⟨x2a, x2b⟩, ⟨x3a, x3b⟩, xe⟩ := hx
      obtain ⟨⟨y0a, y0b⟩, ⟨y1a, y1b⟩, ⟨y2a, y2b⟩, ⟨y3a, y3b⟩, ye⟩ := hy
      obtain ⟨k0, k1, k2, k3⟩ := wAndRow c pub wit hfit hsat r hrN ⟨x0a, x0b⟩ ⟨y0a, y0b⟩ ⟨x1a, x1b⟩ ⟨y1a, y1b⟩
        ⟨x2a, x2b⟩ ⟨y2a, y2b⟩ ⟨x3a, x3b⟩ ⟨y3a, y3b⟩
      obtain ⟨hvx, tx0, tx1, tx2, tx3⟩ := toNat_limbs _ _ _ _ _ ⟨x0a, x0b⟩ ⟨x1a, x1b⟩ ⟨x2a, x2b⟩ ⟨x3a, x3b⟩
        (xe.trans ix)
      obtain ⟨hvy, ty0, ty1, ty2, ty3⟩ := toNat_limbs _ _ _ _ _ ⟨y0a, y0b⟩ ⟨y1a, y1b⟩ ⟨y2a, y2b⟩ ⟨y3a, y3b⟩
        (ye.trans iy)
      simp only [WGate.val, take_getD_w _ hw1, take_getD_w _ hw2]
      exact bit_xor_finish (Z r) _ _ (Z r "x0").toNat (Z r "x1").toNat (Z r "x2").toNat (Z r "x3").toNat
        (Z r "y0").toNat (Z r "y1").toNat (Z r "y2").toNat (Z r "y3").toNat q2.2.2.2.2
        (wGate_cong c pub wit hsat gXorLo (by decide) rfl r hrN) (wGate_cong c pub wit hsat gXorHi (by decide) rfl r hrN)
        (fun col h => ⟨rowZ_nonneg _ _ _ _ _, hR r hrN col (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> decide)⟩)
        (fun col _ => rowZ_nonneg _ _ _ _ _) k0 k1 k2 k3 (pair_toNat _ _ x0a x1a) (pair_toNat _ _ x2a x3a)
        (pair_toNat _ _ y0a y1a) (pair_toNat _ _ y2a y3a) hvx hvy
        tx0 tx1 tx2 tx3 ty0 ty1 ty2 ty3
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
