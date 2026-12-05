"""Generates the column, gate and pull definitions of `WordDescriptor.lean`: the section from
`/-- `2^32`. -/` to the doc comment of `PubMatchesW`, keeping the definitions from `wRows` to the
doc comment of `wLimbCols` as they are.

Usage: python3 lean/scripts/regiondescriptor/gendesc.py [--check]"""

from common import RD, finish, index_once, usage

CHECK = usage(__doc__)
p = RD / "WordDescriptor.lean"
s = p.read_text()
a=index_once(s, '/-- `2^32`. -/')
b=index_once(s, '/-- The public columns hold the halves of the wire values on every public row. -/')
def q(xs): return '[' + ', '.join(f'"{x}"' for x in xs) + ']'
L=lambda w: [f'{w}{k}' for k in range(4)]
sels=['qadd','qsub','qltu','qmul','qmulh','qand','qor','qxor','qmux','qconst']
selg={'qadd':'.add _ _','qsub':'.sub _ _','qltu':'.ltu _ _','qmul':'.mul _ _','qmulh':'.mulh _ _','qand':'.and _ _','qor':'.or _ _','qxor':'.xor _ _','qmux':'.mux _ _ _','qconst':'.const _'}
binops=['add','sub','ltu','mul','mulh','and','or','xor']
out=[]
out.append('''/-- `2^32`. -/
def W32 : Nat := 4294967296

/-! ## Preprocessed columns -/

def wxi (r : Nat) : Option WGate → Nat
  | ''' + ' | '.join(f'some (.{o} x _)' for o in binops) + ''' | some (.mux _ x _) => x
  | _ => r
def wyi (r : Nat) : Option WGate → Nat
  | ''' + ' | '.join(f'some (.{o} _ y)' for o in binops) + ''' | some (.mux _ _ y) => y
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
  | _ => 0''')
for sl in sels:
    out.append(f'''def w{sl} : Option WGate → Nat
  | some ({selg[sl]}) => 1
  | _ => 0''')
s1='\n'.join(out)+'\n'
mid_a=index_once(s, 'def wRows (c : WCircuit)')
mid_b=index_once(s, '/-- The limb columns of `w`')
mid=s[mid_a:mid_b]
pre_cols=['xi','yi','zi','ip','klo','khi']+sels
pc=[]
pc.append('      .preprocessedValues "xi" (wColVals c wxi)')
pc.append('      .preprocessedValues "yi" (wColVals c wyi)')
pc.append('      .preprocessedValues "zi" (wColVals c wzi)')
pc.append('      .preprocessedValues "ip" (wColVals c (wip c.gates.length c.nOut))')
for x in ['klo','khi']+sels:
    pc.append(f'      .preprocessedValues "{x}" (wColVals c (fun _ g => w{x} g))')
def P(terms):  # list of (i,j) pairs low part, high part
    lo,hi=terms
    def sm(ps):
        es=[f'.mul [.col "x{i}", .col "y{j}"]' for i,j in ps]
        return es[0] if len(es)==1 else '.add [' + ', '.join(es) + ']'
    if not hi: return sm(lo)
    return f'.add [{sm(lo)}, .mul [.const 65536, {sm(hi)}]]'
P0=P(([(0,0)],[(0,1),(1,0)]))
P1=P(([(0,2),(1,1),(2,0)],[(0,3),(1,2),(2,1),(3,0)]))
P2=P(([(1,3),(2,2),(3,1)],[(2,3),(3,2)]))
P3=P(([(3,3)],[]))
TEMPLATE = r'''/-- The limb columns of `w`: the limbs of the wire and of the auxiliary words `t`, `u` and
`v0 v1`, the limbs of the three operand copies, two carries and a flag, and the `and` of every
byte pair of `x` and `y`. -/
def wLimbCols : List String :=
  ["o0", "o1", "o2", "o3", "t0", "t1", "t2", "t3", "u0", "u1", "u2", "u3", "v0", "v1", "x0", "x1", "x2", "x3", "y0", "y1", "y2", "y3", "z0", "z1", "z2", "z3", "c0", "c1", "e", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"]

/-- The range-checked limbs of `w`. -/
def wRanged : List String := ["o0", "o1", "o2", "o3", "t0", "t1", "t2", "t3", "u0", "u1", "u2", "u3", "v0", "v1"]

/-- The low byte column of a range-checked limb. -/
def loB (col : String) : String := col ++ "l"

/-- The high byte column of a range-checked limb. -/
def hiB (col : String) : String := col ++ "h"

/-- The byte columns of `w`: the low and the high byte of every range-checked limb. -/
def wByteCols : List String := wRanged.flatMap fun col => [loB col, hiB col]

/-- The limbs checked below `2^12`, through `16 · hi < 2^8` on their high byte: the high limbs of
the carries of a product. -/
def wScaled : List String := ["u1", "u3", "v1"]

/-- The four limb pairs of `x` and `y`: the limb and the two byte-`and` columns of the pair. -/
def wAndLimbs : List (String × String × String) :=
  [("0", "a0", "a1"), ("1", "a2", "a3"), ("2", "a4", "a5"), ("3", "a6", "a7")]

/-- The nibbles of a limb, least significant first. -/
def nibs : List String := ["0", "1", "2", "3"]

/-- Nibble `i` of limb `k` of `x`. -/
def xnC (k i : String) : String := "xn" ++ k ++ i

/-- Nibble `i` of limb `k` of `y`. -/
def ynC (k i : String) : String := "yn" ++ k ++ i

/-- The `and` of nibble `i` of limb `k` of `x` and `y`. -/
def anC (k i : String) : String := "an" ++ k ++ i

/-- The nibble columns of `w`. -/
def wNibCols : List String :=
  wAndLimbs.flatMap fun L => nibs.flatMap fun i => [xnC L.1 i, ynC L.1 i, anC L.1 i]

/-- The committed data columns of `w`: the limb columns, the byte columns and the nibble columns. -/
def wDataCols : List String := wLimbCols ++ wByteCols ++ wNibCols

/-- The multiplicity columns of `r`: one per byte lookup and one per scaled lookup. -/
def rMultCols : List String := wByteCols.map ("m" ++ ·) ++ wScaled.map ("s" ++ ·)

/-- The multiplicity columns of `n`: one per nibble lookup. -/
def nMultCols : List String := wAndLimbs.flatMap fun L => nibs.map fun i => "mn" ++ L.1 ++ i

def wTable (c : WCircuit) : EmitTable :=
  { name := "w"
    logRows := rowsLog c.gates.length
    columns := wDataCols.map .committed ++ [.committed "mx", .committed "my", .committed "mz",
      .pubCol "plo", .pubCol "phi",
      .preprocessedIndex "idx",
@@PRE@@
    ] }

/-- The byte table: `v` runs over `0 .. 255`; one multiplicity column per byte lookup and per
scaled lookup. -/
def rTable : EmitTable :=
  { name := "r"
    logRows := 8
    columns := .preprocessedIndex "v" :: rMultCols.map .committed }

/-- The high nibble of each row of `n`. -/
def nhVals : List Nat := (List.range 256).map fun v => v / 16

/-- The `and` of the two nibbles of each row of `n`. -/
def naVals : List Nat := (List.range 256).map fun v => v % 16 &&& v / 16

/-- The nibble `and` table: row `v = a + 2^4 b` holds the nibbles `a = v − 2^4 nh`, `b = nh` and
`na = a &&& b`, all preprocessed; one multiplicity column per nibble lookup. -/
def nTable : EmitTable :=
  { name := "n"
    logRows := 8
    columns := [.preprocessedIndex "v", .preprocessedValues "nh" nhVals, .preprocessedValues "na" naVals] ++
      nMultCols.map .committed }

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
def mulP0 : EmitExpr := @@P0@@
def mulP1 : EmitExpr := @@P1@@
def mulP2 : EmitExpr := @@P2@@
def mulP3 : EmitExpr := @@P3@@

/-- `a0 + 2^8 a1 + 2^16 (a2 + 2^8 a3)`: the `and` of a half of `x` and `y`. -/
def andHalf (a0 a1 a2 a3 : String) : EmitExpr :=
  .add [.col a0, .mul [.const 256, .col a1], .mul [.const 65536, .add [.col a2, .mul [.const 256, .col a3]]]]

@@GATES@@

/-- The gates of table `w` that the limb arithmetic reads. -/
def wGatesW : List EmitPolyGate :=
  [gBoolC0, gBoolC1, gBoolE, gAddLo, gAddHi, gSubLo, gSubHi, gLtuLo, gLtuHi, gLtuOLo, gLtuOHi,
    gMulLo, gMulHi, gMulhL0, gMulhL1, gMulhH0, gMulhH1, gAndLo, gAndHi, gOrLo, gOrHi, gXorLo, gXorHi,
    gMuxZ, gMuxTLo, gMuxTHi, gMuxOLo, gMuxOHi, gConstLo, gConstHi, gPubLo, gPubHi]

/-- `col = lo + 2^8 hi`: a range-checked limb is its two byte columns. -/
def splitGate (col : String) : EmitPolyGate :=
  { name := "split_" ++ col, table := "w"
    expr := .sub (.col col) (.add [.col (loB col), .mul [.const 256, .col (hiB col)]]) }

/-- `n 0 + 2^4 n 1 + 2^8 n 2 + 2^12 n 3`. -/
def nib4 (n : String → String) : EmitExpr :=
  .add [.col (n "0"), .mul [.const 16, .col (n "1")], .mul [.const 256, .col (n "2")],
    .mul [.const 4096, .col (n "3")]]

/-- Limb `k` of `x` is its four nibble columns. -/
def nibXGate (k : String) : EmitPolyGate :=
  { name := "nib_x" ++ k, table := "w", expr := .sub (.col ("x" ++ k)) (nib4 (xnC k)) }

/-- Limb `k` of `y` is its four nibble columns. -/
def nibYGate (k : String) : EmitPolyGate :=
  { name := "nib_y" ++ k, table := "w", expr := .sub (.col ("y" ++ k)) (nib4 (ynC k)) }

/-- The low byte `and` `a` of limb pair `k` is the `and` of its nibbles `0` and `1`. -/
def nibALoGate (k a : String) : EmitPolyGate :=
  { name := "nib_" ++ a, table := "w"
    expr := .sub (.col a) (.add [.col (anC k "0"), .mul [.const 16, .col (anC k "1")]]) }

/-- The high byte `and` `a` of limb pair `k` is the `and` of its nibbles `2` and `3`. -/
def nibAHiGate (k a : String) : EmitPolyGate :=
  { name := "nib_" ++ a, table := "w"
    expr := .sub (.col a) (.add [.col (anC k "2"), .mul [.const 16, .col (anC k "3")]]) }

/-- The byte splits of the range-checked limbs. -/
def wSplitGates : List EmitPolyGate := wRanged.map splitGate

/-- The nibble splits of the operand limbs and of the byte `and`s. -/
def wNibGates : List EmitPolyGate :=
  wAndLimbs.flatMap fun L => [nibXGate L.1, nibYGate L.1, nibALoGate L.1 L.2.1, nibAHiGate L.1 L.2.2]

def wGates : List EmitPolyGate := wGatesW ++ wSplitGates ++ wNibGates

/-- Operand copy `(xi, a0, a1, a2, a3)` is the four limbs of wire `xi`. -/
def wirePull (nm xi a0 a1 a2 a3 m : String) : EmitLogUpPull :=
  { name := nm, source := "w", target := "w", selector := .const 1, multiplicity := m
    sourceTuple := [.col xi, .col a0, .col a1, .col a2, .col a3]
    targetTuple := [.col "idx", .col "o0", .col "o1", .col "o2", .col "o3"] }

/-- Byte column `b` of `w` is below `256` on every row. -/
def bytePull (b : String) : EmitLogUpPull :=
  { name := "byte_" ++ b, source := "w", target := "r", selector := .const 1, multiplicity := "m" ++ b
    sourceTuple := [.col b], targetTuple := [.col "v"] }

/-- `16` times the high byte of limb `col` is below `256` on every row. -/
def scaledPull (col : String) : EmitLogUpPull :=
  { name := "scaled_" ++ col, source := "w", target := "r", selector := .const 1, multiplicity := "s" ++ col
    sourceTuple := [.mul [.const 16, .col (hiB col)]], targetTuple := [.col "v"] }

/-- `(xn, yn, an)` of nibble `i` of limb pair `k` is a row of `n`: two nibbles and their `and`. -/
def nibPull (k i : String) : EmitLogUpPull :=
  { name := "nand_" ++ k ++ i, source := "w", target := "n", selector := .const 1
    multiplicity := "mn" ++ k ++ i
    sourceTuple := [.col (xnC k i), .col (ynC k i), .col (anC k i)]
    targetTuple := [.sub (.col "v") (.mul [.const 16, .col "nh"]), .col "nh", .col "na"] }

/-- The three operand copies. -/
def wWirePulls : List EmitLogUpPull :=
  [wirePull "wire_x" "xi" "x0" "x1" "x2" "x3" "mx",
    wirePull "wire_y" "yi" "y0" "y1" "y2" "y3" "my",
    wirePull "wire_z" "zi" "z0" "z1" "z2" "z3" "mz"]

/-- The byte lookups. -/
def wBytePulls : List EmitLogUpPull := wByteCols.map bytePull

/-- The scaled lookups. -/
def wScaledPulls : List EmitLogUpPull := wScaled.map scaledPull

/-- The nibble `and` lookups of the four limb pairs of `x` and `y`. -/
def wNibPulls : List EmitLogUpPull := wAndLimbs.flatMap fun L => nibs.map (nibPull L.1)

def wPulls : List EmitLogUpPull := wWirePulls ++ wBytePulls ++ wScaledPulls ++ wNibPulls

def wDescriptor (c : WCircuit) : CanonicalDescriptor :=
  { tables := [wTable c, rTable, nTable]
    polyGates := wGates
    logupPulls := wPulls
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

'''
GATES = r'''def gAddLo := wGate "add_lo" "qadd" (sumEq (lo2 "x0" "x1") (lo2 "y0" "y1") (lo2 "o0" "o1") (.const 0) (.col "c0"))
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
def gBoolE := mkBoolGate "bool_e" "w" "e"'''
s2 = TEMPLATE.replace('@@PRE@@', (','+chr(10)).join(pc)).replace('@@P0@@', P0).replace('@@P1@@', P1).replace('@@P2@@', P2).replace('@@P3@@', P3).replace('@@GATES@@', GATES)
finish(p, s[:a]+s1+'\n'+mid+s2+s[b:], CHECK)
