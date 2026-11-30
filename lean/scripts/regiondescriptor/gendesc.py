"""Generates the column, gate and pull definitions of `WordDescriptor.lean`: the section from
`/-- `2^32`. -/` to the doc comment of `PubMatchesW`, keeping the definitions from `wRows` to the
doc comment of `wDataCols` as they are.

Usage: python3 lean/scripts/regiondescriptor/gendesc.py [--check]"""

from common import RD, finish, index_once, usage

CHECK = usage(__doc__)
p = RD / "WordDescriptor.lean"
s = p.read_text()
a=index_once(s, '/-- `2^32`. -/')
b=index_once(s, '/-- The public columns hold the halves of the wire values on every public row. -/')
def q(xs): return '[' + ', '.join(f'"{x}"' for x in xs) + ']'
L=lambda w: [f'{w}{k}' for k in range(4)]
data = L('o')+L('t')+L('u')+['v0','v1']+L('x')+L('y')+L('z')+['c0','c1','e']+L('xb')+L('yb')+[f'a{k}' for k in range(8)]
rng = L('o')+L('t')+L('u')+['v0','v1']
bits=[f'b{i}' for i in range(16)]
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
mid_b=index_once(s, '/-- The committed data columns of `w`')
mid=s[mid_a:mid_b]
pre_cols=['xi','yi','zi','ip','klo','khi']+sels
pc=[]
pc.append('      .preprocessedValues "xi" (wColVals c wxi)')
pc.append('      .preprocessedValues "yi" (wColVals c wyi)')
pc.append('      .preprocessedValues "zi" (wColVals c wzi)')
pc.append('      .preprocessedValues "ip" (wColVals c (wip c.gates.length c.nOut))')
for x in ['klo','khi']+sels:
    pc.append(f'      .preprocessedValues "{x}" (wColVals c (fun _ g => w{x} g))')
lo8='.add [' + ', '.join(['.col "b0"']+[f'.mul [.const {2**i}, .col "b{i}"]' for i in range(1,8)]) + ']'
hi8='.add [' + ', '.join(['.col "b8"']+[f'.mul [.const {2**i}, .col "b{i+8}"]' for i in range(1,8)]) + ']'
andv='.add [' + ', '.join(['.mul [.col "b0", .col "b8"]']+[f'.mul [.const {2**i}, .col "b{i}", .col "b{i+8}"]' for i in range(1,8)]) + ']'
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
s2 = f'''/-- The committed data columns of `w`: the limbs of the wire and of the auxiliary words `t`,
`u` and `v0 v1`, the limbs of the three operand copies, two carries and a flag, the low bytes of
the operand limbs of `x` and `y`, and the `and` of every byte pair of `x` and `y`. -/
def wDataCols : List String :=
  {q(data)}

/-- The range-checked columns of `w`: `(pull, column, multiplicity column of r)`. -/
def wRangeCols : List (String × String × String) :=
  [{', '.join(f'("range_{x}", "{x}", "m{x}")' for x in rng)}]

/-- The names of the range-checked columns. -/
def wRanged : List String := wRangeCols.map (·.2.1)

/-- The columns checked below `2^12` (through `16 · col < 2^16`): the high limbs of the carries
of a product. -/
def wScaledCols : List (String × String × String) :=
  [("scaled_u1", "u1", "su1"), ("scaled_u3", "u3", "su3"), ("scaled_v1", "v1", "sv1")]

/-- The committed bit columns of `r`. -/
def rBitCols : List String := {q(bits)}

/-- The committed data columns of `r`: sixteen bits and the `and` of its two bytes. -/
def rDataCols : List String := rBitCols ++ ["an"]

/-- The multiplicity columns of the byte lookups. -/
def rAndMults : List String := ["ml0", "ml1", "ml2", "ml3", "mh0", "mh1", "mh2", "mh3"]

def wTable (c : WCircuit) : EmitTable :=
  {{ name := "w"
    logRows := rowsLog c.gates.length
    columns := wDataCols.map .committed ++ [.committed "mx", .committed "my", .committed "mz",
      .pubCol "plo", .pubCol "phi",
      .preprocessedIndex "idx",
{(","+chr(10)).join(pc)}
    ] }}

/-- The range and byte table: `v` runs over `0 .. 65535`; the bits `b0..b15` of a byte pair and
the `and` `an` of its bytes; one multiplicity column per checked column and per byte lookup. -/
def rTable : EmitTable :=
  {{ name := "r"
    logRows := 16
    columns := .preprocessedIndex "v" :: (rDataCols.map .committed ++ wRangeCols.map (fun p => .committed p.2.2) ++
      wScaledCols.map (fun p => .committed p.2.2) ++ rAndMults.map .committed) }}

/-- `a + 2^16 b`. -/
def lo2 (a b : String) : EmitExpr := .add [.col a, .mul [.const 65536, .col b]]

def wGate (nm q : String) (body : EmitExpr) : EmitPolyGate :=
  {{ name := nm, table := "w", expr := .mul [.col q, body] }}

/-- `(a + b + cin) − (s + 2^32 cout)`. -/
def sumEq (a b s cin cout : EmitExpr) : EmitExpr :=
  .sub (.add [a, b, cin]) (.add [s, .mul [.const 4294967296, cout]])

/-- `p − (s + 2^32 k)`. -/
def carryEq (p s k : EmitExpr) : EmitExpr := .sub p (.add [s, .mul [.const 4294967296, k]])

/-- The partial products of the limbs of `x` and `y` by weight: `P0` has weights `1, 2^16`,
`P1` weights `2^32, 2^48`, `P2` weights `2^64, 2^80`, `P3` weight `2^96`. -/
def mulP0 : EmitExpr := {P0}
def mulP1 : EmitExpr := {P1}
def mulP2 : EmitExpr := {P2}
def mulP3 : EmitExpr := {P3}

/-- The low and high byte of a byte pair of `r`. -/
def lo8 : EmitExpr := {lo8}
def hi8 : EmitExpr := {hi8}
/-- The bitwise product of the two bytes. -/
def andBits : EmitExpr := {andv}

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
{chr(10).join(f'def gBoolB{i} := mkBoolGate "bool_b{i}" "r" "b{i}"' for i in range(16))}
/-- The `and` column of `r` is the bitwise product of its two bytes. -/
def gAndBits : EmitPolyGate := {{ name := "and_bits", table := "r", expr := .sub (.col "an") andBits }}

/-- The gates of table `w`. -/
def wGatesW : List EmitPolyGate :=
  [gBoolC0, gBoolC1, gBoolE, gAddLo, gAddHi, gSubLo, gSubHi, gLtuLo, gLtuHi, gLtuOLo, gLtuOHi,
    gMulLo, gMulHi, gMulhL0, gMulhL1, gMulhH0, gMulhH1, gAndLo, gAndHi, gOrLo, gOrHi, gXorLo, gXorHi,
    gMuxZ, gMuxTLo, gMuxTHi, gMuxOLo, gMuxOHi, gConstLo, gConstHi, gPubLo, gPubHi]

/-- The gates of table `r`. -/
def rGates : List EmitPolyGate :=
  [{', '.join(f'gBoolB{i}' for i in range(16))}, gAndBits]

def wGates : List EmitPolyGate := wGatesW ++ rGates

/-- Operand copy `(xi, a0, a1, a2, a3)` is the four limbs of wire `xi`. -/
def wirePull (nm xi a0 a1 a2 a3 m : String) : EmitLogUpPull :=
  {{ name := nm, source := "w", target := "w", selector := .const 1, multiplicity := m
    sourceTuple := [.col xi, .col a0, .col a1, .col a2, .col a3]
    targetTuple := [.col "idx", .col "o0", .col "o1", .col "o2", .col "o3"] }}

/-- Column `col` of `w` is below `65536` on every row. -/
def rangePull (nm col m : String) : EmitLogUpPull :=
  {{ name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.col col], targetTuple := [.col "v"] }}

/-- `16 · col` is below `65536` on every row. -/
def scaledPull (nm col m : String) : EmitLogUpPull :=
  {{ name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.mul [.const 16, .col col]], targetTuple := [.col "v"] }}

/-- `(xb, yb, a)` is a byte pair and its `and`. -/
def andLoPull (nm xb yb a m : String) : EmitLogUpPull :=
  {{ name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.col xb, .col yb, .col a], targetTuple := [lo8, hi8, .col "an"] }}

/-- `(x − xb, y − yb, a)` is `2^8` times a byte pair, and the `and` of that pair. -/
def andHiPull (nm x xb y yb a m : String) : EmitLogUpPull :=
  {{ name := nm, source := "w", target := "r", selector := .const 1, multiplicity := m
    sourceTuple := [.sub (.col x) (.col xb), .sub (.col y) (.col yb), .col a]
    targetTuple := [.mul [.const 256, lo8], .mul [.const 256, hi8], .col "an"] }}

/-- The three operand copies. -/
def wWirePulls : List EmitLogUpPull :=
  [wirePull "wire_x" "xi" "x0" "x1" "x2" "x3" "mx",
    wirePull "wire_y" "yi" "y0" "y1" "y2" "y3" "my",
    wirePull "wire_z" "zi" "z0" "z1" "z2" "z3" "mz"]

/-- The byte lookups of the four limb pairs of `x` and `y`. -/
def wAndPulls : List EmitLogUpPull :=
  [{', '.join(f'andLoPull "and_l{k}" "xb{k}" "yb{k}" "a{2*k}" "ml{k}"' for k in range(4))},
    {', '.join(f'andHiPull "and_h{k}" "x{k}" "xb{k}" "y{k}" "yb{k}" "a{2*k+1}" "mh{k}"' for k in range(4))}]

def wPulls : List EmitLogUpPull :=
  wWirePulls ++ wRangeCols.map (fun p => rangePull p.1 p.2.1 p.2.2) ++
    wScaledCols.map (fun p => scaledPull p.1 p.2.1 p.2.2) ++ wAndPulls

def wDescriptor (c : WCircuit) : CanonicalDescriptor :=
  {{ tables := [wTable c, rTable]
    polyGates := wGates
    logupPulls := wPulls
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }}

'''
finish(p, s[:a]+s1+'\n'+mid+s2+s[b:], CHECK)
