import Dsig.Ir.UnifiedSatAndDcbor

/-! # `Dsig.Emit.GuardrailDescriptor` — a table of width-16 permutations over `Fp61`

The permutation table of `Aikwua.StateChainDescriptor`: the 12 rate inputs and one column per S-box
output are committed, each S-box is one cubic gate, and the linear layers are folded into the gate
expressions. The capacity inputs are the constant `0`. A bus answers requests for the hash of a row.
-/

namespace Dsig.Emit.Guardrail

open Dsig.Ir
open Dsig.Piop

set_option autoImplicit false

/-! ## 1. Width-16 `Poseidon2` over `p61`, generic in the carrier -/

/-- Round constants in application order: `4 × 16` initial external, `22` internal,
    `4 × 16` terminal external. -/
def roundConstants : List Nat := [
  165747798327160891, 189697386920234242, 1027097398859407951, 515908736440357430, 385327864917403796,
  1046730726976998375, 477612574488011614, 614817664857235695, 1117311447947780063, 1302525716841528511,
  1437819158946219262, 2039893007032765153, 1976100707059502547, 880224063211876231, 1317676529012886595,
  1576808437674858879, 128621597224110465, 1013087491866279390, 82012154107495855, 373982940740602859,
  437536667027610965, 871924372439150390, 1321449215903918164, 246841945342649539, 781003854810844675,
  345445560366393005, 1346358036905030460, 1579323178561886406, 1330614606788698003, 308601857062236653,
  26519999913915316, 255112244064604144, 970432538414307017, 1340360955772992860, 994311485117255325,
  497722909129843967, 522703936037041931, 594517904169614026, 269153596776311180, 886525478285957623,
  1655789024746401239, 2008049605973991628, 1496687687243840398, 753799818154647964, 1515371360145316889,
  669598751049841019, 33806453873282831, 1885150803368004308, 1316917966567050213, 2104225103497747105,
  749139770445995979, 1516538391756893231, 1683775767687137311, 480796789717479942, 756216838536761395,
  825383839945333776, 2281638654326286761, 790661383019167529, 2095838451796180246, 467854188532505749,
  140599492379897753, 461216969138235536, 2281532180540363788, 582345324264694562, 484977991717872751,
  415390100080452977, 1916115499016163424, 2069521710456541098, 1148096516540722416, 1853777079922799664,
  1005672476513178870, 299859311163081028, 2282538528258148835, 1893609483745579148, 184109857549008620,
  1622411357847928088, 709169658965000610, 446181046358303093, 1768552021254583551, 1515733617085908872,
  617777823377104155, 202542557581410742, 1841818727312056706, 1643076272173482531, 101859001686454456,
  109607564867618283, 1785862108681341036, 2286722538337399977, 1635852928201826088, 92872254987400553,
  1928710128794410327, 729414057746732302, 687820373038750340, 1917316832055774078, 314667945833193613,
  1164908778487720387, 220880989163351056, 1594895368270881741, 821772699512899206, 523005639626306907,
  1829098114194812645, 861623351161914326, 825687847640477700, 1193522811860744083, 987336361911783319,
  475640753491719418, 592290568784587012, 1470970439287980710, 734391498669588593, 1603967924838630219,
  1745664146645863872, 1093304584411736497, 434998709365729459, 179812178896183256, 120274584906139071,
  2077856704394822193, 2131855245731154071, 1873228983014596436, 293506335715145744, 1792383918550802144,
  578923881678153833, 619249626949621315, 1216111282005796521, 419164297473637703, 1628733019259713756,
  954191810420243269, 1069340983252872214, 124076166556304101, 1559268771777510553, 1070010719272176437,
  1955837332742326245, 444478206718843448, 1299563904574034679, 859922430331700307, 145776793006863192,
  1945817393831649618, 44999661838260978, 975549034916837420, 299273245037369870, 1388459083645096725,
  977837919379990892, 1743054250618257639, 584144454738578155, 1039928429351970698, 1315282148660104623,
  123027098031887149, 2259922205238333826, 1470605346840089286, 940778075097377003, 1413277062889286651
]

def poseidonWidth : Nat := 16
def poseidonRate : Nat := 12
def fullHalf : Nat := 4
def partialRounds : Nat := 22

def rcExtInit (r i : Nat) : Nat := roundConstants.getD (16 * r + i) 0
def rcInternal (r : Nat) : Nat := roundConstants.getD (64 + r) 0
def rcExtTerm (r i : Nat) : Nat := roundConstants.getD (86 + 16 * r + i) 0

/-- The operations the permutation needs from its carrier. `sbox` receives the name of the
    S-box it is computing. -/
structure PermOps (α : Type) where
  zero : α
  add : α → α → α
  scale : Nat → α → α
  addConst : α → Nat → α
  sbox : String → α → α

section Perm
variable {α : Type} (O : PermOps α)

def at_ (s : List α) (i : Nat) : α := s.getD i O.zero

/-- The `4 × 4` block `[[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]`. -/
def mds4 (x0 x1 x2 x3 : α) : List α :=
  let t0 := O.add x0 x1
  let t1 := O.add x2 x3
  let t2 := O.add (O.add x1 x1) t1
  let t3 := O.add (O.add x3 x3) t0
  let t4 := O.add (O.scale 4 t1) t3
  let t5 := O.add (O.scale 4 t0) t2
  let t6 := O.add t3 t5
  let t7 := O.add t2 t4
  [t6, t5, t7, t4]

/-- External layer `circ(2·M4, M4, M4, M4)`. -/
def matExternal (s : List α) : List α :=
  let blocks := (List.range 4).flatMap fun b =>
    mds4 O (at_ O s (4 * b)) (at_ O s (4 * b + 1)) (at_ O s (4 * b + 2)) (at_ O s (4 * b + 3))
  let sums := (List.range 4).map fun j =>
    O.add (O.add (at_ O blocks j) (at_ O blocks (4 + j)))
      (O.add (at_ O blocks (8 + j)) (at_ O blocks (12 + j)))
  (List.range 16).map fun i => O.add (at_ O blocks i) (at_ O sums (i % 4))

/-- Internal layer `1 + diag(-2, 1, 2, 4, …, 2^14)`. -/
def matInternal (s : List α) : List α :=
  let sum := s.foldl O.add O.zero
  (List.range 16).map fun i =>
    if i = 0 then O.add sum (O.scale (p61 - 2) (at_ O s 0))
    else O.add sum (O.scale (2 ^ (i - 1)) (at_ O s i))

def fullRound (tag : String) (rc : Nat → Nat → Nat) (s : List α) (r : Nat) : List α :=
  matExternal O ((List.range 16).map fun i =>
    O.sbox s!"{tag}{r}_{i}" (O.addConst (at_ O s i) (rc r i)))

def partialRound (s : List α) (r : Nat) : List α :=
  matInternal O ((List.range 16).map fun i =>
    if i = 0 then O.sbox s!"p{r}" (O.addConst (at_ O s 0) (rcInternal r)) else at_ O s i)

/-- The permutation: an external layer, `4` full rounds, `22` partial rounds, `4` full rounds. -/
def permute (s : List α) : List α :=
  let s := matExternal O s
  let s := (List.range fullHalf).foldl (fullRound O "f" rcExtInit) s
  let s := (List.range partialRounds).foldl (partialRound O) s
  (List.range fullHalf).foldl (fullRound O "g" rcExtTerm) s

end Perm

/-- The carrier `Nat` modulo `p61`. -/
def natOps : PermOps Nat where
  zero := 0
  add a b := (a + b) % p61
  scale c a := (c * a) % p61
  addConst a c := (a + c) % p61
  sbox _ x := (x * x % p61) * x % p61

/-- The permutation on canonical residues. -/
def permuteNat (s : List Nat) : List Nat := permute natOps s

/-- Known answer shared with the Rust permutation: input `(1, …, 12, 0, 0, 0, 0)`. -/
def permuteKatInput : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 0, 0, 0]

def permuteKatOutput : List Nat := [
  906882944078304346, 485323831055847716, 2135443702795363075, 887161628451085632,
  147763403069783424, 1572595161151887575, 1795090120410770769, 1967539513291735578,
  701490114437589007, 19080384607210215, 1584169599758297182, 309340818310727727,
  2029106706190622868, 640732276316193565, 578290219424427366, 282751783851681339]

set_option maxRecDepth 100000 in
/-- The permutation reproduces the known answer the Rust permutation is tested against. -/
theorem permuteNat_kat : permuteNat permuteKatInput = permuteKatOutput := by decide

/-! ## 2. Affine forms over column names -/

/-- `const + Σ coeff · column`, coefficients reduced modulo `p61`, one entry per column. -/
structure Lin where
  const : Nat
  terms : List (String × Nat)
  deriving Repr, DecidableEq

namespace Lin

def zero : Lin := ⟨0, []⟩
def ofCol (n : String) : Lin := ⟨0, [(n, 1)]⟩
def ofConst (c : Nat) : Lin := ⟨c % p61, []⟩

def addTerm (ts : List (String × Nat)) (n : String) (c : Nat) : List (String × Nat) :=
  match ts with
  | [] => [(n, c % p61)]
  | (m, d) :: rest => if m = n then (m, (d + c) % p61) :: rest else (m, d) :: addTerm rest n c

def add (a b : Lin) : Lin :=
  ⟨(a.const + b.const) % p61, b.terms.foldl (fun ts t => addTerm ts t.1 t.2) a.terms⟩

def scale (c : Nat) (a : Lin) : Lin :=
  ⟨(c * a.const) % p61, a.terms.map fun t => (t.1, (c * t.2) % p61)⟩

def addConst (a : Lin) (c : Nat) : Lin := ⟨(a.const + c) % p61, a.terms⟩

def neg (a : Lin) : Lin := scale (p61 - 1) a
def sub (a b : Lin) : Lin := add a (neg b)

/-- The affine form as a descriptor expression: zero coefficients dropped, unit coefficients
    bare, and no one-element sums or products. -/
def toExpr (l : Lin) : EmitExpr :=
  let ts := (l.terms.filter fun t => t.2 ≠ 0).map fun t =>
    if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]
  let ts := if l.const = 0 then ts else ts ++ [EmitExpr.const l.const]
  match ts with
  | [] => .const 0
  | [e] => e
  | es => .add es

/-- Value under an assignment of residues to columns. -/
def eval (env : String → Nat) (l : Lin) : Nat :=
  l.terms.foldl (fun acc t => (acc + t.2 * env t.1) % p61) (l.const % p61)

end Lin

/-- The symbolic carrier: every S-box output is the column named by its tag. -/
def linOps : PermOps Lin where
  zero := Lin.zero
  add := Lin.add
  scale := Lin.scale
  addConst := Lin.addConst
  sbox name _ := Lin.ofCol name

/-- The carrier that records each S-box input beside its symbolic output. -/
def traceOps : PermOps (Lin × List (String × Lin)) where
  zero := (Lin.zero, [])
  add a b := (Lin.add a.1 b.1, [])
  scale c a := (Lin.scale c a.1, [])
  addConst a c := (Lin.addConst a.1 c, [])
  sbox name x := (Lin.ofCol name, [(name, x.1)])

def inputName (i : Nat) : String := s!"in_{i}"

/-- The symbolic input state: 12 rate columns and 4 capacity zeros. -/
def symbolicInput : List Lin :=
  (List.range 16).map fun i => if i < poseidonRate then Lin.ofCol (inputName i) else Lin.zero

/-- The four output limbs as affine forms over the last round's S-box columns. -/
def outputForms : List Lin := (permute linOps symbolicInput).take 4

/-- The first five output limbs as affine forms over the last round's S-box columns
    (limb 4 supplies the 5th coefficient of the `Ext5` slash-line slope). -/
def outputForms5 : List Lin := (permute linOps symbolicInput).take 5

/-- A full round over `linOps` that also records its 16 S-boxes `(output column, affine input)`. -/
def sboxFullStep (tag : String) (rc : Nat → Nat → Nat)
    (acc : List Lin × List (String × Lin)) (r : Nat) : List Lin × List (String × Lin) :=
  let ins := (List.range 16).map fun i => Lin.addConst (acc.1.getD i Lin.zero) (rc r i)
  let names := (List.range 16).map fun i => s!"{tag}{r}_{i}"
  (matExternal linOps (names.map Lin.ofCol), acc.2 ++ names.zip ins)

/-- A partial round over `linOps` that also records its one S-box. -/
def sboxPartialStep (acc : List Lin × List (String × Lin)) (r : Nat) :
    List Lin × List (String × Lin) :=
  let x := Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r)
  let name := s!"p{r}"
  (matInternal linOps ((List.range 16).map fun i =>
    if i = 0 then Lin.ofCol name else acc.1.getD i Lin.zero), acc.2 ++ [(name, x)])

/-- Every S-box as `(output column, affine input)`, in application order. It unfolds to the
    three folds of `permute` over the recording steps, so a proof about those folds applies to
    it without evaluating them. -/
def sboxSchedule : List (String × Lin) :=
  ((List.range fullHalf).foldl (sboxFullStep "g" rcExtTerm)
    ((List.range partialRounds).foldl sboxPartialStep
      ((List.range fullHalf).foldl (sboxFullStep "f" rcExtInit)
        (matExternal linOps symbolicInput, ([] : List (String × Lin)))))).2

/-- One cubic gate per S-box: `out - in^3`. -/
def sboxGates (table : String) : List EmitPolyGate :=
  sboxSchedule.map fun (name, x) =>
    { name := s!"sbox_{name}", table := table, expr := .sub (.col name) (.pow x.toExpr 3) }

/-- Fill the S-box columns of one permutation row from its 12 rate inputs. -/
def sboxWitness (inputs : List Nat) : List (String × Nat) :=
  sboxSchedule.foldl (fun (acc : List (String × Nat)) (nx : String × Lin) =>
    let env (n : String) : Nat :=
      match acc.find? (·.1 = n) with
      | some v => v.2
      | none => 0
    let x := nx.2.eval env
    acc ++ [(nx.1, (x * x % p61) * x % p61)])
    ((List.range poseidonRate).map fun i => (inputName i, inputs.getD i 0))

/-- The output limbs read off a filled row. -/
def outputOfWitness (w : List (String × Nat)) : List Nat :=
  outputForms.map (Lin.eval fun n => match w.find? (·.1 = n) with | some v => v.2 | none => 0)

/-! ## 3. Domain tags, shape and column names -/

def domState : Nat := 1
def domNullifier : Nat := 2
def domSlope : Nat := 3
def domNode : Nat := 4
def domDepositKey : Nat := 5

def digestLimbs : Nat := 4
def secretLimbs : Nat := 4
def saltLimbs : Nat := 2
def capBits : Nat := 32
def ewmaBits : Nat := 16
def spendBits : Nat := 40
def epochBits : Nat := 40

def names (pfx : String) (n : Nat) : List String := (List.range n).map fun i => s!"{pfx}_{i}"
def cols (pfx : String) (n : Nat) : List EmitExpr := (names pfx n).map EmitExpr.col

/-- `Σ 2^i · pfx_i` over `n` bit columns. -/
def bitSum (pfx : String) (n : Nat) : EmitExpr :=
  .add ((List.range n).map fun i =>
    if i = 0 then EmitExpr.col s!"{pfx}_{i}" else .mul [.const (2 ^ i), .col s!"{pfx}_{i}"])

def boolGates (table pfx : String) (n : Nat) : List EmitPolyGate :=
  (names pfx n).map fun c => mkBoolGate s!"bool_{c}" table c

def eqGate (name table : String) (lhs rhs : EmitExpr) : EmitPolyGate :=
  { name := name, table := table, expr := .sub lhs rhs }

def zeros (n : Nat) : List EmitExpr := (List.range n).map fun _ => EmitExpr.const 0

/-- Preprocessed 0/1 column that is `1` exactly on rows `lo ≤ r < hi`. -/
def rangeSelector (name : String) (logRows lo hi : Nat) : EmitColumn :=
  .preprocessedValues name ((List.range (1 <<< logRows)).map fun r =>
    if lo ≤ r ∧ r < hi then 1 else 0)

/-! ## 4. The permutation table -/

/-- Columns of a permutation table with `ioRows` hash rows followed by `depth` Merkle rows. -/
def permColumns (logRows ioRows depth : Nat) : List EmitColumn :=
  [.preprocessedIndex "idx", rangeSelector "sel_io" logRows 0 ioRows] ++
  (if depth = 0 then [] else [rangeSelector "is_merkle" logRows ioRows (ioRows + depth)]) ++
  (names "in" poseidonRate).map EmitColumn.committed ++
  (if depth = 0 then [] else
    (names "cur" digestLimbs ++ names "sib" digestLimbs ++ ["dir"]).map EmitColumn.committed) ++
  sboxSchedule.map fun nx => EmitColumn.committed nx.1

/-- On a Merkle row the input is `(domNode, left, right, 0, 0, 0)`, with `(left, right)` equal
    to `(cur, sib)` when `dir = 0` and to `(sib, cur)` when `dir = 1`. -/
def merkleGates (table : String) : List EmitPolyGate :=
  let sel (e : EmitExpr) : EmitExpr := .mul [.col "is_merkle", e]
  let pick (a b : String) : EmitExpr :=
    .add [.col a, .mul [.col "dir", .sub (.col b) (.col a)]]
  [mkBoolGate "bool_dir" table "dir",
   { name := "merkle_dom", table := table, expr := sel (.sub (.col "in_0") (.const domNode)) }] ++
  (List.range digestLimbs).map (fun j =>
    { name := s!"merkle_left_{j}", table := table,
      expr := sel (.sub (.col s!"in_{1 + j}") (pick s!"cur_{j}" s!"sib_{j}")) }) ++
  (List.range digestLimbs).map (fun j =>
    { name := s!"merkle_right_{j}", table := table,
      expr := sel (.sub (.col s!"in_{5 + j}") (pick s!"sib_{j}" s!"cur_{j}")) }) ++
  (List.range 3).map (fun j =>
    { name := s!"merkle_pad_{j}", table := table, expr := sel (.col s!"in_{9 + j}") })

def outputExprs : List EmitExpr := outputForms.map Lin.toExpr

/-- The 5th Poseidon2 output limb (`state[4]`) as a descriptor expression. -/
def outputExpr4 : EmitExpr := (outputForms5.getD 4 Lin.zero).toExpr

/-- The bus term every hash row answers: `(row, 12 inputs, 4 output limbs)`. -/
def ioPop (table : String) : EmitLinMemTerm :=
  { op := "pop", table := table, multiplicity := .col "sel_io",
    tuple := [EmitExpr.col "idx"] ++ cols "in" poseidonRate ++ outputExprs }

/-- A request from another table for the hash at row `row`. -/
def ioPush (table mult : String) (row : Nat) (inputs outputs : List EmitExpr) : EmitLinMemTerm :=
  { op := "push", table := table, multiplicity := .col mult,
    tuple := [EmitExpr.const row] ++ inputs ++ outputs }

end Dsig.Emit.Guardrail
