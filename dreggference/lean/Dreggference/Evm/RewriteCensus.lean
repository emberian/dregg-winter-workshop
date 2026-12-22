-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegCost

/-!
# `evm-rewrite-census`: which circuit rewritings would pay on a recorded block

`evm-rewrite-census <recording dir>` replays a recorded block, lifts every executed basic block to
its template as `evm-seg-cost --lift` does (`SegCost.tmplOf`, key `(code, start)`, the same
coverage rule) and measures, per distinct template and over the executed instances, how often
each candidate rewriting of the template's circuit applies and what it would save.

**Node costs.** Each template's path circuit is lowered node by node in `breakdown`'s order (one
memo; definitions, conditions, outputs, storage records). A node's cost is what `compileE` emits
for it with its operands already in the memo, counted as it stands after linear elimination:
AND rows that are not linear (`SlabLinElim.linPart` is `none`), multiplication rows, and words
less the linear rows (each linear row eliminates about one word). A Keccak term's permutations
are calls (600 rows and 575 words each leave the circuit), as in the keys.

**Rewritings priced by the lowering.** Where a rewriting is a node (a multiplication by a
literal as shifts and additions, `ISZERO` of a 0/1 word as `XOR 1`, a memory read over a
shorter write chain), the rewritten node is lowered in the same memo from the same state and its
cost is the `after` column. Where it is a narrower gadget (operands proved below `2^64k`), the
gadget of `LowerArith`/`Word256` runs on the operand limbs with the zero limbs dropped. Other
columns are estimates and are printed as such.

**Executions.** Every executed arithmetic instruction in a covered block records its operands'
widths per `(code, pc)`; the narrowing a width-specialised key could reach is priced with the same
gadgets at the widths observed. `KECCAK256` inputs are hashed from memory to count repeats in a
frame, a transaction and the block; repeated templates in a frame (loops) and frame-invariant
subexpressions are counted per frame; short pure `if` arms (a `JUMPI` whose one successor is a
few pure instructions that jump to the other) are counted per execution.

Prices (one core): AND row 0.3 us, committed word 0.4 us, multiplication row 19.6 us, table access
2 us, Keccak-f 100 us.
-/

namespace Dreggference.Evm.RewriteCensus
open Jaune Recording Census
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabGadgets PanZk.Zkvm.Word256

/-! ## Prices and costs -/

def usAnd : Float := 0.3
def usWord : Float := 0.4
def usMul : Float := 19.6
def usTab : Float := 2.0
def usKf : Float := 100.0

/-- Rows and words as they stand after linear elimination. -/
structure C where
  ands : Nat := 0
  muls : Nat := 0
  words : Nat := 0
deriving Inhabited

def C.add (a b : C) : C := ⟨a.ands + b.ands, a.muls + b.muls, a.words + b.words⟩
def C.scale (n : Nat) (a : C) : C := ⟨n * a.ands, n * a.muls, n * a.words⟩
def C.us (a : C) : Float := usAnd * a.ands.toFloat + usMul * a.muls.toFloat + usWord * a.words.toFloat
instance : Add C := ⟨C.add⟩

/-- A candidate's occurrences, its cost now and after the rewriting, the table accesses the
rewritten form adds and the Keccak-f permutations it removes. -/
structure Tally where
  n : Nat := 0
  now : C := {}
  after : C := {}
  tab : Int := 0
  kf : Nat := 0
deriving Inhabited

def Tally.add (a b : Tally) : Tally :=
  ⟨a.n + b.n, a.now + b.now, a.after + b.after, a.tab + b.tab, a.kf + b.kf⟩
def Tally.scale (k : Nat) (a : Tally) : Tally :=
  ⟨k * a.n, a.now.scale k, a.after.scale k, (k : Int) * a.tab, k * a.kf⟩
def Tally.savedUs (t : Tally) : Float :=
  t.now.us - t.after.us - usTab * Float.ofInt t.tab + usKf * t.kf.toFloat

abbrev Tallies := Std.HashMap String Tally

def Tallies.note (b : Tallies) (k : String) (t : Tally) : Tallies := b.insert k ((b.getD k {}).add t)

def effDelta (s0 s1 : SlabSt) : C :=
  let n := s1.rowsRev.length - s0.rowsRev.length
  let lin := (s1.rowsRev.take n).countP fun r => (Dsig.Compiler.SlabLinElim.linPart r).isSome
  let w := s1.nextWord - s0.nextWord
  ⟨n - lin, s1.mulRowsRev.length - s0.mulRowsRev.length, w - min w lin⟩

/-- A carry row of `addChainW` (`carryRow`): its third side holds a carry word and the same word
shifted left by one. -/
def isCarry (r : SlabAndRow) : Bool :=
  r.c.terms.any fun (i, op) => op == .id && r.c.terms.contains (i, .sll 1)

def carriesOf (s0 s1 : SlabSt) : Nat :=
  ((s1.rowsRev.take (s1.rowsRev.length - s0.rowsRev.length)).filter isCarry).length

/-! ## Numbers -/

def W : Nat := 2 ^ 256
def bitlen (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1
def limbsOf (w : Nat) : Nat := max 1 ((w + 63) / 64)
def isPow2 (v : Nat) : Bool := v != 0 && (v &&& (v - 1)) == 0

def powMod (b e m : Nat) : Nat := Id.run do
  let mut r := 1 % m
  let mut x := b % m
  let mut k := e
  while k > 0 do
    if k % 2 = 1 then r := r * x % m
    x := x * x % m
    k := k / 2
  return r

/-- Miller-Rabin on twelve bases (a classification, not a certificate). -/
def isPrime (n : Nat) : Bool := Id.run do
  if n < 2 then return false
  if n < 4 then return true
  if n % 2 = 0 then return false
  let mut d := n - 1
  let mut s := 0
  while d % 2 = 0 do
    d := d / 2
    s := s + 1
  for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] do
    if a % n == 0 then continue
    let mut x := powMod a d n
    if x == 1 || x == n - 1 then continue
    let mut comp := true
    for _ in [1:s] do
      x := x * x % n
      if x == n - 1 then
        comp := false
        break
    if comp then return false
  return true

/-- The non-adjacent form of `n`: signed digits, the highest first. -/
partial def naf (n k : Nat) (acc : List (Int × Nat)) : List (Int × Nat) :=
  if n = 0 then acc
  else if n % 2 = 1 then
    if n % 4 = 3 then naf ((n + 1) / 2) (k + 1) ((-1, k) :: acc)
    else naf ((n - 1) / 2) (k + 1) ((1, k) :: acc)
  else naf (n / 2) (k + 1) acc

def shlE (k : Nat) (x : Sym.Expr) : Sym.Expr := if k = 0 then x else .op2 .shl (.lit k) x

/-- `x * v mod 2^256` as shifts, additions and subtractions (its non-adjacent form). -/
def mulByShifts (x : Sym.Expr) (v : Nat) : Sym.Expr :=
  let ds := (naf v 0 []).filter (·.2 < 256)
  match ds with
  | [] => .lit 0
  | (d, k) :: rest =>
    let first : Sym.Expr := if d = 1 then shlE k x else .op2 .sub (.lit 0) (shlE k x)
    rest.foldl (fun acc (d, k) => if d = 1 then .op2 .add acc (shlE k x) else .op2 .sub acc (shlE k x)) first

def litClass (v : Nat) : String :=
  let w := (naf v 0 []).length
  if isPow2 (v + 1) then "2^a - 1"
  else if w ≤ 2 then "2^a +- 2^b"
  else if w ≤ 4 then "3-4 signed digits"
  else if w ≤ 8 then "5-8 signed digits"
  else if w ≤ 16 then "9-16 signed digits"
  else "17+ signed digits"

/-! ## What a node is known to be -/

/-- A node's width bound in bits (from its own form), whether it is a function of the frame's
call alone (literals, context words, call data at fixed offsets), and a structural hash. -/
structure Info where
  wd : Nat := 256
  inv : Bool := false
  h : UInt64 := 0
deriving Inhabited

def envWidth : Sym.EnvOp → Nat
  | .address | .origin | .caller | .coinbase => 160
  | .calldatasize | .codesize => 32
  | .number | .timestamp | .gaslimit | .chainid | .slotnum => 64
  | _ => 256

def leadZeroBytes : Sym.Data → Nat
  | .zeros l _ => l
  | .lit bs _ => (bs.takeWhile (· == 0)).length
  | _ => 0

partial def dataInfo (look : Sym.Expr → Info) : Sym.Data → Bool × UInt64
  | .nil => (true, 7)
  | .cons w ws => let i := look w; let (b, h) := dataInfo look ws; (i.inv && b, mixHash (mixHash 8 i.h) h)
  | .part e s l ws =>
    let i := look e; let (b, h) := dataInfo look ws
    (i.inv && b, mixHash (mixHash (mixHash 9 i.h) (hash (s, l))) h)
  | .cd b o l ws =>
    let i : Info := match b with | .lit n => { inv := true, h := hash n } | _ => look b
    let (bb, h) := dataInfo look ws
    (i.inv && bb, mixHash (mixHash 10 i.h) (mixHash (hash (o, l)) h))
  | .lit bs ws => let (b, h) := dataInfo look ws; (b, mixHash (mixHash 11 (hash bs)) h)
  | .zeros l ws => let (b, h) := dataInfo look ws; (b, mixHash (mixHash 12 (hash l)) h)
  | .rd j o l ws => let (_, h) := dataInfo look ws; (false, mixHash (hash (j, o, l)) h)
  | .mem _ _ _ _ ws => let (_, h) := dataInfo look ws; (false, mixHash 13 h)

def w2 (o : Sym.Op2) (a b : Sym.Expr) (wa wb : Nat) : Nat :=
  match o with
  | .add => min 256 (max wa wb + 1)
  | .mul => min 256 (wa + wb)
  | .div => wa
  | .mod => match b with
    | .lit n => if n % W = 0 then 0 else min wa (bitlen (n % W - 1))
    | _ => min wa wb
  | .lt | .gt | .slt | .sgt | .eq => 1
  | .and => min wa wb
  | .or | .xor => max wa wb
  | .byte => 8
  | .shl => match a with | .lit n => if n % W ≥ 256 then 0 else min 256 (wb + n % W) | _ => 256
  | .shr => match a with | .lit n => wb - min wb (n % W) | _ => wb
  | .exp => match a with | .lit n => if n % W ≤ 1 then 1 else 256 | _ => 256
  | _ => 256

def infoOf (look : Sym.Expr → Info) (defI : Nat → Option Info) : Sym.Expr → Info
  | .lit n => ⟨bitlen (n % W), true, mixHash 1 (hash (n % W))⟩
  | .arg b o => match b with
    | .lit n => ⟨256, true, mixHash (mixHash 2 (hash n)) (hash o)⟩
    | _ => let i := look b; ⟨256, i.inv, mixHash (mixHash 3 i.h) (hash o)⟩
  | .env e => ⟨envWidth e, true, mixHash 4 (hash e.ctorIdx)⟩
  | .obs i => match defI i with
    | some x => x
    | none => ⟨256, false, mixHash 5 (hash i)⟩
  | .op1 o a =>
    let x := look a
    let w := match o with | .iszero => 1 | .clz => 9 | _ => 256
    ⟨w, x.inv, mixHash (mixHash 6 (hash o.ctorIdx)) x.h⟩
  | .op2 o a b =>
    let x := look a; let y := look b
    ⟨w2 o a b x.wd y.wd, x.inv && y.inv, mixHash (mixHash (mixHash 14 (hash o.ctorIdx)) x.h) y.h⟩
  | .op3 o a b c =>
    let x := look a; let y := look b; let z := look c
    ⟨z.wd, x.inv && y.inv && z.inv, mixHash (mixHash (mixHash (mixHash 15 (hash o.ctorIdx)) x.h) y.h) z.h⟩
  | .keccak d => let (b, h) := dataInfo look d; ⟨256, b, mixHash 16 h⟩
  | .word d => let (b, h) := dataInfo look d; ⟨8 * (d.size - min d.size (leadZeroBytes d)), b, mixHash 17 h⟩
  | .load _ _ => ⟨256, false, 18⟩
  | .rdsize j => ⟨32, false, mixHash 19 (hash j)⟩
  | .keccakR _ _ _ => ⟨256, false, 20⟩

/-! ## Narrow gadgets -/

/-- The lowering's gadget of the instruction byte `b` on operand limbs, with operands of `la`,
`lb`, `lc` limbs: the multiplier and the modular operations with the upper limbs zero (the
multiplier skips zero limbs), the carry chains, zero tests and divisions on the low limbs. -/
def narrowOp (b : Nat) (xs ys zs : List SlabLin) (la lb lc : Nat) : SlabM Unit := do
  let pad (l : List SlabLin) (k : Nat) : List SlabLin :=
    (List.range 4).map fun i => if i < k then l.getD i SlabLin.zero else SlabLin.zero
  let tk (l : List SlabLin) (k : Nat) := l.take (max k 1)
  if b == 0x01 then
    let n := max la lb
    let _ ← addW (tk xs n) (tk ys n)
  else if b == 0x02 then
    let _ ← mulLoW (pad xs la) 4 (pad ys lb)
  else if b == 0x03 || b == 0x10 || b == 0x11 then
    let n := max la lb
    let _ ← subW (tk xs n) (tk ys n)
  else if b == 0x04 || b == 0x06 then
    let _ ← divModW (tk xs la) (tk ys lb)
  else if b == 0x08 then
    let _ ← Sym.addmodL (pad xs la) (pad ys lb) (pad zs lc)
  else if b == 0x09 then
    let _ ← Sym.mulmodL (pad xs la) (pad ys lb) (pad zs lc)
  else if b == 0x14 then
    let n := max la lb
    let _ ← isZeroW (List.zipWith SlabLin.xor (tk xs n) (tk ys n))
  else if b == 0x15 then
    let _ ← isZeroW (tk xs la)
  else if b == 0x16 then
    let n := min la lb
    let _ ← andW (tk xs n) (tk ys n)
  else if b == 0x17 then
    let n := max la lb
    let _ ← andW (tk xs n) (tk ys n)

def opByte : Sym.Expr → Option Nat
  | .op2 .add .. => some 0x01 | .op2 .mul .. => some 0x02 | .op2 .sub .. => some 0x03
  | .op2 .div .. => some 0x04 | .op2 .mod .. => some 0x06
  | .op2 .lt .. => some 0x10 | .op2 .gt .. => some 0x11 | .op2 .eq .. => some 0x14
  | .op1 .iszero _ => some 0x15 | .op2 .and .. => some 0x16 | .op2 .or .. => some 0x17
  | .op3 .addmod .. => some 0x08 | .op3 .mulmod .. => some 0x09
  | _ => none

def kids3 : Sym.Expr → List Sym.Expr
  | .op1 _ a => [a]
  | .op2 _ a b => [a, b]
  | .op3 _ a b c => [a, b, c]
  | _ => []

def fresh (k : Nat) : SlabM (List SlabLin) := do
  let v ← allocPrivVec k
  pure (v.words.map WWord.lin)

/-- A gadget's cost on fresh operand limbs (`lits`: literal operands as constant limbs). -/
def gadgetCost (b : Nat) (lits : Array (Option Nat)) (ls : Array Nat) : C :=
  let prep : SlabM (List (List SlabLin)) := (List.range 3).mapM fun q =>
    match lits.getD q none with
    | some v => pure (Sym.litLins v)
    | none => fresh 4
  let (ops, s1) := prep.run SlabSt.empty
  let (_, s2) := (narrowOp b (ops.getD 0 []) (ops.getD 1 []) (ops.getD 2 []) (ls.getD 0 4) (ls.getD 1 4)
    (ls.getD 2 4)).run s1
  effDelta s1 s2

def runCost (m : SlabM Unit) (pre : Nat) : C :=
  let (_, s1) := (fresh pre).run SlabSt.empty
  let (_, s2) := m.run s1
  effDelta s1 s2

/-- The zero-divisor handling of `divModW` (zero test, mask, masked dividend, quotient rows and
the remainder bound's guard), which a divisor known nonzero does not need. -/
def zeroDivCost : C :=
  runCost (do
    let xs ← fresh 4
    let ys ← fresh 4
    let t ← orAllW ys
    let tw ← allocPrivWord
    emitRow (SlabAndRow.eqLin tw.lin t)
    let m ← isNonZeroMaskW tw
    let _ ← andW xs (List.replicate 4 m.lin)
    let q ← fresh 4
    emitRows (q.map fun x => ⟨x, m.lin.not, SlabLin.zero⟩)
    emitRow ⟨SlabLin.zero, m.lin, SlabLin.zero⟩) 0

/-- A select of one 256-bit word on a flag. -/
def selectCost : C :=
  runCost (do
    let f ← fresh 1
    let xs ← fresh 4
    let ys ← fresh 4
    let _ ← Sym.selectW (f.headD SlabLin.zero) xs ys) 0

/-- A 512/256 division (the whole of `FullMath.mulDiv` as one gadget): the 512-bit product and
the quotient and remainder of it by the denominator. -/
def mulDivCost : C :=
  runCost (do
    let xs ← fresh 4
    let ys ← fresh 4
    let ds ← fresh 4
    let p ← mulW xs ys
    let _ ← divModW p (ds ++ [SlabLin.zero, SlabLin.zero, SlabLin.zero, SlabLin.zero])) 0

/-! ## Memory reads -/

def baseOf (b : Sym.Expr) : Option Sym.Expr × Nat :=
  match b with | .lit n => (none, n % W) | _ => (some b, 0)

def sameAddr? (a b : Option Sym.Expr × Nat) : Option Bool :=
  match a.1, b.1 with
  | none, none => some (a.2 == b.2)
  | some x, some y => if x.beqP y then some (a.2 == b.2) else none
  | _, _ => none

partial def chainOf : Sym.Mem → List (Sym.Expr × Nat × Sym.Data) × Sym.Mem
  | .write h c o d => let (ws, bot) := chainOf h; ((c, o, d) :: ws, bot)
  | m => ([], m)

def rebuild (kept : List (Sym.Expr × Nat × Sym.Data)) (bot : Sym.Mem) : Sym.Mem :=
  kept.foldr (fun (c, o, d) acc => .write acc c o d) bot

/-- What reading one aligned word through a write chain costs the lowering. -/
structure MemSt where
  words : Nat := 0
  visits : Nat := 0
  baseChecks : Nat := 0
  winFalse : Nat := 0
  winTrue : Nat := 0
  undLC : Nat := 0
  undCC : Nat := 0
  fmpDecides : Nat := 0
  shadowed : Nat := 0
  addrAdds : Nat := 0
deriving Inhabited

def MemSt.add (a b : MemSt) : MemSt :=
  ⟨a.words + b.words, a.visits + b.visits, a.baseChecks + b.baseChecks, a.winFalse + b.winFalse,
   a.winTrue + b.winTrue, a.undLC + b.undLC, a.undCC + b.undCC, a.fmpDecides + b.fmpDecides,
   a.shadowed + b.shadowed, a.addrAdds + b.addrAdds⟩

/-- The fact "every computed memory base of the template is at least `0x80`" (Solidity's scratch
space and free memory pointer sit below it) decides a literal window below `0x80` against a
computed address. -/
def fmpFalse (A w : Option Sym.Expr × Nat) : Bool :=
  match A.1, w.1 with
  | some _, none => w.2 + 32 ≤ 0x80
  | none, some _ => A.2 + 32 ≤ 0x80
  | _, _ => false

/-- One aligned word `A` read through the writes `ws` (newest first): the lowering's work, and
the chains of two rewritings: `shadow` drops writes the address form decides elsewhere and stops
under a write that covers the word; `fmp` also drops writes the base fact decides elsewhere. -/
def readWord (A : Option Sym.Expr × Nat) (ws : List (Sym.Expr × Nat × Sym.Data)) :
    MemSt × (List (Sym.Expr × Nat × Sym.Data) × Bool) × (List (Sym.Expr × Nat × Sym.Data) × Bool) := Id.run do
  let mut st : MemSt := { words := 1, addrAdds := if A.1.isSome && A.2 != 0 then 1 else 0 }
  let mut k1 : Array (Sym.Expr × Nat × Sym.Data) := #[]
  let mut k2 : Array (Sym.Expr × Nat × Sym.Data) := #[]
  let mut stop1 := false
  let mut stop2 := false
  for (c, o, d) in ws do
    let (wb, wd) := baseOf c
    let s0 := wd + o
    let w0 := 32 * (s0 / 32)
    let s := s0 % 32
    st := { st with visits := st.visits + 1, baseChecks := st.baseChecks + (if wb.isSome then 1 else 0) }
    if stop1 then st := { st with shadowed := st.shadowed + 1 }
    let mut all1 := true
    let mut all2 := true
    let mut full := false
    for k in List.range (Sym.winCount s d.size) do
      let win := (wb, w0 + 32 * k)
      let covers := s ≤ 32 * k && s + d.size ≥ 32 * k + 32
      match sameAddr? A win with
      | some false => st := { st with winFalse := st.winFalse + 1 }
      | some true =>
        st := { st with winTrue := st.winTrue + 1 }
        all1 := false
        all2 := false
        if covers then full := true
      | none =>
        all1 := false
        if A.1.isSome && wb.isSome then st := { st with undCC := st.undCC + 1 }
        else st := { st with undLC := st.undLC + 1 }
        if wb.isSome && win.2 != 0 then st := { st with addrAdds := st.addrAdds + 1 }
        if fmpFalse A win then st := { st with fmpDecides := st.fmpDecides + 1 } else all2 := false
    if !stop1 && !all1 then
      k1 := k1.push (c, o, d)
      if full then stop1 := true
    if !stop2 && !all2 then
      k2 := k2.push (c, o, d)
      if full then stop2 := true
  return (st, (k1.toList, stop1), (k2.toList, stop2))

/-- The aligned words a `.mem` piece reads, and its read address. -/
def memWords (b : Sym.Expr) (c l : Nat) : List (Option Sym.Expr × Nat) :=
  let (ab, ad) := baseOf b
  let disp := ad + c
  if l = 0 then [] else
    (List.range ((disp + l - 1) / 32 - disp / 32 + 1)).map fun i => (ab, 32 * (disp / 32 + i))

partial def dataMemStats : Sym.Data → MemSt
  | .nil => {}
  | .cons _ ws | .part _ _ _ ws | .cd _ _ _ ws | .lit _ ws | .rd _ _ _ ws | .zeros _ ws => dataMemStats ws
  | .mem h b c l ws =>
    let (chain, _) := chainOf h
    let st := (memWords b c l).foldl (fun (a : MemSt) A => a.add (readWord A chain).1) {}
    st.add (dataMemStats ws)

/-! ## The template census -/

/-- One template's census. -/
structure TC where
  tallies : Tallies := {}
  ops : Std.HashMap String C := {}
  nodes : C := {}
  /-- Frame-invariant nodes: hash, cost, Keccak-f. -/
  invs : Array (UInt64 × C × Nat) := #[]
  induct : C := {}
  bound : C := {}
  mem : MemSt := {}
  /-- Distinct computed memory bases (the rows of the base fact). -/
  bases : Nat := 0
  gasStatic : Nat := 0
  gasCharges : Nat := 0
  gasGrow : Nat := 0
  gasAccess : Nat := 0
deriving Inhabited

structure St where
  memo : Sym.Memo
  s : SlabSt
  /-- What is known of each node visited, and its cost, by its key (`Sym.exprKey false`). -/
  info : Std.HashMap UInt64 Info := {}
  cost : Std.HashMap UInt64 C := {}
  /-- The keys of the nodes met. -/
  keys : Sym.Keys := .empty
  defI : Std.HashMap Nat Info := {}
  pairs : Array (Nat × Sym.Expr × Sym.Expr) := #[]
  bases : Array Sym.Expr := #[]
  tc : TC := {}

def isAtom : Sym.Expr → Bool
  | .op1 .. | .op2 .. | .op3 .. | .keccak _ | .word _ | .load .. => false
  | .arg (.lit _) _ => true
  | .arg .. => false
  | _ => true

def entryWord : Sym.Expr → Bool
  | .obs i => i < Seg.ownBase
  | _ => false

def litOf : Sym.Expr → Option Nat
  | .lit n => some (n % W)
  | _ => none

def isInduct : Sym.Expr → Bool
  | .op2 .add a b | .op2 .sub a b =>
    (entryWord a && (litOf b).any (· < 2 ^ 16)) || (entryWord b && (litOf a).any (· < 2 ^ 16))
  | _ => false

def mask160 : Nat := 2 ^ 160 - 1
def maxW : Nat := 2 ^ 256 - 1

def isEnvSize : Sym.Expr → Bool
  | .env .calldatasize => true
  | .op2 .add a b | .op2 .sub a b =>
    (match a with | .env .calldatasize => true | _ => false) || (match b with | .env .calldatasize => true | _ => false)
  | _ => false

/-- The gadget a node shares with another of the same operands: 0 the subtraction's borrow
(`SUB a b`, `LT a b`, `GT b a`), 1 the division (`DIV`, `MOD`). -/
def shared? : Sym.Expr → Option (Nat × Sym.Expr × Sym.Expr)
  | .op2 .sub a b | .op2 .lt a b => some (0, a, b)
  | .op2 .gt a b => some (0, b, a)
  | .op2 .div a b | .op2 .mod a b => some (1, a, b)
  | _ => none

/-- `Tree.charge` sum and count, dynamic expansions, state-priced nodes along a walked tree. -/
partial def gasWalk : Sym.Tree → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | .charge n k, (s, c, g, a) => gasWalk k (s + n, c + 1, g, a)
  | .grow n sz rs k, (s, c, g, a) =>
    let lit : Sym.Expr → Bool := fun e => match e with | .lit _ => true | _ => false
    let dyn := match sz with | .lit _ => !(rs.all fun r => lit r.1) | _ => true
    gasWalk k (s + n, c + 1, g + (if dyn then 1 else 0), a)
  | .sload _ k, (s, c, g, a) | .sstore _ _ k, (s, c, g, a) | .eff _ _ _ k, (s, c, g, a)
  | .extcopy _ _ _ k, (s, c, g, a) | .call _ _ _ _ _ _ k, (s, c, g, a) => gasWalk k (s, c, g, a + 1)
  | .log _ _ k, x | .guard _ _ k, x => gasWalk k x
  | _, x => x

/-- What is known of a node: of one not visited, its literal value or its key alone. -/
def St.look (st : St) (e : Sym.Expr) : Info :=
  match st.info.get? (st.keys.of e) with
  | some i => i
  | none => match e with
    | .lit n => ⟨bitlen (n % W), true, mixHash 1 (hash (n % W))⟩
    | _ => { h := st.keys.of e }

/-- Census one node `e` that the memo does not hold: lower it, then price the rewritings that
apply to it from the state before it. `k` is its key. -/
def visitNode (L : Sym.Loads) (st : St) (e : Sym.Expr) (k : UInt64) (inf : Info) : St := Id.run do
  let look := st.look
  let s0 := st.s
  let ((_, memo'), s1) := (Sym.compileE L st.memo e).run s0
  let c0 := effDelta s0 s1
  let (c, kf) := match e with
    | .keccak d =>
      let p := if c0.ands = 0 then 0 else PanZk.Keccak.Keccak256Slab.k256Blocks d.size
      ((⟨c0.ands - min c0.ands (600 * p), c0.muls, c0.words - min c0.words (575 * p)⟩ : C), p)
    | _ => (c0, 0)
  let price (e' : Sym.Expr) : C := effDelta s0 ((Sym.compileE L st.memo e').run s0).2
  let limbs (a : Sym.Expr) : List SlabLin := ((Sym.compileE L st.memo a).run s0).1.1
  let gad (m : SlabM Unit) : C := effDelta s0 (m.run s0).2
  let costAt (a : Sym.Expr) : C := (st.cost.get? (st.keys.of a)).getD {}
  let mut tc := st.tc
  let one (now after : C) : Tally := ⟨1, now, after, 0, 0⟩
  tc := { tc with nodes := tc.nodes + c, ops := tc.ops.insert (SegCost.nodeClass e) ((tc.ops.getD (SegCost.nodeClass e) {}) + c) }
  if inf.inv && (c.ands + c.muls > 0 || kf > 0) then
    tc := { tc with invs := tc.invs.push (inf.h, c, kf) }
  if isInduct e then tc := { tc with induct := tc.induct + c }
  match e with
  | .op2 .lt a b | .op2 .gt a b | .op2 .slt a b | .op2 .sgt a b | .op2 .eq a b =>
    if (entryWord a || isInduct a) && (entryWord b || isInduct b || (litOf b).isSome) then
      tc := { tc with bound := tc.bound + c }
  | .op1 .iszero a => if entryWord a || isInduct a then tc := { tc with bound := tc.bound + c }
  | _ => pure ()
  let mut pairs := st.pairs
  if let some (g, a, b) := shared? e then
    if pairs.any (fun (g', a', b') => g' == g && a'.beqP a && b'.beqP b) then
      tc := { tc with tallies := tc.tallies.note (if g == 0 then "10 SUB/LT/GT recomputes the borrow of a subtraction of the same operands" else "10 DIV/MOD recomputes a division of the same operands") (one c {}) }
    else pairs := pairs.push (g, a, b)
  -- 1. strength reduction, 2. narrowing, 3/4 modular arithmetic, 6 checks, 11 and 12
  let lits := (kids3 e).map litOf
  let wds := (kids3 e).map fun a => (look a).wd
  -- 13. a node of literals is a literal (SymSimp folds only the operations `Op2.nat?` has)
  if !lits.isEmpty && lits.all (·.isSome) then
    tc := { tc with tallies := tc.tallies.note s!"13 constant folding not done: {SegCost.nodeClass e} of literals" (one c {}) }
  match e with
  | .op2 .mul a b =>
    match litOf a, litOf b with
    | some v, none | none, some v =>
      if !isPow2 v && v > 1 then
        let x := if (litOf a).isSome then b else a
        tc := { tc with tallies := tc.tallies.note s!"1 MUL by a literal ({litClass v}) as shifts and adds" (one c (price (mulByShifts x v))) }
    | _, _ => pure ()
  | .op2 .div a b | .op2 .mod a b =>
    if let some v := litOf b then
      if !isPow2 v && v > 1 then
        let isMod := match e with | .op2 .mod .. => true | _ => false
        let l := bitlen (v - 1)
        let m := (2 ^ (256 + l) + v - 1) / v
        let xs := limbs a
        let after := gad (do
          let p ← mulW xs (Sym.litLins (m % W))
          let q ← addW (p.drop 4) xs
          if isMod then
            let qd ← mulLoW q 4 (Sym.litLins v)
            let _ ← subW xs qd)
        tc := { tc with tallies := tc.tallies.note (if isMod then "1 MOD by a literal that is not a power of two, as multiply-high (estimate)" else "1 DIV by a literal that is not a power of two, as multiply-high (estimate)") (one c after) }
  | .op2 .exp a b =>
    let k := match litOf a, litOf b with
      | some _, some _ => none
      | some v, none => some (if isPow2 v then "1 EXP of a power-of-two base by a computed exponent (a shift by k*y)" else "1 EXP of a literal base by a computed exponent (not lowered)")
      | none, some n => some s!"1 EXP by a literal exponent (square and multiply, {bitlen n} bits)"
      | none, none => some "1 EXP, computed base and exponent (not lowered)"
    if let some k := k then tc := { tc with tallies := tc.tallies.note k (one c c) }
  | .op3 o _ _ n =>
    let nm := match o with | .addmod => "ADDMOD" | .mulmod => "MULMOD"
    match litOf n with
    | some v =>
      if v == maxW then
        tc := { tc with tallies := tc.tallies.note s!"4 {nm} by 2^256-1 (the 512-bit product of FullMath.mulDiv)" (one c c) }
      else if isPrime v then
        tc := { tc with tallies := tc.tallies.note s!"3 {nm} by a literal prime (moved to the prime-field side)" (one c {}) }
      else
        tc := { tc with tallies := tc.tallies.note s!"3 {nm} by a literal composite modulus" (one c c) }
    | none => tc := { tc with tallies := tc.tallies.note s!"3 {nm} by a computed modulus" (one c c) }
  | _ => pure ()
  -- 2. narrowing on the template's own range facts
  if let some b := opByte e then
    let ks := kids3 e
    let la := wds.map limbsOf
    let varLitMask := b == 0x16 && lits.any (·.isSome)
    let mulLit := b == 0x02 && lits.any (·.isSome)
    let divLit := (b == 0x04 || b == 0x06) && (lits.getD 1 none).isSome
    if !varLitMask && !mulLit && !divLit && la.any (· < 4) then
      let xs := ks.map limbs
      let after := gad (narrowOp b (xs.getD 0 []) (xs.getD 1 []) (xs.getD 2 []) (la.getD 0 4) (la.getD 1 4) (la.getD 2 4))
      if after.us < c.us then
        let nm := match e with
          | .op2 o _ _ => reprStr o | .op1 o _ => reprStr o | .op3 o _ _ _ => reprStr o | _ => "?"
        tc := { tc with tallies := tc.tallies.note s!"2 narrowing by the template's own range facts: {SegCost.lastName nm}" (one c after) }
  match e with
  | .op1 .iszero a =>
    if (look a).wd ≤ 1 then
      tc := { tc with tallies := tc.tallies.note "11 ISZERO of a 0/1 word as XOR 1" (one c (price (.op2 .xor a (.lit 1)))) }
  | .op2 .eq a b =>
    if (look a).wd ≤ 1 && (look b).wd ≤ 1 then
      tc := { tc with tallies := tc.tallies.note "11 EQ of 0/1 words as XNOR" (one c (price (.op2 .xor (.op2 .xor a b) (.lit 1)))) }
    -- ABI cleanup check of an address: x == x & (2^160 - 1)
    let isClean (x y : Sym.Expr) : Bool := match y with
      | .op2 .and p q => (p.beqP x && litOf q == some mask160) || (q.beqP x && litOf p == some mask160)
      | _ => false
    if isClean a b || isClean b a then
      tc := { tc with tallies := tc.tallies.note "6 ABI address check x == x & (2^160-1) (fact: the word came in below 2^160)" (one c {}) }
  | .op2 .and a b =>
    if (litOf a).isSome || (litOf b).isSome then
      tc := { tc with tallies := tc.tallies.note "12 AND with a literal mask (free as wiring at the stated prices)" (one c {}) }
  | _ => pure ()
  match e with
  | .op2 .div (.op2 .mul x y) z =>
    if z.beqP x || z.beqP y then
      let xs := limbs x
      let ys := limbs y
      let full := gad (do let _ ← mulW xs ys)
      let low := gad (do let _ ← mulLoW xs 4 ys)
      let after : C := ⟨full.ands - min full.ands low.ands + 3, full.muls - min full.muls low.muls, full.words - min full.words low.words + 1⟩
      tc := { tc with tallies := tc.tallies.note "6 checked MUL overflow as DIV(MUL(x,y),x): the product's high half instead" (one c after) }
  | _ => pure ()
  match e with
  | .op2 .gt _ (.lit v) =>
    if v == 2 ^ 64 - 1 then
      tc := { tc with tallies := tc.tallies.note "6 ABI bound check x > 2^64-1 (fact: offsets and lengths below 2^64)" (one c {}) }
  | .op2 .slt a b | .op2 .sgt a b | .op2 .lt a b | .op2 .gt a b =>
    if isEnvSize a || isEnvSize b then
      tc := { tc with tallies := tc.tallies.note "6 ABI call data size check (fact: the selector's frame always has it)" (one c {}) }
  | _ => pure ()
  match e with
  | .op2 .lt (.op2 .add x y) z | .op2 .gt z (.op2 .add x y) =>
    if z.beqP x || z.beqP y then
      tc := { tc with tallies := tc.tallies.note "6 checked ADD overflow (carry out of the addition, already a wire)" (one c {}) }
  | .op2 .gt _ (.op2 .sub (.lit v) _) =>
    if v % W == maxW then
      tc := { tc with tallies := tc.tallies.note "6 checked ADD overflow (carry out of the addition, already a wire)" (one c {}) }
  | _ => pure ()
  match e with
  | .op2 .div _ b | .op2 .mod _ b =>
    if (litOf b).isNone then
      tc := { tc with tallies := tc.tallies.note "6 DIV/MOD by a computed divisor: zero-divisor handling (fact: Solidity checked it nonzero in the block before)" (one zeroDivCost {}) }
  | _ => pure ()
  -- 4. Newton step of the inverse modulo 2^256: x * (2 - d * x)
  match e with
  | .op2 .mul x (.op2 .sub (.lit 2) (.op2 .mul p q)) | .op2 .mul (.op2 .sub (.lit 2) (.op2 .mul p q)) x =>
    if p.beqP x || q.beqP x then
      let inner := match e with
        | .op2 .mul a b => (match a with | .op2 .sub .. => a | _ => b)
        | _ => e
      let sub := match inner with | .op2 .sub _ m => [inner, m] | _ => []
      let now := sub.foldl (fun a n => a + costAt n) c
      tc := { tc with tallies := tc.tallies.note "4 Newton step of an inverse modulo 2^256 (FullMath.mulDiv; one 512/256 division gadget replaces the routine)" (one now now) }
  | _ => pure ()
  -- 7. memory reads
  if let .word d := e then
    let ms := dataMemStats d
    let carries := carriesOf s0 s1
    tc := { tc with mem := tc.mem.add ms }
    if ms.words > 0 then
      let disj := carries - min carries (4 * ms.addrAdds)
      tc := { tc with tallies := tc.tallies.note "7 memory word reads through the write chain (now)" (one c c) }
      tc := { tc with tallies := tc.tallies.note "7 alternative: every such read through the read/write table" ⟨1, c, {}, ms.words, 0⟩ }
      tc := { tc with tallies := tc.tallies.note "7 disjoint byte pieces added with carry chains (XOR would do; estimate)" (one ⟨disj, 0, disj⟩ {}) }
      match d with
      | .mem h b off l .nil =>
        let (ab, ad) := baseOf b
        let disp := ad + off
        if l ≤ 32 && disp % 32 + l ≤ 32 then
          let A := (ab, 32 * (disp / 32))
          let (chain, bot) := chainOf h
          let (_, (k1, t1), (k2, t2)) := readWord A chain
          let h1 := rebuild k1 (if t1 then .zero else bot)
          let h2 := rebuild k2 (if t2 then .zero else bot)
          tc := { tc with tallies := tc.tallies.note "7 one-word read: drop writes decided elsewhere and those under a covering write (no fact)" (one c (price (.word (.mem h1 b off l .nil)))) }
          tc := { tc with tallies := tc.tallies.note "7 one-word read: also drop scratch writes below 0x80 (fact: computed bases are at least 0x80)" (one c (price (.word (.mem h2 b off l .nil)))) }
        else
          tc := { tc with tallies := tc.tallies.note "7 reads spanning two words or several pieces (not rewritten)" (one c c) }
      | _ => tc := { tc with tallies := tc.tallies.note "7 reads spanning two words or several pieces (not rewritten)" (one c c) }
  if let .keccak _ := e then
    tc := { tc with tallies := tc.tallies.note "8 Keccak-256 in a template (duplicates inside it are already shared)" ⟨1, c, c, 0, 0⟩ }
  return { st with memo := memo', s := s1, tc, pairs,
                   cost := st.cost.insert k c }

/-- Census the nodes of `roots` not visited before, each after its operands. -/
def visitAll (L : Sym.Loads) (st : St) (roots : List Sym.Expr) : St :=
  let (order, keys) := Sym.postOrderK st.keys roots
  order.foldl (fun st (e, k) =>
    if st.info.contains k then st else
      let inf := infoOf st.look (fun i => st.defI.get? i) e
      let st := { st with info := st.info.insert k inf }
      if isAtom e then st
      else match st.memo.ins.find e with
        | some _ => st
        | none => visitNode L st e k inf) { st with keys }

/-- The memory bases a template computes (the base fact's rows: one 128-bit comparison each). -/
def noteBase (st : St) (b : Sym.Expr) : St :=
  match b with
  | .lit _ => st
  | _ => if st.bases.any (·.beqP b) then st else { st with bases := st.bases.push b }

/-- **The census of a template**: its tree walked to its end, or to its cut. -/
def censusTmpl (t : Sym.Tree) (cut : Option (Sym.Stuck × Nat)) : TC :=
  match t.walk [] with
  | none => {}
  | some (cs, t') => Id.run do
    let P := match cut with
      | some (st, depth) => Seg.cutSpec [] cs t' st depth
      | none => Sym.specOf cs t'
    let (pub, s0) := (allocPubVec P.size).run SlabSt.empty
    let L := P.loadsOf pub.words
    let mut st : St := { memo := { ins := Sym.mkIns pub.words 0 P.plan.base }, s := s0 }
    for (i, e) in P.defs do
      st := visitAll L st [e]
      let ((ls, m), s') := (Sym.compileE L st.memo e).run st.s
      st := { st with memo := m.add (.obs i) ls [], s := s', defI := st.defI.insert i (st.look e) }
    for (c, _) in P.conds do
      st := visitAll L st [c]
      let ((_, m), s') := (Sym.compileE L st.memo c).run st.s
      st := { st with memo := m, s := s' }
    for e in P.outs ++ L.st.map (·.1) ++ P.fins do
      st := visitAll L st [e]
      let ((_, m), s') := (Sym.compileE L st.memo e).run st.s
      st := { st with memo := m, s := s' }
    for b in P.bases do st := noteBase st b
    let (gs, gc, gg, ga) := gasWalk t' (0, 0, 0, 0)
    let nb := st.bases.size
    let tc := { st.tc with bases := nb, gasStatic := gs, gasCharges := gc, gasGrow := gg, gasAccess := ga }
    let tc := if nb > 0 && tc.tallies.contains "7 one-word read: also drop scratch writes below 0x80 (fact: computed bases are at least 0x80)" then
      { tc with tallies := tc.tallies.note "7 the base fact's rows (a 128-bit comparison per computed base)" ⟨1, {}, ⟨2 * nb, 0, 2 * nb⟩, 0, 0⟩ }
      else tc
    return tc

/-! ## The walk -/

structure TInfo where
  stat : SegCost.TStat
  tc : TC
  addr : String
  start : Nat
  nHand : Nat
deriving Inhabited

/-- An executed arithmetic instruction's operands at one `(code, pc)`: literals of the block and
the most limbs any execution's operand needed. -/
structure Dyn where
  op : Nat
  n : Nat := 0
  lits : Array (Option Nat)
  maxL : Array Nat
  /-- The first execution's operand words, and whether every later execution had the same. -/
  first : Array Nat := #[]
  same : Array Bool := #[true, true, true]
  jop : Option Jaune.Op := none
deriving Inhabited

structure Dia where
  nA : Nat := 0
  nB : Nat := 0
  bLen : Nat := 0
deriving Inhabited

structure WB where
  execs : Nat := 0
  instrs : Nat := 0
  covered : Nat := 0
  coveredInstrs : Nat := 0
  tmpls : Std.HashMap UInt64 TInfo := {}
  lifted : Std.HashMap (Nat × Nat) (Option UInt64) := {}
  uses : Std.HashMap UInt64 Nat := {}
  dyn : Std.HashMap (Nat × Nat) Dyn := {}
  dia : Std.HashMap (Nat × Nat × Nat) Dia := {}
  loopKeys : Nat := 0
  loopInst : Nat := 0
  loopTmpls : Std.HashSet UInt64 := {}
  induct : C := {}
  bound : C := {}
  invRe : C := {}
  invReN : Nat := 0
  invReKf : Nat := 0
  kecCalls : Nat := 0
  kecPerms : Nat := 0
  dupInst : Nat × Nat := (0, 0)
  dupFrame : Nat × Nat := (0, 0)
  dupTx : Nat × Nat := (0, 0)
  dupBlock : Nat × Nat := (0, 0)
  kecBlock : Std.HashSet UInt64 := {}
  gasInst : Nat := 0
  gasCharges : Nat := 0
  gasGrow : Nat := 0
  gasAccess : Nat := 0
deriving Inhabited

def dynOps : List Nat := [0x01, 0x02, 0x03, 0x04, 0x06, 0x08, 0x09, 0x10, 0x11, 0x14, 0x15, 0x16, 0x17]

/-- Word operations whose operand constancy is recorded (`dynOps` and the rest that lower to rows
on computed operands and to wiring or a literal on literal ones). -/
def constOps : List Nat := dynOps ++ [0x05, 0x07, 0x0a, 0x0b, 0x12, 0x13, 0x1a, 0x1b, 0x1c, 0x1d]

/-- The node of an executed word operation with the literals `lits` (`SegCost.wordNode`; `EXP`,
which it leaves to its caller, here too). -/
def opNode (b : Nat) (op : Option Jaune.Op) (lits : List (Option Nat)) : Option Sym.Expr :=
  let arg (i : Nat) : Sym.Expr := match lits.getD i none with
    | some n => .lit n
    | none => Sym.holeExpr i
  if b == 0x0a then some (.op2 .exp (arg 0) (arg 1))
  else op.bind fun o => SegCost.wordNode o lits

/-- `compileE`'s cost of one node over fresh operand limbs, as it stands after elimination. -/
def nodeEff (e : Sym.Expr) : C :=
  let (e', holes) := e.shallow
  let prep : SlabM Sym.Memo := do
    let ins ← holes.mapM fun h => do
      let v ← allocPrivVec 4
      pure (h, v.words.map WWord.lin)
    pure { ins := ins }
  let (m, s1) := prep.run SlabSt.empty
  let (_, s2) := (Sym.compileE {} m e').run s1
  effDelta s1 s2

/-- A short pure block from `x` that continues at `y` (a `PUSH y; JUMP` at its end, or falling
into the `JUMPDEST` at `y`): its instruction count. -/
def shortPure (code : ByteArray) (x y : Nat) : Option Nat := Id.run do
  let mut pc := x
  let mut n := 0
  let mut lastPush : Option Nat := none
  for _ in [0:16] do
    if pc ≥ code.size then return none
    let b := (code.get! pc).toNat
    if b == 0x5b then
      if n > 0 then return (if pc == y then some n else none)
      pc := pc + 1
    else if b ≥ 0x5f && b ≤ 0x7f then
      let len := b - 0x5f
      let v := (List.range len).foldl (fun a i => a * 256 + (if pc + 1 + i < code.size then (code.get! (pc + 1 + i)).toNat else 0)) 0
      lastPush := some v
      n := n + 1
      pc := pc + 1 + len
    else if b == 0x56 then
      return (if lastPush == some y && n ≥ 2 then some (n + 1) else none)
    else if SegCost.pure_ b || (b ≥ 0x80 && b ≤ 0x9f) || b == 0x50 then
      n := n + 1
      lastPush := none
      pc := pc + 1
    else return none
  return none

def frameWalk (feats : List Sym.Feature) (tables : Std.HashMap Nat Sym.Code) (wb : WB) (h : Nat)
    (fr : FrameRec) (txSeen : Std.HashSet UInt64) : WB × Std.HashMap Nat Sym.Code × Std.HashSet UInt64 := Id.run do
  let code := fr.ctx.code
  let (c, tables) := match tables[h]? with
    | some c => (c, tables)
    | none => let c := table code; (c, tables.insert h c)
  let cfg : Sym.Cfg := { features := feats, code := some c }
  let runs := fr.runs
  let opAt (j : Nat) : Option Jaune.Op := (runs[j]?).bind (·.getOp)
  let byteAt (j : Nat) : Nat := match runs[j]? with
    | some r => if r.pc < code.size then (code.get! r.pc).toNat else 0
    | none => 0
  let mut wb := wb
  let mut txSeen := txSeen
  let mut keyCount : Std.HashMap UInt64 Nat := {}
  let mut invSeen : Std.HashSet UInt64 := {}
  let mut frameKec : Std.HashSet UInt64 := {}
  let mut i := 0
  while i < runs.size do
    let some r := runs[i]? | break
    let start := r.pc
    let mut j := i + 1
    let mut pj := match r.getOp with | some (.jump .jump) | some (.jump .jumpi) => true | _ => false
    while j < runs.size && !pj && !(match opAt j with | some (.jump .jumpdest) => true | _ => false) do
      pj := match opAt j with | some (.jump .jump) | some (.jump .jumpi) => true | _ => false
      j := j + 1
    let n := j - i
    let d := r.state.machine.stack.length
    wb := { wb with execs := wb.execs + 1, instrs := wb.instrs + n }
    let key ← match wb.lifted[(h, start)]? with
      | some key => pure key
      | none =>
        match SegCost.tmplOf cfg c start with
        | .tree key t nHand _ nw cut =>
          if !wb.tmpls.contains key then
            let ti : TInfo := ⟨SegCost.lowerTmpl t nHand cut nw false, censusTmpl t cut,
              addrHex fr.codeAddress, start, nHand.getD 0⟩
            wb := { wb with tmpls := wb.tmpls.insert key ti }
          wb := { wb with lifted := wb.lifted.insert (h, start) (some key) }
          pure (some key)
        | .stop .. =>
          wb := { wb with lifted := wb.lifted.insert (h, start) none }
          pure none
    let fits := Seg.segDepth c.getOp start ≤ d && d + Seg.blockLen c.getOp start ≤ 1024
    if let some key := (if fits then key else none) then
      let ti := (wb.tmpls[key]?).getD default
      wb := { wb with covered := wb.covered + 1, coveredInstrs := wb.coveredInstrs + n,
                      uses := wb.uses.insert key (wb.uses.getD key 0 + 1),
                      gasInst := wb.gasInst + 1, gasCharges := wb.gasCharges + ti.tc.gasCharges,
                      gasGrow := wb.gasGrow + ti.tc.gasGrow, gasAccess := wb.gasAccess + ti.tc.gasAccess }
      keyCount := keyCount.insert key (keyCount.getD key 0 + 1)
      for (hh, cc, p) in ti.tc.invs do
        if invSeen.contains hh then
          wb := { wb with invRe := wb.invRe + cc, invReN := wb.invReN + 1, invReKf := wb.invReKf + p }
        else invSeen := invSeen.insert hh
      -- the executed instructions: literals of the block, operand widths, Keccak inputs
      let mut lits : List (Option Nat) := []
      let mut instKec : Std.HashSet UInt64 := {}
      for k in [i:j] do
        let some rk := runs[k]? | continue
        let b := byteAt k
        let stk := rk.state.machine.stack
        let val (q : Nat) : Nat := ((stk[q]?).map (·.toNat)).getD 0
        if b ≥ 0x5f && b ≤ 0x7f then
          let v := match rk.getOp with | some (.next (.push bs _)) => some (Jaune.Bytes.toNat bs) | _ => none
          lits := v :: lits
        else if b ≥ 0x80 && b ≤ 0x8f then
          lits := lits.getD (b - 0x80) none :: lits
        else if b ≥ 0x90 && b ≤ 0x9f then
          let m := b - 0x8f
          let a := (lits ++ List.replicate (m + 1 - min (m + 1) lits.length) none).toArray
          lits := ((a.set! 0 a[m]!).set! m a[0]!).toList
        else if b == 0x50 then lits := lits.drop 1
        else if b == 0x5b then pure ()
        else
          let (a, p) := (SegCost.arity b).getD (0, 0)
          let opL := (List.range a).map fun q => lits.getD q none
          let allLit := a > 0 && opL.all (·.isSome)
          if constOps.contains b && !allLit then
            let dk := (h, rk.pc)
            let vs := (List.range 3).toArray.map fun q => if q < a then val q else 0
            let dy := wb.dyn.getD dk { op := b, lits := opL.toArray, maxL := #[0, 0, 0], first := vs, jop := rk.getOp }
            let ml := (List.range 3).toArray.map fun q =>
              if q < a then max (dy.maxL.getD q 0) (limbsOf (bitlen (val q))) else 0
            let sm := (List.range 3).toArray.map fun q => dy.same.getD q true && dy.first.getD q 0 == vs.getD q 0
            wb := { wb with dyn := wb.dyn.insert dk { dy with n := dy.n + 1, maxL := ml, same := sm } }
          if b == 0x20 then
            let off := val 0
            let len := val 1
            if len ≤ 1 <<< 20 then
              let bytes := Array.sliceD rk.state.machine.memory.data off len 0
              let hh := mixHash (hash bytes) (hash len)
              let p := len / 136 + 1
              wb := { wb with kecCalls := wb.kecCalls + 1, kecPerms := wb.kecPerms + p }
              if instKec.contains hh then
                wb := { wb with dupInst := (wb.dupInst.1 + 1, wb.dupInst.2 + p) }
              else
                if frameKec.contains hh then wb := { wb with dupFrame := (wb.dupFrame.1 + 1, wb.dupFrame.2 + p) }
                if txSeen.contains hh then wb := { wb with dupTx := (wb.dupTx.1 + 1, wb.dupTx.2 + p) }
                if wb.kecBlock.contains hh then wb := { wb with dupBlock := (wb.dupBlock.1 + 1, wb.dupBlock.2 + p) }
                instKec := instKec.insert hh
          let res : Option Nat := if SegCost.pure_ b && allLit then
              (runs[k + 1]?).bind fun r' => r'.state.machine.stack.head?.map (·.toNat) else none
          lits := List.replicate p res ++ lits.drop a
      for hh in instKec do
        frameKec := frameKec.insert hh
        txSeen := txSeen.insert hh
        wb := { wb with kecBlock := wb.kecBlock.insert hh }
    -- a JUMPI whose one successor is a short pure arm that rejoins the other
    if j ≥ 1 && byteAt (j - 1) == 0x57 then
      if let some rj := runs[j - 1]? then
        let tgt := (rj.state.machine.stack.head?.map (·.toNat)).getD 0
        let fall := rj.pc + 1
        let next := (runs[j]?).map (·.pc)
        for (x, y) in [(fall, tgt), (tgt, fall)] do
          if let some len := shortPure code x y then
            let dk := (h, start, x)
            let dd := wb.dia.getD dk {}
            wb := { wb with dia := wb.dia.insert dk { nA := dd.nA + 1, nB := dd.nB + (if next == some x then 1 else 0), bLen := len } }
    i := j
  for (key, n) in keyCount.toList do
    if n ≥ 2 then
      let ti := (wb.tmpls[key]?).getD default
      wb := { wb with loopKeys := wb.loopKeys + 1, loopInst := wb.loopInst + n, loopTmpls := wb.loopTmpls.insert key,
                      induct := wb.induct + ti.tc.induct.scale n, bound := wb.bound + ti.tc.bound.scale n }
  return (wb, tables, txSeen)

/-! ## Report -/

def fmt := SegCost.fmt

def f1 (x : Float) : String :=
  let r := (Float.abs x * 10).round.toUInt64.toNat
  (if x < 0 then "-" else "") ++ s!"{r / 10}.{r % 10}"

def fi (x : Int) : String := if x < 0 then "-" ++ fmt x.natAbs else fmt x.toNat

def row (k : String) (tm nd ni : Nat) (inst : Tally) (total : Float) : String :=
  let dA : Int := (inst.now.ands : Int) - inst.after.ands
  let dM : Int := (inst.now.muls : Int) - inst.after.muls
  let dW : Int := (inst.now.words : Int) - inst.after.words
  let s := inst.savedUs
  s!"{k}\t{fmt tm}\t{fmt nd}\t{fmt ni}\t{fmt inst.now.ands}/{fmt inst.now.muls}/{fmt inst.now.words}\t{fi dA}\t{fi dM}\t{fi dW}\t{fi (-inst.tab)}\t{fmt inst.kf}\t{f1 (s / 1000)}\t{f1 (100 * s / total)}%"

def run (dir : String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let feats := features r.fork
  let ref ← IO.mkRef (({} : WB), ({} : Std.HashMap Nat Sym.Code))
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (_ : TxRun) (acc : Acc) => do
      let mut txSeen : Std.HashSet UInt64 := {}
      for fr in acc.frames do
        if !fr.ranCode || fr.ctx.code.size == 0 then continue
        let (wb, tables) ← ref.get
        let h := keccakNat fr.ctx.code
        let (wb, tables, ts) := frameWalk feats tables wb h fr txSeen
        txSeen := ts
        ref.set (wb, tables)
  let (wb, _) ← ref.get
  IO.println s!"=== block {r.number}: rewriting census of the basic-block templates, {(← IO.monoMsNow) - t0} ms ==="
  IO.println s!"executions {fmt wb.execs} ({fmt wb.instrs} instructions); covered {fmt wb.covered} ({fmt wb.coveredInstrs} instructions, {pct wb.coveredInstrs wb.instrs}); distinct templates {fmt wb.tmpls.size}"
  -- the workload
  let mut tot : SegCost.TStat := {}
  let mut nodes : C := {}
  let mut distNodes : C := {}
  for (k, ti) in wb.tmpls.toList do
    let u := wb.uses.getD k 0
    tot := { tot with ands := tot.ands + u * ti.stat.ands, muls := tot.muls + u * ti.stat.muls,
                      words := tot.words + u * ti.stat.words, calls := tot.calls + u * ti.stat.calls,
                      mreads := tot.mreads + u * ti.stat.mreads, mwrites := tot.mwrites + u * ti.stat.mwrites }
    nodes := nodes + ti.tc.nodes.scale u
    distNodes := distNodes + ti.tc.nodes
  let tab := tot.mreads + tot.mwrites
  let total : Float := usAnd * tot.ands.toFloat + usMul * tot.muls.toFloat + usWord * tot.words.toFloat +
    usKf * tot.calls.toFloat + usTab * tab.toFloat
  IO.println s!"WORKLOAD (the covered instances' keys, after linear elimination): {fmt tot.ands} AND rows x 0.3 = {f1 (usAnd * tot.ands.toFloat / 1000)} ms; {fmt tot.muls} mul rows x 19.6 = {f1 (usMul * tot.muls.toFloat / 1000)} ms; {fmt tot.words} words x 0.4 = {f1 (usWord * tot.words.toFloat / 1000)} ms; {fmt tot.calls} Keccak-f x 100 = {f1 (usKf * tot.calls.toFloat / 1000)} ms; {fmt tab} table records x 2 = {f1 (usTab * tab.toFloat / 1000)} ms; TOTAL {f1 (total / 1000)} ms"
  IO.println s!"control: the nodes' own costs sum over instances to {fmt nodes.ands} AND, {fmt nodes.muls} mul, {fmt nodes.words} words (the rest of the keys is publishing and records); distinct templates' nodes {fmt distNodes.ands} AND, {fmt distNodes.muls} mul"
  -- the tallies
  let mut agg : Std.HashMap String (Nat × Nat × Tally) := {}
  for (k, ti) in wb.tmpls.toList do
    let u := wb.uses.getD k 0
    for (key, t) in ti.tc.tallies.toList do
      let (tm, nd, it) := agg.getD key (0, 0, {})
      agg := agg.insert key (tm + 1, nd + t.n, it.add (t.scale u))
  IO.println "\nCANDIDATES ON THE TEMPLATES (counted on the lifted templates; 'after' by lowering unless the name says estimate or fact)"
  IO.println "candidate\ttemplates\tnodes in distinct templates\tnodes in executed instances\tinstances now AND/mul/words\tAND saved\tmul saved\twords saved\ttable accesses added\tKeccak-f removed\tms saved\tshare"
  for (k, (tm, nd, it)) in agg.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println (row k tm nd it.n it total)
  -- dynamic narrowing
  IO.println "\nNARROWING AT THE WIDTHS THE EXECUTIONS HAD (per (code, pc): the most limbs any execution's operand needed; priced with the lowering's gadgets on fresh limbs)"
  IO.println "op\tdistinct pcs\texecutions\tnow AND/mul/words\tAND saved\tmul saved\twords saved\tms saved\tshare"
  let mut byOp : Std.HashMap Nat (Nat × Tally) := {}
  let mut cache : Std.HashMap (Nat × List (Option Nat) × List Nat) (C × C) := {}
  for (_, dy) in wb.dyn.toList do
    let b := dy.op
    let pow2Lit (l : Option Nat) : Bool := l.any isPow2
    if !dynOps.contains b || (b == 0x02 && dy.lits.any pow2Lit) ||
        ((b == 0x04 || b == 0x06) && pow2Lit (dy.lits.getD 1 none)) || (b == 0x16 && dy.lits.any (·.isSome)) then
      continue
    let ls := (List.range 3).map fun q => match dy.lits.getD q none with
      | some v => limbsOf (bitlen v)
      | none => max 1 (dy.maxL.getD q 4)
    let ck := (dy.op, dy.lits.toList, ls)
    let x := match cache[ck]? with
      | some x => x
      | none => (gadgetCost dy.op dy.lits #[4, 4, 4], gadgetCost dy.op dy.lits ls.toArray)
    cache := cache.insert ck x
    let (now, after) := x
    let (pcs, t) := byOp.getD dy.op (0, {})
    byOp := byOp.insert dy.op (pcs + 1, t.add ((⟨1, now, after, 0, 0⟩ : Tally).scale dy.n))
  let opName (b : Nat) : String := match b with
    | 0x01 => "ADD" | 0x02 => "MUL" | 0x03 => "SUB" | 0x04 => "DIV" | 0x06 => "MOD" | 0x08 => "ADDMOD"
    | 0x09 => "MULMOD" | 0x10 => "LT" | 0x11 => "GT" | 0x14 => "EQ" | 0x15 => "ISZERO" | 0x16 => "AND"
    | 0x17 => "OR" | 0x05 => "SDIV" | 0x07 => "SMOD" | 0x0a => "EXP" | 0x0b => "SIGNEXTEND" | 0x12 => "SLT"
    | 0x13 => "SGT" | 0x1a => "BYTE" | 0x1b => "SHL" | 0x1c => "SHR" | 0x1d => "SAR" | _ => "?"
  let mut dynTot : Tally := {}
  for (b, (pcs, t)) in byOp.toArray.qsort (fun a b => a.2.2.savedUs > b.2.2.savedUs) do
    dynTot := dynTot.add t
    IO.println s!"{opName b}\t{fmt pcs}\t{fmt t.n}\t{fmt t.now.ands}/{fmt t.now.muls}/{fmt t.now.words}\t{fi ((t.now.ands : Int) - t.after.ands)}\t{fi ((t.now.muls : Int) - t.after.muls)}\t{fi ((t.now.words : Int) - t.after.words)}\t{f1 (t.savedUs / 1000)}\t{f1 (100 * t.savedUs / total)}%"
  IO.println s!"all\t{fmt (byOp.fold (fun a _ v => a + v.1) 0)}\t{fmt dynTot.n}\t{fmt dynTot.now.ands}/{fmt dynTot.now.muls}/{fmt dynTot.now.words}\t{fi ((dynTot.now.ands : Int) - dynTot.after.ands)}\t{fi ((dynTot.now.muls : Int) - dynTot.after.muls)}\t{fi ((dynTot.now.words : Int) - dynTot.after.words)}\t{f1 (dynTot.savedUs / 1000)}\t{f1 (100 * dynTot.savedUs / total)}%"
  -- constants across executions
  IO.println "\nOPERANDS THAT WERE ONE WORD IN EVERY EXECUTION OF THEIR PC (pcs executed twice or more; not a literal of the block): the node with those operands as literals (an upper bound for keys specialised on code-determined words handed across cuts)"
  IO.println "op\tdistinct pcs\texecutions\tnow AND/mul/words\tAND saved\tmul saved\twords saved\tms saved\tshare"
  let mut byC : Std.HashMap Nat (Nat × Tally) := {}
  let mut ccache : Std.HashMap (Nat × List (Option Nat) × List (Option Nat)) (C × C) := {}
  for (_, dy) in wb.dyn.toList do
    if dy.n < 2 then continue
    let a := ((SegCost.arity dy.op).getD (0, 0)).1
    let cl := (List.range a).map fun q => match dy.lits.getD q none with
      | some v => some v
      | none => if dy.same.getD q false then some (dy.first.getD q 0) else none
    let l0 := (List.range a).map fun q => dy.lits.getD q none
    if cl == l0 then continue
    let ck := (dy.op, l0, cl)
    let x := match ccache[ck]? with
      | some x => x
      | none =>
        let now := ((opNode dy.op dy.jop l0).map nodeEff).getD {}
        let after := if cl.all (·.isSome) then {} else ((opNode dy.op dy.jop cl).map nodeEff).getD now
        (now, after)
    ccache := ccache.insert ck x
    let (pcs, t) := byC.getD dy.op (0, {})
    byC := byC.insert dy.op (pcs + 1, t.add ((⟨1, x.1, x.2, 0, 0⟩ : Tally).scale dy.n))
  let mut cTot : Tally := {}
  for (b, (pcs, t)) in byC.toArray.qsort (fun a b => a.2.2.savedUs > b.2.2.savedUs) do
    cTot := cTot.add t
    IO.println s!"{opName b}\t{fmt pcs}\t{fmt t.n}\t{fmt t.now.ands}/{fmt t.now.muls}/{fmt t.now.words}\t{fi ((t.now.ands : Int) - t.after.ands)}\t{fi ((t.now.muls : Int) - t.after.muls)}\t{fi ((t.now.words : Int) - t.after.words)}\t{f1 (t.savedUs / 1000)}\t{f1 (100 * t.savedUs / total)}%"
  IO.println s!"all\t{fmt (byC.fold (fun a _ v => a + v.1) 0)}\t{fmt cTot.n}\t{fmt cTot.now.ands}/{fmt cTot.now.muls}/{fmt cTot.now.words}\t{fi ((cTot.now.ands : Int) - cTot.after.ands)}\t{fi ((cTot.now.muls : Int) - cTot.after.muls)}\t{fi ((cTot.now.words : Int) - cTot.after.words)}\t{f1 (cTot.savedUs / 1000)}\t{f1 (100 * cTot.savedUs / total)}%"
  -- memory
  let mut mem : MemSt := {}
  let mut memD : MemSt := {}
  for (k, ti) in wb.tmpls.toList do
    let u := wb.uses.getD k 0
    let m := ti.tc.mem
    memD := memD.add m
    mem := mem.add ⟨u * m.words, u * m.visits, u * m.baseChecks, u * m.winFalse, u * m.winTrue, u * m.undLC,
      u * m.undCC, u * m.fmpDecides, u * m.shadowed, u * m.addrAdds⟩
  for (nm, m) in [("distinct templates", memD), ("executed instances", mem)] do
    IO.println s!"\nMEMORY READS THROUGH WRITE CHAINS ({nm}): aligned words read {fmt m.words}; writes walked {fmt m.visits} (of them with a computed base, re-checked each walk: {fmt m.baseChecks}); windows decided elsewhere by form {fmt m.winFalse}, decided the same {fmt m.winTrue}, undecided {fmt (m.undLC + m.undCC)} (a literal against a computed address {fmt m.undLC}, two computed bases {fmt m.undCC}); undecided the base fact decides {fmt m.fmpDecides}; writes walked under a covering write {fmt m.shadowed}; address additions {fmt m.addrAdds}"
  -- Keccak
  IO.println s!"\nKECCAK256 in covered blocks: {fmt wb.kecCalls} instructions, {fmt wb.kecPerms} Keccak-f; input repeated inside one template instance (already shared by the memo) {fmt wb.dupInst.1} ({fmt wb.dupInst.2} Keccak-f); input of an EARLIER instance in the same frame {fmt wb.dupFrame.1} ({fmt wb.dupFrame.2} Keccak-f, {f1 (usKf * wb.dupFrame.2.toFloat / 1000)} ms, {f1 (100 * usKf * wb.dupFrame.2.toFloat / total)}%), in the same transaction {fmt wb.dupTx.1} ({fmt wb.dupTx.2} Keccak-f, {f1 (usKf * wb.dupTx.2.toFloat / 1000)} ms, {f1 (100 * usKf * wb.dupTx.2.toFloat / total)}%), in the block {fmt wb.dupBlock.1} ({fmt wb.dupBlock.2} Keccak-f, {f1 (usKf * wb.dupBlock.2.toFloat / 1000)} ms, {f1 (100 * usKf * wb.dupBlock.2.toFloat / total)}%)"
  -- loops and invariants
  IO.println s!"\nLOOPS: (frame, template) pairs executed twice or more {fmt wb.loopKeys}, their executions {fmt wb.loopInst} of {fmt wb.covered}, distinct templates {fmt wb.loopTmpls.size}; in those executions the counter steps (entry word +- a literal below 2^16) cost {fmt wb.induct.ands} AND / {fmt wb.induct.muls} mul / {fmt wb.induct.words} words = {f1 (wb.induct.us / 1000)} ms ({f1 (100 * wb.induct.us / total)}%), the compares of entry words and counters {fmt wb.bound.ands} AND / {fmt wb.bound.words} words = {f1 (wb.bound.us / 1000)} ms ({f1 (100 * wb.bound.us / total)}%)"
  IO.println s!"FRAME-INVARIANT SUBEXPRESSIONS (literals, context words, call data at fixed offsets) computed again in a later instance of the same frame: {fmt wb.invReN} nodes, {fmt wb.invRe.ands} AND / {fmt wb.invRe.muls} mul / {fmt wb.invRe.words} words + {fmt wb.invReKf} Keccak-f = {f1 ((wb.invRe.us + usKf * wb.invReKf.toFloat) / 1000)} ms ({f1 (100 * (wb.invRe.us + usKf * wb.invReKf.toFloat) / total)}%) gross; a port per reuse costs 4 words = {f1 (1.6 * wb.invReN.toFloat / 1000)} ms"
  -- diamonds
  let mut dA := 0
  let mut dB := 0
  let mut dSaved : Float := 0
  let mut dAdded : Float := 0
  for ((h, _, x), dd) in wb.dia.toList do
    dA := dA + dd.nA
    dB := dB + dd.nB
    if let some (some k) := wb.lifted[(h, x)]? then
      let ti := (wb.tmpls[k]?).getD default
      let st := ti.stat
      let cB : C := ⟨st.ands, st.muls, st.words⟩
      dSaved := dSaved + dd.nB.toFloat * cB.us
      dAdded := dAdded + dd.nA.toFloat * (ti.tc.nodes.us + (max 1 ti.nHand).toFloat * selectCost.us)
  IO.println s!"\nSHORT IF ARMS AS SELECTS: {fmt wb.dia.size} (code, block, arm) diamonds; the branching block executed {fmt dA} times, the arm {fmt dB} times; the arm's instances cost {f1 (dSaved / 1000)} ms ({f1 (100 * dSaved / total)}%); computing the arm in every execution of the branching block with a select per handed-out word ({f1 selectCost.us} us each) would add {f1 (dAdded / 1000)} ms; net {f1 ((dSaved - dAdded) / 1000)} ms (estimate)"
  -- gas
  IO.println s!"\nGAS (no rows today: gas is not a constrained word): over {fmt wb.gasInst} instances, charge nodes {fmt wb.gasCharges} (static, one constant per template if folded), memory expansions with a computed size {fmt wb.gasGrow}, state-priced operations (warm/cold) {fmt wb.gasAccess}"
  -- the hottest templates
  IO.println "\nTOP 20 TEMPLATES BY COST (uses x key): address start | uses | AND/mul/words per instance | ms total | the nodes' rows by operation (AND/mul)"
  let ranked := (wb.tmpls.toArray.map fun (k, ti) =>
    let u := wb.uses.getD k 0
    let c : C := ⟨ti.stat.ands, ti.stat.muls, ti.stat.words⟩
    (k, ti, u, u.toFloat * (c.us + usKf * ti.stat.calls.toFloat))).qsort (fun a b => a.2.2.2 > b.2.2.2)
  let mut top : Float := 0
  for (_, ti, u, us) in ranked.extract 0 20 do
    top := top + us
    let parts := (ti.tc.ops.toArray.qsort (fun a b => a.2.us > b.2.us)).toList.take 6 |>.map fun (k, c) => s!"{k} {c.ands}/{c.muls}"
    IO.println s!"{ti.addr} {ti.start}\t{fmt u}\t{ti.stat.ands}/{ti.stat.muls}/{ti.stat.words}\t{f1 (us / 1000)}\t{parts}"
  IO.println s!"top 20: {f1 (top / 1000)} ms ({f1 (100 * top / total)}%)"
  return 0

end Dreggference.Evm.RewriteCensus

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => Dreggference.Evm.RewriteCensus.run dir
  | _ =>
    IO.eprintln "usage: evm-rewrite-census <recording dir>"
    return 2
