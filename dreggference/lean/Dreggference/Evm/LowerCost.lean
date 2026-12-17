-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerStatement

/-!
# What a lowered path costs

`pathCost P t` runs the path circuit's builder (`lowerPath P`) and counts what it emitted: witness
words, AND rows, 64-bit multiplication rows and public words. The counts are split by the phase
of `lowerPath` that emitted them, by running the same builders from the same states:

* **Keccak**: the Keccak pass (`keccakPass`): each Keccak-256 the path computes, its message
  words and its permutations. `perms` counts the Keccak-f permutations, which become coprocessor
  calls when the circuit is lifted (`TrieCall`, `KeccakCall.liftKeccak`), removing their rows.
* **Execution**: everything else the circuit computes: the storage keys it reads, the branch
  conditions and guards the path took, and the outputs (writes and returned words).
* **State access**, counted rather than circuited here: the storage words read at entry (each a
  trie opening at a published key), the storage writes (each a trie update), and the words the
  path observed from other instructions (`Tree.eff`: balances, code hashes, gas).

`Tree.gasCharged` is the gas the path's `charge` nodes take: every instruction's static and memory
gas; the storage instructions' warm/cold and set/reset prices are the meter's (`SymGas`) and are
not in it. `rowsPerGas` divides the execution rows (AND plus multiplication) by it.

`pathCostAt t ds` is the census entry point: the cost of the path of `t` along branch directions
`ds`, and whether every operation on it is lowered (`PathSpec.Ok`); a path with an operation the
lowering does not take yet is reported with `ok = false` and the operations it is missing
(`missingOps`), since its counts would leave them out.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Counts -/

/-- What a circuit or a part of one emits. -/
structure Cost where
  words : Nat := 0
  ands : Nat := 0
  muls : Nat := 0
  pubs : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Cost.ofSt (s : SlabSt) : Cost :=
  ⟨s.nextWord, s.rowsRev.length, s.mulRowsRev.length, s.pubIoRev.length⟩

/-- What `s₁` emitted beyond `s₀`. -/
def Cost.delta (s₀ s₁ : SlabSt) : Cost :=
  ⟨s₁.nextWord - s₀.nextWord, s₁.rowsRev.length - s₀.rowsRev.length,
    s₁.mulRowsRev.length - s₀.mulRowsRev.length, s₁.pubIoRev.length - s₀.pubIoRev.length⟩

/-- The cost of a builder run from the empty state. -/
def Cost.of {α : Type} (m : SlabM α) : Cost := Cost.ofSt (m.run SlabSt.empty).2

/-- The cost of a circuit: its words, rows, multiplication rows and public words. -/
def Cost.ofCircuit (c : SlabCircuit) : Cost :=
  ⟨c.numWords, c.allAndRows.length, c.mulRows.length, c.pubIoWords.length⟩

theorem Cost.of_build {α : Type} (m : SlabM α) : Cost.of m = Cost.ofCircuit (SlabM.build m) := by
  simp [Cost.of, Cost.ofSt, Cost.ofCircuit, SlabM.build, SlabSt.toCircuit, SlabCircuit.allAndRows]

/-- Rows of either kind. -/
def Cost.rows (c : Cost) : Nat := c.ands + c.muls

/-! ## The path's own counts -/

/-- Gas taken by the path's `charge` nodes. -/
def Tree.gasCharged : Tree → Nat
  | .charge n k => n + k.gasCharged
  | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k | .guard _ _ k | .call _ _ _ _ _ _ k =>
    k.gasCharged
  | .branch _ _ _ | .ret _ _ | .revert _ _ | .stop | .invalid => 0

/-- Observed words of the path's other state reads (`eff` nodes) and calls (the pushed word). -/
def Tree.observed : Tree → Nat
  | .eff _ _ out k => out.length + k.observed
  | .call _ _ _ _ _ _ k => 1 + k.observed
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k => k.observed
  | .branch _ _ _ | .ret _ _ | .revert _ _ | .stop | .invalid => 0

/-- The Keccak-f permutations of the Keccak-256 terms, one per 136-byte rate block. -/
def keccakPerms (ks : List Data) : Nat := (ks.map fun d => PanZk.Keccak.Keccak256Slab.k256Blocks d.size).sum

/-! ## Operations the lowering does not take -/

mutual
/-- The operations of `e` that `compileE` does not lower (with the atoms `keys`). -/
def Expr.missing (keys : List Expr) : Expr → List String
  | e@(.op1 o a) => (if o.lowered then [] else [reprStr o]) ++
      (if e ∈ keys then [] else a.missing keys)
  | e@(.op2 o a b) => (if o.lowered b then [] else [reprStr o]) ++
      (if e ∈ keys then [] else a.missing keys ++ b.missing keys)
  | e@(.op3 _ a b c) => if e ∈ keys then [] else a.missing keys ++ b.missing keys ++ c.missing keys
  | e@(.word _) => if e ∈ keys then [] else ["word"]
  | e@(.rdsize _) => if e ∈ keys then [] else ["rdsize"]
  | e@(.load h x) => if e ∈ keys then [] else x.missing keys ++ h.missing keys
  | .keccak d => d.missing keys
  | _ => []
def Store.missing (keys : List Expr) : Store → List String
  | .init => []
  | .write h k v => h.missing keys ++ k.missing keys ++ v.missing keys
def Data.missing (keys : List Expr) : Data → List String
  | .nil => []
  | .cons w ws => w.missing keys ++ ws.missing keys
  | .part e _ _ ws => "part" :: e.missing keys ++ ws.missing keys
  | .cd _ _ ws => "cd" :: ws.missing keys
  | .lit _ ws => "lit" :: ws.missing keys
  | .rd _ _ _ ws => "rd" :: ws.missing keys
  | .zeros _ ws => "zeros" :: ws.missing keys
end

/-- The distinct operations a path spec needs that the lowering does not take. -/
def PathSpec.missingOps (P : PathSpec) : List String :=
  let es := P.plan.loads ++ P.conds.map Prod.fst ++ P.outs ++
    P.plan.keccaks.map Expr.keccak
  (es.flatMap (Expr.missing P.keys2)).eraseDups

/-! ## The cost of a path -/

structure PathCost where
  /-- The whole circuit `lowerPath P`. -/
  total : Cost
  /-- The Keccak pass: message words and permutation rows. -/
  keccak : Cost
  /-- Keccak-f permutations (coprocessor calls once lifted). -/
  perms : Nat
  /-- Storage keys, conditions and outputs. -/
  exec : Cost
  /-- Storage words read at entry: trie openings. -/
  reads : Nat
  /-- Storage writes: trie updates. -/
  writes : Nat
  /-- Words observed from other state reads. -/
  observed : Nat
  /-- Branch conditions and guards the path checks. -/
  conds : Nat
  /-- Gas of the path's `charge` nodes. -/
  gas : Nat
  /-- Every operation on the path is lowered (`PathSpec.Ok`). -/
  ok : Bool
  /-- The operations it is missing when it is not. -/
  missing : List String
  deriving Repr

/-- Execution rows (AND and multiplication) per unit of charged gas, times 1000. -/
def PathCost.rowsPerKGas (c : PathCost) : Nat := c.exec.rows * 1000 / max c.gas 1

/-- The cost of the path circuit of spec `P`, whose branch-free tree is `t`. The phases are
`lowerPath`'s own, run from the states it runs them from. -/
def pathCost (P : PathSpec) (t : Tree) : PathCost :=
  let r0 := (allocPubVec P.size).run SlabSt.empty
  let r1 := (keccakPass (mkIns r0.1.words 0 P.plan.base) P.plan.keccaks).run r0.2
  let sEnd := ((lowerPath P).run SlabSt.empty).2
  let keccak := Cost.delta r0.2 r1.2
  { total := Cost.ofSt sEnd
    keccak
    perms := keccakPerms P.plan.keccaks
    exec := Cost.delta r1.2 sEnd
    reads := P.plan.loads.length
    writes := t.writes.length
    observed := t.observed
    conds := P.conds.length
    gas := t.gasCharged
    ok := P.Ok
    missing := P.missingOps }

/-- **The census entry point.** The cost of the path of `t` along branch directions `ds`;
`none` when `ds` is not a path of `t`. -/
def pathCostAt (t : Tree) (ds : List Bool) : Option PathCost :=
  (t.walk ds).map fun (cs, t') => pathCost (specOf cs t') t'

/-! ## Shared subterms

The lifter builds expressions by reusing subterms (an operand pushed twice, a word written to
memory and read back), so a path's expressions are trees in meaning and much smaller graphs in
memory: a Uniswap v3 `mulDiv` stretch is exponential as a tree. `sharedCost` measures both:
the rows a lowering of the tree emits (each operation node times its number of occurrences in
the tree) and the rows with each distinct node computed once, which is what `compileE` emits: its
memo finds a node it has lowered (`toyShared` below checks the two agree). Each node's own cost is
`compileE` run on that node with its operands replaced by fresh atom limbs (literal operands
kept, so a literal factor's zero limbs cost nothing). It is a measurement, computed through
pointer identity (`@[implemented_by]` an `unsafe` traversal) and has no reference definition. -/

/-- The expressions a byte string reads. -/
def Data.exprs : Data → List Expr
  | .nil => []
  | .cons w ws => w :: ws.exprs
  | .part e _ _ ws => e :: ws.exprs
  | .cd _ _ ws | .lit _ ws | .rd _ _ _ ws | .zeros _ ws => ws.exprs

/-- The keys and values written in a store, newest first. -/
def Store.kvs : Store → List Expr
  | .init => []
  | .write h k v => k :: v :: h.kvs

/-- A placeholder atom for an operand. -/
def holeExpr (i : Nat) : Expr := .obs (2 ^ 40 + i)

/-- The node with each non-literal operand replaced by a placeholder, and the placeholders. -/
def Expr.shallow : Expr → Expr × List Expr
  | .op1 o a => match a with
    | .lit n => (.op1 o (.lit n), [])
    | _ => (.op1 o (holeExpr 0), [holeExpr 0])
  | .op2 o a b =>
    let (a', ha) := match a with | .lit n => (Expr.lit n, []) | _ => (holeExpr 0, [holeExpr 0])
    let (b', hb) := match b with | .lit n => (Expr.lit n, []) | _ => (holeExpr 1, [holeExpr 1])
    (.op2 o a' b', ha ++ hb)
  | .op3 o a b c =>
    let (a', ha) := match a with | .lit n => (Expr.lit n, []) | _ => (holeExpr 0, [holeExpr 0])
    let (b', hb) := match b with | .lit n => (Expr.lit n, []) | _ => (holeExpr 1, [holeExpr 1])
    let (c', hc) := match c with | .lit n => (Expr.lit n, []) | _ => (holeExpr 2, [holeExpr 2])
    (.op3 o a' b' c', ha ++ hb ++ hc)
  | e => (e, [])

/-- `compileE`'s cost for one node over fresh operand limbs. -/
def nodeCost (e : Expr) : Cost :=
  let (e', holes) := e.shallow
  let m : SlabM (List SlabLin × Inputs) := do
    let ins ← holes.mapM fun h => do
      let v ← allocPrivVec 4
      pure (h, v.words.map WWord.lin)
    compileE ins e'
  Cost.delta { nextWord := 4 * holes.length } (m.run SlabSt.empty).2

/-- A node of the measured graph: its own cost, its kind and its operands' node indices. -/
structure DagNode where
  cost : Cost
  kind : String
  kids : List Nat
  lowered : Bool

structure SharedCost where
  /-- Distinct nodes, by kind: count. -/
  kinds : List (String × Nat) := []
  /-- Operation nodes (distinct). -/
  nodes : Nat := 0
  /-- Occurrences of operation nodes in the trees (what `compileE` lowers). -/
  occurrences : Nat := 0
  /-- `compileE`'s rows: each node's cost times its occurrences. -/
  tree : Cost := {}
  /-- Each distinct node once. -/
  shared : Cost := {}
  /-- Distinct Keccak-256 terms and their permutations. -/
  keccaks : Nat := 0
  perms : Nat := 0
  /-- Distinct entry storage reads (`load .init`). -/
  reads : Nat := 0
  /-- Operations `compileE` does not lower yet, by name: distinct nodes. -/
  missing : List (String × Nat) := []
  deriving Repr, Inhabited

def Cost.add (a b : Cost) : Cost := ⟨a.words + b.words, a.ands + b.ands, a.muls + b.muls, a.pubs + b.pubs⟩
def Cost.scale (n : Nat) (a : Cost) : Cost := ⟨n * a.words, n * a.ands, n * a.muls, n * a.pubs⟩

def opKind : Expr → String
  | .op1 o _ => reprStr o
  | .op2 o _ _ => reprStr o
  | .op3 o _ _ _ => reprStr o
  | .keccak _ => "keccak"
  | .load .init _ => "sload"
  | .load (.write ..) _ => "load-after-write"
  | .word _ => "word"
  | .rdsize _ => "rdsize"
  | _ => "atom"

def bump (xs : List (String × Nat)) (k : String) : List (String × Nat) :=
  if xs.any (·.1 == k) then xs.map fun (a, n) => if a == k then (a, n + 1) else (a, n)
  else xs ++ [(k, 1)]

unsafe def sharedCostImpl (roots : List Expr) : SharedCost := Id.run do
  let mut idx : Std.HashMap USize Nat := {}
  let mut nodes : Array (Expr × List Nat) := #[]
  -- iterative post-order: each pointer gets an index once.
  for r in roots do
    let mut stack : List (Expr × Bool) := [(r, false)]
    for _ in [0:100000000] do
      match stack with
      | [] => break
      | (e, done) :: rest =>
        stack := rest
        let k := ptrAddrUnsafe e
        if idx.contains k then continue
        let kids : List Expr := match e with
          | .op1 _ a => [a]
          | .op2 _ a b => [a, b]
          | .op3 _ a b c => [a, b, c]
          | .load h x => h.kvs ++ [x]
          | .keccak d => d.exprs
          | _ => []
        if done then
          let ks := kids.map fun c => idx.getD (ptrAddrUnsafe c) 0
          idx := idx.insert k nodes.size
          nodes := nodes.push (e, ks)
        else
          stack := (kids.map fun c => (c, false)) ++ (e, true) :: stack
  -- occurrences: roots once each, then parents to children in reverse post-order
  let mut occ : Array Nat := Array.replicate nodes.size 0
  for r in roots do
    let i := idx.getD (ptrAddrUnsafe r) 0
    occ := occ.set! i (occ[i]! + 1)
  for j in [0:nodes.size] do
    let i := nodes.size - 1 - j
    let (_, ks) := ((nodes[i]?).getD (.lit 0, []))
    for c in ks do
      occ := occ.set! c (occ[c]! + occ[i]!)
  let mut out : SharedCost := {}
  for i in [0:nodes.size] do
    let (e, _) := ((nodes[i]?).getD (.lit 0, []))
    match e with
    | .op1 .. | .op2 .. | .op3 .. | .load (.write ..) _ =>
      let c := match e with
        | .load h _ => Cost.scale (h.kvs.length / 2)
            ((Cost.of (selectW SlabLin.zero (litLins 0) (litLins 0))).add (Cost.of (isZeroW (litLins 0))))
        | _ => nodeCost e
      let lowered := match e with
        | .op1 o _ => o.lowered
        | .op2 o _ b => o.lowered b
        | _ => true
      let o := occ[i]!
      let rd := match e with | .load .. => 1 | _ => 0
      out := { out with
        reads := out.reads + rd
        nodes := out.nodes + 1
        occurrences := out.occurrences + o
        tree := out.tree.add (c.scale o)
        shared := out.shared.add c
        kinds := bump out.kinds (opKind e)
        missing := if lowered then out.missing else bump out.missing (opKind e) }
    | .keccak d =>
      let pm := PanZk.Keccak.Keccak256Slab.k256Blocks d.size
      let ms := if d.whole then out.missing else bump out.missing "keccak of bytes"
      out := { out with keccaks := out.keccaks + 1, perms := out.perms + pm, missing := ms }
    | .load .init _ => out := { out with reads := out.reads + 1 }
    | .word _ | .rdsize _ =>
      out := { out with missing := bump out.missing (opKind e) }
    | _ => pure ()
  return out

/-- **Shared-subterm measurement** of a list of expressions (a path's conditions and outputs). -/
@[implemented_by sharedCostImpl]
opaque sharedCost (roots : List Expr) : SharedCost

/-- The expressions of a path: its conditions, its storage keys read, its outputs. -/
def pathRoots (cs : List (Expr × Bool)) (t : Tree) : List Expr :=
  cs.map Prod.fst ++ outsOf t

/-! ## Cost of each operation

Each operation's lowering on fresh operand words (`opCost`): what one instance costs inside a
path, before any rewrite. -/

/-- `n` fresh words as limbs. -/
def freshLimbs (n : Nat) : SlabM (List SlabLin) := do
  let v ← allocPrivVec n
  return v.words.map WWord.lin

/-- The cost of a two-operand lowering on fresh operands (the operand words not counted). -/
def opCost2 (f : List SlabLin → List SlabLin → SlabM (List SlabLin)) : Cost :=
  let r := (do let x ← freshLimbs 4; let y ← freshLimbs 4; f x y : SlabM _).run SlabSt.empty
  Cost.delta { nextWord := 8 } r.2

def opCost3 (f : List SlabLin → List SlabLin → List SlabLin → SlabM (List SlabLin)) : Cost :=
  let r := (do let x ← freshLimbs 4; let y ← freshLimbs 4; let z ← freshLimbs 4; f x y z :
    SlabM _).run SlabSt.empty
  Cost.delta { nextWord := 12 } r.2

def opCost1 (f : List SlabLin → SlabM (List SlabLin)) : Cost :=
  let r := (do let x ← freshLimbs 4; f x : SlabM _).run SlabSt.empty
  Cost.delta { nextWord := 4 } r.2

/-- The per-operation table: name, cost. -/
def opTable : List (String × Cost) :=
  [("ADD", opCost2 addW),
   ("SUB", opCost2 fun x y => do let r ← subW x y; return r.1),
   ("LT", opCost2 fun x y => do let r ← subW x y; return flagLins r.2),
   ("EQ", opCost2 fun x y => do let f ← isZeroW (List.zipWith SlabLin.xor x y); return flagLins f),
   ("AND", opCost2 andW),
   ("MUL", opCost2 mulL),
   ("DIV/MOD", opCost2 fun x y => do let r ← divModL x y; return r.1),
   ("SDIV", opCost2 sdivL),
   ("SMOD", opCost2 smodL),
   ("ADDMOD", opCost3 addmodL),
   ("MULMOD", opCost3 mulmodL),
   ("EXP 3", opCost1 fun x => expK x 3),
   ("EXP 2^64-1", opCost1 fun x => expK x (2 ^ 64 - 1))]

#guard opCost2 mulL = { words := 44, ands := 24, muls := 10, pubs := 0 }
#guard opCost2 (fun x y => do let r ← divModL x y; return r.1) =
  { words := 143, ands := 117, muls := 16, pubs := 0 }
#guard opCost1 (fun x => mulL x (litLins 1000)) = { words := 14, ands := 6, muls := 4, pubs := 0 }

/-! ## The lowering against the measurement

`toyShared` has five operation nodes and fifteen occurrences of them in its tree. `compileE`
lowers each node once: its rows over fresh atom limbs are exactly `sharedCost`'s `shared`. As a
path (`toyPath`: the expression as a condition and `b`, `c` as outputs), the execution rows are
that plus the path's own checks: the condition's zero test and direction row, and four equality
rows per output; `b` and `c` are found in the memo. -/

def toyShared : Expr :=
  let a := Expr.op2 .add (.arg 4) (.arg 36)
  let b := Expr.op2 .mul a a
  let c := Expr.op2 .add b a
  let d := Expr.op2 .and c b
  .op2 .lt d c

/-- The rows `compileE` emits for `toyShared` beyond its two atoms' words. -/
def toySharedLowered : Cost :=
  let m : SlabM (List SlabLin × Inputs) := do
    let x ← freshLimbs 4
    let y ← freshLimbs 4
    compileE [(.arg 4, x), (.arg 36, y)] toyShared
  Cost.delta { nextWord := 8 } (m.run SlabSt.empty).2

#guard (sharedCost [toyShared]).occurrences = 15
#guard (sharedCost [toyShared]).tree = { words := 224, ands := 164, muls := 30, pubs := 0 }
#guard (sharedCost [toyShared]).shared = { words := 72, ands := 52, muls := 10, pubs := 0 }
#guard toySharedLowered = (sharedCost [toyShared]).shared

def toyPath : PathSpec :=
  let a := Expr.op2 .add (.arg 4) (.arg 36)
  let b := Expr.op2 .mul a a
  let c := Expr.op2 .add b a
  let d := Expr.op2 .and c b
  { plan := { base := [.arg 4, .arg 36] }, conds := [(.op2 .lt d c, true)], outs := [b, c] }

/-- A condition's own check: the zero test of its limbs and the direction row. -/
def condCheckCost : Cost :=
  (opCost1 fun x => do let f ← isZeroW x; return [f]).add { ands := 1 }

#guard (pathCost toyPath .stop).exec =
  ((sharedCost (toyPath.conds.map Prod.fst ++ toyPath.outs)).shared.add condCheckCost).add
    { ands := 4 * toyPath.outs.length }

end Dreggference.Evm.Sym
