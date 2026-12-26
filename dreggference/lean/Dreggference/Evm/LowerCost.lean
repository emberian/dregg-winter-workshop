-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerStatement
import Dreggference.Evm.NodeMemo

/-!
# What a lowered path costs

`pathCost P t` runs the path circuit's builder (`lowerPath P`) and counts what it emitted: witness
words, AND rows, 64-bit multiplication rows and public words, the Keccak-f permutations of the
Keccak-256 terms it computes (each becomes one coprocessor call when the circuit is lifted:
`TrieCall`, `KeccakCall.liftKeccak`), and what the path reads and writes as state access,
counted rather than circuited here: the storage words read at entry (each a trie opening at a
published key), the storage writes (each a trie update), and the words the path observed from
other instructions and calls (`Tree.eff`, `Tree.call`: balances, code hashes, gas, call results).

`Tree.gasCharged` is the gas the path takes at literal prices: every instruction's static gas, and
its memory gas where offset and size are literals. The memory gas at a computed offset or size, and
the storage instructions' warm/cold and set/reset prices, are the meter's (`SymGas`) and are not in
it. `rowsPerKGas` divides the execution rows (AND plus multiplication) by it.

`pathCostAt t ds` is the census entry point: the cost of the path of `t` along branch directions
`ds`. Whether every operation on the path is lowered is read off the circuit (`lowered`: it holds
no `failRow`); the operations that are not are named by `sharedCost`.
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

/-- Gas the path's nodes take at a literal price: `charge`, and the fixed part `n` of `grow` and
`growR`. The memory extension of those two, and the part of `growR` by its length word, are words of
the run and are not in it. -/
def Tree.gasCharged : Tree → Nat
  | .charge n k | .grow n _ _ k | .growR n _ _ _ _ _ k => n + k.gasCharged
  | .sload _ k | .sstore _ _ k | .log _ _ k | .logR _ _ _ _ k | .eff _ _ _ k | .guard _ _ k
  | .call _ _ _ _ _ _ k | .callR _ _ _ _ _ k | .extcopy _ _ _ k => k.gasCharged
  | .branch .. | .ret .. | .revert .. | .retR .. | .revertR .. | .stop | .selfdestruct ..
  | .invalid => 0

/-- Observed words of the path's other state reads (`eff` nodes) and calls (the pushed word). -/
def Tree.observed : Tree → Nat
  | .eff _ _ out k => out.length + k.observed
  | .call _ _ _ _ _ _ k | .callR _ _ _ _ _ k | .extcopy _ _ _ k => 1 + k.observed
  | .charge _ k | .grow _ _ _ k | .growR _ _ _ _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k
  | .logR _ _ _ _ k | .guard _ _ k => k.observed
  | .branch .. | .ret .. | .revert .. | .retR .. | .revertR .. | .stop | .selfdestruct ..
  | .invalid => 0

/-- The Keccak-f permutations of the Keccak-256 terms, one per 136-byte rate block. -/
def keccakPerms (ks : List Data) : Nat := (ks.map fun d => PanZk.Keccak.Keccak256Slab.k256Blocks d.size).sum

/-! ## Shared subterms

The lifter builds expressions by reusing subterms (an operand pushed twice, a word written to
memory and read back), so a path's expressions are trees in meaning and much smaller graphs in
memory: a Uniswap v3 `mulDiv` stretch is exponential as a tree. `sharedCost` measures both:
the rows a lowering of the tree emits (each operation node times its number of occurrences in
the tree) and the rows with each distinct node computed once, which is what `compileE` emits: its
memo finds a node it has lowered (`toyShared` below checks the two agree). Each node's own cost is
`compileE` run on that node with its operands replaced by fresh atom limbs (literal operands
kept, so a literal factor's zero limbs cost nothing). Nodes are told apart by their 64-bit hash
(`postOrderK`), so equal nodes built apart count once, as in `compileE`'s memo. -/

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
  let m : SlabM (List SlabLin × Memo) := do
    let ins ← holes.mapM fun h => do
      let v ← allocPrivVec 4
      pure (h, v.words.map WWord.lin)
    compileE {} { ins := ins } e'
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
  /-- Occurrences of operation nodes in the trees. -/
  occurrences : Nat := 0
  /-- Rows without a memo: each node's cost times its occurrences. -/
  tree : Cost := {}
  /-- `compileE`'s rows: each distinct node once. -/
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

/-- Shared-subterm estimate for a list of expressions. Storage reads here charge the
whole chain of writes. Use `pathCost` for actual rows after exact-key forwarding. -/
def sharedCost (roots : List Expr) : SharedCost := Id.run do
  let (order, keys) := postOrderK .empty roots
  let idx : Std.HashMap UInt64 Nat := order.foldl (fun m (_, k) => m.insert k m.size) {}
  let at_ (e : Expr) : Nat := idx.getD (keys.of e) 0
  let nodes : Array (Expr × List Nat) := order.map fun (e, _) => (e, e.kids.map at_)
  -- occurrences: roots once each, then parents to children in reverse post-order
  let mut occ : Array Nat := Array.replicate nodes.size 0
  for r in roots do
    let i := at_ r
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
        | .op1 .blobhash _ | .op1 .blockhash _ => false
        | .op2 .exp _ (.lit _) => true
        | .op2 .exp (.lit n) _ => (pow2Of? n).isSome
        | .op2 .exp _ _ => false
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
      out := { out with keccaks := out.keccaks + 1, perms := out.perms + pm }
    | .load .init _ => out := { out with reads := out.reads + 1 }
    | .word d =>
      if d.size > 32 then out := { out with missing := bump out.missing "word of more than 32 bytes" }
    | _ => pure ()
  return out

/-- The expressions of a path: its conditions, its storage keys read, its outputs. -/
def pathRoots (cs : List (Expr × Bool)) (t : Tree) : List Expr :=
  cs.map Prod.fst ++ outsOf t

/-! ## The cost of a path -/

structure PathCost where
  /-- The whole circuit `lowerPath P`. -/
  total : Cost
  /-- Everything after the public words: definitions, conditions, outputs, storage keys and
  the Keccak-256 terms they need. -/
  exec : Cost
  /-- Keccak-f permutations of the Keccak-256 terms (coprocessor calls once lifted). -/
  perms : Nat
  /-- Storage words read at entry: trie openings. -/
  reads : Nat
  /-- Storage writes: trie updates. -/
  writes : Nat
  /-- Words observed from other state reads and calls. -/
  observed : Nat
  /-- Observations the path's guards define (internal wires). -/
  defs : Nat
  /-- Branch conditions and guards the circuit checks. -/
  conds : Nat
  /-- Gas the path takes at literal prices (`Tree.gasCharged`). -/
  gas : Nat
  /-- Every operation on the path is lowered (`lowered`). -/
  ok : Bool
  /-- The operations it is missing when it is not. -/
  missing : List (String × Nat)
  deriving Repr

/-- Execution rows (AND and multiplication) per unit of charged gas, times 1000. -/
def PathCost.rowsPerKGas (c : PathCost) : Nat := c.exec.rows * 1000 / max c.gas 1

/-- The cost of the path circuit of spec `P`, whose branch-free tree is `t`. -/
def pathCost (P : PathSpec) (t : Tree) : PathCost :=
  let r0 := (allocPubVec P.size).run SlabSt.empty
  let sEnd := ((lowerPath P).run SlabSt.empty).2
  let sc := sharedCost (P.defs.map Prod.snd ++ P.conds.map Prod.fst ++ P.outs)
  { total := Cost.ofSt sEnd
    exec := Cost.delta r0.2 sEnd
    perms := sc.perms
    reads := P.plan.loads.length
    writes := t.writes.length
    observed := t.observed
    defs := P.defs.length
    conds := P.conds.length
    gas := t.gasCharged
    ok := !sEnd.rowsRev.contains failRow
    missing := sc.missing }

/-- **The census entry point.** The cost of the path of `t` along branch directions `ds`;
`none` when `ds` is not a path of `t`. -/
def pathCostAt (t : Tree) (ds : List Bool) : Option PathCost :=
  (t.walk ds).map fun (cs, t') => pathCost (specOf cs t') t'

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
   ("SDIV", opCost2 fun x y => do let r ← sdivL x y; return r.1),
   ("SMOD", opCost2 fun x y => do let r ← smodL x y; return r.1),
   ("ADDMOD", opCost3 fun x y z => do let r ← addmodL x y z; return r.1),
   ("MULMOD", opCost3 fun x y z => do let r ← mulmodL x y z; return r.1),
   ("MULMOD by 2^256-1", opCost2 mulmodMaxL),
   ("EXP 256^y", opCost1 fun y => expPow2L 8 y),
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
that plus one direction row for the comparison flag and four equality rows per output.
The memo already holds `b` and `c`. -/

def toyShared : Expr :=
  let a := Expr.op2 .add (.arg (.lit 0) 4) (.arg (.lit 0) 36)
  let b := Expr.op2 .mul a a
  let c := Expr.op2 .add b a
  let d := Expr.op2 .and c b
  .op2 .lt d c

/-- The rows `compileE` emits for `toyShared` beyond its two atoms' words. -/
def toySharedLowered : Cost :=
  let m : SlabM (List SlabLin × Memo) := do
    let x ← freshLimbs 4
    let y ← freshLimbs 4
    compileE {} { ins := [(.arg (.lit 0) 4, x), (.arg (.lit 0) 36, y)] } toyShared
  Cost.delta { nextWord := 8 } (m.run SlabSt.empty).2

#guard (sharedCost [toyShared]).occurrences = 15
#guard (sharedCost [toyShared]).tree = { words := 224, ands := 164, muls := 30, pubs := 0 }
#guard (sharedCost [toyShared]).shared = { words := 72, ands := 52, muls := 10, pubs := 0 }
#guard toySharedLowered = (sharedCost [toyShared]).shared

def toyPath : PathSpec :=
  let a := Expr.op2 .add (.arg (.lit 0) 4) (.arg (.lit 0) 36)
  let b := Expr.op2 .mul a a
  let c := Expr.op2 .add b a
  let d := Expr.op2 .and c b
  { plan := { base := [.arg (.lit 0) 4, .arg (.lit 0) 36] }, defs := [], conds := [(.op2 .lt d c, true)], outs := [b, c] }

/-- Conservative cost when the condition's expression is unknown to the census. -/
def condCheckCost : Cost :=
  (opCost1 fun x => do let f ← isZeroW x; return [f]).add { ands := 1 }

#guard condCheckCost = { words := 8, ands := 9 }
#guard (pathCost toyPath .stop).exec =
  (sharedCost (toyPath.conds.map Prod.fst ++ toyPath.outs)).shared.add
    { ands := 1 + 4 * toyPath.outs.length }

-- Both directions of a flag use wiring. A word with only a high limb set needs the full test.
#guard Cost.of (checkConds {} { ins := [] } [(.lit 0, false), (.lit 1, true)]) = { ands := 2 }
#guard Cost.of (checkConds {} { ins := [] } [(.lit (2 ^ 192), true)]) = condCheckCost

-- Forwarding a write preserves all three record fields and the outputs of every SSTORE.
#guard Cost.of (lowerPath (specOf [] (.sstore (.lit 7) (.lit 23) .stop))) =
  { words := 20, ands := 16, pubs := 20 }
#guard Cost.of (lowerPath (specOf [] (.sstore (.lit 7) (.lit 23) (.sstore (.lit 7) (.lit 24) .stop)))) =
  { words := 28, ands := 24, pubs := 28 }

end Dreggference.Evm.Sym
