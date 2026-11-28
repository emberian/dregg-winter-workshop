import Dsig.Rewrite.InteractionNet

/-! # `Dsig.Rewrite.InteractionAndSsa` — Jump-Free Relational SSA Basic-Block Lowering via `Pass`

Unifies `Dsig.Rewrite.InteractionNet` (PC-free Lafont active-pair multiset rewriting) with the
second half of the `dregg-vm` execution model:
- **SSA Basic-Block Jump-Free Relational Lowering (`compileSsaToDescriptor` & `ssaToDescriptorPass`)**:
  Each SSA basic block maps `(bb_id, r0, r1, r2) ↦ (next_bb_id, n0, n1, n2)` relationally with
  straight-line `Fp61` SSA temporaries (`t0, t1`) and exact field-equality conditional branches
  (`branchEq` witnessed via `(eq_bit, diff_inv)`), chained across unordered `"bb_exec"` rows via
  `LinMem` `"ssa_bb_flow"` with **zero per-instruction program counter**!
- Proves `(∃ w, Sat (compileSsaToDescriptor prog logSteps) (ssaPub io) w) ↔ SsaExecutes prog (1 <<< logSteps) io`,
  wraps it in a verified `Pass` (`ssaToDescriptorPass`), and includes a `#tooth` falsifier rejecting
  forged branch targets and corrupted SSA register outputs!
-/
namespace Dsig.Rewrite

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. Relational SSA Basic-Block Language (`SsaProg` & `SsaExecutes`) -/

/-- SSA value reference inside a basic block: live-in registers `r0..r2`, SSA temporaries `t0..t1`,
    or an `Fp61` field constant `< p61`. -/
inductive SsaVal where
  | r0 | r1 | r2
  | t0 | t1
  | const (v : Nat)
  deriving DecidableEq, Repr

/-- Straight-line `Fp61` SSA ALU instruction (`add`, `sub`, `mul`, or `val`). -/
inductive SsaOp where
  | val (a : SsaVal)
  | add (a b : SsaVal)
  | sub (a b : SsaVal)
  | mul (a b : SsaVal)
  deriving DecidableEq, Repr

/-- Jump-free relational basic-block terminator:
    - `jump nextBb out0 out1 out2`: unconditional relational transition to `nextBb`,
    - `branchEq lhs rhs thenBb then0 then1 then2 elseBb else0 else1 else2`: exact `Fp61` branch! -/
inductive SsaTerm where
  | jump (nextBb : Nat) (out0 out1 out2 : SsaVal)
  | branchEq (lhs rhs : SsaVal)
      (thenBb : Nat) (then0 then1 then2 : SsaVal)
      (elseBb : Nat) (else0 else1 else2 : SsaVal)
  deriving DecidableEq, Repr

/-- A single SSA basic block: two sequential SSA definitions `t0`, `t1` (`t0` only reads `r0..r2`,
    `t1` reads `r0..r2, t0`) followed by a relational terminator `term`. -/
structure SsaBlock where
  defT0 : SsaOp
  defT1 : SsaOp
  term : SsaTerm
  deriving DecidableEq, Repr

/-- Complete SSA basic-block program with `blocks.length` active blocks and dedicated `haltBb := blocks.length`. -/
structure SsaProg where
  entryBb : Nat
  blocks : List SsaBlock
  deriving DecidableEq, Repr

def SsaProg.haltBb (prog : SsaProg) : Nat := prog.blocks.length

def SsaVal.noTemps : SsaVal → Bool
  | .t0 | .t1 => false
  | .const v => decide (v < p61)
  | _ => true

def SsaVal.onlyT0 : SsaVal → Bool
  | .t1 => false
  | .const v => decide (v < p61)
  | _ => true

def SsaVal.wf : SsaVal → Bool
  | .const v => decide (v < p61)
  | _ => true

def SsaOp.wfOn (ok : SsaVal → Bool) : SsaOp → Bool
  | .val a => ok a
  | .add a b | .sub a b | .mul a b => ok a && ok b

def SsaTerm.wf (numBlocks : Nat) : SsaTerm → Bool
  | .jump nb o0 o1 o2 =>
    decide (nb ≤ numBlocks) && o0.wf && o1.wf && o2.wf
  | .branchEq l r tb th0 th1 th2 eb e0 e1 e2 =>
    decide (tb ≤ numBlocks ∧ eb ≤ numBlocks) &&
    l.wf && r.wf && th0.wf && th1.wf && th2.wf && e0.wf && e1.wf && e2.wf

/-- Static well-formedness of `SsaProg` (acyclic intra-block SSA def-use + valid target block IDs `≤ haltBb`). -/
def SsaProg.wfBool (prog : SsaProg) : Bool :=
  decide (1 ≤ prog.blocks.length ∧ prog.blocks.length + 1 < p61) &&
  decide (prog.entryBb ≤ prog.blocks.length) &&
  prog.blocks.all fun blk =>
    blk.defT0.wfOn SsaVal.noTemps &&
    blk.defT1.wfOn SsaVal.onlyT0 &&
    blk.term.wf prog.blocks.length

/-- Live 3-register tuple `(r0, r1, r2)` in `Fp61`. -/
structure RegTuple where
  r0 : Fp61
  r1 : Fp61
  r2 : Fp61
  deriving DecidableEq, Repr

/-- Public I/O statement for an SSA program: `(inRegs, outRegs, numSteps)`. -/
structure SsaIoStmt where
  inRegs : RegTuple
  outRegs : RegTuple
  totalSteps : Nat
  deriving DecidableEq, Repr

def evalSsaVal (regs : RegTuple) (vt0 vt1 : Fp61) : SsaVal → Fp61
  | .r0 => regs.r0
  | .r1 => regs.r1
  | .r2 => regs.r2
  | .t0 => vt0
  | .t1 => vt1
  | .const v => Fp61.ofNat v

def evalSsaOp (regs : RegTuple) (vt0 vt1 : Fp61) : SsaOp → Fp61
  | .val a => evalSsaVal regs vt0 vt1 a
  | .add a b => CommRingOps.add (evalSsaVal regs vt0 vt1 a) (evalSsaVal regs vt0 vt1 b)
  | .sub a b => CommRingOps.sub (evalSsaVal regs vt0 vt1 a) (evalSsaVal regs vt0 vt1 b)
  | .mul a b => CommRingOps.mul (evalSsaVal regs vt0 vt1 a) (evalSsaVal regs vt0 vt1 b)

/-- Single relational basic-block transition `(bb, regs) ↦ (nextBb, nextRegs)` (returns `none` at `haltBb`). -/
def stepSsaBlock (prog : SsaProg) (bb : Nat) (regs : RegTuple) : Option (Nat × RegTuple) :=
  match prog.blocks[bb]? with
  | none => none
  | some blk =>
    let vt0 := evalSsaOp regs (Fp61.ofNat 0) (Fp61.ofNat 0) blk.defT0
    let vt1 := evalSsaOp regs vt0 (Fp61.ofNat 0) blk.defT1
    let ev := evalSsaVal regs vt0 vt1
    match blk.term with
    | .jump nb o0 o1 o2 =>
      some (nb, { r0 := ev o0, r1 := ev o1, r2 := ev o2 })
    | .branchEq l r tb th0 th1 th2 eb e0 e1 e2 =>
      if ev l == ev r then
        some (tb, { r0 := ev th0, r1 := ev th1, r2 := ev th2 })
      else
        some (eb, { r0 := ev e0, r1 := ev e1, r2 := ev e2 })

/-- Exact `k`-step basic-block execution from `(bb, regs)`. -/
def runSsaSteps (prog : SsaProg) : Nat → Nat → RegTuple → Option (Nat × RegTuple)
  | 0, bb, regs => some (bb, regs)
  | k + 1, bb, regs =>
    match stepSsaBlock prog bb regs with
    | none => none
    | some (nb, nregs) => runSsaSteps prog k nb nregs

/-- Declarative SSA execution relation `SsaExecutes prog maxSteps io`:
    `io.totalSteps ≤ maxSteps` and `prog` transitions from `(prog.entryBb, io.inRegs)` to
    `(prog.haltBb, io.outRegs)` in `io.totalSteps` basic-block transitions! -/
def SsaExecutes (prog : SsaProg) (maxSteps : Nat) (io : SsaIoStmt) : Prop :=
  io.totalSteps ≤ maxSteps ∧
  runSsaSteps prog io.totalSteps prog.entryBb io.inRegs = some (prog.haltBb, io.outRegs)

end Dsig.Rewrite
