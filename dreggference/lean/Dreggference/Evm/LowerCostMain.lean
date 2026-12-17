-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Census
import Dreggference.Evm.LowerCost

/-!
# `evm-lower-cost`: what the lowering of a recorded block's lifted paths costs

For the chosen transactions of a recorded block (`consensus/ethcap/mainnet/<N>`), every frame
that runs code is lifted along its own execution in stretches, as the census does
(`Census.stretches`): from the frame's first instruction, and again after each instruction where
the lifter stops. A stretch that reaches the frame's end gives its tree. A stretch that stops at
instruction `j` is lifted again with `STOP` in place of the instruction at `j`'s program counter,
which gives the tree of the instructions before it (the "prefix"; the lifter returns no tree
when it stops). Each tree's path (its guards and outputs, `pathRoots`) is measured by
`LowerCost.sharedCost`: the AND and multiplication rows `compileE` emits (`tree`) and the rows
with each shared subterm lowered once (`shared`), the Keccak permutations, the entry storage
reads and the operations not lowered yet, against the gas the stretch's instructions took in
the recorded run.

Usage: `evm-lower-cost <recording dir> <tx index>...` (no index: every transaction).
-/

namespace Dreggference.Evm.LowerCostRun
open Jaune Recording Sym Census

structure Row where
  tx : Nat
  frame : Nat
  code : String
  start : Nat
  stop : Nat
  prefix_ : Bool
  gas : Nat
  sc : SharedCost

/-- The tree of a stretch, `STOP` replacing the instruction at `stopPc` when given. -/
def liftStretch (cfg : Cfg) (c : Code) (e : Ev) (fuel : Nat) (σ : SymState) (stopPc : Option Nat) :
    Except Stuck Tree :=
  let getOp := fun pc => if some pc = stopPc then some (Op.halt .stop) else c.getOp pc
  trace cfg getOp c.jumpOk e.ev fuel σ

def measureFrame (cfg : Cfg) (tx : Nat) (c : Code) (fr : FrameRec) : IO (Array Row) := do
  let n := fr.runs.size
  let obs := observations fr
  let gas := fr.instrGas
  let mut out : Array Row := #[]
  let mut start := 0
  for _ in [0:n + 1] do
    let some s0 := fr.runs[start]? | break
    let σ := if start == 0 then SymState.entry else restartState s0
    let env := stretchEnv fr obs start s0
    let e ← evOf env
    let fuel := min (n - start + 16) stepCap
    let r := liftStretch cfg c e fuel σ none
    if ← e.over (tag r) then
      -- An operand at instruction `j` is over the census's evaluation budget: measure the
      -- instructions before it, and restart after it.
      let mut lo := 1
      let mut hi := fuel
      for _ in [0:64] do
        if lo ≥ hi then break
        let mid := (lo + hi) / 2
        e.reset
        if ← e.over (tag (liftStretch cfg c e mid σ none)) then hi := mid else lo := mid + 1
      let j := start + lo - 1
      e.reset
      match liftStretch cfg c e fuel σ (fr.runs[j]?.map (·.pc)) with
      | .ok t =>
        if !(← e.over (tag (.ok t))) then
          match t.walk [] with
          | some (cs, t') =>
            let g := (gas.extract start j).foldl (· + ·) 0
            out := out.push ⟨tx, fr.frame, addrHex fr.codeAddress, start, j, true, g,
              sharedCost (pathRoots cs t')⟩
          | none => pure ()
      | .error _ => pure ()
      start := j + 1
      continue
    let measure (t : Tree) (stop : Nat) (pfx : Bool) : IO (Option Row) := do
      match t.walk [] with
      | some (cs, t') =>
        let sc := sharedCost (pathRoots cs t')
        let g := (gas.extract start stop).foldl (· + ·) 0
        let row : Row := ⟨tx, fr.frame, addrHex fr.codeAddress, start, stop, pfx, g, sc⟩
        pure (some row)
      | none => pure none
    match r with
    | .ok t =>
      if let some row ← measure t n false then out := out.push row
      break
    | .error st =>
      if st.why == .fuel then
        start := start + fuel
        continue
      let mut lo := 1
      let mut hi := fuel
      for _ in [0:64] do
        if lo ≥ hi then break
        let mid := (lo + hi) / 2
        match liftStretch cfg c e mid σ none with
        | .error st' => if st'.why == .fuel then lo := mid + 1 else hi := mid
        | .ok _ => hi := mid
      let j := start + lo - 1
      let stopPc := (fr.runs[j]?.map (·.pc))
      match liftStretch cfg c e fuel σ stopPc with
      | .ok t => if let some row ← measure t j true then out := out.push row
      | .error _ => pure ()
      start := j + 1
  return out

def kindsText (xs : List (String × Nat)) : String :=
  ", ".intercalate (xs.map fun (k, n) => s!"{(k.splitOn ".").getLast!}×{n}")

def run (dir : System.FilePath) (txs : List Nat) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let cfg : Cfg := { features := features r.fork }
  IO.println s!"block {r.number}: tx | frame | code | instructions | prefix | gas | nodes | \
    occurrences | tree AND | tree MUL | shared AND | shared MUL | keccak perms | reads | \
    shared rows per gas x1000 | not lowered | operations"
  let rowsRef ← IO.mkRef (#[] : Array Row)
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      if !txs.isEmpty && !txs.contains t.index then return ()
      for fr in acc.frames do
        if !fr.ranCode || fr.ctx.code.size == 0 then continue
        let c := table fr.ctx.code
        for row in ← measureFrame cfg t.index c fr do
          rowsRef.modify (·.push row)
          let sc := row.sc
          let rows := sc.shared.ands + sc.shared.muls
          IO.println s!"{row.tx}\t{row.frame}\t{row.code}\t{row.start}-{row.stop}\t\
            {if row.prefix_ then "prefix" else "end"}\t{row.gas}\t{sc.nodes}\t{sc.occurrences}\t\
            {sc.tree.ands}\t{sc.tree.muls}\t{sc.shared.ands}\t{sc.shared.muls}\t{sc.perms}\t\
            {sc.reads}\t{rows * 1000 / max row.gas 1}\t{kindsText sc.missing}\t{kindsText sc.kinds}"
        (← IO.getStdout).flush
  let rows ← rowsRef.get
  let g := rows.foldl (fun a x => a + x.gas) 0
  let ta := rows.foldl (fun a x => a + x.sc.tree.ands) 0
  let tm := rows.foldl (fun a x => a + x.sc.tree.muls) 0
  let sa := rows.foldl (fun a x => a + x.sc.shared.ands) 0
  let sm := rows.foldl (fun a x => a + x.sc.shared.muls) 0
  let pm := rows.foldl (fun a x => a + x.sc.perms) 0
  let rd := rows.foldl (fun a x => a + x.sc.reads) 0
  IO.println s!"total: {rows.size} stretches, gas {g}; compileE (tree) AND {ta} MUL {tm}; \
    shared AND {sa} MUL {sm}; keccak permutations {pm}; entry reads {rd}; \
    shared rows per gas x1000 {(sa + sm) * 1000 / max g 1}"
  return 0

end Dreggference.Evm.LowerCostRun

def main (args : List String) : IO UInt32 := do
  match args with
  | dir :: txs => Dreggference.Evm.LowerCostRun.run dir (txs.filterMap String.toNat?)
  | _ => IO.eprintln "usage: evm-lower-cost <consensus/ethcap/mainnet/N> [tx index...]"; return 2
