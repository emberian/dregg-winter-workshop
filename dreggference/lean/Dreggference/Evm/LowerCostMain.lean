-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Census
import Dreggference.Evm.LowerCost

/-!
# `evm-lower-cost`: what the lowering of a recorded block's lifted paths costs

For the chosen transactions of a recorded block (`consensus/ethcap/mainnet/<N>`), every frame
that runs code is lifted along its own execution in stretches by the census (`Census.stretches`):
from the frame's first instruction, and again after each instruction where the lifter stops. A
stretch that reaches the frame's end gives its tree; a stretch that stops at instruction `j` gives
the tree of the instructions before it (the "prefix", `Stuck.pre` with `STOP` in place of the
rest). Each tree's path (its guards and outputs, `pathRoots`) is measured by
`LowerCost.sharedCost`: the AND and multiplication rows `compileE` emits, each shared subterm
lowered once (`shared`), the rows a lowering without that memo would emit (`tree`), the Keccak permutations, the entry storage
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

/-- The branches along a traced tree's zero sides. The only branches `trace` adds are
`RETURNDATACOPY`'s exceptional halts past the return data's end (`rdCopy`, `rdCopyR`), whose nonzero
sides are `invalid`; the run that was traced takes the zero side of each. -/
def zeroSides : Tree → Nat → Nat
  | .charge _ k, n | .grow _ _ _ k, n | .growR _ _ _ _ _ _ k, n | .sload _ k, n | .sstore _ _ k, n
  | .log _ _ k, n | .logR _ _ _ _ k, n | .guard _ _ k, n | .eff _ _ _ k, n | .extcopy _ _ _ k, n
  | .call _ _ _ _ _ _ k, n | .callR _ _ _ _ _ k, n => zeroSides k n
  | .branch _ _ z, n => zeroSides z (n + 1)
  | .ret .., n | .revert .., n | .retR .., n | .revertR .., n | .stop, n | .selfdestruct .., n
  | .invalid, n => n

def measureFrame (cfg : Cfg) (tx : Nat) (c : Code) (fr : FrameRec) : IO (Array Row) := do
  let n := fr.runs.size
  let gas := fr.instrGas
  let mut out : Array Row := #[]
  for p in ← stretches { cfg with code := some c } c fr do
    let (start, stop, pfx, t) : Nat × Nat × Bool × Tree := match p with
      | .toEnd s t _ _ => (s, n, false, t)
      | .stop s j st => (s, j, true, st.pre .stop)
    match t.walk (List.replicate (zeroSides t 0) false) with
    | some (cs, t') =>
      let g := (gas.extract start stop).foldl (· + ·) 0
      out := out.push ⟨tx, fr.frame, addrHex fr.codeAddress, start, stop, pfx, g,
        sharedCost (pathRoots cs t')⟩
    | none => pure ()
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
  IO.println s!"total: {rows.size} stretches, gas {g}; without sharing (tree) AND {ta} MUL {tm}; \
    compileE (shared) AND {sa} MUL {sm}; keccak permutations {pm}; entry reads {rd}; \
    shared rows per gas x1000 {(sa + sm) * 1000 / max g 1}"
  return 0

end Dreggference.Evm.LowerCostRun

def main (args : List String) : IO UInt32 := do
  match args with
  | dir :: txs => Dreggference.Evm.LowerCostRun.run dir (txs.filterMap String.toNat?)
  | _ => IO.eprintln "usage: evm-lower-cost <consensus/ethcap/mainnet/N> [tx index...]"; return 2
