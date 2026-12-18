-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxKeys
import Dsig.Compiler.SlabLinElim

/-!
# `emit-evm-path`: one lifted path of a recorded block as a word circuit

`emit-evm-path <recording dir> <tx index> <code address> [<outDir>]` replays the recorded block
with Jaune, takes the first frame of transaction `tx` that runs the code at `code address`, and
lifts it along its own execution (`Census.stretches`) from its first instruction: to the frame's
end, or up to the first instruction the lifter stops at (the tree of the instructions before
it). The path's circuit is `lowerPath (specOf cs t')` (`LowerStatement`), and the tool prints
what it costs: words, AND rows, multiplication rows, public words, Keccak-f permutations,
the definitions, conditions and outputs, the storage reads at entry, the observed words, and
whether every operation on the path is lowered.
-/

namespace Dreggference.Evm.PathEmit
open Jaune Recording Sym Census
open TxKeys (dirsOf limbs64 pubWords)
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl

def kindsText (xs : List (String × Nat)) : String :=
  ", ".intercalate (xs.map fun (k, n) => s!"{(k.splitOn ".").getLast!}×{n}")

/-- The tree of the frame's first stretch: to its end, or up to the instruction it stops at. -/
def firstStretch (cfg : Cfg) (fr : FrameRec) : IO (Option (Tree × Nat × Bool)) := do
  let c := table fr.ctx.code
  let ps : Array Stretch ← stretches { cfg with code := some c } c fr
  match ps[0]? with
  | some (Stretch.toEnd _ t _ _) => return some (t, fr.runs.size, false)
  | some (Stretch.stop _ j st) => return some (st.pre .stop, j, true)
  | none => return none

/-- A short description of an expression: its constructor and, for small operands, them. -/
partial def brief (d : Nat) (e : Expr) : String :=
  if d = 0 then "…" else
  match e with
  | .lit n => s!"{n}"
  | .arg (.lit 0) o => s!"arg {o}"
  | .arg b o => s!"arg({brief (d-1) b}+{o})"
  | .env x => s!"{reprStr x}"
  | .obs i => s!"obs {i}"
  | .rdsize j => s!"rdsize {j}"
  | .op1 o a => s!"{reprStr o}({brief (d-1) a})"
  | .op2 o a b => s!"{reprStr o}({brief (d-1) a}, {brief (d-1) b})"
  | .op3 o a b c => s!"{reprStr o}({brief (d-1) a}, {brief (d-1) b}, {brief (d-1) c})"
  | .keccak x => s!"keccak({briefD (d-1) x})"
  | .load _ k => s!"load({brief (d-1) k})"
  | .word x => s!"word({briefD (d-1) x})"
  | .keccakR _ x l => s!"keccakR({brief (d-1) x}, {brief (d-1) l})"
where briefD (d : Nat) : Data → String
  | .nil => "."
  | .cons w ws => s!"{brief d w} :: {briefD d ws}"
  | .part e s l ws => s!"part({brief d e},{s},{l}) :: {briefD d ws}"
  | .cd _ o l ws => s!"cd({o},{l}) :: {briefD d ws}"
  | .lit bs ws => s!"lit[{bs.length}] :: {briefD d ws}"
  | .rd j o l ws => s!"rd({j},{o},{l}) :: {briefD d ws}"
  | .zeros l ws => s!"zeros({l}) :: {briefD d ws}"
  | .mem _ _ o l ws => s!"mem({o},{l}) :: {briefD d ws}"

/-- The nodes of `roots` an operation `p` picks, each distinct node once. -/
partial def pick (p : Expr → Bool) (roots : List Expr) : List Expr := Id.run do
  let mut seen : List Expr := []
  let mut out : List Expr := []
  let mut stack := roots
  for _ in [0:1000000] do
    match stack with
    | [] => break
    | e :: rest =>
      stack := rest
      if seen.any (·.beqP e) then continue
      seen := e :: seen
      if p e then out := e :: out
      let kids : List Expr := match e with
        | .op1 _ a => [a] | .op2 _ a b => [a, b] | .op3 _ a b c => [a, b, c]
        | .load _ k => [k] | .keccak d => d.exprs | .word d => d.exprs | _ => []
      stack := kids ++ stack
  return out

/-- **The emitted circuit is the path circuit's key.** The emitter writes `keyOfWith`'s circuit,
which is `keyOf` of the path circuit (`keyOfWith_fst`): a witness of it gives one of the path
circuit on the same public words (`keyOf_carries`), so `trace_path_statement` and
`lowerPath_sound` apply to what the prover proves. Who discharges `h`: the emitter, which writes the
key only when `keyOfWith` returns it. -/
theorem key_path_sat {P : PathSpec} {kc : Dsig.Compiler.SlabCall.Circuit} {f : Nat → Nat}
    (h : keyOfWith (SlabM.build (lowerPath P)) = some (kc, f))
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : kc.Sat pubIo w) :
    ∃ w', (SlabM.build (lowerPath P)).Sat pubIo w' :=
  keyOf_carries _ pubIo _ (fun w h => ⟨w, h⟩) w (keyOfWith_fst h ▸ hs)

/-- The node a branch-free path ends at. -/
def lastNode : Tree → String
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .eff _ _ _ k | .guard _ _ k
  | .call _ _ _ _ _ _ k | .extcopy _ _ _ k | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k
  | .callR _ _ _ _ _ k => lastNode k
  | .branch .. => "a branch"
  | .ret .. => "RETURN"
  | .revert .. => "REVERT"
  | .stop => "STOP"
  | .selfdestruct .. => "SELFDESTRUCT"
  | .invalid => "an exceptional halt"
  | .retR .. => "RETURN of a range"
  | .revertR .. => "REVERT of a range"

def bytesOf (ws : List (BitVec 64)) : ByteArray := ws.foldl (fun b (x : BitVec 64) =>
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty

def run (dir : System.FilePath) (tx : Nat) (code : String) (out : Option String) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  let cfg : Cfg := { features := features r.fork }
  let found ← IO.mkRef (none : Option (FrameRec))
  let _ ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Acc))
    fun (t : TxRun) (acc : Acc) => do
      if t.index != tx then return ()
      for fr in acc.frames do
        if fr.ranCode && fr.ctx.code.size != 0 && (addrHex fr.codeAddress).toLower == code.toLower then
          if (← found.get).isNone then found.set (some fr)
  let some fr ← found.get | do IO.eprintln s!"no frame of {code} in tx {tx}"; return 1
  let some (t, stop, pfx) ← firstStretch cfg fr | do IO.eprintln "nothing lifted"; return 1
  let gas := (fr.instrGas.extract 0 stop).foldl (· + ·) 0
  let some r0 := fr.runs[0]? | do IO.eprintln "no run"; return 1
  let env := stretchEnv fr 0 r0
  let ds := dirsOf env t
  let some (cs, t') := t.walk ds | do IO.eprintln "the stretch's branches do not walk"; return 1
  let P := specOf cs t'
  let t0 ← IO.monoMsNow
  let r := (lowerPathH P).run SlabSt.empty
  let c := r.2.toCircuit
  let ms := (← IO.monoMsNow) - t0
  let sc := sharedCost (P.defs.map Prod.snd ++ P.conds.map Prod.fst ++ P.outs)
  IO.println s!"tx {tx} frame {fr.frame} {addrHex fr.codeAddress}: instructions 0-{stop} \
    ({if pfx then "prefix" else "to the end"}), gas {gas}"
  IO.println s!"path: {ds.length} branches, {cs.length} conditions = {P.defs.length} definitions + {P.conds.length} checked; \
    {P.outs.length} outputs; {P.plan.base.length} atoms; {P.plan.loads.length} entry reads; \
    {t'.writes.length} writes; {t'.observed} observed words"
  IO.println s!"ending: {lastNode t'}{match t'.ends with
    | some (_, _, n) => s!", {n} bytes"
    | none => " (no Tree.ends: pathPlan has no plan for this path)"}"
  IO.println s!"circuit ({ms} ms): words {c.numWords}, AND rows {c.andRows.length}, \
    multiplication rows {c.mulRows.length}, public words {c.pubIoWords.length}, \
    Keccak-f {sc.perms}, lowered {lowered c}"
  IO.println s!"rows per gas x1000: {(c.andRows.length + c.mulRows.length) * 1000 / max gas 1}"
  IO.println s!"distinct nodes {sc.nodes}, occurrences {sc.occurrences}; shared estimate AND {sc.shared.ands} MUL {sc.shared.muls}"
  IO.println s!"not lowered: {kindsText sc.missing}"
  IO.println s!"operations: {kindsText sc.kinds}"
  -- the witness: the public words read in the run's environment, the rest solved from them
  let pubV := (pubWords P env).flatMap limbs64
  let t1 ← IO.monoMsNow
  match SlabSolve.solve c r.1.2 (c.pubIoWords.zip pubV) with
  | .error e => IO.println s!"witness: {e}"
  | .ok wit =>
    let wf := fun i => wit.getD i 0#64
    let ok := SlabSolve.checkB c pubV wf
    IO.println s!"witness ({(← IO.monoMsNow) - t1} ms, {r.1.2.length} division hints): \
      {if ok then "satisfies every row" else s!"FAILS at {SlabSolve.firstFailure c pubV wf}"}"
    if ok then
      -- the key (`pathKey`'s `keyOf`): permutations as Keccak-f calls, then linear elimination
      let cb := SlabM.build (lowerPath P)
      let t2 ← IO.monoMsNow
      match keyOfWith cb with
      | none => IO.println "the Keccak-f lift refused the circuit"
      | some (kc, kmap) =>
        let w2a := (Array.range kc.base.numWords).map fun k => wit.getD (kmap k) 0#64
        let w2 := w2a.toList
        let wk := fun k => w2a.getD k 0#64
        let ok2 := cb == c && SlabSolve.checkB kc.base pubV wk && callsOkB kc wk
        IO.println s!"key ({(← IO.monoMsNow) - t2} ms): words {kc.base.numWords}, \
          AND rows {kc.base.andRows.length}, multiplication rows {kc.base.mulRows.length}, \
          Keccak-f calls {(kc.calls.map (·.instances)).sum}; \
          witness {if ok2 then "satisfies every row and call" else "FAILS"}"
        if ok2 then
          if let some o := out then
            let name := s!"path_{tx}_{code.take 10}"
            IO.FS.createDirAll o
            IO.FS.writeBinFile s!"{o}/{name}.slcl" (Dsig.Compiler.SlabCall.encode kc)
            IO.FS.writeBinFile s!"{o}/{name}.pub" (bytesOf pubV)
            IO.FS.writeBinFile s!"{o}/{name}.wit" (bytesOf w2)
            IO.println s!"wrote {o}/{name}.slcl, .pub ({pubV.length} words), .wit ({w2.length} words)"
  let roots := P.defs.map Prod.snd ++ P.conds.map Prod.fst ++ P.outs
  for e in pick (fun e => match e with
      | .word _ | .op2 .exp _ _ | .keccak _ | .op2 .div _ _ | .op2 .mod _ _ | .op3 _ _ _ _
      | .op2 .sdiv _ _ | .op2 .smod _ _ => true
      | _ => false) roots do
    IO.println s!"  {brief 3 e}"
  return 0

end Dreggference.Evm.PathEmit

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, tx, code] => Dreggference.Evm.PathEmit.run dir tx.toNat! code none
  | [dir, tx, code, out] => Dreggference.Evm.PathEmit.run dir tx.toNat! code (some out)
  | _ => IO.eprintln "usage: emit-evm-path <recording dir> <tx index> <code address> [<outDir>]"; return 2
