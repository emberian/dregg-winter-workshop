import SolanaLift.Consensus.Emit
import Dsig.Compiler.SlabMerge

/-!
`solana-bank-merge CHANGES_JSON [BANK ...]`, from solana-lift/lean:

    gzip -dc ../../consensus/agave/changes.json.gz > "$TMP/changes.json"
    .lake/build/bin/solana-bank-merge "$TMP/changes.json" fill.json rollback.json

For each named bank of the capture (default `fill.json`), the merge pass
(`Dsig.Compiler.SlabMerge.mergeCircuit`) on the bank's key, the call form of
`BankStep.stepCircuit` of its shape (`Dreggference.Finality.SolanaBankKey.bankKey`): the key
before and after (words, AND rows, call instances per block, `Key.weight`), the number of merges
by reason, both certificate checks (`simCheck`, `mergeCheck`) and the time of each.

Call outputs are merged only for `arx` programs of width 64, the ones whose relation is a function
of the input words. The bank's two blocks are width 32 (BLAKE3 and SHA-256 compressions), whose
relation fixes only the low 32 bits of each output word, so a second run reports the call merges
the pass would make if every coprocessor were taken as a function, without checking them.
-/

open SolanaLift.Consensus
open Dsig.Compiler.SlabCall Dsig.Compiler.SlabKey Dsig.Compiler.SlabMerge

/-- `arx` programs of width 64: the width word of their `ARXP` bytes (`Arx.encode`). -/
def arx64 (tag : String) (params : List UInt8) : Bool :=
  tag == "arx" && (params.drop 8).take 4 == [64, 0, 0, 0]

def everyFn : String → List UInt8 → Bool := fun _ _ => true

def keyLine (k : Key) : String :=
  let insts := k.calls.map fun b => (b.families.map (·.count)).sum
  s!"words {k.base.numWords}, AND rows {k.base.andRows.length}, mul rows {k.base.mulRows.length}, " ++
    s!"call instances per block {insts}, weight {k.weight}"

def mergeCounts (m : Cert) : String :=
  let n (p : Merge → Bool) := (m.merges.filter p).size
  s!"{m.merges.size} merges: copy {n fun | .copy _ => true | _ => false}, " ++
    s!"defn {n fun | .defn .. => true | _ => false}, call {n fun | .call .. => true | _ => false}"

/-- Run `f`, returning its value and the milliseconds it took. -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  return (a, t1 - t0)

def runBank (json : Lean.Json) (name : String) : IO Unit := do
  let bank ← IO.ofExcept (Bank.load json name)
  let s := shape bank
  let (c, tc) ← timed fun _ => ofSlabArx (PanZk.Solana.BankStep.stepCircuit s)
  let K := Circuit.key c
  IO.println s!"{name}: {s.length} changes; circuit in {tc} ms"
  IO.println s!"  before: {keyLine K}"
  let (m, tm) ← timed fun _ => mergeCircuit arx64 c
  let K' := Circuit.key m.circuit
  IO.println s!"  after:  {keyLine K'}"
  IO.println s!"  pass {tm} ms; {mergeCounts m.cert}"
  let (sok, ts) ← timed fun _ => simCheck K' K m.sim
  let (cok, tk) ← timed fun _ => mergeCheck arx64 K K' m.sim.word m.cert
  IO.println s!"  simCheck {sok} ({ts} ms), mergeCheck {cok} ({tk} ms)"
  let (mAll, ta) ← timed fun _ => mergeCircuit everyFn c
  IO.println (s!"  every coprocessor as a function (not checked): {mergeCounts mAll.cert}; " ++
    s!"words {mAll.circuit.base.numWords}; {ta} ms")

def main (args : List String) : IO UInt32 := do
  let path :: names := args
    | IO.eprintln "usage: solana-bank-merge CHANGES_JSON [BANK ...]"; return 2
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  for n in (if names.isEmpty then ["fill.json"] else names) do
    runBank json n
  return 0
