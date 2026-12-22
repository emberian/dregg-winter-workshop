import SolanaLift.Consensus.Fold
import SolanaLift.Consensus.Block

/-!
`solana-consensus-emit OUT_DIR CHANGES_JSON [bank [BANK ...] | fold [BANK ...]]`,
`solana-consensus-emit OUT_FILE key SHAPE_FILE` or
`solana-consensus-emit OUT_FILE open-key SHAPE_FILE [WORDS [BEFORE]]` or
`solana-consensus-emit OUT_DIR replay FILE ...` or
`solana-consensus-emit OUT_DIR replay-span FILE ...`, from solana-lift/lean:

    gzip -dc ../../consensus/agave/changes.json.gz > "$TMP/changes.json"
    .lake/build/bin/solana-consensus-emit ../../panzk/crates/panzk-zkvm/descriptors "$TMP/changes.json"

writes what `panzk-zkvm/tests/solana_lattice_term.rs`, `solana_fold_join.rs` and `solana_fold.rs`
include, from the bank `fill.json` of the capture (a private Agave 4.5.0 chain): the lattice term
of the funded order's outcome marker (the first new image of 174 bytes), the bank hash, a close of
the bank for the fold's Join program, the light fold script (two changes of the bank,
`SolanaLift.Consensus.Fold`) and the vector of a Step that performs no action. The fold's programs themselves are written by `solana-fold-blocks`. With `bank` it writes instead what the ignored
tests read from a directory: `BankStep.stepCircuit` of the bank's whole change table,
`BankOpen.stepCircuit` of it with images hashed by BLAKE3 tree openings, and the
lattice term of its largest new image. With `fold` it writes `solana_fold_<k>.script`, the fold
of the `k` named consecutive banks (default `rollback.json fill.json`) into one chain. With `bank BANK ...` it
writes `solana_bank_step_<bank>.{shape,slcl,vec}` for each named bank (`rollback fill` are
consecutive), and `solana-consensus-emit OUT_FILE key SHAPE_FILE` writes the circuit of a shape
from the shape alone: the key a node recomputes. `open-key` does the same for the tree-opened step,
from the `solana_bank_step_open.shape` written beside its circuit, for a circuit of at most `WORDS`
words (default 2^24), with `BEFORE` steps before it in its span (default 0): the function a slot receipt's receiver runs (`BankOpen.openKeyBytes`). `Emit`
documents the vector format, `Fold` the script. With `replay` the banks come from Svm's replay of
real blocks (`SolanaLift.Consensus.Block`, files written by `svm-test bankchange`); with
`replay-span` they are consecutive and each tree-opened step reads the old sides an earlier one
wrote (`emitReplaySpan`).
-/

open SolanaLift.Consensus

def main (args : List String) : IO UInt32 := do
  if let dir :: "replay" :: files := args then return ← emitReplay dir files
  if let dir :: "replay-span" :: files := args then return ← emitReplaySpan dir files
  if let [out, "key", shapeFile] := args then
    emitKey out shapeFile
    return 0
  if let out :: "open-key" :: shapeFile :: limit := args then
    let nat (w : String) : IO Nat := match w.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"{w} is not a number")
    let (limit, before) ← match limit with
      | [] => pure (2 ^ 24, 0)
      | [w] => pure (← nat w, 0)
      | [w, n] => pure (← nat w, ← nat n)
      | _ => throw (IO.userError "open-key takes a shape file, a word count and the number of steps before it")
    emitOpenKey out shapeFile limit before
    return 0
  if let dir :: path :: "bank" :: name :: names := args then
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    for n in name :: names do
      let bank ← IO.ofExcept (Bank.load json n)
      emitStep dir bank ((n.splitOn ".").headD n)
      discard <| emitOpenStep dir bank ((n.splitOn ".").headD n)
    return 0
  let (dir, path, mode, names) ← match args with
    | [dir, path] => pure ((dir : System.FilePath), path, "", [])
    | [dir, path, "bank"] => pure ((dir : System.FilePath), path, "bank", [])
    | dir :: path :: "fold" :: names => pure ((dir : System.FilePath), path, "fold", names)
    | _ => IO.eprintln "usage: solana-consensus-emit OUT_DIR (CHANGES_JSON [bank | fold [BANK ...]] | key SHAPE_FILE | open-key SHAPE_FILE [WORDS [BEFORE]] | replay FILE ... | replay-span FILE ...)"; return 2
  let text ← IO.FS.readFile path
  let json ← IO.ofExcept (Lean.Json.parse text)
  if mode == "fold" then
    let names := if names.isEmpty then ["rollback.json", "fill.json"] else names
    let banks ← names.toArray.mapM fun n => IO.ofExcept (Bank.load json n)
    emitFold dir banks
    return 0
  let bank ← IO.ofExcept (Bank.load json "fill.json")
  let news := bank.changes.filterMap (·.new)
  if mode == "bank" then
    emitStep dir bank
    discard <| emitOpenStep dir bank
    let some big := news.foldl (fun (m : Option ByteArray) x =>
      match m with | some y => if y.size < x.size then some x else m | none => some x) none
      | IO.eprintln "the bank creates or changes no account"; return 1
    emitTerm dir bank big
  else
    let some marker := news.find? (·.size == 174)
      | IO.eprintln "no new image of 174 bytes"; return 1
    emitTerm dir bank marker
    emitBankHash dir bank
    emitJoin dir bank
    emitFoldLight dir bank
    emitFoldIdle dir
  return 0
