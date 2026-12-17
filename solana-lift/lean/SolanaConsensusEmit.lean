import SolanaLift.Consensus.Fold
import SolanaLift.Consensus.Block

/-!
`solana-consensus-emit OUT_DIR CHANGES_JSON [bank | fold [BANK ...]]` or
`solana-consensus-emit OUT_DIR replay FILE ...`, from solana-lift/lean:

    gzip -dc ../../consensus/agave/changes.json.gz > "$TMP/changes.json"
    .lake/build/bin/solana-consensus-emit ../../panzk/crates/panzk-zkvm/descriptors "$TMP/changes.json"

writes what `panzk-zkvm/tests/solana_lattice_term.rs`, `solana_fold_join.rs` and `solana_fold.rs`
include, from the bank `fill.json` of the capture (a private Agave 4.5.0 chain): the lattice term
of the funded order's outcome marker (the first new image of 174 bytes), the bank hash, a close of
the bank for the fold's Join program, and the light fold script (two changes of the bank,
`SolanaLift.Consensus.Fold`). The fold's programs themselves are written by `solana-fold-blocks`. With `bank` it writes instead what the ignored
tests read from a directory: `BankStep.stepCircuit` of the bank's whole change table, and the
lattice term of its largest new image. With `fold` it writes `solana_fold_<k>.script`, the fold
of the `k` named consecutive banks (default `rollback.json fill.json`) into one chain. `Emit`
documents the vector format, `Fold` the script. With `replay` the banks come from Svm's replay of
real blocks (`SolanaLift.Consensus.Block`, files written by `svm-test bankchange`).
-/

open SolanaLift.Consensus

def main (args : List String) : IO UInt32 := do
  if let dir :: "replay" :: files := args then return ← emitReplay dir files
  let (dir, path, mode, names) ← match args with
    | [dir, path] => pure ((dir : System.FilePath), path, "", [])
    | [dir, path, "bank"] => pure ((dir : System.FilePath), path, "bank", [])
    | dir :: path :: "fold" :: names => pure ((dir : System.FilePath), path, "fold", names)
    | _ => IO.eprintln "usage: solana-consensus-emit OUT_DIR (CHANGES_JSON [bank | fold [BANK ...]] | replay FILE ...)"; return 2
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
  return 0
