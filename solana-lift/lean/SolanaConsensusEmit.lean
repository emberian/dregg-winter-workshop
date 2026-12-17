import SolanaLift.Consensus.Emit

/-!
`solana-consensus-emit OUT_DIR CHANGES_JSON [bank]`, from solana-lift/lean:

    gzip -dc ../../consensus/agave/changes.json.gz > "$TMP/changes.json"
    .lake/build/bin/solana-consensus-emit ../../panzk/crates/panzk-zkvm/descriptors "$TMP/changes.json"

writes what `panzk-zkvm/tests/solana_lattice_term.rs` and `solana_fold_join.rs` include, from the
bank `fill.json` of the capture (a private Agave 4.5.0 chain): the lattice term of the funded
order's outcome marker (the first new image of 174 bytes), the bank hash, and the fold's Join
program with a close of the bank. With `bank` it writes instead what the ignored tests read from a
directory: `BankStep.stepCircuit` of the bank's whole change table, and the lattice term of its
largest new image. `SolanaLift.Consensus.Emit` documents each file and the vector format.
-/

open SolanaLift.Consensus

def main (args : List String) : IO UInt32 := do
  let (dir, path, whole) ← match args with
    | [dir, path] => pure ((dir : System.FilePath), path, false)
    | [dir, path, "bank"] => pure ((dir : System.FilePath), path, true)
    | _ => IO.eprintln "usage: solana-consensus-emit OUT_DIR CHANGES_JSON [bank]"; return 2
  let text ← IO.FS.readFile path
  let bank ← IO.ofExcept (Lean.Json.parse text >>= (Bank.load · "fill.json"))
  let news := bank.changes.filterMap (·.new)
  if whole then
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
  return 0
