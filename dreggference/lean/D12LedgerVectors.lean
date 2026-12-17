-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12Ledger

open Dreggference.D12Ledger

/-! Transitions of `Dreggference.D12Ledger.step`, printed by
dreggference-sdk/build.rs into its OUT_DIR on every build and replayed on
`ChainShieldedPool` by the test `d12_ledger_replays_lean_vectors`. Every
operation kind is admitted at least once, and each refusal the local
ledger can reach is refused at least once: every admission code but 7 (a
full tree, which the checkpoint's own limit of 8192 leaves always precedes
on this ledger) and the checkpoint's 12. Each line is one
append followed by `=`, the code `step` returns (0 admits) and the counts
of leaves, spent nullifiers, frames, PayWord records and tickets, and the
vault of assets 1 and 2, after it. -/

def note (cm asset amount nf : Nat) : Note := ⟨cm, asset, amount, nf⟩

def three (asset : Nat) (base : Nat) : List Note :=
  [note base asset 4 (base + 100), note (base + 1) asset 6 (base + 101),
    note (base + 2) asset 0 (base + 102)]

def scenario : List Op :=
  [ .credit 1 [note 101 1 10 201],
    .credit 1 [note 102 1 5 202, note 103 2 5 203],
    .credit 1 [note 104 1 0 204],
    .credit 2 [note 105 2 5 205, note 106 2 7 206],
    .credit 2 [note 107 2 18446744073709551615 207],
    .credit 2 [note 108 2 9223372036854775808 208, note 109 2 9223372036854775808 209],
    .spend false true [201, 301] 1 0 (three 1 111) 2 none,
    .spend true false [201, 301] 1 0 (three 1 111) 2 none,
    .spend true true [0, 301] 1 0 (three 1 111) 2 none,
    .spend true true [201, 201] 1 0 (three 1 111) 2 none,
    .spend true true [201, 301] 1 11 (three 1 111) 0 none,
    .spend true true [201, 301] 1 0 [note 111 1 4 211, note 0 1 6 212, note 113 1 0 213] 2 none,
    .spend true true [201, 301] 1 0 (three 1 111) 2 none,
    .spend true true [201, 302] 1 0 (three 1 114) 2 none,
    .collect true true 205 [note 121 2 3 221, note 122 2 2 222] true,
    .collect true true 205 [note 123 2 3 223, note 124 2 2 224] true,
    .collect true true 206 [note 125 2 1 225, note 126 2 1 226, note 127 2 5 227] false,
    .spend true true [221, 303] 2 0 (three 2 131) 2 (some 999),
    .spend true true [221, 303] 2 0 (three 2 131) 2 (some 205),
    .spend true true [222, 304] 2 2 (three 2 134) 0 none,
    .collect true true 206 [note 141 2 7 241] false,
    .collect true true 207 [] false,
    .credit 1 ((List.range 8192).map fun i => note (1000 + i) 1 1 (20000 + i)) ]

def bit (b : Bool) : String := if b then "1" else "0"

def notes (ns : List Note) : String :=
  " ".intercalate (toString ns.length :: ns.map fun n => s!"{n.cm} {n.asset} {n.amount} {n.nf}")

def encode : Op → String
  | .credit asset outs => s!"credit {asset} {notes outs}"
  | .spend scope root burn asset debit outs frames release =>
    let burns := " ".intercalate (toString burn.length :: burn.map toString)
    let r := match release with | none => "none" | some c => toString c
    s!"spend {bit scope} {bit root} {burns} {asset} {debit} {notes outs} {frames} {r}"
  | .collect scope root channel outs keep =>
    s!"collect {bit scope} {bit root} {channel} {notes outs} {bit keep}"
  | .auction goods quote locks outs =>
    let ls := " ".intercalate (toString locks.length :: locks.map toString)
    s!"auction {goods} {quote} {ls} {notes outs}"

def summary (s : State) : String :=
  s!"{s.leaves.length} {s.spent.length} {s.memos} {s.refunds.length} {s.tickets.length} " ++
    s!"{s.vault 1} {s.vault 2}"

def main : IO Unit := do
  let mut s := init
  for op in scenario do
    match step s op with
    | .ok t =>
      s := t
      IO.println s!"{encode op} = 0 {summary s}"
    | .error e => IO.println s!"{encode op} = {e} {summary s}"
