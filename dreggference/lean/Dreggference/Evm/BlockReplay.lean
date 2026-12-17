-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Recording
import Dreggference.Evm.OpCensus
import Jaune.MessageCall.Trace

/-!
# `evm-block-replay`: a recorded mainnet block re-executed by Jaune

`lake exe evm-block-replay <recording dir>` (a directory `consensus/ethcap/mainnet/<N>/`) reads
the recording and runs block `N` on its recorded pre-state with Jaune's own block operations
(`Recording.replay`).

From the trace it collects what each transaction reached: the account of every frame it entered
(recipient, caller and code address), every address a `BALANCE`, `EXTCODESIZE`, `EXTCODECOPY`,
`EXTCODEHASH`, `SELFDESTRUCT` or call instruction names, and every storage slot an `SLOAD` or
`SSTORE` names. It reports, per transaction, Jaune's status, gas and logs against the recorded
receipt, and the accounts and slots the execution reached that the recording's touched set
lacks; after the block, every account of Jaune's final state that the touched set lacks, and,
for each touched account and slot, Jaune's final value against the value the recorded nodes prove
under header `N`'s state root. With `--ops` it lists instead which block statement covers each
operation of the block (`OpCensus`). With `--missing <file>` it writes what the execution reached beyond
the touched set, one account (`0x<address>`) or slot (`0x<address> 0x<slot>`) per line, the form
`ethcap record --extra` reads.
-/

namespace Dreggference.Evm.BlockReplay

open Jaune Recording

/-- What a traced execution reached. -/
structure Reach where
  accounts : Std.HashSet Address := {}
  slots : Std.HashSet (Address × U256) := {}
  steps : Nat := 0
  frames : Nat := 0

/-- The opcodes whose operand at stack position 0 (or 1, for the calls) names an account. -/
def accountOperand : UInt8 → Option Nat
  | 0x31 | 0x3b | 0x3c | 0x3f | 0xff => some 0
  | 0xf1 | 0xf2 | 0xf4 | 0xfa => some 1
  | _ => none

/-- Add what one trace event reaches. -/
def Reach.note (r : Reach) : Trace.Event → Reach
  | .instruction _ _ before _ =>
    let r := { r with steps := r.steps + 1 }
    let code := before.context.code
    if before.pc < code.size then
      let op := code.get! before.pc
      let st := before.state.machine.stack
      match accountOperand op with
      | some i =>
        match st[i]? with
        | some w => { r with accounts := r.accounts.insert w.toAddress }
        | none => r
      | none =>
        if op == 0x54 || op == 0x55 then
          match st[0]? with
          | some k => { r with slots := r.slots.insert (before.context.recipient, k) }
          | none => r
        else r
    else r
  | .entered _ f _ =>
    let c := f.message.context
    let accounts := (r.accounts.insert c.recipient).insert c.caller
    let accounts := match f.message.codeAddress with
      | some a => accounts.insert a
      | none => accounts
    { r with accounts, frames := r.frames + 1 }
  | _ => r

def hex (b : Bytes) : String := "0x" ++ Bytes.toHex b
def addrHex (a : Address) : String := "0x" ++ a.toHex

def logEq (a b : Log) : Bool :=
  a.address == b.address && a.topics.map U256.toNat == b.topics.map U256.toNat && a.data == b.data

/-- The touched set as sets. -/
def touchedSets (r : Loaded) : Std.HashSet Address × Std.HashSet (Address × U256) :=
  r.touched.foldl (init := ({}, {})) fun (as, ks) t =>
    (as.insert t.address, t.slots.foldl (fun ks k => ks.insert (t.address, k)) ks)

def run (dir : System.FilePath) (missingOut : Option System.FilePath) : IO UInt32 := do
  let r ← load dir
  let state ← liftE "pre-state" (preState r)
  IO.println s!"block {r.number} fork {repr r.fork}: {r.transactions.size} transactions, \
    {r.touched.size} touched accounts, {state.size} of them present at N-1"
  let (runs, p) ← replay r state (fun _ ev => modify (·.note ev)) (fun _ => ({} : Reach))
    (fun t reach => pure (t, reach))
  let (tAcc, tSlot) := touchedSets r
  let mut agree := 0
  let mut firstDiff : Option Nat := none
  let mut missingAcc : Std.HashSet Address := {}
  let mut missingSlot : Std.HashSet (Address × U256) := {}
  let mut prevCum := 0
  let mut prevRec := 0
  let mut steps := 0
  let mut frames := 0
  for (t, reach) in runs do
    let some rec_ := r.receipts[t.index]? | throw (IO.userError s!"no receipt for transaction {t.index}")
    let gasRec := rec_.cumulativeGasUsed - prevRec
    prevRec := rec_.cumulativeGasUsed
    steps := steps + reach.steps
    frames := frames + reach.frames
    let lacks := reach.accounts.toList.filter (!tAcc.contains ·)
    let lacksS := reach.slots.toList.filter (!tSlot.contains ·)
    missingAcc := lacks.foldl (·.insert ·) missingAcc
    missingSlot := lacksS.foldl (·.insert ·) missingSlot
    match t.rejected with
    | some e =>
      firstDiff := firstDiff <|> some t.index
      IO.println s!"tx {t.index}: Jaune rejects it: {e}"
    | none =>
      let gas := t.cumulativeGasUsed - prevCum
      prevCum := t.cumulativeGasUsed
      let logsOk := t.logs.length == rec_.logs.size &&
        (t.logs.zip rec_.logs.toList).all fun (a, b) => logEq a b
      let ok := t.status == rec_.status && t.cumulativeGasUsed == rec_.cumulativeGasUsed && logsOk
      if ok then agree := agree + 1
      else
        firstDiff := firstDiff <|> some t.index
        IO.println s!"tx {t.index}: status {t.status}/{rec_.status} gas {gas}/{gasRec} \
          cumulative {t.cumulativeGasUsed}/{rec_.cumulativeGasUsed} logs {t.logs.length}/{rec_.logs.size}\
          {if logsOk then "" else " (logs differ)"} (Jaune/recorded)"
    if !lacks.isEmpty || !lacksS.isEmpty then
      IO.println s!"tx {t.index}: reached outside the recording: \
        {lacks.map addrHex} {lacksS.map fun (a, k) => s!"{addrHex a}[{hex k.toBytes}]"}"
  IO.println s!"receipts: {agree} of {r.transactions.size} transactions agree with the recorded \
    receipt in status, cumulative gas and logs; first differing transaction: \
    {firstDiff.map toString |>.getD "none"}"
  IO.println s!"trace: {steps} instructions in {frames} frames; reached outside the recording: \
    {missingAcc.size} accounts, {missingSlot.size} slots"
  let header := r.headers.back?.map (·.gasUsed) |>.getD 0
  IO.println s!"block gas: Jaune {p.cumulativeGasUsed}, header {header}"
  -- The final state against what header N's state root proves.
  let extra := p.state.toList.filter fun (a, _) => !tAcc.contains a
  let mut accOk := 0
  let mut slotOk := 0
  let mut slotN := 0
  let mut shown := 0
  for t in r.touched do
    let proven ← match prove r.both r.postRoot t with
      | .ok x => pure x
      | .error e => throw (IO.userError s!"post-state of {addrHex t.address}: {e.render}")
    let mine := p.state.get? t.address
    let same := match proven.account, mine with
      | none, none => true
      | some a, some m =>
        a.nonce == m.nonce.toNat && a.balance == m.balance.toNat &&
          a.codeHash == keccakNat m.code
      | _, _ => false
    if same then accOk := accOk + 1
    else if shown < 20 then
      shown := shown + 1
      IO.println s!"post {addrHex t.address}: recorded {repr proven.account}, Jaune \
        {mine.map fun m => (m.nonce.toNat, m.balance.toNat, keccakNat m.code)}"
    for (k, v) in proven.slots do
      slotN := slotN + 1
      let jv := (mine.map fun m => (m.storage.get k).toNat).getD 0
      if jv == v then slotOk := slotOk + 1
      else if shown < 20 then
        shown := shown + 1
        IO.println s!"post {addrHex t.address}[{hex k.toBytes}]: recorded {v}, Jaune {jv}"
  IO.println s!"post-state: {accOk} of {r.touched.size} touched accounts and {slotOk} of {slotN} \
    touched slots equal what header N's state root proves; {extra.length} accounts of Jaune's \
    final state are outside the touched set {extra.map (addrHex ·.1)}"
  -- What the execution reached beyond the recording, as `ethcap record --extra` reads it.
  if let some out := missingOut then
    let accs := (missingAcc.toList ++ extra.map (·.1)).map addrHex
    let slots := missingSlot.toList.map fun (a, k) => s!"{addrHex a} {hex k.toBytes}"
    IO.FS.writeFile out (String.intercalate "\n" (accs ++ slots) ++ "\n")
    IO.println s!"wrote {accs.length} accounts and {slots.length} slots to {out}"
  let clean := agree == r.transactions.size && missingAcc.isEmpty && missingSlot.isEmpty &&
    accOk == r.touched.size && slotOk == slotN && extra.isEmpty
  return if clean then 0 else 1

end Dreggference.Evm.BlockReplay

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => Dreggference.Evm.BlockReplay.run dir none
  | [dir, "--missing", out] => Dreggference.Evm.BlockReplay.run dir (some out)
  | [dir, "--ops"] => Dreggference.Evm.OpCensus.run dir
  | _ => IO.eprintln "usage: evm-block-replay <consensus/ethcap/mainnet/N> [--missing <file> | --ops]"; return 2
