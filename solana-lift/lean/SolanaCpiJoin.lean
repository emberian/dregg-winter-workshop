-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Child
import SolanaLift.Cpi.Callee
import SolanaLift.Cpi.MappedFee

/-!
`solana-cpi-join mapped-fee TOKEN_2022.so` checks two TransferChecked calls around a fee schedule change.

`solana-cpi-join CASES`: `SolanaLift.Cpi.join` on the call records a prover made (the cases
`panzk-zkvm/tests/sbpf_cpi_join.rs` writes), each with its caller's accounts and what came of the callee.
It prints one line per case and fails when the join's decision, or the accounts it leaves, are not the
case's.

A case is a line of words separated by blanks, numbers in decimal and bytes in hexadecimal (`-` for none):
the name; whether it joins; the units left at the call; number, `r1..r5`, position, units and `r0`; the
chunks read and those written, each a count and then address and bytes; the caller's transaction; the
callee's units left and the transaction it left; the transaction after the join.
A transaction is: accounts (count, then key, lamports, owner, executable, data), growth, instructions
started, the stack from the top (count, then program, starting lamports, data, accounts as a count and
index, writable, signer).
-/

open SolanaLift.Cpi Svm Svm.Sys PanZk.Zkvm

abbrev P := StateT (List String) (Except String)

def tok : P String := do
  match ← get with
  | [] => throw "the case ends early"
  | x :: xs => set xs; return x

def nat : P Nat := do
  let x ← tok
  match x.toNat? with
  | some n => return n
  | none => throw s!"not a number: {x}"

def flag : P Bool := return (← nat) == 1

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def bytes : P ByteArray := do
  let x ← tok
  if x == "-" then return .empty
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: cs, acc => go cs (acc.push (UInt8.ofNat (16 * hexVal a + hexVal b)))
    | _, acc => acc
  return go x.toList .empty

def pubkey : P Pubkey := do
  match Pubkey.ofBytes? (← bytes) with
  | some k => return k
  | none => throw "not a key"

def many {α : Type} (p : P α) : P (List α) := do
  (List.range (← nat)).mapM fun _ => p

def frame : P InstrFrame := do
  let programIdx ← nat
  let startLamports ← nat
  let data ← bytes
  let accounts ← many do
    return { indexInTxn := ← nat, indexInCaller := 0, isWritable := ← flag, isSigner := ← flag : InstrAccount }
  return { instr := { programIdx, accounts := accounts.toArray, data }, startLamports }

def txn : P TxnCtx := do
  let table ← many do
    let k ← pubkey
    let lamports ← nat
    let owner ← pubkey
    let executable ← flag
    return (k, { lamports, owner, executable, data := ← bytes : Account })
  let resize ← nat
  let started ← nat
  let stack ← many frame
  let none_ : InstrInfo := { programIdx := 0, accounts := #[], data := .empty }
  return { keys := (table.map (·.1)).toArray, accounts := (table.map (·.2)).toArray, resizeDelta := resize, stack
           trace := Array.replicate started { instr := none_, stackHeight := 1 } }

def word : P SbpfWordSem.Word := return BitVec.ofNat 64 (← nat)

def chunk : P SbpfWordSem.Chunk := do
  let va ← word
  return (va, (← bytes).toList.map UInt8.toBitVec)

/-- Every feature but the ones that map accounts to regions of their own. -/
def features : FeatureSet :=
  { active := fun g => g != .virtual_address_space_adjustments && g != .account_data_direct_mapping &&
      g != .direct_account_pointers_in_program_input }

def case : P (String × Bool × Bool) := do
  let name ← tok
  let want ← flag
  let left ← nat
  let hash := BitVec.ofNat 32 (← nat)
  let args ← (List.range 5).mapM fun _ => word
  let spent ← word
  let units ← word
  let r0 ← word
  let reads ← many chunk
  let writes ← many chunk
  let r : SbpfWordSem.CallRecord := { hash, args, spent, units, reads, writes, r0 }
  let before ← txn
  let cu ← nat
  let callee ← txn
  let after ← txn
  let some abi := abiOf hash | throw "not an invocation"
  let some top := before.stack.head? | throw "no caller"
  let sr ← match serializeParameters (SerializeCfg.ofFeatures features) before top.instr false with
    | .ok sr => pure sr
    | .error _ => throw "the caller does not serialize"
  let ctx : InvokeCtx :=
    { features, txn := before, instr := top.instr, isDeprecated := false, epochStakes := .unavailable
      accMetas := sr.metas, regions := sr.regions }
  let blank : Memory :=
    { rodata := .empty, stack := Bytes.zeros stackMax, heap := Bytes.zeros heapDefault
      input := #[SolanaLift.Refine.wholeInput (Bytes.zeros sr.buffer.size)] }
  let c : MemCfg := { lowerRodata := false, stackGaps := false }
  -- The executor pushes what it is asked (depth, reentrancy, the caller's lamport balance); the rest of its
  -- answer is the case's.
  let answer : Invoker := fun t i _ => match t.push i with
    | .ok _ => { txn := callee, cu, result := .ok () }
    | .error e => { txn := t, cu, result := .fail e }
  match join abi answer r (callerAt blank c (left + spent.toNat) ctx r) with
  | some ctx' => return (name, want, decide (ctx'.txn.accounts = after.accounts))
  | none => return (name, want, false)

def main (args : List String) : IO UInt32 := do
  if let ["mapped-fee", file] := args then
    let elf ← IO.FS.readBinFile file
    for (epoch, held, immutable) in [(41, 23, false), (42, 0, true)] do
      match MappedFee.Example.replay elf epoch held immutable with
      | .error e => IO.eprintln s!"mapped-fee failed: {e}"; return 1
      | .ok msg => IO.println msg
    return 0
  let [file] := args | IO.eprintln "usage: solana-cpi-join CASES | mapped-fee TOKEN_2022.so"; return 2
  let mut bad := 0
  for line in ← IO.FS.lines file do
    match case.run ((line.splitOn " ").filter (· ≠ "")) with
    | .error e => IO.println s!"unreadable: {e}"; bad := bad + 1
    | .ok ((name, want, got), _) =>
      IO.println s!"{name}: {if got then "joins" else "refused"}{if got == want then "" else "  WRONG"}"
      if got != want then bad := bad + 1
  return if bad == 0 then 0 else 1
