-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Recording
import Dreggference.Evm.TxPlainTmpl
import Dreggference.Evm.SlabSolve
import Dreggference.Evm.FastRun

/-!
# `emit-evm-plain-tmpl`: a recorded block's plain transfers as one uniform block of one template

`emit-evm-plain-tmpl <recording dir> [<outDir>]` replays the recorded block with Jaune (the
pre-execution system calls, each transaction through `FastRun.Transaction.runFast`, which is
`Transaction.run`). For every transaction it decides whether it is a plain transfer in
`TxPlainTmpl.plainTmpl`'s case and, for each that is, writes its 98 public words: the
transaction's and the block's words, and the sender's, recipient's and coinbase's words
(`BlockLog.AcctW`) before the transaction and after Jaune's run of it. It evaluates the hypotheses
`TxPlainTmpl.tmplStmt` (or `tmplStmt_legacy`) puts on each: the fork prices calls as Prague does,
the signature recovers to the published sender, the gas limit is within the block's gas left.

All instances together are `TmplBlock.tmplCircuit plainTmpl count`: one uniform row block of the
template's AND rows and each instance's multiplication rows. The witness of each instance is
solved from its public words (`SlabSolve.solve`); the emitter checks that the assembled witness
satisfies every row of the block circuit (unrolled, `SlabSolve.checkB_sat`) and writes
`<outDir>/plain_tmpl.slbc`, `.pub` (every instance's 98 words in turn) and `.wit`.
-/

namespace Dreggference.Evm.TxPlainTmplMain
open Jaune Recording
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.BlockLog Dreggference.Evm.TxPlainTmpl
open Dsig.Compiler.SlabCircuit

/-- A 256-bit word as four little-endian 64-bit limbs. -/
def limbs64 (n : Nat) : List (BitVec 64) := (List.range 4).map fun i => BitVec.ofNat 64 (n / 2 ^ (64 * i))

/-- 32 bytes as the four words whose little-endian bytes they are (`TxPlainTmpl.rawAt`). -/
def rawLimbs (x : Raw) : List (BitVec 64) :=
  (List.range 4).map fun i => BitVec.ofNat 64 (TxCallCircuit.pack8 ((x.drop (8 * i)).take 8))

def bytesOf (ws : List (BitVec 64)) : ByteArray := ws.foldl (fun b (x : BitVec 64) =>
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty

/-- An account's nine words: nonce, balance, code hash. -/
def acctWords (x : AcctW) : List (BitVec 64) := [BitVec.ofNat 64 x.nonce] ++ limbs64 x.balance ++ rawLimbs x.code

/-- Why a transaction is not in the template's case, or its type's words (priority fee, fee cap,
recipient). -/
def tmplCase (block : BlockContext) (s s' : State) (tx : Jaune.Transaction) (snd : Address) :
    Except String (Nat × Nat × Address) := do
  let (prio, maxFee, t) ← match tx.type with
    | .eip1559 cid prio maxFee (some t) al =>
      if cid == block.chainId && al.isEmpty then pure (prio, maxFee, t)
      else throw "EIP-1559 with an access list"
    | .legacy gp (some t) => pure (gp, gp, t)
    | .eip2930 .. => throw "access-list type"
    | .eip4844 .. => throw "blob"
    | .eip7702 .. => throw "set-code"
    | _ => throw "creation"
  if (s.get t).code.size != 0 then throw "a call to code"
  if t.toNat < 65536 then throw "plain, to an address below 2^16"
  if t == snd || t == block.coinbase || snd == block.coinbase then throw "plain, two of the three accounts the same"
  if (s.get snd).code.size != 0 then throw "plain, from a sender with a delegation designator"
  if decide (s'.get t).isEmpty then throw "plain, recipient left empty"
  if decide (s'.get block.coinbase).isEmpty then throw "plain, coinbase left empty"
  if tx.gasLimit ≥ 2 ^ 24 then throw "plain, gas limit at least 2^24"
  if tx.data.length ≥ 2 ^ 24 then throw "plain, call data of 2^24 bytes or more"
  return (prio, maxFee, t)

/-- One instance: its public words, and whether `tmplStmt`'s hypotheses hold on it. -/
structure Inst where
  index : Nat
  pub : List (BitVec 64)
  named : Bool
  legacy : Bool

def run (dir : String) (out : Option String) : IO UInt32 := do
  let r ← load dir
  let st0 ← liftE "pre-state" (preState r)
  let block := r.block
  let mut p := Body.Prefix.init st0
  for op in T8n.preExecutionOperations block do
    p ← stepOrThrow block p op "pre-execution system call"
  let mut accepted := 0
  let mut insts : Array Inst := #[]
  let mut reasons : Std.HashMap String Nat := {}
  for raw in r.transactions, i in [0:r.transactions.size] do
    let tx ← match decodeRaw raw with
      | .ok tx => pure tx
      | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    let before := p.state
    let bout := p.toBlockOutput
    let snd ← match Transaction.admit block before bout tx accepted with
      | .ok a => pure a.sender
      | .error _ => throw (IO.userError s!"tx {i}: not admitted")
    match FastRun.Transaction.runFast block before bout tx accepted with
    | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    | .ok (res, bout') =>
      let G := bout.blockGasUsed
      p := Body.Prefix.ofBlockOutput res.state bout'
      accepted := accepted + 1
      match tmplCase block before res.state tx snd with
      | .error why => reasons := reasons.insert why (reasons.getD why 0 + 1)
      | .ok (prio, maxFee, t) =>
        let z := tx.data.count 0
        let n := tx.data.length - z
        let gu := 21000 + 10 * z + 40 * n
        let cb := block.coinbase
        let pub := limbs64 tx.value ++ limbs64 maxFee ++ limbs64 prio ++ limbs64 block.baseFeePerGas ++
          limbs64 tx.nonce.toNat ++ limbs64 tx.gasLimit ++ limbs64 gu ++ limbs64 snd.toNat ++
          limbs64 t.toNat ++ limbs64 cb.toNat ++
          [BitVec.ofNat 64 G, BitVec.ofNat 64 block.gasLimit, BitVec.ofNat 64 z, BitVec.ofNat 64 n] ++
          acctWords (acctW (before.get snd)) ++ acctWords (acctW (before.get t)) ++ acctWords (acctW (before.get cb)) ++
          acctWords (acctW (res.state.get snd)) ++ acctWords (acctW (res.state.get t)) ++
          acctWords (acctW (res.state.get cb))
        let legacy := match tx.type with | .legacy .. => true | _ => false
        -- the hypotheses of tmplStmt / tmplStmt_legacy beyond the circuit
        let recovers := match recoverSender block.chainId tx with
          | .ok s => s == snd
          | .error _ => false
        let named := recovers && [Fork.prague, .osaka, .bpo1, .bpo2].contains block.fork &&
          decide (tx.gasLimit ≤ block.gasLimit - G) && res.gasSettlement.gasUsed == gu &&
          (!legacy || checkTransactionChainId block tx matches .ok ())
        insts := insts.push ⟨i, pub, named, legacy⟩
  IO.println s!"block {r.number}: {r.transactions.size} transactions, {insts.size} plain transfers in the template's case \
    ({(insts.filter (·.legacy)).size} legacy), {(insts.filter (·.named)).size} meeting tmplStmt's hypotheses; \
    the rest: {reasons.toList}"
  unless insts.all (·.named) do
    throw (IO.userError s!"transactions {(insts.filter (!·.named)).map (·.index)} do not meet tmplStmt's hypotheses")
  -- the template and its instances
  let c := plainTmpl
  IO.println s!"template: {c.numWords} words, {c.andRows.length} AND rows, {c.mulRows.length} multiplication rows, \
    {c.pubIoWords.length} public words"
  let count := insts.size
  let bc := TmplBlock.tmplCircuit c count
  let mut wit : Array (BitVec 64) := Array.mkEmpty (count * c.numWords)
  let mut pubAll : Array (BitVec 64) := Array.mkEmpty (count * c.pubIoWords.length)
  for inst in insts do
    match SlabSolve.solve c [] (c.pubIoWords.zip inst.pub) with
    | .error e => throw (IO.userError s!"tx {inst.index}: witness: {e}")
    | .ok w =>
      unless SlabSolve.checkB c inst.pub (fun k => w.getD k 0#64) do
        throw (IO.userError s!"tx {inst.index}: the witness does not satisfy the template: \
          {SlabSolve.firstFailure c inst.pub (fun k => w.getD k 0#64)}")
      wit := wit ++ w
      pubAll := pubAll ++ inst.pub.toArray
  -- the block circuit, checked whole with its rows unrolled
  let flat : SlabCircuit := { bc with andRows := bc.allAndRows, blocks := [] }
  let ok := SlabSolve.checkB flat pubAll.toList (fun k => wit.getD k 0#64)
  IO.println s!"block circuit: {count} instances, {bc.numWords} words, {bc.allAndRows.length} AND rows \
    ({c.andRows.length} in the template), {bc.mulRows.length} multiplication rows, {bc.pubIoWords.length} public words; \
    the witness {if ok then "satisfies every row" else "FAILS"}"
  unless ok do return 1
  if let some o := out then
    IO.FS.createDirAll o
    let bytes := encodeSlabCircuitSlbc bc
    IO.FS.writeBinFile s!"{o}/plain_tmpl.slbc" bytes
    IO.FS.writeBinFile s!"{o}/plain_tmpl.pub" (bytesOf pubAll.toList)
    IO.FS.writeBinFile s!"{o}/plain_tmpl.wit" (bytesOf wit.toList)
    IO.println s!"wrote {o}/plain_tmpl.slbc ({bytes.size} bytes), .pub ({pubAll.size} words), .wit ({wit.size} words)"
  return 0

end Dreggference.Evm.TxPlainTmplMain

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => Dreggference.Evm.TxPlainTmplMain.run dir none
  | [dir, out] => Dreggference.Evm.TxPlainTmplMain.run dir (some out)
  | _ => IO.eprintln "usage: emit-evm-plain-tmpl <recording dir> [<outDir>]"; return 2
