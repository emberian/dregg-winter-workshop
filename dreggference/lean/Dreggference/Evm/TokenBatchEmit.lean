-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenBlockSound
import Dreggference.Evm.TokenRules
import Dreggference.Evm.Weth9BatchEmit

/-!
# `emit-evm-token-batch`: a transfer of a token on a chain's own state, as one circuit with its witness

`emit-evm-token-batch <capture.json> <outDir> <name> <amount>…` reads the nodes that `eth_getProof` gives of
a token's account and of the accounts its code asks, at one block (`dreggference/fixtures/evm`), and makes
one batch of the transfers of the amounts from the capture's sender to its recipient. The chain in the
capture says which rule it is (`TokenRules`): USDC on Base (8453), with the administrator and the pauser
its storage has, or a stock token on Robinhood Chain (4663).

It computes the key as a receiver does from the bytes (`TokenBlockCircuit.receive`), solves the witness,
checks every row and every Keccak-f call, compares the roots with those of the tries, and writes
`<name>.slcl` (the circuit), `.pub` (its seventeen public words), `.wit`, `.key` (the receiver's bytes)
and `.posted` (the posted words).
-/

namespace Dreggference.Evm.TokenBatchEmit
open Jaune Recording Lean
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.BlockTrie Dreggference.Evm.BlockStor Dreggference.Evm.BlockState Dreggference.Evm.NodeTmpl
open Dreggference.Evm.BlockStateEmit Dreggference.Evm.BlockStateKey
open Dreggference.Evm.TokenRule Dreggference.Evm.TokenBlockCircuit

/-- An account of the capture: its address, its trie's nodes open where the proofs open them, its words
before, and the words of storage that were asked for. -/
structure Taken where
  addr : Address
  acct : TrieAccount
  stor : Node
  words : List (Nat × Nat)

structure Capture where
  chain : Nat
  root : Nat
  T0 : Node
  token : Address
  src : Address
  dst : Address
  accts : List Taken

def address (j : Json) (k : String) : Except String Address := do
  return (← hexNat (← jstr j k)).toAddress

def nodesOf (ns : Nodes) (j : Json) (k : String) : Except String Nodes := do
  (← jarr j k).foldlM (init := ns) fun ns n => do
    let b ← hexBytes (← n.getStr?)
    return ns.insert (Bytes.toNat (kec b)) ⟨⟨b⟩⟩

def readCapture (j : Json) : Except String Capture := do
  let accts ← jarr j "accounts"
  let ns ← accts.foldlM (init := ({} : Nodes)) fun ns a => do
    (← jarr a "storageProof").foldlM (init := ← nodesOf ns a "accountProof") fun ns s => nodesOf ns s "proof"
  let root ← hexNat (← jstr j "stateRoot")
  let T0 ← BlockAccess.trieOf ns root
  let taken ← accts.toList.mapM fun a => do
    let addr ← address a "address"
    let acct ← match T0.get (addrKey addr) with
      | some (some v) => TrieAccount.decode v
      | _ => throw s!"0x{addr.toHex}: the capture does not open its account"
    let stor ← BlockAccess.trieOf ns acct.storageRoot
    let words ← (← jarr a "storageProof").toList.mapM fun s => do
      return (← hexNat (← jstr s "key"), ← hexNat (← jstr s "value"))
    pure ({ addr, acct, stor, words } : Taken)
  return { chain := ← jnat j "chainId", root, T0, token := ← address j "token", src := ← address j "sender",
           dst := ← address j "recipient", accts := taken }

def Capture.word (C : Capture) (a : Address) (x : U256) : Except String Nat := do
  let some t := C.accts.find? (·.addr = a) | throw s!"0x{a.toHex} is not in the capture"
  let some w := t.words.lookup x.toNat | throw s!"a word of 0x{a.toHex} is not in the capture"
  return w

/-- The rule of the capture's token. -/
def Capture.rule (C : Capture) : Except String Rule := do
  if C.chain = 8453 then
    return usdc (← C.word C.token TokenRun.usdcAdminAt).toAddress (← C.word C.token (Nat.toU256 1)).toAddress
  else if C.chain = 4663 then return equity
  else throw s!"no rule for a token of chain {C.chain}"

/-- What the code hash of a rule's code has to be, against the account's. -/
def sameCode (what : String) (c : ByteArray) (a : TrieAccount) : Except String Unit :=
  if Bytes.toNat (kec c.data.toList) = a.codeHash then pure () else throw s!"{what}: the account has another code"

/-- An account as the circuit opens it: its words the same after, and the slots with their words. -/
def Capture.open_ (C : Capture) (a : Address) (c : ByteArray) (slots : List (U256 × Nat × Nat)) : Except String AcctRec := do
  let some t := C.accts.find? (·.addr = a) | throw s!"0x{a.toHex} is not in the capture"
  sameCode s!"0x{a.toHex}" c t.acct
  return { addr := a, key := kec a.toBytes, pre := some t.acct, post := some (t.acct.nonce, t.acct.balance, t.acct.codeHash),
           slots := slots.toArray, stor := if slots.isEmpty then none else some t.stor }

def run (path out name : String) (amts : List Nat) : IO UInt32 := do
  let j ← liftE path (Json.parse (← IO.FS.readFile path))
  let C ← liftE path (readCapture j)
  let R ← liftE "the rule" C.rule
  let ps := [C.src, C.dst]
  let a0 ← liftE "the sender's balance" (C.word C.token (R.slot C.src))
  let b0 ← liftE "the recipient's balance" (C.word C.token (R.slot C.dst))
  let sum := amts.foldl (· + ·) 0
  if sum > a0 then throw (IO.userError s!"the sender has {a0}")
  for v in amts do
    unless R.takes ⟨C.src, C.dst, Nat.toU256 v⟩ do throw (IO.userError s!"the rule does not take a transfer of {v}")
  let held := [(C.src, a0, a0 - sum), (C.dst, b0, b0 + sum)]
  let xs := amts.map fun v => (0, 1, v)
  -- each fixed word, held to what the capture has
  let fixed := fun (a : Address) (es : List (U256 × U256)) => es.mapM fun (k, v) => do
    let w ← C.word a k
    if w = v.toNat then pure (k, w, w) else throw s!"a word of 0x{a.toHex} is not what the rule needs"
  let own ← liftE "the token" (fixed C.token R.fixed)
  let tokenRec ← liftE "the token" (C.open_ C.token R.code (held.map (fun (a, v, v') => (R.slot a, v, v')) ++ own))
  let others ← R.others.mapM fun o => liftE s!"0x{o.addr.toHex}" do
    let fx ← fixed o.addr o.fixed
    let clear ← match o.clear with
      | none => pure []
      | some b => ps.mapM fun p => do
        let x := TokenRun.mapSlot (Nat.toU256 b) p.toU256
        let w ← C.word o.addr x
        if w = 0 then pure (x, 0, 0) else throw "a party is blocked"
    C.open_ o.addr o.code (fx ++ clear)
  let b ← liftE "shape" (blockShape C.T0 (tokenRec :: others).toArray)
  let bytes := encodePlan ⟨b.B, xs.map fun (a, b, _) => (a, b)⟩
  let t ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => receive R bytes
  let (P, L) ← match r with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"the receiver: {e}")
  let circ ← IO.lazyPure fun _ => batchOf R P L
  let slcl ← IO.lazyPure fun _ => Dsig.Compiler.SlabCall.encode circ
  IO.println s!"{name}: {xs.length} transfers on chain {C.chain}; the receiver's bytes {bytes.size}, its key in {← msSince t} ms, {slcl.size} SLCL bytes"
  if offsets P.B != offsets b.B then throw (IO.userError "the receiver's input offsets are not the emitter's")
  let f := Weth9BatchEmit.posted { S0 := .empty, T0 := .empty, held := held.toArray, xs := xs.toArray }
  let prew := ((holeDigests P.B b).flatMap fun (h, d) => ((leW d).zipIdx.map fun (v, k) => (h + k, v)).toArray) ++
    f.zipIdx.map fun (v, k) => ((Weth9BlockCircuit.wordAt L k).idx, v)
  let t ← IO.monoNanosNow
  let sv ← IO.lazyPure fun _ => solve circ L b.ins.words prew
  IO.println s!"{name}: witness of {sv.W.size} words in {← msSince t} ms; undefined {sv.undefined}, own rows failing {sv.badRows}, lane rows failing {sv.badLaneRows}, calls failing {sv.badCalls}"
  for m in sv.badTmpls.extract 0 8 do IO.println s!"  {m}"
  let pubW := (circ.base.pubIoWords.map fun i => sv.W.getD i 0).toArray
  -- the root after, from the tries themselves
  let some tk := C.accts.find? (·.addr = C.token) | throw (IO.userError "the token is not in the capture")
  let some S1 := setAll tk.stor (held.map fun (a, _, v') => (keyNibs (kec (R.slot a).toBytes), cell v'))
    | throw (IO.userError "a write does not apply")
  let some T1 := C.T0.put (addrKey C.token) (acctVal tk.acct.nonce tk.acct.balance (rootOf S1) (kec R.code.data.toList))
    | throw (IO.userError "the account's write does not apply")
  let want := (leW (rootOf C.T0) ++ leW (rootOf T1) ++ limbs C.token.toNat).toArray
  let ok := pubW.size == 17 && pubW.extract 0 12 == want && pubW.getD 16 0 == UInt64.ofNat xs.length &&
    Bytes.toNat (rootOf C.T0) == C.root &&
    sv.undefined == 0 && sv.badRows == 0 && sv.badLaneRows == 0 && sv.badCalls == 0
  IO.println s!"{name}: public words {if ok then "are" else "are NOT"} the chain's root, the root after, the token and the count"
  IO.println s!"{name}: words {circ.base.numWords}, own rows {circ.base.andRows.length}, templates {L.length}, Keccak-f {(L.map fun e => e.count * (e.c.calls.map (·.instances)).sum).sum}"
  unless ok do return 1
  IO.FS.createDirAll out
  IO.FS.writeBinFile s!"{out}/{name}.slcl" slcl
  IO.FS.writeBinFile s!"{out}/{name}.pub" (wordsBytes pubW)
  IO.FS.writeBinFile s!"{out}/{name}.wit" (wordsBytes sv.W)
  IO.FS.writeBinFile s!"{out}/{name}.key" bytes
  IO.FS.writeBinFile s!"{out}/{name}.posted" (wordsBytes f)
  return 0

end Dreggference.Evm.TokenBatchEmit
