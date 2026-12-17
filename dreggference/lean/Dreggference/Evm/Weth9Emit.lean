-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Prove
import Dreggference.Finality.Trie
import PanZk.Pool.PoolSpendSlabEmit
import Lean.Data.Json

/-!
# `emit-evm-weth9`: the WETH9 transfer circuit and one statement for it

`lake exe emit-evm-weth9 <fixture.json> <outDir>` writes

* `weth9_transfer.wprg`: `transferCircuit` (`Weth9Prove`) as `WPRG` rows; its words `0 ..< 52`
  are the public words, in the order `transfer_proved` reads them;
* `weth9_transfer.pub`: the 52 public words (little-endian `u64`s) for the transfer recorded in
  the fixture (`dreggference/fixtures/evm/weth9-transfer-anvil.json`): the call value, caller and
  call data words of the transaction, the two balance keys and the two balances before it,
  the two keys and balances after it, and the returned word, each value computed by evaluating
  the path's expressions (`Expr.eval`) on the transaction and the pre-state storage.

Before writing, it checks the published storage words against the fixture's Merkle-Patricia
proofs with `Dreggference.Finality.Trie.lookup`: each read word at its key under the pre-state
storage root, and each written word at its key under the post-state storage root. This check
is outside the circuit.
-/

namespace Dreggference.Evm.Weth9Emit
open Lean Jaune Dreggference.Evm.Sym Dreggference.Evm.Weth9
open Dreggference.Finality

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def strip0x (s : String) : String := if s.startsWith "0x" then String.ofList (s.toList.drop 2) else s

def hexNat (s : String) : Except String Nat :=
  (strip0x s).toList.foldlM (fun acc c => match hexDigit c with
    | some d => .ok (acc * 16 + d)
    | none => .error s!"not hex: {s}") 0

def hexBytes (s : String) : Except String (List UInt8) := do
  let cs := (strip0x s).toList
  if cs.length % 2 ≠ 0 then throw s!"odd hex length: {s}"
  let rec go : List Char → Except String (List UInt8)
    | a :: b :: rest => do
      let some x := hexDigit a | throw s!"not hex: {s}"
      let some y := hexDigit b | throw s!"not hex: {s}"
      return UInt8.ofNat (16 * x + y) :: (← go rest)
    | _ => pure []
  go cs

def getStr (j : Json) (path : List String) : Except String String := do
  let v ← path.foldlM (fun j k => j.getObjVal? k) j
  v.getStr?

def getArr (j : Json) (path : List String) : Except String (Array Json) := do
  let v ← path.foldlM (fun j k => j.getObjVal? k) j
  v.getArr?

/-- Thirty-two big-endian bytes of a natural below `2 ^ 256`. -/
def be32 (n : Nat) : List UInt8 := (List.range 32).reverse.map fun i => UInt8.ofNat (n / 256 ^ i)

def limbs (n : Nat) : List UInt64 := (List.range 4).map fun i => UInt64.ofNat (n / 2 ^ (64 * i))

/-- A fixture storage proof: slot, value, proof nodes. -/
structure SlotProof where
  slot : Nat
  value : Nat
  nodes : List (List UInt8)

def slotProofs (j : Json) (which : String) : Except String (List SlotProof) := do
  let arr ← getArr j [which, "storageProof"]
  arr.toList.mapM fun e => do
    let slot ← hexNat (← getStr e ["key"])
    let value ← hexNat (← getStr e ["value"])
    let nodes ← (← e.getObjValAs? (Array String) "proof").toList.mapM hexBytes
    return ⟨slot, value, nodes⟩

/-- The value an authenticated storage proof gives at `slot`, or an error. -/
def openSlot (root : Nat) (ps : List SlotProof) (slot : Nat) : Except String Nat := do
  let some p := ps.find? (·.slot = slot) | throw s!"no proof for slot {slot}"
  match Trie.lookup root (Trie.hash (be32 slot)) p.nodes with
  | some (some raw) =>
    let some body := Trie.blob raw | throw "leaf value is not one RLP string"
    return Osaka.big body
  | some none => return 0
  | none => throw s!"storage proof for slot {slot} does not check under root {root}"

def run (fixture outDir : String) : ExceptT String IO Unit := do
  let text ← IO.FS.readFile fixture
  let j ← liftExcept (Json.parse text)
  let input ← liftExcept (hexBytes (← liftExcept (getStr j ["tx", "input"])))
  let fromBytes ← liftExcept (hexBytes (← liftExcept (getStr j ["tx", "from"])))
  let tokenBytes ← liftExcept (hexBytes (← liftExcept (getStr j ["token"])))
  let value ← liftExcept (hexNat (← liftExcept (getStr j ["tx", "value"])))
  let some caller := Bytes.toAddress? fromBytes | throw "sender is not 20 bytes"
  let some token := Bytes.toAddress? tokenBytes | throw "token is not 20 bytes"
  let preRoot ← liftExcept (hexNat (← liftExcept (getStr j ["pre", "storageHash"])))
  let postRoot ← liftExcept (hexNat (← liftExcept (getStr j ["post", "storageHash"])))
  let pre ← liftExcept (slotProofs j "pre")
  let post ← liftExcept (slotProofs j "post")
  -- The pre-state storage the path reads, opened under the pre-state root.
  let mut preVals : List (Nat × Nat) := []
  for p in pre do
    preVals := preVals ++ [(p.slot, ← liftExcept (openSlot preRoot pre p.slot))]
  let store : U256 → U256 := fun k =>
    Nat.toU256 (((preVals.find? (·.1 = k.toNat)).map (·.2)).getD 0)
  let ctx : CallContext :=
    { (default : CallContext) with
      caller := caller, recipient := token, value := Nat.toU256 value, calldata := input,
      code := code }
  let env : Env := ⟨ctx, store⟩
  let P := transferSpec
  let ev : Sym.Expr → Nat := fun e => (e.eval env).toNat
  let keys := P.plan.loads.map ev
  for k in keys do
    unless preVals.any (·.1 = k) do throw s!"the path reads slot {k}, which the fixture does not prove"
  let words : List Nat :=
    P.plan.base.map ev ++ keys ++ keys.map (fun k => (store (Nat.toU256 k)).toNat) ++ P.outs.map ev
  -- The written words, opened under the post-state root.
  let writes : List (Nat × Nat) := (transferPath.2.writes).map fun (k, v) => (ev k, ev v)
  for (k, _) in writes do
    let final := ((writes.reverse.find? (·.1 = k)).map (·.2)).getD 0
    let opened ← liftExcept (openSlot postRoot post k)
    unless opened = final do
      throw s!"post-state root holds {opened} at slot {k}; the path writes {final}"
  unless words.length * 4 = P.size do throw "public word count does not match the circuit"
  IO.FS.createDirAll outDir
  IO.FS.writeBinFile s!"{outDir}/weth9_transfer.wprg"
    (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg transferCircuit P.size 0 0)
  let pubBytes := (words.flatMap limbs).foldl (fun b (x : UInt64) =>
    (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty
  IO.FS.writeBinFile s!"{outDir}/weth9_transfer.pub" pubBytes
  IO.println s!"public words {words.length * 4}, circuit words {transferCircuit.numWords}, rows {transferCircuit.andRows.length}"
  IO.println s!"pre-state root {preRoot} opens {preVals}; post-state root {postRoot} opens the writes {writes}"

end Dreggference.Evm.Weth9Emit

def main (args : List String) : IO UInt32 := do
  match args with
  | [fixture, outDir] =>
    match ← (Dreggference.Evm.Weth9Emit.run fixture outDir).run with
    | .ok () => return 0
    | .error e => IO.eprintln e; return 1
  | _ => IO.eprintln "usage: emit-evm-weth9 <fixture.json> <outDir>"; return 2
