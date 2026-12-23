-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.OrderEscrow
import Dreggference.Evm.SendRun

/-!
# `evm-order-escrow`: an order's escrow and its members' gate run by Jaune

    ORDER_RECORDS=DIR cargo test -p panzk-zkvm --test solana_squared_e2e -- an_order_is_filled
    evm-order-escrow DIR

The first runs the orders on the Solana program and writes, for a filled one and an expired one, the terms and the record as that program left it. The
second funds both here, has two of three members vouch for each record, and settles: the payee has the ether of the fill and the maker that of the
expiry, once. Exits 1 naming a check that fails. Each call's gas is printed.
-/

namespace Dreggference.Evm.OrderEscrow.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551.Run
set_option autoImplicit false

def members : List Nat := [0xa1, 0xa2, 0xa3]
def gateA : Nat := 0x6a7e000000000000000000000000000000000a
def escrowA : Nat := 0xe5c40000000000000000000000000000000000b
def anyoneA : Nat := 0xa11

def num (b : List UInt8) : Nat := Bytes.toNat b
def tag (s : String) : List UInt8 := s.toUTF8.toList
def hash (b : List UInt8) : Nat := keccakNat b

/-- The members' gate and an escrow for the orders of `terms` and the records of `record`'s program and cluster. -/
def deploy (terms record : List UInt8) (h : num (terms.take 32) < 2 ^ 256 ∧ num ((terms.drop 32).take 32) < 2 ^ 256 ∧
    num (record.take 32) < 2 ^ 256 ∧ num ((record.drop 32).take 32) < 2 ^ 256 ∧ gateA < 2 ^ 160) : Params :=
  ⟨num (terms.take 32), num ((terms.drop 32).take 32), num (record.take 32), num ((record.drop 32).take 32), gateA, h⟩

def selector (n : Nat) : List UInt8 := (abi [n]).drop 28

def run (dir : System.FilePath) : IO UInt32 := do
  let read (n : String) : IO (List UInt8) := do return (← IO.FS.readBinFile (dir / n)).toList
  let (filled, fill, late, expired) := (← read "filled.terms", ← read "filled.record", ← read "expired.terms", ← read "expired.record")
  if h : num (filled.take 32) < 2 ^ 256 ∧ num ((filled.drop 32).take 32) < 2 ^ 256 ∧ num (fill.take 32) < 2 ^ 256 ∧
      num ((fill.drop 32).take 32) < 2 ^ 256 ∧ gateA < 2 ^ 160 then
    let p := deploy filled fill h
    let (e, g) := (codeOf (escrow p), codeOf (vouch members 2))
    if e.size = 0 ∨ g.size = 0 then throw (.userError "a contract does not compile")
    IO.println s!"escrow {e.size} bytes, gate {g.size} bytes"
    let maker := num ((filled.drop 224).take 32)
    let amount := num ((filled.drop 128).take 16)
    let payee := num (fill.drop 177)
    let mut w : Jaune.State := default
    w := w.setCode (adr escrowA) e
    w := w.setCode (adr gateA) g
    w := w.addBalance (adr maker) (Nat.toU256 (10 * amount))
    let bal (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
    let fund (t : List UInt8) := selector Sel.fund ++ tag "DRGXC/TERMS/v1" ++ t
    let settle (t r : List UInt8) := selector Sel.settle ++ tag "DRGXC/TERMS/v1" ++ t ++ tag "JSP2REV1/ACCOUNT/v1" ++ r
    let leaf (r : List UInt8) := selector Sel.vouch ++ abi [hash (tag "JSP2REV1/ACCOUNT/v1" ++ r)]
    let check (what : String) (ok : Bool) : IO Unit := unless ok do throw (.userError what)
    let does (what : String) (s : Sent) : IO Jaune.State := do
      check what s.ok; IO.println s!"{what}: {s.gas} gas, {s.tx} as a transaction"; return s.world
    let refuses (what : String) (s : Sent) : IO Unit := check s!"{what} was taken" (!s.ok)
    -- Funding: by the maker, of the amount, before the time, once.
    refuses "another's order" (send w 900 anyoneA escrowA amount (fund filled))
    refuses "one wei less" (send w 900 maker escrowA (amount - 1) (fund filled))
    refuses "funding at the order's time" (send w 1000 maker escrowA amount (fund filled))
    w ← does "fund" (send w 900 maker escrowA amount (fund filled))
    refuses "funding twice" (send w 900 maker escrowA amount (fund filled))
    w ← does "fund" (send w 900 maker escrowA amount (fund late))
    check "what the escrow holds" (bal w escrowA == 2 * amount)
    -- One member is not two, and one twice is one; a stranger is none.
    refuses "no word" (send w 2000 anyoneA escrowA 0 (settle filled fill))
    refuses "a stranger's word" (send w 2000 anyoneA gateA 0 (leaf fill))
    w ← does "a member vouches" (send w 2000 0xa1 gateA 0 (leaf fill))
    w ← does "a member vouches" (send w 2000 0xa1 gateA 0 (leaf fill))
    refuses "one member's word" (send w 2000 anyoneA escrowA 0 (settle filled fill))
    w ← does "a member vouches" (send w 2000 0xa3 gateA 0 (leaf fill))
    -- The record of one order for the other, and every byte of the record.
    refuses "another order's record" (send w 2000 anyoneA escrowA 0 (settle late fill))
    for i in [0:fill.length] do
      refuses s!"a changed record, byte {i}" (send w 2000 anyoneA escrowA 0 (settle filled (fill.modify i (· ^^^ 1))))
    w ← does "settle, filled" (send w 2000 anyoneA escrowA 0 (settle filled fill))
    check "the payee's ether" (bal w payee == amount && bal w escrowA == amount)
    refuses "settling twice" (send w 2000 anyoneA escrowA 0 (settle filled fill))
    refuses "funding what was settled" (send w 900 maker escrowA amount (fund filled))
    for m in [0xa2, 0xa3] do w ← does "a member vouches" (send w 2000 m gateA 0 (leaf expired))
    let before := bal w maker
    w ← does "settle, expired" (send w 2000 anyoneA escrowA 0 (settle late expired))
    check "the maker's ether" (bal w maker == before + amount && bal w escrowA == 0)
    IO.println "all checks passed"
    return 0
  else throw (.userError "the records are too short")

end Dreggference.Evm.OrderEscrow.Run

def main : List String → IO UInt32
  | [dir] => Dreggference.Evm.OrderEscrow.Run.run dir
  | _ => do IO.eprintln "usage: evm-order-escrow DIR"; return 2
