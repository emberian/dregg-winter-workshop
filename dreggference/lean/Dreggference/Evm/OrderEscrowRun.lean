-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.OrderEscrow
import Dreggference.Evm.SendRun

/-!
# `evm-order-escrow`: an order's escrow and its members' gate run by Jaune

    evm-order-escrow DIR

`DIR` holds the two calls (`dsig_solana_wire::vault_order::escrow`) of an order that was filled and of one that expired, for one vault: `filled.fund`,
`filled.settle`, `expired.fund`, `expired.settle`. Two tests write them and run this on them: `solana_squared_e2e` (`the_escrow_settles_by_the_records`), of the
records as the Solana program left them, and `layers`, of what the public page of orders shows. This funds both orders, has two of three members vouch for each
record, and settles: the payee has the ether of the fill and the maker that of the expiry, once. Exits 1 naming a check that fails. Each call's gas is printed.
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
  let read (n : String) (size : Nat) : IO (List UInt8) := do
    let b := (← IO.FS.readBinFile (dir / n)).toList
    unless b.length = size do throw (.userError s!"{n} has {b.length} bytes and not {size}")
    return b
  let (fund, settle) := (← read "filled.fund" 394, ← read "filled.settle" 610)
  let (fundLate, settleLate) := (← read "expired.fund" 394, ← read "expired.settle" 610)
  -- The terms of an order and its record, out of the calls; and the record of one under the terms of the other.
  let termsOf (c : List UInt8) := (c.drop 18).take 376
  let recordOf (c : List UInt8) := c.drop 413
  let (filled, fill, late, expired) := (termsOf settle, recordOf settle, termsOf settleLate, recordOf settleLate)
  let under (t r : List UInt8) := settle.take 18 ++ t ++ (settle.drop 394).take 19 ++ r
  let check (what : String) (ok : Bool) : IO Unit := unless ok do throw (.userError what)
  check "the terms of both calls of an order" (termsOf fund == filled && termsOf fundLate == late)
  if h : num (filled.take 32) < 2 ^ 256 ∧ num ((filled.drop 32).take 32) < 2 ^ 256 ∧ num (fill.take 32) < 2 ^ 256 ∧
      num ((fill.drop 32).take 32) < 2 ^ 256 ∧ gateA < 2 ^ 160 then
    let p := deploy filled fill h
    let (e, g) := (codeOf (clockEscrow p ⟨3600, 0xffffffffffffffff, by decide⟩), codeOf (vouch members 2))
    if e.size = 0 ∨ g.size = 0 then throw (.userError "a contract does not compile")
    IO.println s!"escrow {e.size} bytes, gate {g.size} bytes"
    let makerOf (t : List UInt8) := num ((t.drop 224).take 32)
    let amountOf (t : List UInt8) := num ((t.drop 128).take 16)
    let expiryOf (t : List UInt8) := num ((t.drop 288).take 8)
    let (maker, amount, makerLate, amountLate) := (makerOf filled, amountOf filled, makerOf late, amountOf late)
    check "a maker is an address" (maker < 2 ^ 160 && makerLate < 2 ^ 160)
    let payee := num (fill.drop 177)
    let after := max (expiryOf filled) (expiryOf late) + 3601
    let mut w : Jaune.State := default
    w := w.setCode (adr escrowA) e
    w := w.setCode (adr gateA) g
    for (m, a) in [(maker, amount), (makerLate, amountLate), (anyoneA, amount)] do w := w.addBalance (adr m) (Nat.toU256 (10 * a))
    let bal (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
    let leaf (r : List UInt8) := selector Sel.vouch ++ abi [hash (tag "JSP2REV1/ACCOUNT/v1" ++ r)]
    let does (what : String) (s : Sent) : IO Jaune.State := do
      check what s.ok; IO.println s!"{what}: {s.gas} gas, {s.tx} as a transaction"; return s.world
    let refuses (what : String) (s : Sent) : IO Unit := check s!"{what} was taken" (!s.ok)
    let soon := expiryOf filled - 1
    -- Funding: by the maker, of the amount, before the time, once.
    refuses "another's order" (send w soon anyoneA escrowA amount fund)
    refuses "one wei less" (send w soon maker escrowA (amount - 1) fund)
    refuses "funding at the order's time" (send w (expiryOf filled) maker escrowA amount fund)
    w ← does "fund" (send w soon maker escrowA amount fund)
    refuses "funding twice" (send w soon maker escrowA amount fund)
    w ← does "fund" (send w (expiryOf late - 1) makerLate escrowA amountLate fundLate)
    check "what the escrow holds" (bal w escrowA == amount + amountLate)
    -- Same funded world, without any gate records. No caller can redirect a refund.
    let refund := selector Sel.refund ++ fund.drop 4
    let last := expiryOf filled + 3600
    refuses "early refund" (send w soon anyoneA escrowA 0 refund)
    refuses "refund at the deadline" (send w last anyoneA escrowA 0 refund)
    refuses "wrong terms" (send w after anyoneA escrowA 0 (refund.modify 161 (· ^^^ 1)))
    let returned ← does "refund by Ethereum time" (send w (last + 1) anyoneA escrowA 0 refund)
    check "maker alone receives the refund" (bal returned maker == bal w maker + amount && bal returned escrowA == amountLate)
    refuses "refund twice" (send returned after maker escrowA 0 refund)
    -- One member is not two, and one twice is one; a stranger is none.
    refuses "no word" (send w last anyoneA escrowA 0 settle)
    refuses "a stranger's word" (send w last anyoneA gateA 0 (leaf fill))
    w ← does "a member vouches" (send w last 0xa1 gateA 0 (leaf fill))
    w ← does "a member vouches" (send w last 0xa1 gateA 0 (leaf fill))
    refuses "one member's word" (send w last anyoneA escrowA 0 settle)
    w ← does "a member vouches" (send w last 0xa3 gateA 0 (leaf fill))
    -- The record of one order for the other, and every byte of the record.
    refuses "another order's record" (send w last anyoneA escrowA 0 (under late fill))
    for i in [0:fill.length] do
      refuses s!"a changed record, byte {i}" (send w last anyoneA escrowA 0 (under filled (fill.modify i (· ^^^ 1))))
    check "a record still settles until closed" (send w after anyoneA escrowA 0 settle).ok
    w ← does "settle, filled" (send w last anyoneA escrowA 0 settle)
    check "the payee's ether" (bal w payee == amount && bal w escrowA == amountLate)
    refuses "settling twice" (send w last anyoneA escrowA 0 settle)
    refuses "funding what was settled" (send w soon maker escrowA amount fund)
    refuses "refund after settlement" (send w after anyoneA escrowA 0 refund)
    for m in [0xa2, 0xa3] do w ← does "a member vouches" (send w (expiryOf late) m gateA 0 (leaf expired))
    let before := bal w makerLate
    w ← does "settle, expired" (send w (expiryOf late) anyoneA escrowA 0 settleLate)
    check "the maker's ether" (bal w makerLate == before + amountLate && bal w escrowA == 0)
    IO.println "all checks passed"
    return 0
  else throw (.userError "the records are too short")

end Dreggference.Evm.OrderEscrow.Run

def main : List String → IO UInt32
  | [dir] => Dreggference.Evm.OrderEscrow.Run.run dir
  | _ => do IO.eprintln "usage: evm-order-escrow DIR"; return 2
