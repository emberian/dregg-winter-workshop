-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WpCmd
import Dreggference.Evm.Cost.GasRun

/-!
# One call of a compiled contract, run by Jaune, for the scenario programs
-/

namespace Dreggference.Evm.Erc8551.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Cost
set_option autoImplicit false

def ether : Nat := 10 ^ 18

def codeOf (c : Cmd) : ByteArray := match c.prog.compile with | .ok b => b | .error _ => .empty

def adr (n : Nat) : Address := (Nat.toU256 n).toAddress

structure Sent where
  world : Jaune.State
  ok : Bool
  output : List UInt8
  gas : Nat
  tx : Nat
  logs : List Log

/-- One transaction's top-level call, from a fresh access list. A failed call leaves the state. `limit` is the transaction's gas: a chain takes `2 ^ 24` at most (EIP-7825). -/
def send (w : Jaune.State) (time src dst value : Nat) (data : List UInt8) (limit : Nat := 2 ^ 24) : Sent :=
  let code := (w.get (adr dst)).code
  let w1 := ((w.subtractBalance (adr src) (Nat.toU256 value)).getD w).addBalance (adr dst) (Nat.toU256 value)
  let ctx0 := GasRun.callCtx (adr dst) code ⟨data.toArray⟩
  let ctx : CallContext := { ctx0 with
    caller := adr src, value := Nat.toU256 value
    block := { ctx0.block with timestamp := Nat.toU256 time }
    tx := { ctx0.tx with origin := adr src, originalState := w } }
  let nz := (data.filter (· ≠ 0)).length
  let z := data.length - nz
  let gas := limit - 21000 - (4 * z + 16 * nz)
  let (out, _) := GasRun.runFrame false 0 ⟨0, ctx, GasRun.frameState w1 (adr dst) gas⟩ #[]
  let total (used : Nat) := 21000 + max (4 * z + 16 * nz + used) (10 * (z + 4 * nz))
  match out with
  | .ok (.finished o s) =>
    let used := gas - s.machine.gasLeft
    ⟨s.world.state, true, o, used, total used, s.substate.logs⟩
  | .ok (.reverted o s) => ⟨w, false, o, gas - s.machine.gasLeft, total (gas - s.machine.gasLeft), []⟩
  | .ok (.halted _ _) => ⟨w, false, [0xff], gas, total gas, []⟩
  | .error _ => ⟨w, false, [0xfe], gas, total gas, []⟩

end Dreggference.Evm.Erc8551.Run
