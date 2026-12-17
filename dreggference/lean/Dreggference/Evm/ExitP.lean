-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3LocalLink
import Dreggference.Evm.P3ExitAir
import Dreggference.Evm.P3ExitPCS
import Dreggference.Evm.P3ExitRing
import Dreggference.Evm.P3ExitConstraints
import Dreggference.Evm.P3ExitRegular
import Dreggference.Evm.P3NativeOrdinary
import Dreggference.Evm.P3NativeFold
import Dreggference.Evm.P3Merkle
import Lean.Data.Json

/-! Link an atomic S03 deployment with the single-note private exit, for any chain.
The checked public graph fixes both wiring schedules. No payment, note,
opening or witness belongs in the build. `linkAt chain deployer first` gives the
twelve S03 programs with the ExitP router in the router slot (nonce `first + 10`),
then the ten ExitP modules, deployed after the bootstrap (nonce `first + 11`) at
nonces `first + 12` to `first + 21`.
-/
namespace Dreggference.Evm.ExitP
set_option autoImplicit false
open EvmDsl
abbrev Json := Lean.Json

private def nibble (x : UInt8) : Except String UInt8 := do
  if 48 ≤ x && x ≤ 57 then return x - 48
  if 97 ≤ x && x ≤ 102 then return x - 87
  if 65 ≤ x && x ≤ 70 then return x - 55
  throw "expected hex"

private def unhex (raw : String) : Except String ByteArray := do
  let bytes := raw.toUTF8
  if bytes.size % 2 != 0 then throw "odd hex"
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  for i in [0:bytes.size/2] do
    out := out.push ((← nibble bytes[2*i]!) * 16 + (← nibble bytes[2*i+1]!))
  return out

private def ints (obj : Json) : Except String (List Nat) := do
  (← obj.getArr?).toList.mapM Lean.Json.getNat?

private def sparse (obj : Json) : Except String P3ExitRegular.Sparse := do
  let mut ops : Array (Nat × Nat × Nat) := #[]
  for row in ← (← obj.getObjVal? "ops").getArr? do
    let [op, l, r] ← ints row | throw "malformed sparse gate"
    let n := 121 + ops.size
    if op > 1 || l ≥ n || r ≥ n || n ≥ 512 then throw "invalid sparse register"
    ops := ops.push (op, l, r)
  let off ← (← obj.getObjVal? "offset").getNat?
  let lin ← (← obj.getObjVal? "linear").getNat?
  if max off lin ≥ 121 + ops.size then throw "invalid sparse result"
  return ⟨ops.toList, off, lin⟩

private def wiring (data : ByteArray) :
    Except String (EvmProg × P3NativeOrdinary.Plan × P3ExitRegular.Sparse) := do
  if data.size != 216031 ||
      (keccak256Word data.data.toList).toNat !=
        0xfd86d6164fe2ee6e499e98f5c1e3d8310aa583ce71f6f0b029a894eb61dda76f then
    throw "unexpected ExitP wiring graph"
  let some txt := String.fromUTF8? data | throw "malformed graph"
  let plan ← Lean.Json.parse txt
  let tape ← unhex (← (← plan.getObjVal? "ordinaryTape").getStr?)
  let [n, cut, slots, b0, b1, off, mat] ← ints (← plan.getObjVal? "ordinaryFields")
    | throw "malformed ordinary schedule"
  let mut words := #[]
  for i in [0:(tape.size+31)/32] do
    let b := tape.extract (32*i) (32*i+32)
    words := words.push (bytesToNatBE b.data.toList <<< (8*(32-b.size)))
  let p : P3NativeOrdinary.Plan :=
    ⟨tape.size, (keccak256Word tape.data.toList).toNat, n, cut, slots, b0, b1, off, mat⟩
  return (P3NativeOrdinary.book tape.size words.toList, p, ← sparse (← plan.getObjVal? "extraKernel"))

/-- The router's ExitP AIR is the module at `first + 21`, its ExitP PCS the one at `first + 17`. -/
def linkAt (chain deployer first : Nat) (tape graph : ByteArray) :
    Except String (List (String × EvmProg)) := do
  P3LocalLink.checkChain chain
  let addr := fun i => P3LocalLink.create deployer (first + i)
  let (book, ordinary, extra) ← wiring graph
  let s03 ← P3LocalLink.linkAt deployer first
    (fun l => NativePayment.atomicWithExit chain l (addr 21) (addr 17)) tape
  return s03 ++ [
    ("exit_ring", P3ExitRing.prog),
    ("exit_transcript", P3ExitTranscript.profile (addr 12) true),
    ("exit_merkle", P3Merkle.exit1),
    ("exit_fold", P3NativeFold.exit1),
    ("exit_constraints", P3ExitConstraints.prog),
    ("exit_pcs", P3ExitPCS.profile (addr 12) (addr 13) (addr 14) (addr 15) (addr 16) false true),
    ("exit_regular", P3ExitRegular.privateProfile extra),
    ("exit_book", book),
    ("exit_ordinary", P3NativeOrdinary.progLayout (addr 19) ordinary 984 1144),
    ("exit_air", P3ExitAir.profile (addr 18) (addr 20) true)]

end Dreggference.Evm.ExitP
