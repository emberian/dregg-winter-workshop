-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.NativePayment
import Dreggference.Evm.P3ExitAir
import Dreggference.Evm.P3ExitPCS
import Dreggference.Evm.P3ExitRing
import Dreggference.Evm.P3ExitConstraints
import Dreggference.Evm.P3ExitRegular
import Dreggference.Evm.P3NativeOrdinary
import Dreggference.Evm.P3NativeFold
import Dreggference.Evm.P3Merkle
import Lean.Data.Json

/-! Link a local atomic S03 deployment with the single-note private exit.
The checked public graph fixes both wiring schedules. No payment, note,
opening or witness belongs in the build. Emit all eleven programs from Lean.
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

private def word (obj : Json) (name : String) (width : Nat := 20) : Except String Nat := do
  let hex ← (← obj.getObjVal? name).getStr?
  if !hex.startsWith "0x" then throw s!"invalid {name}"
  let data ← unhex (hex.drop 2).toString
  let n := bytesToNatBE data.data.toList
  if n = 0 || data.size != width then throw s!"invalid {name}"
  return n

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

-- All program addresses come from the public CREATE schedule at nonce zero.
-- Nonce 10 is the replacement router, 11 the original vault bootstrap.
private def address (sender nonce : Nat) : Nat :=
  let b := if nonce = 0 then 128 else nonce
  (keccak256Word ([0xd6, 0x94] ++ natToBytesBE 20 sender ++ [UInt8.ofNat b])).toNat % (2^160)

def link (plan : Json) (graph : ByteArray) : Except String (List (String × EvmProg)) := do
  if (← (← plan.getObjVal? "chainId").getNat?) != 31337 ||
     (← (← plan.getObjVal? "nonce").getNat?) != 0 ||
     (← (← plan.getObjVal? "rate").getNat?) != 8 ||
     (← (← plan.getObjVal? "profile").getStr?) != "DWWP3S03" ||
     !(← (← plan.getObjVal? "atomicPublication").getBool?) then
    throw "expected local nonce-zero atomic S03 plan"
  let addr := address (← word plan "deployer")
  let pool ← word plan "vault"
  if (← word plan "verifier") != addr 10 || pool != address (addr 11) 1 then
    throw "unexpected vault or router address"
  let txs ← (← plan.getObjVal? "txs").getArr?
  if txs.size != 12 then throw "expected twelve CREATE transactions"
  let names := #["ring", "transcript", "merkle", "fold", "constraints", "pcs",
                 "regular", "book", "ordinary", "air", "router", "bootstrap"]
  for i in [0:names.size] do
    if (← word txs[i]! "address") != addr i ||
        (← (← txs[i]!.getObjVal? "name").getStr?) != names[i]! then
      throw s!"unexpected CREATE link at {i}"
  let key ← word plan "spendVkDigest" 32
  if key != 0xa949cc51fc1c0e76ccf0689afffb378e29235c07e49bd3fe7c80e4d1b6028d45 then
    throw "unexpected S03 verification key"
  let (book, ordinary, extra) ← wiring graph
  return [
    ("ring", P3ExitRing.prog),
    ("transcript", P3ExitTranscript.profile (addr 12) true),
    ("merkle", P3Merkle.exit1),
    ("fold", P3NativeFold.exit1),
    ("constraints", P3ExitConstraints.prog),
    ("pcs", P3ExitPCS.profile (addr 12) (addr 13) (addr 14) (addr 15) (addr 16) false true),
    ("regular", P3ExitRegular.privateProfile extra),
    ("book", book),
    ("ordinary", P3NativeOrdinary.progLayout (addr 19) ordinary 984 1144),
    ("air", P3ExitAir.profile (addr 18) (addr 20) true),
    ("router", NativePayment.atomicWithExit ⟨pool, addr 9, addr 5, key⟩ (addr 21) (addr 17))]

def emit (args : List String) : IO Unit := do
  let [request, output, descriptor] := args
    | throw (IO.userError "expected plan.json output-dir ExitP.json")
  let graph ← IO.FS.readBinFile descriptor
  let plan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile request))
  let linked ← IO.ofExcept (link plan graph)
  let dir := System.FilePath.mk output
  if ← dir.pathExists then throw (IO.userError "choose a fresh output directory")
  IO.FS.createDirAll dir
  for (name, prog) in linked do
    let runtime ← IO.ofExcept prog.compile
    let init ← IO.ofExcept (wrapCreationBytecode runtime)
    if runtime.size == 0 || runtime.size > 24576 || init.size > 49152 then
      throw (IO.userError s!"invalid deployment size {name}")
    IO.FS.writeBinFile (dir / (name ++ ".runtime")) runtime
    IO.FS.writeBinFile (dir / (name ++ ".bin")) init
    IO.println s!"{name}: {runtime.size} bytes"

end Dreggference.Evm.ExitP
