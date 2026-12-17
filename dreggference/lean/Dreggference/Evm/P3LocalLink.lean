-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.NativePayment
import Dreggference.Evm.P3NativeRing
import Dreggference.Evm.P3NativeTranscript
import Dreggference.Evm.P3Merkle
import Dreggference.Evm.P3NativeFold
import Dreggference.Evm.P3NativeConstraints
import Dreggference.Evm.P3NativePCS
import Dreggference.Evm.P3NativeRegular
import Dreggference.Evm.P3NativeOrdinary
import Dreggference.Evm.P3NativeAir
import Lean.Data.Json

/-! Link the rate-8 DWWP3S03 delivery programs for one deployer.
The first eleven programs use CREATE nonces `first` to `first + 10`. The
bootstrap at the next nonce deploys the vault at its own nonce 1. Its
initialization arguments come from the deployment planner, so emit the bare
vault program here. `linkAtomic chain deployer first` is the atomic schedule
for any chain, deployer and first nonce. `linkSepolia` is the published Sepolia
schedule: deployer `0xcffa…5500` from nonce 4 with the deferred-publication
router on chain 11155111.
-/
namespace Dreggference.Evm.P3LocalLink
set_option autoImplicit false
open EvmDsl

/-- The CREATE address of `sender` at `nonce`: RLP([sender, nonce]) for a nonce below 128. -/
def create (sender nonce : Nat) : Nat :=
  let tag := if nonce = 0 then 0x80 else nonce
  (keccak256Word ([0xd6, 0x94] ++ natToBytesBE 20 sender ++ [UInt8.ofNat tag])).toNat % (2^160)

def sepoliaDeployer := 0xcffa81f7541bb9c92eea5074bbb858bbc0fc5500
def vk := 0xa949cc51fc1c0e76ccf0689afffb378e29235c07e49bd3fe7c80e4d1b6028d45

-- P3LocalLink.tape is the public data returned by the S03 ordinary book
-- (runtime Keccak 3c7447a220aca481584f48fdd6fcf142cbaf2c0e055517ca39669a6f961a613e).
-- The first 125 tagged instructions generate the two bit-weight blocks.
-- The remaining instructions alternate length-prefixed XOR and product runs.
private def ordinary : P3NativeOrdinary.Plan := {
  size := 20656
  digest := 0xe5084cd947eb44c5f3005efa9b9eba733cba6a23cc5d56a338da215fc47cae75
  n := 92
  first := 500
  slots := 5243
  bits0 := 185
  bits1 := 153
  constantAt := 5236
  matrixAt := 5242
}

def linkAt (deployer first : Nat) (router : NativePayment.Links → EvmProg) (tape : ByteArray) :
    Except String (List (String × EvmProg)) := do
  if first + 21 ≥ 128 then throw "the schedule needs nonces below 128"
  let addr := fun i => create deployer (first + i)
  if tape.size != ordinary.size || (keccak256Word tape.data.toList).toNat != ordinary.digest then
    throw "unexpected S03 ordinary wiring tape"
  let mut words := #[]
  for i in [0:(tape.size+31)/32] do
    let chunk := tape.extract (32*i) (32*i+32)
    words := words.push (bytesToNatBE chunk.data.toList <<< (8*(32-chunk.size)))
  let pcs : P3NativePCS.Modules :=
    ⟨true, 21, 27, 22, 17, addr 0, addr 1, addr 2, addr 3, addr 4⟩
  let pool := create (addr 11) 1
  return [
    ("ring", P3NativeRing.prog pcs.folded),
    ("transcript", P3NativeTranscript.profile 8 pcs.ring vk),
    ("merkle", P3Merkle.profile true pcs.height pcs.n0 pcs.n1 pcs.n2),
    ("fold", P3NativeFold.prog 8),
    ("constraints", P3NativeConstraints.prog 8),
    ("pcs", P3NativePCS.profile true pcs false),
    ("regular", P3NativeRegular.prog),
    ("book", P3NativeOrdinary.book tape.size words.toList),
    ("ordinary", P3NativeOrdinary.prog (addr 7) ordinary),
    ("air", P3NativeAir.profile true vk (addr 6) (addr 8) 0),
    ("router", router ⟨pool, addr 9, addr 5, vk⟩),
    ("vault", NativePayment.paymentVault)]

/-- A chain id the vault accepts (`CHAINID < 2^64`) and the router guard can name (nonzero). -/
def checkChain (chain : Nat) : Except String Unit :=
  if chain = 0 || chain ≥ 2^64 then throw "chain id must be in 1 .. 2^64 - 1" else pure ()

/-- The atomic S03 schedule on `chain`: every delivery publishes the root. -/
def linkAtomic (chain deployer first : Nat) (tape : ByteArray) :
    Except String (List (String × EvmProg)) := do
  checkChain chain
  linkAt deployer first (NativePayment.atomicDelivery chain) tape

/-- The published Sepolia schedule, reproduced for its deployment record. -/
def linkSepolia := linkAt sepoliaDeployer 4 (NativePayment.deferredDelivery 11155111)

def hex (bytes : List UInt8) : String :=
  let d := "0123456789abcdef".toList
  "0x" ++ String.ofList (bytes.flatMap fun b => [d[b.toNat / 16]!, d[b.toNat % 16]!])

/-- What `pool5-plan` needs besides the programs: the chain, the deployer and its first nonce,
    whether every delivery publishes the root, whether the ExitP modules follow, and the S03
    key the router and AIR are linked to. -/
def schedule (chain deployer first : Nat) (atomic exitP : Bool) : Lean.Json :=
  Lean.Json.mkObj [("chainId", chain), ("deployer", hex (natToBytesBE 20 deployer)),
    ("nonce", first), ("atomicPublication", atomic), ("exitP", exitP),
    ("spendVkDigest", hex (natToBytesBE 32 vk))]

/-- Write each program's runtime and initcode, and `schedule.json`, into a fresh directory. -/
def write (dir : System.FilePath) (linked : List (String × EvmProg)) (plan : Lean.Json) :
    IO Unit := do
  if ← dir.pathExists then throw (IO.userError "choose a fresh output directory")
  IO.FS.createDirAll (dir.parent.getD ".")
  IO.FS.createDir dir
  for (name, prog) in linked do
    let runtime ← IO.ofExcept prog.compile
    let init ← IO.ofExcept (wrapCreationBytecode runtime)
    if runtime.size == 0 || runtime.size > 24576 || init.size > 49152 then
      throw (IO.userError s!"invalid deployment size {name}")
    IO.FS.writeBinFile (dir / (name ++ ".runtime")) runtime
    IO.FS.writeBinFile (dir / (name ++ ".bin")) init
    IO.println s!"{name}: {runtime.size} bytes"
  IO.FS.writeFile (dir / "schedule.json") (plan.pretty ++ "\n")

/-- The schedule of `linkSepolia`. -/
def sepoliaSchedule := schedule 11155111 sepoliaDeployer 4 false false

end Dreggference.Evm.P3LocalLink
