-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9BlockCircuit
import PanZk.Zkvm.SolanaSquaredBook.Commit
import Dsig.Compiler.SlabKeccak
import Dsig.Emit.TurboShake
import Dsig.Digest50

/-!
# The WETH9 account key and checked batch registration

The fixture emitter and `SolanaSquaredEvmAccount` share these executable definitions.
The latter proves that registration accepts exactly the encoding derived from the shape.
-/

namespace Dreggference.Evm.SolanaSquaredEvmAccount
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Weth9 Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.Weth9BlockCircuit
open Dsig.Compiler.SlabKeccak (le8)
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Digest)
set_option autoImplicit false

/-- The terms of an account whose state is Ethereum's: a chain's id, the token's contract, whose code is WETH9's, the address that has what no
holder has (`reserve`), the ledger's asset, and how many base units of the token one unit of the asset is. -/
structure Terms where
  chain : BitVec 64
  token : Address
  reserve : Address
  asset : SolanaSquared.Asset
  unit : Nat
  unit_pos : 0 < unit
  /-- The full SLCL digest pinned by the account. Without a pin only the direct path is available. -/
  circuit : Option Digest := none

/-- `"DRGEVMAC/v1"`. -/
def stateTag : List UInt8 := [0x44, 0x52, 0x47, 0x45, 0x56, 0x4D, 0x41, 0x43, 0x2F, 0x76, 0x31]

/-- What a commitment is the digest of: the chain, the contract, the count of batches and the state's root. -/
def Terms.opening (K : Terms) (root : Raw) (seq : BitVec 64) : List UInt8 :=
  stateTag ++ (le8 K.chain ++ (K.token.toBytes ++ (le8 seq ++ root)))

/-- One-block `TurboSHAKE256`, 50 bytes. -/
def sponge (m : List UInt8) : Digest := Dsig.Compiler.SlabKeccak.turboShake256Block50Digest m 0x1F

def Terms.commit (K : Terms) (root : Raw) (seq : BitVec 64) : Digest := sponge (K.opening root seq)

/-- The step ledger's `wide(short(d))`. The first four little-endian words are retained. -/
def stepName (d : Digest) : Digest := SolanaSquared.Book.wide (SolanaSquared.Book.nar d)

def frame (b : List UInt8) : List UInt8 := le8 (BitVec.ofNat 64 b.length) ++ b

/-- The digest a key is registered by: `TurboSHAKE256` of the framed tag `"SSQMOSVK1"`, a description and the root of what is verified. -/
def mosaicVk (desc root : List UInt8) : Digest :=
  BitVec.ofNat 400 (Osaka.big (Dsig.Emit.turboShake256List (frame "SSQMOSVK1".toUTF8.data.toList ++ frame desc ++ frame root) 0x1F 50).reverse)

/-- The WETH9 rule in `Terms::vk`, including the framed digest when the account pins a circuit. -/
def Terms.vk (K : Terms) : Digest :=
  let rule := frame "Weth9BlockCircuit.batchKey/v1".toUTF8.data.toList ++ frame (kec code.data.toList)
  let pinned := match K.circuit with
    | none => rule
    | some pin => rule ++ frame pin.toLeBytes
  mosaicVk (le8 K.chain ++ K.token.toBytes ++ K.reserve.toBytes ++ le8 K.asset ++ le8 (BitVec.ofNat 64 K.unit))
    (Dsig.Emit.turboShake256List pinned 0x1F 32)

/-- `LoadedSlabCircuit::digest50` on the whole SLCL file, with `DOMAIN_GATE_TABLE`. -/
def circuitDigest (slcl : ByteArray) : Digest :=
  BitVec.ofNat 400 (Osaka.big (Dsig.Emit.turboShake256List slcl.data.toList 0x22 50).reverse)

/-- Derive the circuit from the received shape, then compare its complete encoding with the
descriptor supplied for registration. The returned circuit is the one derived from the shape. -/
def admitWeth9 (shape slcl : ByteArray) : Except String Dsig.Compiler.SlabCall.Circuit := do
  let c ← batchKey shape
  if Dsig.Compiler.SlabCall.encode c = slcl then pure c
  else throw "WETH9 circuit differs from the checked shape"

end Dreggference.Evm.SolanaSquaredEvmAccount
