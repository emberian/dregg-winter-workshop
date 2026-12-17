import Dsig.Sidecar.Ed25519Witness
import Dsig.Sidecar.Secp256k1Witness
import Dsig.Sidecar.P256Witness
import Dsig.Sidecar.Bls.PairingWitness
import Dsig.Sidecar.Bls.KeyWitness

/-! `lake exe sidecar-emit [dir]`: writes the prime-field sidecar circuits (`.qcir`, format in
`Dsig.Sidecar.QuadCircuit`) that `dsig-v2/crates/dsig-sidecar` loads, by default into
`../crates/dsig-sidecar/circuits`. Each circuit's length and FNV-1a digest are pinned by
`#guard`s next to its definition. `ed25519_tv1.wit` is the input vector of RFC 8032's first test
vector (3343 field elements, 32 little-endian bytes each), on which the circuit holds;
`ed25519_vectors.wit` the input vectors of that test, a Solana mainnet transaction signature and
RFC 8032 `TEST SHA(abc)`, one after another. `secp256k1_ecdsa.qcir` is the secp256k1 ECDSA and
key-recovery circuit (`Dsig.Sidecar.Secp256k1`), `secp256k1_eip155.wit` its input vector for
EIP-155's example transaction (3228 elements of 32 little-endian bytes). `p256_ecdsa.qcir` is the P-256
ECDSA circuit (`Dsig.Sidecar.P256`), `p256_rfc6979.wit` and `p256_passkey.wit` its input vectors
for RFC 6979 A.2.5's signature and the `valid` passkey assertion of `panzk-passkey`'s vectors
(3228 elements of 32 little-endian bytes each). `bls_pairing.qcir` is the
pairing check of BLS12-381 aggregate verification (`Dsig.Sidecar.Bls.PairingCircuit`, over
BLS12-381's base field), `bls_pairing_sepolia.wit` its input vector for the Sepolia
sync-committee aggregate of `Dsig.Bls12381.Vectors` (elements of 48 little-endian bytes).
`bls_key.qcir` is the BLS12-381 key copy circuit (`Dsig.Sidecar.Bls.Key`); `bls_keys_sepolia.wit`
the input vectors of the 512 Sepolia committee keys with their participation bits, chained from
the identity (3584 elements of 48 bytes per copy; 88 MB, not committed: `circuits/.gitignore`),
and `bls_keys_sepolia8.wit` its first eight copies; `bls_keys_1000.wit` (172 MB, not committed)
the 1,000-key measurement batch (the 512 committee keys, then the first 488 again, all included).
Before writing them the emitter checks that every copy satisfies the circuit and that each chain
ends at the aggregate of its included keys. -/

open Dsig.Sidecar

def artifacts : List (String × ByteArray) :=
  [("ed25519.qcir", Ed25519.artifact)] ++
    (Ed25519.Witness.tv1.map fun a => [("ed25519_tv1.wit", encodeWitness a)]).getD [] ++
    (Ed25519.Witness.vectors.map fun vs =>
      [("ed25519_vectors.wit", vs.foldl (fun b a => b ++ encodeWitness a) ByteArray.empty)]).getD [] ++
    [("secp256k1_ecdsa.qcir", Secp256k1.artifact)] ++
    (Secp256k1.Witness.eip155.map fun a => [("secp256k1_eip155.wit", encodeWitness a)]).getD [] ++
    [("p256_ecdsa.qcir", P256.artifact)] ++
    (P256.Witness.rfc6979.map fun a => [("p256_rfc6979.wit", encodeWitness a)]).getD [] ++
    (P256.Witness.passkey.map fun a => [("p256_passkey.wit", encodeWitness a)]).getD [] ++
    [("bls_pairing.qcir", Bls.PairingCircuit.artifact)] ++
    (Bls.PairingWitness.sepolia.map fun a => [("bls_pairing_sepolia.wit", encodeWitness a)]).getD []

/-- The key circuit and the Sepolia committee's chained key copies, checked. -/
def blsKeys (_ : Unit) : IO (List (String × ByteArray)) := do
  let some (vs, S) := Bls.Key.Witness.sepolia () | throw (IO.userError "a Sepolia committee key does not decode")
  unless vs.size == 512 && vs.all (checksVanish Bls.Key.circuit) do
    throw (IO.userError "a Sepolia key copy does not satisfy the key circuit")
  let agg := (Dsig.Bls12381.Vectors.participants.mapM Dsig.Bls12381.decodeG1).map Dsig.Bls12381.aggregate
  unless agg == some S do
    throw (IO.userError "the Sepolia key chain does not end at the participants' aggregate")
  let some (ws, T) := Bls.Key.Witness.keys1000 () | throw (IO.userError "a measurement key does not decode")
  unless ws.size == 1000 && ws.all (checksVanish Bls.Key.circuit) do
    throw (IO.userError "a measurement key copy does not satisfy the key circuit")
  let ks := Dsig.Bls12381.Vectors.sepoliaKeys.map Dsig.Bls12381.Vectors.unhex
  unless ((ks ++ ks.take 488).mapM Dsig.Bls12381.decodeG1).map Dsig.Bls12381.aggregate == some T do
    throw (IO.userError "the measurement key chain does not end at its aggregate")
  return [("bls_key.qcir", Bls.Key.artifact), ("bls_keys_sepolia8.wit", Bls.Key.Witness.encodeAll (vs.extract 0 8)),
    ("bls_keys_sepolia.wit", Bls.Key.Witness.encodeAll vs), ("bls_keys_1000.wit", Bls.Key.Witness.encodeAll ws)]

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "../crates/dsig-sidecar/circuits"
  IO.FS.createDirAll dir
  for (name, bytes) in artifacts ++ (← blsKeys ()) do
    IO.FS.writeBinFile (dir ++ "/" ++ name) bytes
    IO.println s!"{name} {bytes.size} fnv1a64 {fnv1a64 bytes}"
  return 0
