import Dsig.Sidecar.Ed25519Witness
import Dsig.Sidecar.Ed25519Run
import Dsig.Sidecar.Ed25519BatchRun
import Dsig.Sidecar.Secp256k1Witness
import Dsig.Sidecar.P256Witness
import Dsig.Sidecar.Bls.PairingWitness
import Dsig.Sidecar.Bls.CertWitness

/-! `lake exe sidecar-emit [dir]` (or `sidecar-emit ed25519-wire OUT WIRE ...`, the input vectors of
every signature of captured blocks, `emitWire`): writes the prime-field sidecar circuits (`.qcir`, format in
`Dsig.Sidecar.QuadCircuit`) that `dsig-v2/crates/dsig-sidecar` loads, by default into
`../crates/dsig-sidecar/circuits`. Each circuit's length and FNV-1a digest are pinned by
`#guard`s next to its definition. `ed25519.qrun` is the Ed25519 circuit's run order
(`Dsig.Sidecar.Ed25519Run`, `QRN1`), from which the prover computes a signature's input vector from
its 1,024 public bits (`dsig-sidecar` checks it gives `ed25519_vectors.wit`'s three vectors). `ed25519_tv1.wit` is the input vector of RFC 8032's first test
vector (1936 field elements, 32 little-endian bytes each), on which the circuit holds;
`ed25519_vectors.wit` the input vectors of that test, a Solana mainnet transaction signature and
RFC 8032 `TEST SHA(abc)`, one after another. `secp256k1_ecdsa.qcir` is the secp256k1 ECDSA and
key-recovery circuit (`Dsig.Sidecar.Secp256k1`), `secp256k1_eip155.wit` its input vector for
EIP-155's example transaction (1943 elements of 32 little-endian bytes). `p256_ecdsa.qcir` is the P-256
ECDSA circuit (`Dsig.Sidecar.P256`), `p256_rfc6979.wit` and `p256_passkey.wit` its input vectors
for RFC 6979 A.2.5's signature and the `valid` passkey assertion of `panzk-passkey`'s vectors
(1687 elements of 32 little-endian bytes each). `bls_pairing.qcir` is the
pairing check of BLS12-381 aggregate verification (`Dsig.Sidecar.Bls.PairingCircuit`, over
BLS12-381's base field), `bls_pairing_sepolia.wit` its input vector for the Sepolia
sync-committee aggregate of `Dsig.Bls12381.Vectors` (elements of 48 little-endian bytes).
`bls_key.qcir` is the BLS12-381 key copy circuit of an epoch (`Dsig.Sidecar.Bls.Key`),
`bls_cert.qcir` the certificate copy circuit (`Dsig.Sidecar.Bls.Cert`). `bls_keys_sepolia.wit` is
the input vectors of the 512 Sepolia committee keys (1952 elements of 48 bytes per copy; 48 MB,
not committed: `circuits/.gitignore`) and `bls_cert_sepolia.wit` the certificate's copies over
their decoded table with the participation bits, chained from the identity (22 elements per
copy); `bls_keys_sepolia8.wit` and `bls_cert_sepolia8.wit` the first eight of each.
`bls_keys_1000.wit` (93 MB, not committed) and `bls_cert_1000.wit` are the 1,000-key measurement
epoch (the 512 committee keys, then the first 488 again) and a certificate over it with every row
included. Before writing them the emitter checks that every copy satisfies its circuit and that
each certificate's chain ends at the aggregate of its included keys. -/

open Dsig.Sidecar

/-- The Ed25519 batch's copy circuits (`Ed25519Sig.circuit` at `lam = 128` and `80`, `Ed25519Key.circuit`)
and their run orders (`Ed25519BatchRun`). -/
def ed25519Batch (_ : Unit) : List (String × ByteArray) :=
  [("ed25519_sig128.qcir", Dsig.Sidecar.encode (Ed25519Sig.circuit 128)), ("ed25519_sig128.qrun", Ed25519BatchRun.sigArtifact 128),
    ("ed25519_sig80.qcir", Dsig.Sidecar.encode (Ed25519Sig.circuit 80)), ("ed25519_sig80.qrun", Ed25519BatchRun.sigArtifact 80),
    ("ed25519_key.qcir", Dsig.Sidecar.encode Ed25519Key.circuit), ("ed25519_key.qrun", Ed25519BatchRun.keyArtifact)]

def artifacts (_ : Unit) : List (String × ByteArray) :=
  [("ed25519.qcir", Ed25519.artifact), ("ed25519.qrun", Ed25519Run.artifact)] ++ ed25519Batch () ++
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

/-- The aggregate of the decoded keys, if every key decodes. -/
def aggOf (keys : List (List UInt8)) : Option (Dsig.Bls12381.Pt Dsig.Bls12381.Fp) :=
  (keys.mapM Dsig.Bls12381.decodeG1).map Dsig.Bls12381.aggregate

/-- An epoch's key copies and a certificate's copies over its table, checked: every copy
satisfies its circuit and the certificate's chain ends at the aggregate of its included keys. -/
def blsBatch (name : String) (keys : List (List UInt8)) (bits : List Bool) :
    IO (Array (Array Dsig.Bls12381.Fp) × Array (Array Dsig.Bls12381.Fp)) := do
  let some vs := Bls.Key.Witness.epoch keys | throw (IO.userError s!"{name}: a key does not decode")
  unless vs.size == keys.length && vs.all (checksVanish Bls.Key.circuit) do
    throw (IO.userError s!"{name}: a key copy does not satisfy the key circuit")
  let (cs, S) := Bls.Cert.Witness.chain (Bls.Key.Witness.table vs) bits
  unless cs.size == keys.length && cs.all (checksVanish Bls.Cert.circuit) do
    throw (IO.userError s!"{name}: a certificate copy does not satisfy the certificate circuit")
  unless aggOf ((keys.zip bits).filter (·.2) |>.map (·.1)) == some S do
    throw (IO.userError s!"{name}: the certificate's chain does not end at the included keys' aggregate")
  return (vs, cs)

/-- The key and certificate circuits, the Sepolia committee's epoch and certificate, and the
1,000-key measurement batch. -/
def blsKeys (_ : Unit) : IO (List (String × ByteArray)) := do
  let ks := Dsig.Bls12381.Vectors.sepoliaKeys.map Dsig.Bls12381.Vectors.unhex
  let (vs, cs) ← blsBatch "Sepolia" ks Bls.Key.Witness.sepoliaIncl
  let (ws, ds) ← blsBatch "1000" (ks ++ ks.take 488) (List.replicate 1000 true)
  return [("bls_key.qcir", Bls.Key.artifact), ("bls_cert.qcir", Bls.Cert.artifact),
    ("bls_keys_sepolia8.wit", Bls.Key.Witness.encodeAll (vs.extract 0 8)),
    ("bls_cert_sepolia8.wit", Bls.Key.Witness.encodeAll (cs.extract 0 8)),
    ("bls_keys_sepolia.wit", Bls.Key.Witness.encodeAll vs), ("bls_cert_sepolia.wit", Bls.Key.Witness.encodeAll cs),
    ("bls_keys_1000.wit", Bls.Key.Witness.encodeAll ws), ("bls_cert_1000.wit", Bls.Key.Witness.encodeAll ds)]

/-- A compact-u16 (Solana's short-vec length) at `i`: the value and the index after it. -/
def shortVec (t : ByteArray) (i : Nat) : Except String (Nat × Nat) := do
  let byte (j : Nat) : Except String Nat :=
    if h : j < t.size then pure t[j].toNat else throw "a short-vec runs past the transaction"
  let b0 ← byte i
  if b0 < 0x80 then return (b0, i + 1)
  let b1 ← byte (i + 1)
  if b1 < 0x80 then return (b0 % 0x80 + b1 * 0x80, i + 2)
  let b2 ← byte (i + 2)
  return (b0 % 0x80 + (b1 % 0x80) * 0x80 + b2 * 0x4000, i + 3)

/-- The signatures of one wire transaction as `(msg, key, sig)`, as `agave-transaction-view`
frames it (`consensus/solcap/src/tx.rs`): legacy and v0 put a short-vec of signatures before the
message (v0 behind a `0x80` prefix), whose header's first byte counts them and whose first keys
sign; v1 (prefix `0x81`, SIMD-0385) is the message first, then its `header[0]` signatures, with
the keys at byte 42 (version, header (3), config mask (4), blockhash (32), instruction count,
key count). -/
def txSignatures (t : ByteArray) : Except String (List (List UInt8 × List UInt8 × List UInt8)) := do
  let at_ (j : Nat) : Except String Nat :=
    if h : j < t.size then pure t[j].toNat else throw "the transaction ends early"
  let part (a n : Nat) : List UInt8 := (t.extract a (a + n)).toList
  if (← at_ 0) == 0x81 then
    let nsig ← at_ 1
    let nkeys ← at_ 41
    if nsig > nkeys || t.size < 42 + 32 * nkeys + 64 * nsig then throw "v1: signer keys or signatures"
    let m := t.size - 64 * nsig
    let msg := part 0 m
    return (List.range nsig).map fun j => (msg, part (42 + 32 * j) 32, part (m + 64 * j) 64)
  let (nsig, p) ← shortVec t 0
  let m := p + 64 * nsig
  let h := if (← at_ m) == 0x80 then m + 1 else m
  if (← at_ h) != nsig then throw "the header's signature count is not the transaction's"
  let (nkeys, q) ← shortVec t (h + 3)
  if nsig > nkeys || q + 32 * nkeys > t.size then throw "signer keys"
  let msg := part m (t.size - m)
  return (List.range nsig).map fun j => (msg, part (q + 32 * j) 32, part (p + 64 * j) 64)

/-- Every signature of a block in `SVMWIRE1` form (`consensus/solcap/src/blockctx.rs` `wire`: the
magic, then per transaction a `LE16` length and its wire bytes), in block order. -/
def wireSignatures (b : ByteArray) : Except String (Array (List UInt8 × List UInt8 × List UInt8)) := do
  unless (b.extract 0 8).toList == "SVMWIRE1".toUTF8.toList do throw "not an SVMWIRE1 file"
  let mut o := 8
  let mut out := #[]
  for _ in [0:b.size] do
    if o ≥ b.size then break
    unless o + 2 ≤ b.size do throw s!"a length runs past the file at byte {o}"
    let n := b[o]!.toNat + 256 * b[o + 1]!.toNat
    unless o + 2 + n ≤ b.size do throw s!"the transaction at byte {o} runs past the file"
    match txSignatures (b.extract (o + 2) (o + 2 + n)) with
    | .ok sigs => out := sigs.foldl Array.push out
    | .error e => throw s!"the transaction at byte {o}: {e}"
    o := o + 2 + n
  return out

/-- `sidecar-emit ed25519-wire OUT WIRE [OUT WIRE ...]`: the Ed25519 circuit's input vector of every
signature of the block in each `WIRE`, one after another, each checked to satisfy the circuit,
into its `OUT`. Prints progress every 64 signatures. -/
def emitWire (out wire : String) : IO UInt32 := do
  let sigs ← IO.ofExcept (wireSignatures (← IO.FS.readBinFile wire))
  let mut bytes := ByteArray.empty
  for h : i in [0:sigs.size] do
    let (msg, key, sig) := sigs[i]
    let some a := Ed25519.Witness.witness msg key sig
      | throw (IO.userError s!"{wire}: signature {i} does not decode")
    unless checksVanish Ed25519.circuit a do
      throw (IO.userError s!"{wire}: signature {i}'s input vector does not satisfy the circuit")
    bytes := bytes ++ encodeWitness a
    if (i + 1) % 64 == 0 then
      IO.println s!"{wire}: {i + 1} of {sigs.size}"
      (← IO.getStdout).flush
  IO.FS.writeBinFile out bytes
  IO.println s!"{out}: {sigs.size} signatures, {bytes.size} bytes, fnv1a64 {fnv1a64 bytes}"
  return 0

def main (args : List String) : IO UInt32 := do
  if let "ed25519-wire" :: pairs := args then
    let rec go : List String → IO UInt32
      | out :: wire :: rest => do let _ ← emitWire out wire; go rest
      | [] => pure 0
      | _ => do IO.eprintln "usage: sidecar-emit ed25519-wire (OUT WIRE)..."; pure 2
    return ← go pairs
  if let "ed25519-batch" :: rest := args then
    let dir := rest.headD "../crates/dsig-sidecar/circuits"
    IO.FS.createDirAll dir
    for (name, bytes) in ed25519Batch () do
      IO.FS.writeBinFile (dir ++ "/" ++ name) bytes
      IO.println s!"{name} {bytes.size} fnv1a64 {fnv1a64 bytes}"
    return 0
  let dir := args.headD "../crates/dsig-sidecar/circuits"
  IO.FS.createDirAll dir
  for (name, bytes) in artifacts () ++ (← blsKeys ()) do
    IO.FS.writeBinFile (dir ++ "/" ++ name) bytes
    IO.println s!"{name} {bytes.size} fnv1a64 {fnv1a64 bytes}"
  return 0
