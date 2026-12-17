-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean.Data.Json
import Solana.AlpenglowBlock
import Dsig.Sidecar.Bls.CertWitness
import Dsig.Sidecar.Bls.PairingWitness

/-!
# Mainnet Alpenglow certificates received, and their BLS sidecar witnesses

`alpenglow-cert-emit OUT (FOOTER STAKES OPENING CERTIFIED)...` reads, for each certificate of one
epoch `E`:

* a captured block footer (`FOOTER`, `solcap`'s `block-N.footer.json`: bitmaps, rank lists,
  signatures, BlockId, shred version), whose final certificate at its slot `S` it reads as a
  `Votor.Certificate` (`finalCert`: a footer certificate without a `notarize` aggregate is a fast
  one, whose `finalize` aggregate signs the notarize payload);
* that block's `SOLCAP01` sidecar (`STAKES`), for the epoch's stakes from the snapshot: the staked
  vote accounts with node, stake and BLS key, from which `admitted` takes the voters as Agave's
  rank map does. That map is not what `getVoteAccounts` answers during the epoch (stake as it
  activates then, the next map's input): for epoch 1117 that gave 680 voters where the map has 644,
  in another order from rank 16 on, and `blsVerify` rejects the aggregate over them;
* the opening of block `S` at its BlockId (`OPENING`, written by `solcap opening`: the batch
  roots, five data shreds with their paths, the parent), a `Solana.AlpenglowBlock.Witness`;
* block `S`'s own `SOLCAP01` sidecar (`CERTIFIED`), for the bank hash Svm's replay of block `S` is
  checked against (`svm-test mainnet-chain`).

For each it evaluates `Votor.receive (AlpenglowBlock.runChecks w) s [] c ⟨t, 0⟩`, with `s` the
schedule of the admitted voters, `c` the certificate and `t` the target the opening `w` gives at
the certificate's `(S, shred version, BlockId)` (`certificate`): `s` is `Votor.wellFormed`, `S` is
in its epoch, `Votor.quorum` accepts the certificate with the executable specification
`Dsig.Bls12381.blsVerify` on the vote's wire payload (the stake thresholds and every aggregate's
signature), and `w` opens the certified BlockId to the target's bank hash, last blockhash and
producer time. By `AlpenglowBlock.run_finalizes` that is
`(Consensus.alpenglow AlpenglowBlock.opensTarget transition).Finalizes (s, []) (c, ⟨t, 0⟩) S bank`,
what `SolanaLift.Consensus.Finality.finalized_is_execution` asks of a receipt's last bank hash.
It then checks that `bank` is the bank hash of `CERTIFIED`, and that every bitmap decodes
(`Votor.decodeBitmap`) to exactly the footer's rank list and the sidecar's.

It writes into `OUT`:

* `alpenglow_keys_E.wit`: the epoch's key copies (`Dsig.Sidecar.Bls.Key.Witness.epoch`), one per
  ranked voter, the keys of `Consensus.keyTable (Votor.ranks s) bits` for every bitmap
  (`Consensus.keyTable_keys`);
* per aggregate of a certificate, `V` its vote (`notarize`, and `finalize` on the slow path):
  `alpenglow_cert_S_V.wit`, the certificate's copies over the epoch's decoded table with the
  bitmap's bits, chained from the identity (`Dsig.Sidecar.Bls.Cert.Witness.chain`), and
  `alpenglow_pairing_S_V.wit`, the pairing copy on the signature, the chain's end and
  `H = hashToG2 msg dstPop` for `msg` the vote's wire payload (`Votor.Vote.payload`).

These are the copies `Dsig.Sidecar.Bls.Received msg (keyTable (ranks s) bits) sig` speaks of, so a
receiver of their proofs passes `Consensus.circuitChecks`' BLS check of Votor's vote
(`Consensus.received_bls`). Before writing, it checks that the footers give one schedule, that
every key, certificate and pairing copy satisfies its circuit (`checksVanish`), and that each
certificate chain ends at the aggregate of its included keys. It stops at the first failure and
names it.

The schedule's and the target's `network` and the schedule's `anchor` are 0: `ranks`,
`wellFormed`, `quorum`, the payloads and the opening do not read them.
-/

namespace Solana.AlpenglowCertEmit

open Solana.Votor Solana.Consensus Dsig.Sidecar
open Dsig.Sha256 (beBytes beNat)

set_option autoImplicit false

/-- Mainnet slots per epoch (no warmup epochs). -/
def width : Nat := 432000

def b58 : String := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

/-- The integer a base58 string spells (leading `1`s are zero bytes). -/
def base58Nat (s : String) : Except String Nat :=
  s.foldl (fun acc c => do
    let n ← acc
    let some d := b58.toList.idxOf? c | throw s!"{s}: not base58"
    return 58 * n + d) (.ok 0)

def unhex (s : String) : Except String (List UInt8) := do
  unless s.length % 2 == 0 && s.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')) do throw s!"{s}: not hex"
  return Dsig.Bls12381.Vectors.unhex s

def field (j : Lean.Json) (k : String) : Except String Lean.Json :=
  (j.getObjVal? k).mapError fun _ => s!"no field {k}"

/-- The little-endian integer of `n` bytes of `b` at `o`. -/
def le (b : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (b.get! (o + i)).toNat) 0

def slice (b : ByteArray) (o n : Nat) : List UInt8 := (b.extract o (o + n)).toList

/-- A row of the epoch's stakes: vote account, node, stake, compressed BLS key, whether the key
decompresses. -/
structure Row where
  vote : Nat
  node : Nat
  stake : Nat
  key : List UInt8
  keyOk : Bool

/-- The `SOLCAP01` sidecar of a captured block (`consensus/solcap/src/blockctx.rs` `sidecar`): its
slot, its footer's bank hash, the footer certificates' slots and ranks, and the rows of the block's epoch stakes from the
snapshot (`stakes_for(manifest, epoch)`, every staked vote account, by vote account). -/
def solcap (b : ByteArray) : Except String (Nat × List UInt8 × List (Nat × List Nat) × List Row) := do
  unless b.size ≥ 8 && slice b 0 8 == "SOLCAP01".toUTF8.toList do throw "not a SOLCAP01 sidecar"
  let slot := le b 8 8
  let mut o := 8 + 8 + 32 + 1
  -- the lattice hash (2,048 bytes) and the capitalization after the block, each behind a flag
  if b.get! o == 1 then o := o + 2048
  o := o + 1
  if b.get! o == 1 then o := o + 8
  o := o + 1
  unless b.get! o == 1 do throw "the block has no footer"
  o := o + 1 + 8
  let mut certs := #[]
  for _ in [0:2] do
    if b.get! o == 1 then
      let cs := le b (o + 1) 8
      let n := le b (o + 9) 4
      certs := certs.push (cs, (List.range n).map fun i => le b (o + 13 + 2 * i) 2)
      o := o + 13 + 2 * n
    else o := o + 1
  let n := le b o 4
  o := o + 4
  unless b.size == o + 121 * n do throw "the validator rows do not fill the sidecar"
  let rows := (List.range n).map fun i =>
    let r := o + 121 * i
    (⟨beNat (slice b r 32), beNat (slice b (r + 32) 32), le b (r + 64) 8, slice b (r + 72) 48,
      b.get! (r + 120) == 1⟩ : Row)
  return (slot, slice b 16 32, certs.toList, rows)

/-- The epoch's voters as Agave's rank map admits them (`BLSPubkeyToRankMap::new`, Agave 4.5
`runtime/src/epoch_stakes.rs`): staked rows with a BLS key that decompresses, dropping every row
whose key or node another admitted row shares. -/
def admitted (rows : List Row) : List Voter :=
  let ok := rows.filter fun r => 0 < r.stake && r.keyOk && r.key != List.replicate 48 0
  let count {α : Type} [BEq α] (f : Row → α) (x : α) := (ok.filter (f · == x)).length
  (ok.filter fun r => count (·.key) r.key == 1 && count (·.node) r.node == 1).map fun r =>
    ⟨r.vote, r.node, beNat r.key, r.stake⟩

/-- One aggregate of a footer certificate: the bitmap's bytes, the footer's rank list and the
96-byte signature. -/
structure Agg where
  bitmap : List UInt8
  signers : List Nat
  sig : List UInt8

def agg (j : Lean.Json) : Except String Agg := do
  let bitmap ← unhex (← (← field j "bitmap").getStr?)
  let signers ← ((← (← field j "ranks").getArr?).toList.mapM (·.getNat?))
  let sig ← unhex (← (← field j "signature").getStr?)
  unless sig.length == 96 do throw "a signature is not 96 bytes"
  return ⟨bitmap, signers, sig⟩

/-- The footer's final certificate as Votor's: the shred version, the certified slot, its BlockId
(the big-endian integer of its 32 bytes), the aggregate over the notarize payload and, on the slow
path, the aggregate over the finalize payload. A footer certificate with no `notarize` aggregate is
a fast one: its `finalize` aggregate is the FinalizeFast aggregate over the notarize payload
(Agave 4.5 `runtime/src/validated_block_finalization.rs`), Votor's `notar` with no `finalize`. -/
def finalCert (j : Lean.Json) : Except String (Nat × Nat × Nat × Agg × Option Agg) := do
  let version ← (← field j "shred_version").getNat?
  let markers ← (← field j "markers").getArr?
  let some footer := markers.findSome? (fun m => (m.getObjVal? "footer").toOption)
    | throw "no footer marker"
  let cert ← field footer "final_cert"
  let slot ← (← field cert "slot").getNat?
  let block ← base58Nat (← (← field cert "block_id").getStr?)
  let fin ← agg (← field cert "finalize")
  match cert.getObjValD "notarize" with
  | .null => return (version, slot, block, fin, none)
  | n => return (version, slot, block, ← agg n, some fin)

def ok {α : Type} (e : Except String α) : IO α := IO.ofExcept (e.mapError fun m => s!"alpenglow-cert-emit: {m}")

def fail {α : Type} (m : String) : IO α := throw (IO.userError s!"alpenglow-cert-emit: {m}")

def line (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- The opening of a block at its BlockId as `solcap opening` writes it: the parent slot and
BlockId, the roots of the batches before the last three (20 bytes each), and five data shreds, each
its 24 header bytes, its data, and the chained root followed by six 20-byte siblings. -/
def opening (j : Lean.Json) : Except String AlpenglowBlock.Witness := do
  let hex (x : Lean.Json) : Except String (List UInt8) := do unhex (← x.getStr?)
  let #[parentSlot, parent] ← (← field j "parent").getArr? | throw "parent is not a slot and a BlockId"
  let roots ← (← (← field j "prefix").getArr?).toList.mapM hex
  let shreds ← (← (← field j "shreds").getArr?).toList.mapM fun x => do
    let #[h, b, t] ← (← x.getArr?).mapM hex | throw "a shred is not header, data and path"
    unless t.length == 152 do throw "a shred's chained root and path are not 152 bytes"
    return (⟨h, b, t.take 32, (List.range 6).map fun k => (t.drop (32 + 20 * k)).take 20⟩ :
      AlpenglowBlock.Packet)
  let [before, first, stop, tick, last] := shreds | throw "the opening does not hold five shreds"
  return ⟨roots, before, first, stop, tick, last, ← parentSlot.getNat?, ← hex parent⟩

def hexOf (b : List UInt8) : String :=
  String.ofList (b.flatMap fun x => [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

/-- The certificate and pairing copies of one aggregate over the epoch's key copies `ks`, for the
vote `v` and the decoded bits `bits`, checked; the vote's name for the file names. -/
def aggWitnesses (s : Schedule) (ks : Array (Array Dsig.Bls12381.Fp)) (v : Vote) (bits : List Bool)
    (sig : List UInt8) : IO (ByteArray × ByteArray) := do
  let some msg := v.payload | fail "no payload"
  let table := keyTable (ranks s) bits
  let incl := Bls.included table
  let (cs, S) := Bls.Cert.Witness.chain (Bls.Key.Witness.table ks) (table.map (·.2))
  unless cs.size == table.length && cs.all (checksVanish Bls.Cert.circuit) do
    fail "a certificate copy does not satisfy the certificate circuit"
  unless (incl.mapM Dsig.Bls12381.decodeG1).map Dsig.Bls12381.aggregate == some S do
    fail "the certificate's chain does not end at the included keys' aggregate"
  let .aff ax ay := S | fail "the included keys' aggregate is the identity"
  let .aff hx hy := Dsig.Bls12381.hashToG2 msg Dsig.Bls12381.dstPop | fail "H is the identity"
  let some pw := Bls.PairingWitness.witness sig ax ay hx hy | fail "the signature does not decode"
  unless checksVanish Bls.PairingCircuit.circuit pw do
    fail "the pairing copy does not satisfy the pairing circuit"
  return (Bls.Key.Witness.encodeAll cs, encodeWitness pw)

/-- A captured footer's final certificate with its epoch's schedule, received: every bitmap decodes
to the footer's rank list and the sidecar's, and `Votor.receive` with `AlpenglowBlock.runChecks`
of the opening accepts the certificate (the admitted voters are `wellFormed`, the certified slot is
in their epoch, `Votor.quorum` with `blsVerify`, the opening of the certified BlockId) for a
target whose bank hash is the certified block's sidecar's. With it, the signature bytes of the
notarize aggregate and of the finalize aggregate if any. -/
def certificate (footerPath solcapPath openingPath certifiedPath : System.FilePath) :
    IO (Schedule × Certificate × List UInt8 × Option (List UInt8)) := do
  let (version, slot, block, notar, final) ←
    ok (finalCert (← ok (Lean.Json.parse (← IO.FS.readFile footerPath))))
  let (carrier, _, certs, rows) ← ok (solcap (← IO.FS.readBinFile solcapPath))
  let w ← ok (opening (← ok (Lean.Json.parse (← IO.FS.readFile openingPath))))
  let (certified, bank, _, _) ← ok (solcap (← IO.FS.readBinFile certifiedPath))
  let epoch := carrier / width
  unless slot / width == epoch do fail s!"the certified slot {slot} is not in the carrier's epoch {epoch}"
  let vs := admitted rows
  let s : Schedule := ⟨0, version, width, epoch, 0, vs⟩
  unless wellFormed s do fail "the voter table is not wellFormed"
  let decode (a : Agg) : IO Aggregate := do
    let some bits := decodeBitmap (ranks s).length a.bitmap | fail "a bitmap does not decode"
    unless ((List.range bits.length).filter fun i => bits.getD i false) == a.signers do
      fail "a bitmap's ranks are not the footer's rank list"
    return ⟨bits, beNat a.sig⟩
  unless certs.contains (slot, (final.getD notar).signers) do
    fail "the sidecar's finalization certificate is not the footer's"
  let n ← decode notar
  let f ← match final with
    | some a => some <$> decode a
    | none => pure none
  let c : Certificate := ⟨slot, block, n, f⟩
  let some t := AlpenglowBlock.target 0 slot version block w
    | fail s!"the witness does not open slot {slot}'s BlockId to a footer and a final tick"
  unless matchesTarget s c t do fail "the target is not the certificate's in the schedule's epoch"
  let some got := receive (AlpenglowBlock.runChecks w) s [] c ⟨t, 0⟩
    | fail "Votor's quorum check with blsVerify rejects the certificate"
  line s!"block {carrier}: slot {slot} (epoch {epoch}, shred version {version}, \
    {if f.isSome then "slow" else "fast"} path); {rows.length} staked vote accounts, {vs.length} \
    admitted; Votor.receive accepts it with blsVerify and the opening of its BlockId"
  line s!"slot {got.slot} finalized: bank hash {hexOf (beBytes 32 got.bank)}, last blockhash \
    {hexOf (beBytes 32 got.last)}, parent slot {w.parentSlot}, producer time {got.nanos} ns"
  unless certified == slot && bank == beBytes 32 got.bank do
    fail s!"the finalized bank hash is not the bank hash of block {certified}'s sidecar"
  line s!"slot {slot}: that is the bank hash its replay is checked against"
  return (s, c, notar.sig, final.map (·.sig))

/-- Receive each footer's certificate and write the witnesses: the epoch's key copies once, which
every certificate's copies are chained over, and each aggregate's certificate and pairing copies.
The footers' schedules must be one schedule. -/
def emit (dir : System.FilePath) (footers : List (Array System.FilePath)) : IO Unit := do
  let cs ← footers.mapM fun p => certificate p[0]! p[1]! p[2]! p[3]!
  let (s, _) :: _ := cs | fail "no footer"
  unless cs.all (·.1 == s) do fail "the footers' schedules differ"
  let some ks := Bls.Key.Witness.epoch ((keyTable (ranks s) []).map (·.1)) | fail "a key does not decode"
  unless ks.size == (ranks s).length && ks.all (checksVanish Bls.Key.circuit) do
    fail "a key copy does not satisfy the key circuit"
  let mut out := [(s!"alpenglow_keys_{s.epoch}.wit", Bls.Key.Witness.encodeAll ks)]
  for (_, c, nsig, fsig) in cs do
    for (v, a, name, sig) in [(Vote.notarize c.slot c.block s.version, c.notar, "notarize", nsig)] ++
        (match c.finalize, fsig with
          | some fd, some fs => [(Vote.finalize c.slot s.version, fd, "finalize", fs)]
          | _, _ => []) do
      let (cw, pw) ← aggWitnesses s ks v a.bits sig
      line s!"slot {c.slot} {name} aggregate: {(select (ranks s) a.bits).length} of \
        {(ranks s).length} voters, {weight (select (ranks s) a.bits)} of {weight (ranks s)} stake; \
        every copy satisfies its circuit"
      out := out ++ [(s!"alpenglow_cert_{c.slot}_{name}.wit", cw), (s!"alpenglow_pairing_{c.slot}_{name}.wit", pw)]
  IO.FS.createDirAll dir
  for (file, bytes) in out do
    IO.FS.writeBinFile (dir / file) bytes
    line s!"{file} {bytes.size} fnv1a64 {fnv1a64 bytes}"

end Solana.AlpenglowCertEmit

/-- `OUT_DIR`, then per certificate the carrying footer's JSON and `SOLCAP01` sidecar, the certified
block's opening and its `SOLCAP01` sidecar. -/
def groups : List String → Option (List (Array System.FilePath))
  | [] => some []
  | f :: c :: o :: b :: rest => (groups rest).map (#[f, c, o, b] :: ·)
  | _ => none

def main (args : List String) : IO UInt32 := do
  let usage := "usage: alpenglow-cert-emit OUT_DIR (FOOTER.json FOOTER.solcap OPENING.json CERTIFIED.solcap)..."
  let out :: rest := args | IO.eprintln usage; return 2
  let some gs := groups rest | IO.eprintln usage; return 2
  Solana.AlpenglowCertEmit.emit out gs
  return 0
