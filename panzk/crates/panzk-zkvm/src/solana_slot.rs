//! One receipt per Solana slot (prototype): the slot's shared fields and its four proofs
//! as one object, and one receiver that derives every proof's public input from those fields.
//!
//! The shared fields ([`SlotReceipt::shared`]) are the certificate, the opening of the certified
//! BlockId (`Solana.AlpenglowBlock.Witness`) and the block's entries with their transactions'
//! bytes, laid out as `slot-receive`'s input (`panzk/lean/SlotReceiveMain.lean`). The proofs are
//! the epoch's key table and the certificate on it (`dsig_sidecar::bls12381`), the Ed25519
//! signatures in batches (`dsig_sidecar::ed25519`, Lean `Dsig.Sidecar.Link.public_verifyStrict`),
//! and the bank step with tree openings (`Solana.OpenStep.stepCircuit_step`).
//!
//! [`Receiver::receive`] runs the Lean receiver `Solana.SlotReceipt.receive` compiled, as the child
//! process `slot-receive`, on what the receiver holds ([`Held`]) and the shared fields. It returns
//! the target (Votor's receiver with the opening computed and the BLS check asking for the
//! certificate's own aggregate), the block's proof of history recomputed from the held parent's
//! last blockhash and required to end at the opened last blockhash, and every proof's public
//! input ([`Statement`]). The Rust then checks each proof on exactly those: the epoch proof on the
//! schedule's ranked keys, the certificate proof on the bits, signature and its own `H` of the
//! notarize payload, each signature batch on the signers, signatures and challenges of the block's
//! transactions, the bank step on `parent ‖ LE64 count ‖ last` and the opened bank hash. So the
//! bank step's output is the certified bank hash and the signatures verified are the ones the
//! block's proof of history mixes in.
//!
//! What acceptance gives is proved of the Lean receiver: `Solana.SlotReceipt.receive_sound` (with
//! the certificate's and the bank step's statements: Votor's receiver with `blsVerify` accepts the
//! certificate, the bank step is a one-block chain from the held parent ending at the certified bank
//! hash, the entries give its last blockhash and signature count), `receive_signatures` (with the
//! batches' statements: every signature of every entry satisfies `verify_strict`), and
//! `SolanaLift.Consensus.Finality.slot_is_execution`. What is not yet the end state: the Rust trusts
//! `slot-receive`'s output and its decoding of the bytes (a process boundary, not a linked receiver),
//! and the proofs have no wire codec here (their bytes are their `byte_len`; the shared fields are
//! serialized whole).
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Instant;

use dsig_binfield::BinTarget;
use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::CircleP256Profile;
use dsig_sidecar::bls12381::witness::pairing_copy;
use dsig_sidecar::bls12381::{
    BlsCertificate, BlsCertificateProof, BlsCertificatePublic, BlsEpoch, G2Coords, cert_copies, g2_from_uncompressed,
};
use dsig_sidecar::ed25519;
use dsig_sidecar::fields::{Fp25519, FpBls381};
use dsig_sidecar::sidecar::{Sidecar, SidecarProof};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitTransparentProof, prove_slab_circuit_transparent, verify_slab_circuit_transparent,
};

/// The bank step's proof context.
pub const CONTEXT: &[u8] = b"panzk-zkvm/solana_slot";
const DST_POP: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";
const PROFILE: CircleP256Profile = CircleP256Profile::Everyday80;

/// The receiver's own `H = hash_to_curve(m, DST_POP)` (RFC 9380).
pub fn hash_to_g2(msg: &[u8]) -> G2Coords {
    let mut p = blst::blst_p2::default();
    let mut a = blst::blst_p2_affine::default();
    let mut ser = [0u8; 192];
    // SAFETY: blst writes into the three locals and reads `msg` and `DST_POP` within their lengths.
    unsafe {
        blst::blst_hash_to_g2(&mut p, msg.as_ptr(), msg.len(), DST_POP.as_ptr(), DST_POP.len(), core::ptr::null(), 0);
        blst::blst_p2_to_affine(&mut a, &p);
        blst::blst_p2_affine_serialize(ser.as_mut_ptr(), &a);
    }
    g2_from_uncompressed(&ser).expect("blst's affine output decodes")
}

/// The words a `solana-consensus-emit` vector places (`SolanaLift.Consensus.Emit`, "Vector
/// format"), their values, and the bytes after it: little-endian `u64`s, runs of `count, first
/// word, count values` until a zero count.
pub fn placed(bytes: &[u8]) -> (Vec<usize>, Vec<u64>, &[u8]) {
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let (mut index, mut values, mut at) = (Vec::new(), Vec::new(), 0);
    loop {
        let count = word(at) as usize;
        at += 8;
        if count == 0 {
            return (index, values, &bytes[at..]);
        }
        let first = word(at) as usize;
        for k in 0..count {
            index.push(first + k);
            values.push(word(at + 8 + 8 * k));
        }
        at += 8 + 8 * count;
    }
}

/// The transactions of a block in `SVMWIRE1` form (`consensus/solcap/src/blockctx.rs` `wire`):
/// each transaction's bytes, in block order.
pub fn wire_transactions(b: &[u8]) -> Result<Vec<&[u8]>, String> {
    if b.get(..8) != Some(b"SVMWIRE1") {
        return Err("not SVMWIRE1".into());
    }
    let (mut o, mut out) = (8, Vec::new());
    while o < b.len() {
        let n = u16::from_le_bytes([b[o], *b.get(o + 1).ok_or("truncated length")?]) as usize;
        out.push(b.get(o + 2..o + 2 + n).ok_or("truncated transaction")?);
        o += 2 + n;
    }
    Ok(out)
}

/// The offset and count of the stake rows of a `SOLCAP01` sidecar (121 bytes each).
fn solcap_rows_at(b: &[u8]) -> Option<(usize, usize)> {
    if b.get(..8)? != b"SOLCAP01" {
        return None;
    }
    let le = |o: usize, n: usize| -> Option<usize> { Some(b.get(o..o + n)?.iter().rev().fold(0, |a, &x| a << 8 | x as usize)) };
    let mut o = 8 + 8 + 32 + 1;
    o += if *b.get(o)? == 1 { 2049 } else { 1 };
    o += if *b.get(o)? == 1 { 9 } else { 1 };
    if *b.get(o)? != 1 {
        return None;
    }
    o += 1 + 8;
    for _ in 0..2 {
        o += if *b.get(o)? == 1 { 13 + 2 * le(o + 9, 4)? } else { 1 };
    }
    let n = le(o, 4)?;
    (b.len() == o + 4 + 121 * n).then_some((o + 4, n))
}

/// What the receiver holds: the epoch's schedule (shred version, epoch width and number, and the
/// epoch's stake rows, from which `Solana.SlotReceipt.admitted` takes the voters) and the parent
/// bank's hash and last blockhash. A chain of receipts holds the previous receipt's
/// [`Statement::bank`] and [`Statement::last`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub version: u64,
    pub width: u64,
    pub epoch: u64,
    /// `SOLCAP01` stake rows, 121 bytes each.
    pub rows: Vec<u8>,
    pub parent: [u8; 32],
    pub parent_last: [u8; 32],
}

impl Held {
    /// The held state from an epoch's `SOLCAP01` sidecar (its stake rows), the shred version, the
    /// certified slot (for its epoch, 432,000 slots wide) and the parent checkpoint.
    pub fn new(solcap: &[u8], version: u64, slot: u64, parent: [u8; 32], parent_last: [u8; 32]) -> Result<Self, String> {
        let (at, n) = solcap_rows_at(solcap).ok_or("not a SOLCAP01 sidecar with stake rows")?;
        Ok(Held { version, width: 432_000, epoch: slot / 432_000, rows: solcap[at..at + 121 * n].to_vec(), parent, parent_last })
    }

    /// `slot-receive`'s input before the shared fields.
    fn lean_prefix(&self) -> Vec<u8> {
        let mut o = b"SLOTRCV1".to_vec();
        for v in [0, self.version, self.width, self.epoch, 0] {
            o.extend_from_slice(&v.to_le_bytes());
        }
        o.extend_from_slice(&((self.rows.len() / 121) as u32).to_le_bytes());
        o.extend_from_slice(&self.rows);
        o.extend_from_slice(&self.parent);
        o.extend_from_slice(&self.parent_last);
        o
    }

    pub fn byte_len(&self) -> usize {
        self.lean_prefix().len()
    }
}

/// Lowercase hex to bytes.
fn unhex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err(format!("odd hex length {}", s.len()));
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|e| e.to_string())).collect()
}

/// The quoted strings and the bare numbers of a JSON text after `key`, up to the bracket that
/// closes the value's array.
fn json_array<'a>(json: &'a str, key: &str) -> Result<Vec<&'a str>, String> {
    let at = json.find(&format!("\"{key}\"")).ok_or(format!("no {key}"))? + key.len() + 2;
    let rest = &json[at..];
    let open = rest.find('[').ok_or(format!("{key} is not an array"))?;
    let (mut depth, mut out, mut i) = (0i32, Vec::new(), open);
    let b = rest.as_bytes();
    while i < b.len() {
        match b[i] {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Ok(out);
                }
            }
            b'"' => {
                let end = rest[i + 1..].find('"').ok_or("unterminated string")? + i + 1;
                out.push(&rest[i + 1..end]);
                i = end;
            }
            c if c.is_ascii_digit() => {
                let end = rest[i..].find(|c: char| !c.is_ascii_digit()).map_or(rest.len(), |e| e + i);
                out.push(&rest[i..end]);
                i = end - 1;
            }
            _ => {}
        }
        i += 1;
    }
    Err(format!("{key} does not close"))
}

/// The receipt's shared fields in `slot-receive`'s layout from the captured data: the fast
/// certificate (`FastCertificate`, inclusion bits padded to the epoch's `ranks`), the opening
/// `solcap opening` wrote, the block's `SOLENT01` entries and its `SVMWIRE1` transactions.
pub fn shared_from_capture(
    cert: &dsig_sidecar::bls12381::alpenglow::FastCertificate,
    opening_json: &str,
    entries: &[u8],
    wire: &[u8],
) -> Result<Vec<u8>, String> {
    let mut o = Vec::new();
    o.extend_from_slice(&cert.slot.to_le_bytes());
    o.extend_from_slice(&cert.block_id);
    o.extend_from_slice(&(cert.bits.len() as u32).to_le_bytes());
    o.extend(cert.bits.iter().map(|&b| b as u8));
    o.extend_from_slice(&cert.sig);
    o.push(0);
    let parent = json_array(opening_json, "parent")?;
    let [parent_slot, parent_id] = parent[..] else { return Err("parent is not a slot and a BlockId".into()) };
    o.extend_from_slice(&parent_slot.parse::<u64>().map_err(|e| e.to_string())?.to_le_bytes());
    o.extend_from_slice(&unhex(parent_id)?);
    let prefix = json_array(opening_json, "prefix")?;
    o.extend_from_slice(&(prefix.len() as u32).to_le_bytes());
    for r in prefix {
        o.extend_from_slice(&unhex(r)?);
    }
    let shreds = json_array(opening_json, "shreds")?;
    if shreds.len() != 15 {
        return Err("the opening does not hold five shreds".into());
    }
    for s in shreds.chunks(3) {
        let body = unhex(s[1])?;
        o.extend_from_slice(&unhex(s[0])?);
        o.extend_from_slice(&(body.len() as u32).to_le_bytes());
        o.extend_from_slice(&body);
        o.extend_from_slice(&unhex(s[2])?);
    }
    if entries.get(..8) != Some(b"SOLENT01") {
        return Err("not SOLENT01".into());
    }
    let txs = wire_transactions(wire)?;
    let n = u32::from_le_bytes(entries[8..12].try_into().unwrap()) as usize;
    if entries.len() != 12 + 44 * n {
        return Err("SOLENT01 length".into());
    }
    o.extend_from_slice(&(n as u32).to_le_bytes());
    let mut k = 0;
    for e in entries[12..].chunks_exact(44) {
        o.extend_from_slice(&e[..40]);
        let c = u32::from_le_bytes(e[40..44].try_into().unwrap()) as usize;
        o.extend_from_slice(&e[40..44]);
        for t in txs.get(k..k + c).ok_or("the entries count more transactions than the wire holds")? {
            o.extend_from_slice(&(t.len() as u16).to_le_bytes());
            o.extend_from_slice(t);
        }
        k += c;
    }
    if k != txs.len() {
        return Err("the wire holds transactions no entry counts".into());
    }
    Ok(o)
}

/// What `Solana.SlotReceipt.receive` returns: the target and every proof's public input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub slot: u64,
    pub block: [u8; 32],
    /// The certified bank hash and last blockhash, which a next receipt's receiver holds.
    pub bank: [u8; 32],
    pub last: [u8; 32],
    pub nanos: u64,
    /// The certificate proof's message, the epoch proof's keys, the certificate proof's inclusion
    /// bits and signature.
    pub payload: Vec<u8>,
    pub keys: Vec<[u8; 48]>,
    pub bits: Vec<bool>,
    pub sig: [u8; 96],
    pub signatures: u64,
    /// The bank step's public words.
    pub pub_io: Vec<u64>,
    /// The signature batch: signer, signature, message.
    pub items: Vec<([u8; 32], [u8; 64], Vec<u8>)>,
}

impl Statement {
    fn decode(b: &[u8]) -> Result<Self, String> {
        let mut at = 0usize;
        let mut take = |n: usize| -> Result<&[u8], String> {
            let s = b.get(at..at + n).ok_or("statement truncated")?;
            at += n;
            Ok(s)
        };
        if take(8)? != b"SLOTSTM1" {
            return Err("not SLOTSTM1".into());
        }
        if take(1)? != [1] {
            return Err(format!("slot-receive: {}", String::from_utf8_lossy(&b[9..])));
        }
        let u = |s: &[u8]| s.iter().rev().fold(0u64, |a, &x| a << 8 | x as u64);
        let a32 = |s: &[u8]| -> [u8; 32] { s.try_into().unwrap() };
        let _network = u(take(8)?);
        let _version = u(take(8)?);
        let slot = u(take(8)?);
        let block = a32(take(32)?);
        let bank = a32(take(32)?);
        let last = a32(take(32)?);
        let nanos = u(take(8)?);
        let n = u(take(4)?) as usize;
        let payload = take(n)?.to_vec();
        let n = u(take(4)?) as usize;
        let keys = (0..n).map(|_| take(48).map(|k| k.try_into().unwrap())).collect::<Result<_, _>>()?;
        let n = u(take(4)?) as usize;
        let bits = take(n)?.iter().map(|&x| x == 1).collect();
        let sig = take(96)?.try_into().unwrap();
        let signatures = u(take(8)?);
        let n = u(take(4)?) as usize;
        let pub_io = (0..n).map(|_| take(8).map(u)).collect::<Result<_, _>>()?;
        let n = u(take(4)?) as usize;
        let mut items = Vec::with_capacity(n);
        for _ in 0..n {
            let key = a32(take(32)?);
            let sig: [u8; 64] = take(64)?.try_into().unwrap();
            let m = u(take(4)?) as usize;
            items.push((key, sig, take(m)?.to_vec()));
        }
        Ok(Statement { slot, block, bank, last, nanos, payload, keys, bits, sig, signatures, pub_io, items })
    }
}

/// Run `slot-receive` (the compiled `Solana.SlotReceipt.receive`) at `bin` on `held` and `shared`.
pub fn lean_receive(bin: &Path, held: &Held, shared: &[u8]) -> Result<Statement, String> {
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{}: {e}", bin.display()))?;
    let mut input = held.lean_prefix();
    input.extend_from_slice(shared);
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(&input));
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    writer.join().unwrap().map_err(|e| e.to_string())?;
    Statement::decode(&out.stdout)
}

/// The four proofs of a slot.
#[derive(Clone, Debug)]
pub struct SlotProofs {
    pub epoch: SidecarProof<FpBls381>,
    pub cert: BlsCertificateProof<FpBls381>,
    pub sigs: Vec<SidecarProof<Fp25519>>,
    pub bank: SlabCircuitTransparentProof,
}

/// One slot's receipt: its shared fields and its proofs.
#[derive(Clone, Debug)]
pub struct SlotReceipt {
    pub shared: Vec<u8>,
    pub proofs: SlotProofs,
}

/// The signature batches of `n` signatures: the fewest equal batches the prover accepts.
pub fn batch_sizes(n: usize) -> Vec<usize> {
    let mut parts = 1;
    while ed25519::batch::<Fp25519>(n.div_ceil(parts), PROFILE, Destination::Offchain).is_err() {
        parts += 1;
        assert!(parts <= n, "no batch size the prover accepts");
    }
    let per = n.div_ceil(parts);
    (0..n).step_by(per).map(|s| per.min(n - s)).collect()
}

/// The bytes of a receipt by part.
#[derive(Clone, Copy, Debug, Default)]
pub struct Bytes {
    pub certificate_and_opening: usize,
    pub entries: usize,
    pub epoch: usize,
    pub certificate: usize,
    pub signatures: usize,
    pub bank: usize,
}

impl Bytes {
    pub fn total(&self) -> usize {
        self.certificate_and_opening + self.entries + self.epoch + self.certificate + self.signatures + self.bank
    }
}

/// The receiver of a slot's receipts: what it holds, its proof layouts, the slot's bank key and
/// the path of `slot-receive`.
pub struct Receiver {
    pub held: Held,
    epoch: BlsEpoch,
    cert: BlsCertificate,
    bank: LoadedSlabCircuit,
    lean: std::path::PathBuf,
}

/// A receive's wall ms by part.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReceiveMs {
    /// `slot-receive`: Votor's receiver, the opening and the block's proof of history.
    pub lean: f64,
    pub epoch: f64,
    /// `H` and the certificate's two proofs.
    pub certificate: f64,
    /// The challenges `k = SHA-512(R ‖ A ‖ M) mod L` and the batches.
    pub signatures: f64,
    pub bank: f64,
    /// The signature batches' layouts, built for the receipt's count.
    pub setup: f64,
}

impl ReceiveMs {
    pub fn total(&self) -> f64 {
        self.lean + self.epoch + self.certificate + self.signatures + self.bank
    }
}

impl Receiver {
    /// A receiver holding `held`, the epoch's `ranks` voters' layouts, the slot's bank key (its
    /// `SLCL` bytes) and `slot-receive` at `lean`.
    pub fn new(held: Held, ranks: usize, bank_slcl: &[u8], lean: &Path) -> Result<Self, String> {
        Ok(Receiver {
            held,
            epoch: BlsEpoch::new::<FpBls381>(ranks, PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}"))?,
            cert: BlsCertificate::new::<FpBls381>(ranks, PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}"))?,
            bank: LoadedSlabCircuit::from_slcl_bytes(bank_slcl).map_err(|e| format!("{e:?}"))?,
            lean: lean.to_path_buf(),
        })
    }

    /// Receive `r`: the Lean receiver on the shared fields, then every proof on the public input
    /// it returns. On success the statement, of which `bank` and `last` are the next receiver's
    /// parent, the receive's time by part and the receipt's bytes by part.
    pub fn receive(&self, r: &SlotReceipt) -> Result<(Statement, ReceiveMs, Bytes), String> {
        let mut ms = ReceiveMs::default();
        let t = Instant::now();
        let st = lean_receive(&self.lean, &self.held, &r.shared)?;
        ms.lean = t.elapsed().as_secs_f64() * 1e3;

        let t = Instant::now();
        let table = self.epoch.verify(&st.keys, &r.proofs.epoch).map_err(|e| format!("epoch: {e:?}"))?;
        ms.epoch = t.elapsed().as_secs_f64() * 1e3;

        let t = Instant::now();
        let public = BlsCertificatePublic { bits: st.bits.clone(), sig: st.sig, h: hash_to_g2(&st.payload) };
        self.cert.verify(&table, &public, &r.proofs.cert).map_err(|e| format!("certificate: {e:?}"))?;
        ms.certificate = t.elapsed().as_secs_f64() * 1e3;

        let t = Instant::now();
        let sizes = batch_sizes(st.items.len());
        let batches: Vec<Sidecar<Fp25519>> = sizes
            .iter()
            .map(|&k| ed25519::batch::<Fp25519>(k, PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}")))
            .collect::<Result<_, _>>()?;
        ms.setup = t.elapsed().as_secs_f64() * 1e3;
        if batches.len() != r.proofs.sigs.len() {
            return Err("signature batch count".into());
        }
        let t = Instant::now();
        let mut start = 0;
        for ((sc, proof), &k) in batches.iter().zip(&r.proofs.sigs).zip(&sizes) {
            let items: Vec<([u8; 32], [u8; 64], [u8; 32])> = st.items[start..start + k]
                .iter()
                .map(|(key, sig, msg)| (*key, *sig, ed25519::challenge(key, sig, msg)))
                .collect();
            ed25519::verify_batch(sc, &items, proof).map_err(|e| format!("signatures: {e:?}"))?;
            start += k;
        }
        ms.signatures = t.elapsed().as_secs_f64() * 1e3;

        let t = Instant::now();
        verify_slab_circuit_transparent(&self.bank, &st.pub_io, CONTEXT, BinTarget::Everyday80, Destination::Offchain, &r.proofs.bank)
            .map_err(|e| format!("bank: {e:?}"))?;
        ms.bank = t.elapsed().as_secs_f64() * 1e3;
        let entries_at = shared_entries_at(&r.shared).ok_or("shared fields")?;
        let bytes = Bytes {
            certificate_and_opening: entries_at,
            entries: r.shared.len() - entries_at,
            epoch: r.proofs.epoch.byte_len(&self.epoch.keys),
            certificate: r.proofs.cert.byte_len(&self.cert),
            signatures: batches.iter().zip(&r.proofs.sigs).map(|(sc, p)| p.byte_len(sc)).sum(),
            bank: r.proofs.bank.byte_len(),
        };
        Ok((st, ms, bytes))
    }
}

/// Where the entries begin in a receipt's shared fields.
fn shared_entries_at(s: &[u8]) -> Option<usize> {
    let le = |o: usize, n: usize| -> Option<usize> { Some(s.get(o..o + n)?.iter().rev().fold(0, |a, &x| a << 8 | x as usize)) };
    let mut o = 8 + 32;
    o += 4 + le(o, 4)? + 96 + 1;
    o += 8 + 32;
    o += 4 + 20 * le(o, 4)?;
    for _ in 0..5 {
        o += 24;
        o += 4 + le(o, 4)?;
        o += 32 + 120;
    }
    Some(o)
}

/// A slot's prover: the epoch's key copies, the certificate's bits, signature and `H`, the
/// block's signatures (signer, signature, message) and the bank step's key, vector values and run
/// order. Each proof computes its input vectors and witness again, as a prover pays every slot.
pub struct Prover {
    pub epoch: BlsEpoch,
    pub cert: BlsCertificate,
    pub key_copies: Vec<Vec<FpBls381>>,
    pub cert_bits: Vec<bool>,
    pub cert_sig: [u8; 96],
    pub cert_h: G2Coords,
    pub sigs: Vec<(Sidecar<Fp25519>, Vec<([u8; 32], [u8; 64], Vec<u8>)>)>,
    pub bank: LoadedSlabCircuit,
    pub bank_values: Vec<u64>,
    pub bank_slrn: Vec<u8>,
}

/// A prove's wall ms by part: epoch, certificate witnesses and proof, Ed25519 witnesses, Ed25519
/// proofs, bank witness, bank proof.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProveMs(pub [f64; 7]);

impl ProveMs {
    pub const NAMES: [&'static str; 7] =
        ["epoch table", "certificate witnesses", "certificate", "Ed25519 witnesses", "Ed25519", "bank witness", "bank step"];
}

impl Prover {
    /// The signatures of `wire`'s transactions in block order: signer, signature, signed message
    /// (the prover's reading; the receiver's is the Lean `parse`'s).
    pub fn wire_signatures(wire: &[u8]) -> Result<Vec<([u8; 32], [u8; 64], Vec<u8>)>, String> {
        let mut out = Vec::new();
        for t in wire_transactions(wire)? {
            let short_vec = |i: usize| -> (usize, usize) {
                let (mut v, mut j) = (0usize, i);
                for shift in [0, 7, 14] {
                    let b = t[j] as usize;
                    j += 1;
                    v |= (b & 0x7f) << shift;
                    if b < 0x80 {
                        break;
                    }
                }
                (v, j)
            };
            let key = |at: usize| -> [u8; 32] { t[at..at + 32].try_into().unwrap() };
            let sig = |at: usize| -> [u8; 64] { t[at..at + 64].try_into().unwrap() };
            if t[0] == 0x81 {
                let nsig = t[1] as usize;
                let m = t.len() - 64 * nsig;
                out.extend((0..nsig).map(|j| (key(42 + 32 * j), sig(m + 64 * j), t[..m].to_vec())));
            } else {
                let (nsig, p) = short_vec(0);
                let m = p + 64 * nsig;
                let h = if t[m] == 0x80 { m + 1 } else { m };
                let (_, q) = short_vec(h + 3);
                out.extend((0..nsig).map(|j| (key(q + 32 * j), sig(p + 64 * j), t[m..].to_vec())));
            }
        }
        Ok(out)
    }

    /// Prove a slot whose shared fields are `shared`.
    pub fn prove(&self, shared: Vec<u8>, rng: &mut XofRng) -> Result<(SlotReceipt, ProveMs), String> {
        let mut ms = [0.0; 7];
        let e = |e: dsig_sidecar::sidecar::SidecarError| format!("{e:?}");
        let t = Instant::now();
        let (_, epoch, table) = self.epoch.prove::<FpBls381>(&self.key_copies, rng).map_err(e)?;
        ms[0] = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let (copies, end) = cert_copies(&self.key_copies, &self.cert_bits);
        let pairing = pairing_copy(&self.cert_sig, &self.cert_h, &[end[1], end[2]]).ok_or("the signature does not decode")?;
        ms[1] = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let (_, cert) = self.cert.prove::<FpBls381>(&table, &copies, &pairing, rng).map_err(e)?;
        ms[2] = t.elapsed().as_secs_f64() * 1e3;
        let mut sigs = Vec::new();
        for (sc, items) in &self.sigs {
            let t = Instant::now();
            let copies: Vec<Vec<Fp25519>> = items.iter().map(|(k, s, m)| ed25519::witness(k, s, m)).collect();
            ms[3] += t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            sigs.push(sc.prove::<Fp25519>(&copies, rng).map_err(e)?.1);
            ms[4] += t.elapsed().as_secs_f64() * 1e3;
        }
        let t = Instant::now();
        let witness = self.bank.run(&self.bank_slrn, &self.bank_values).map_err(|e| format!("{e:?}"))?;
        let io: Vec<u64> = self.bank.pub_io_words().iter().map(|&i| witness[i]).collect();
        ms[5] = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let bank = prove_slab_circuit_transparent(&self.bank, &io, &witness, CONTEXT, BinTarget::Everyday80, Destination::Offchain, rng)
            .map_err(|e| format!("{e:?}"))?;
        ms[6] = t.elapsed().as_secs_f64() * 1e3;
        Ok((SlotReceipt { shared, proofs: SlotProofs { epoch, cert, sigs, bank } }, ProveMs(ms)))
    }
}
