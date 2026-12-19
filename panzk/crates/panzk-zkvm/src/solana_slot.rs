//! One receipt per Solana slot (prototype): the slot's shared fields and its four proofs
//! as one object with one byte form, and one receiver that derives every proof's public input
//! from those fields.
//!
//! The shared fields ([`SlotReceipt::shared`]) are the certificate, the opening of the certified
//! BlockId (`Solana.AlpenglowBlock.Witness`) and the block's entries with their transactions'
//! bytes, laid out as the Lean receiver reads them (`Solana.SlotReceipt.input`,
//! `panzk/lean/Solana/SlotReceive.lean`). The proofs are the epoch's key table and the
//! certificate on it (`dsig_sidecar::bls12381`), the Ed25519 signatures in batches
//! (`dsig_sidecar::ed25519`, Lean `Dsig.Sidecar.Link.public_verifyStrict`), and the bank step with
//! tree openings (`Solana.OpenStep.stepCircuit_step`). [`SlotReceipt::to_bytes`] is the receipt's
//! byte form (`SLOTRCP1`): every part after its length, each proof in its own wire form at the
//! receiver's layouts.
//!
//! [`Receiver::receive_bytes`] reads the bytes (a receipt that is not exactly one is refused there,
//! before any check), then runs the Lean receiver `Solana.SlotReceipt.receive`, compiled and
//! linked into this crate (feature `lean-native`, [`lean_receive`]), on what the receiver holds
//! ([`Held`]) and the shared fields. It returns the target (Votor's receiver with the opening
//! computed and the BLS check asking for the certificate's own aggregate), the block's proof of
//! history recomputed from the held parent's last blockhash and required to end at the opened last
//! blockhash, and every proof's public input ([`Statement`]). The Rust then checks each proof on
//! exactly those: the epoch proof on the schedule's ranked keys, the certificate proof on the
//! bits, signature and its own `H` of the notarize payload, each signature batch on the signers,
//! signatures and challenges of the block's transactions, the bank step on
//! `parent ‖ LE64 count ‖ last` and the opened bank hash. So the bank step's output is the
//! certified bank hash and the signatures verified are the ones the block's proof of history
//! mixes in.
//!
//! What acceptance gives is proved of the Lean receiver: `Solana.SlotReceipt.receive_sound` (with
//! the certificate's and the bank step's statements: Votor's receiver with `blsVerify` accepts the
//! certificate, the bank step is a one-block chain from the held parent ending at the certified bank
//! hash, the entries give its last blockhash and signature count), `receive_signatures` (with the
//! batches' statements: every signature of every entry satisfies `verify_strict`), and
//! `SolanaLift.Consensus.Finality.slot_is_execution`. No theorem covers the byte forms: the Rust
//! decoding of the receipt and its proofs, the Lean receiver's decoding of its input (`input`) and
//! the Rust decoding of its answer ([`Statement`]).
use std::path::Path;
use std::time::Instant;

use dsig_binfield::BinTarget;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::CircleP256Profile;
use dsig_sidecar::bls12381::witness::pairing_copy;
#[cfg(feature = "lean-native")]
use dsig_sidecar::bls12381::BlsCertificatePublic;
use dsig_sidecar::bls12381::{
    BlsCertificate, BlsCertificateProof, BlsEpoch, G2Coords, cert_copies, g2_from_uncompressed,
};
use dsig_sidecar::ed25519;
use dsig_sidecar::fields::{Fp25519, FpBls381};
use dsig_sidecar::sidecar::{Sidecar, SidecarProof};
#[cfg(feature = "lean-native")]
use dsig_slab::slab_circuit::verify_slab_circuit_transparent;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitTransparentProof, prove_slab_circuit_transparent};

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

    /// The Lean receiver's input before the shared fields (`Solana.SlotReceipt.input`).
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

/// The receipt's shared fields in the Lean receiver's layout from the captured data: the fast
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

#[cfg(feature = "lean-native")]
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
            return Err(format!("the Lean receiver: {}", String::from_utf8_lossy(&b[9..])));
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

/// The compiled Lean receiver, linked (`Solana.SlotReceipt.receiveBytes`, `src/solana_slot/bridge.c`,
/// compiled from `panzk/lean/Solana/SlotReceive.lean` and its imports by `build.rs`): its answer
/// to what `held` holds and the shared fields `shared`.
#[cfg(feature = "lean-native")]
pub fn lean_receive(held: &Held, shared: &[u8]) -> Result<Statement, String> {
    use core::ffi::c_void;
    unsafe extern "C" {
        fn dww_slot_init() -> i32;
        fn dww_slot_run(input: *const u8, n: usize) -> *mut c_void;
        fn dww_slot_len(out: *const c_void) -> usize;
        fn dww_slot_bytes(out: *const c_void) -> *const u8;
        fn dww_slot_free(out: *mut c_void);
    }
    static INIT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    // SAFETY: once per process, before any receive, serialized by the lock.
    if !*INIT.get_or_init(|| unsafe { dww_slot_init() } == 1) {
        return Err("the Lean receiver's modules did not initialize".into());
    }
    let mut input = held.lean_prefix();
    input.extend_from_slice(shared);
    let answer = crate::zolean::lean_ffi::on_lean_thread(|| {
        // SAFETY: `input` outlives the call, which copies it; the answer is a byte array read
        // within its length and freed once, here.
        unsafe {
            let out = dww_slot_run(input.as_ptr(), input.len());
            let bytes = std::slice::from_raw_parts(dww_slot_bytes(out), dww_slot_len(out)).to_vec();
            dww_slot_free(out);
            bytes
        }
    });
    Statement::decode(&answer)
}

/// The four proofs of a slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotProofs {
    pub epoch: SidecarProof<FpBls381>,
    pub cert: BlsCertificateProof<FpBls381>,
    pub sigs: Vec<SidecarProof<Fp25519>>,
    pub bank: SlabCircuitTransparentProof,
}

/// One slot's receipt: its shared fields and its proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotReceipt {
    pub shared: Vec<u8>,
    pub proofs: SlotProofs,
}

/// The tag a receipt's bytes begin with.
const RECEIPT_TAG: &[u8; 8] = b"SLOTRCP1";

impl SlotReceipt {
    /// The receipt's bytes (`SLOTRCP1`, words little-endian): the tag, the block's signature
    /// count, then each part after its length: the shared fields, the epoch proof, the certificate
    /// proofs, the count of signature batches and each batch's proof, the bank step. Each proof is
    /// its own wire form at the layout given (`epoch`, `cert`, `batches`, one per signature proof:
    /// [`batch_layouts`] of the signature count).
    pub fn to_bytes(&self, epoch: &BlsEpoch, cert: &BlsCertificate, batches: &[&Sidecar<Fp25519>]) -> Vec<u8> {
        assert_eq!(batches.len(), self.proofs.sigs.len(), "one layout per signature batch");
        fn part(w: &mut Writer, bytes: &[u8]) {
            w.count(bytes.len());
            w.part(bytes);
        }
        let mut w = Writer::new();
        w.tag(RECEIPT_TAG);
        w.count(batches.iter().map(|b| b.n).sum());
        part(&mut w, &self.shared);
        part(&mut w, &self.proofs.epoch.to_bytes(&epoch.keys));
        part(&mut w, &self.proofs.cert.to_bytes(cert));
        w.count(batches.len());
        for (p, sc) in self.proofs.sigs.iter().zip(batches) {
            part(&mut w, &p.to_bytes(sc));
        }
        part(&mut w, &self.proofs.bank.to_bytes());
        w.finish()
    }

    /// The receipt in `parts`, its proofs decoded at the receiver's layouts (`batches`: one per
    /// signature proof, [`batch_layouts`] of `parts.signatures`). No proof is checked.
    pub fn from_parts(
        parts: &ReceiptParts<'_>,
        epoch: &BlsEpoch,
        cert: &BlsCertificate,
        batches: &[Sidecar<Fp25519>],
    ) -> Result<Self, String> {
        if batches.len() != parts.sigs.len() {
            return Err(format!("receipt: {} signature proofs for {} batches", parts.sigs.len(), batches.len()));
        }
        let proofs = SlotProofs {
            epoch: SidecarProof::from_bytes(parts.epoch, &epoch.keys, true).ok_or("receipt: the epoch proof does not decode")?,
            cert: BlsCertificateProof::from_bytes(parts.cert, cert).ok_or("receipt: the certificate proofs do not decode")?,
            sigs: parts
                .sigs
                .iter()
                .zip(batches)
                .map(|(b, sc)| SidecarProof::from_bytes(b, sc, false))
                .collect::<Option<_>>()
                .ok_or("receipt: a signature proof does not decode")?,
            bank: SlabCircuitTransparentProof::from_bytes(parts.bank).ok_or("receipt: the bank proof does not decode")?,
        };
        Ok(SlotReceipt { shared: parts.shared.to_vec(), proofs })
    }

    /// The inverse of [`Self::to_bytes`]: the receipt and its signature batches' layouts.
    pub fn from_bytes(
        bytes: &[u8],
        epoch: &BlsEpoch,
        cert: &BlsCertificate,
    ) -> Result<(Self, Vec<Sidecar<Fp25519>>), String> {
        let parts = ReceiptParts::read(bytes)?;
        let batches = batch_layouts(parts.signatures)?;
        Ok((Self::from_parts(&parts, epoch, cert, &batches)?, batches))
    }
}

/// A receipt's bytes read into its parts ([`SlotReceipt::to_bytes`]): the tag, every length and
/// the end checked, nothing decoded.
#[derive(Clone, Debug)]
pub struct ReceiptParts<'a> {
    pub signatures: usize,
    pub shared: &'a [u8],
    pub epoch: &'a [u8],
    pub cert: &'a [u8],
    pub sigs: Vec<&'a [u8]>,
    pub bank: &'a [u8],
}

impl<'a> ReceiptParts<'a> {
    pub fn read(bytes: &'a [u8]) -> Result<Self, String> {
        fn part<'a>(r: &mut Reader<'a>, what: &str) -> Result<&'a [u8], String> {
            let n = r.count_within(usize::MAX, 1).ok_or(format!("receipt: the {what}'s length passes the end"))?;
            r.part(n).ok_or(format!("receipt: the {what} passes the end"))
        }
        let mut r = Reader::new(bytes);
        r.tag(RECEIPT_TAG).ok_or("receipt: not SLOTRCP1")?;
        let signatures = r.count().ok_or("receipt: no signature count")?;
        let shared = part(&mut r, "shared fields")?;
        let epoch = part(&mut r, "epoch proof")?;
        let cert = part(&mut r, "certificate proofs")?;
        let n = r.count_within(usize::MAX, COUNT_BYTES).ok_or("receipt: the signature batch count passes the end")?;
        let sigs = (0..n).map(|_| part(&mut r, "signature proof")).collect::<Result<_, _>>()?;
        let bank = part(&mut r, "bank proof")?;
        r.finish().ok_or("receipt: bytes after the bank proof")?;
        Ok(ReceiptParts { signatures, shared, epoch, cert, sigs, bank })
    }

    /// The bytes by part of the `total` bytes these were read from.
    pub fn bytes(&self, total: usize) -> Result<Bytes, String> {
        let entries_at = shared_entries_at(self.shared).filter(|&e| e <= self.shared.len()).ok_or("shared fields")?;
        let b = Bytes {
            frame: 0,
            certificate_and_opening: entries_at,
            entries: self.shared.len() - entries_at,
            epoch: self.epoch.len(),
            certificate: self.cert.len(),
            signatures: self.sigs.iter().map(|s| s.len()).sum(),
            bank: self.bank.len(),
        };
        Ok(Bytes { frame: total - b.total(), ..b })
    }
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

/// The layouts of the signature batches of `n` signatures ([`batch_sizes`]).
pub fn batch_layouts(n: usize) -> Result<Vec<Sidecar<Fp25519>>, String> {
    batch_sizes(n)
        .into_iter()
        .map(|k| ed25519::batch::<Fp25519>(k, PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}")))
        .collect()
}

/// The bytes of a receipt by part: `frame` is the tag and the count and length words.
#[derive(Clone, Copy, Debug, Default)]
pub struct Bytes {
    pub frame: usize,
    pub certificate_and_opening: usize,
    pub entries: usize,
    pub epoch: usize,
    pub certificate: usize,
    pub signatures: usize,
    pub bank: usize,
}

impl Bytes {
    pub fn total(&self) -> usize {
        self.frame + self.certificate_and_opening + self.entries + self.epoch + self.certificate + self.signatures + self.bank
    }
}

/// The receiver of a slot's receipts: what it holds, its proof layouts and the slot's bank key.
#[cfg(feature = "lean-native")]
pub struct Receiver {
    pub held: Held,
    epoch: BlsEpoch,
    cert: BlsCertificate,
    bank: LoadedSlabCircuit,
}

/// A receive's wall ms by part.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReceiveMs {
    /// Reading the receipt's parts and decoding its proofs.
    pub decode: f64,
    /// The Lean receiver: the receiver's bytes read, Votor's receiver, the opening and the
    /// block's proof of history.
    pub lean: f64,
    pub epoch: f64,
    /// `H` and the certificate's two proofs.
    pub certificate: f64,
    /// The challenges `k = SHA-512(R ‖ A ‖ M) mod L` and the batches.
    pub signatures: f64,
    pub bank: f64,
    /// The signature batches' layouts, built for the receipt's count.
    pub setup: f64,
    /// User-mode instructions of each part, in the order above (Linux; 0 elsewhere).
    pub instructions: [u64; 7],
}

impl ReceiveMs {
    /// Every part but `setup`, which a receiver holding the layouts for the count would not pay.
    pub fn total(&self) -> f64 {
        self.decode + self.lean + self.epoch + self.certificate + self.signatures + self.bank
    }
}

#[cfg(feature = "lean-native")]
impl Receiver {
    /// A receiver holding `held`, the epoch's `ranks` voters' layouts and the slot's bank key (its
    /// `SLCL` bytes).
    pub fn new(held: Held, ranks: usize, bank_slcl: &[u8]) -> Result<Self, String> {
        Ok(Receiver {
            held,
            epoch: BlsEpoch::new::<FpBls381>(ranks, PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}"))?,
            cert: BlsCertificate::new::<FpBls381>(ranks, PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}"))?,
            bank: LoadedSlabCircuit::from_slcl_bytes(bank_slcl).map_err(|e| format!("{e:?}"))?,
        })
    }

    /// Receive the receipt `receipt` ([`SlotReceipt::to_bytes`]): its parts read and its proofs
    /// decoded at the receiver's layouts (a receipt whose bytes are not exactly one receipt is
    /// refused here, before any check), the Lean receiver on the shared fields, then every proof
    /// on the public input it returns. On success the statement, of which `bank` and `last` are
    /// the next receiver's parent, the receive's time by part and the receipt's bytes by part.
    pub fn receive_bytes(&self, receipt: &[u8]) -> Result<(Statement, ReceiveMs, Bytes), String> {
        let mut ms = ReceiveMs::default();
        let mut lap = Lap::start();
        let parts = ReceiptParts::read(receipt)?;
        let bytes = parts.bytes(receipt.len())?;
        let read = lap.next();
        let batches = batch_layouts(parts.signatures)?;
        (ms.setup, ms.instructions[6]) = lap.next();
        let r = SlotReceipt::from_parts(&parts, &self.epoch, &self.cert, &batches)?;
        let decode = lap.next();
        (ms.decode, ms.instructions[0]) = (read.0 + decode.0, read.1 + decode.1);

        let st = lean_receive(&self.held, &r.shared)?;
        (ms.lean, ms.instructions[1]) = lap.next();
        if st.items.len() != parts.signatures {
            return Err(format!("the receipt counts {} signatures, the block {}", parts.signatures, st.items.len()));
        }

        let table = self.epoch.verify(&st.keys, &r.proofs.epoch).map_err(|e| format!("epoch: {e:?}"))?;
        (ms.epoch, ms.instructions[2]) = lap.next();

        let public = BlsCertificatePublic { bits: st.bits.clone(), sig: st.sig, h: hash_to_g2(&st.payload) };
        self.cert.verify(&table, &public, &r.proofs.cert).map_err(|e| format!("certificate: {e:?}"))?;
        (ms.certificate, ms.instructions[3]) = lap.next();

        let mut start = 0;
        for (sc, proof) in batches.iter().zip(&r.proofs.sigs) {
            let k = sc.n;
            let items: Vec<([u8; 32], [u8; 64], [u8; 32])> = st.items[start..start + k]
                .iter()
                .map(|(key, sig, msg)| (*key, *sig, ed25519::challenge(key, sig, msg)))
                .collect();
            ed25519::verify_batch(sc, &items, proof).map_err(|e| format!("signatures: {e:?}"))?;
            start += k;
        }
        (ms.signatures, ms.instructions[4]) = lap.next();

        verify_slab_circuit_transparent(&self.bank, &st.pub_io, CONTEXT, BinTarget::Everyday80, Destination::Offchain, &r.proofs.bank)
            .map_err(|e| format!("bank: {e:?}"))?;
        (ms.bank, ms.instructions[5]) = lap.next();
        Ok((st, ms, bytes))
    }
}

/// Wall time and user-mode instructions retired (`dsig_field::traffic::instructions`: Linux; the
/// calling thread and threads that have exited) since the last lap.
#[cfg(feature = "lean-native")]
struct Lap(Instant, u64);

#[cfg(feature = "lean-native")]
impl Lap {
    fn start() -> Self {
        Lap(Instant::now(), dsig_field::traffic::instructions())
    }

    /// Milliseconds and instructions since the last lap; the next lap starts now.
    fn next(&mut self) -> (f64, u64) {
        let now = Self::start();
        let lap = ((now.0 - self.0).as_secs_f64() * 1e3, now.1.saturating_sub(self.1));
        *self = now;
        lap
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

    /// `r`'s bytes ([`SlotReceipt::to_bytes`]) at this prover's layouts.
    pub fn receipt_bytes(&self, r: &SlotReceipt) -> Vec<u8> {
        let batches: Vec<&Sidecar<Fp25519>> = self.sigs.iter().map(|(sc, _)| sc).collect();
        r.to_bytes(&self.epoch, &self.cert, &batches)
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

/// The 32 bytes a base58 string spells.
fn base58_32(s: &str) -> Result<[u8; 32], String> {
    const A: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut out = [0u8; 32];
    for c in s.bytes() {
        let mut carry = A.iter().position(|&a| a == c).ok_or(format!("{s} is not base58"))? as u32;
        for b in out.iter_mut().rev() {
            carry += 58 * *b as u32;
            *b = carry as u8;
            carry >>= 8;
        }
        if carry != 0 {
            return Err(format!("{s} is over 32 bytes"));
        }
    }
    Ok(out)
}

/// The string value of `"key": "..."` after `from` in a JSON text.
fn quoted_after<'a>(json: &'a str, from: &str, key: &str) -> Result<&'a str, String> {
    let s = &json[json.find(from).ok_or(format!("no {from}"))?..];
    let s = &s[s.find(&format!("\"{key}\"")).ok_or(format!("no {key} after {from}"))? + key.len() + 2..];
    let s = &s[s.find('"').ok_or(format!("{key} is not a string"))? + 1..];
    Ok(&s[..s.find('"').ok_or(format!("{key} does not close"))?])
}

/// A mainnet slot's captured data in the repository at `root`: the slot's
/// `consensus/solcap/mainnet/block-<slot>.{wire,entries,opening.json}` and its parent's
/// `block-<slot - 1>.footer.json`, the certificate and the epoch's stakes in the carrier's
/// `consensus/helius/mainnet/block-<carrier>.footer.{json,solcap}`, the epoch's key copies
/// `dsig-v2/crates/dsig-sidecar/circuits/alpenglow_keys_<epoch>.wit` (`scripts/emit-all
/// panzk/alpenglow-cert`), and the bank step `<dir>/<slot>/solana_bank_step_open.{slcl,vec,slrn}`
/// for the first directory of `bank_dirs` (`:`-separated) that holds it.
#[derive(Clone, Debug)]
pub struct Capture {
    pub root: std::path::PathBuf,
    pub slot: u64,
    pub carrier: u64,
    pub bank_dirs: String,
}

/// The bank step's inputs: its key (`SLCL`), vector values and run order, and the bank hash it
/// records.
pub struct BankInputs {
    pub slcl: Vec<u8>,
    pub values: Vec<u64>,
    pub slrn: Vec<u8>,
    pub frozen: Vec<u8>,
}

impl Capture {
    fn read(&self, path: &str) -> Result<Vec<u8>, String> {
        let p = self.root.join(path);
        std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))
    }

    fn text(&self, path: &str) -> Result<String, String> {
        String::from_utf8(self.read(path)?).map_err(|e| format!("{path}: {e}"))
    }

    fn solcap(&self) -> Result<Vec<u8>, String> {
        self.read(&format!("consensus/helius/mainnet/block-{}.footer.solcap", self.carrier))
    }

    /// The epoch's ranked voters' count.
    pub fn ranks(&self) -> Result<usize, String> {
        let (_, stakes) = dsig_sidecar::bls12381::alpenglow::solcap_rows(&self.solcap()?).ok_or("not a SOLCAP01 sidecar")?;
        Ok(dsig_sidecar::bls12381::alpenglow::rank_map(&stakes).len())
    }

    /// The fast certificate in `carrier`'s footer over `ranks` voters.
    pub fn certificate(&self, carrier: u64, ranks: usize) -> Result<dsig_sidecar::bls12381::alpenglow::FastCertificate, String> {
        let footer = self.text(&format!("consensus/helius/mainnet/block-{carrier}.footer.json"))?;
        dsig_sidecar::bls12381::alpenglow::FastCertificate::from_footer(&footer, ranks)
            .ok_or(format!("block {carrier}'s footer holds no fast certificate over {ranks} voters"))
    }

    /// What the receiver holds: the epoch's stake rows, the shred version `version`, the parent's
    /// bank hash and last blockhash.
    pub fn held(&self, version: u64) -> Result<Held, String> {
        let parent = self.text(&format!("consensus/solcap/mainnet/block-{}.footer.json", self.slot - 1))?;
        Held::new(
            &self.solcap()?,
            version,
            self.slot,
            base58_32(quoted_after(&parent, "\"footer\"", "bank_hash")?)?,
            base58_32(quoted_after(&parent, "\"blockhash\"", "blockhash")?.trim())?,
        )
    }

    /// The shared fields with `cert` and the slot's entries and transactions (`edit` applied to
    /// their bytes).
    pub fn shared(
        &self,
        cert: &dsig_sidecar::bls12381::alpenglow::FastCertificate,
        edit: impl FnOnce(&mut Vec<u8>, &mut Vec<u8>),
    ) -> Result<Vec<u8>, String> {
        let mut entries = self.read(&format!("consensus/solcap/mainnet/block-{}.entries", self.slot))?;
        let mut wire = self.read(&format!("consensus/solcap/mainnet/block-{}.wire", self.slot))?;
        edit(&mut entries, &mut wire);
        let opening = self.text(&format!("consensus/solcap/mainnet/block-{}.opening.json", self.slot))?;
        shared_from_capture(cert, &opening, &entries, &wire)
    }

    pub fn bank(&self) -> Result<BankInputs, String> {
        let at = |name: &str| -> Result<Vec<u8>, String> {
            let p = self
                .bank_dirs
                .split(':')
                .map(|d| Path::new(d).join(format!("{}/{name}", self.slot)))
                .find(|p| p.is_file())
                .ok_or(format!("{}/{name} in none of {}", self.slot, self.bank_dirs))?;
            std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))
        };
        let vec = at("solana_bank_step_open.vec")?;
        let (_, values, frozen) = placed(&vec);
        Ok(BankInputs {
            slcl: at("solana_bank_step_open.slcl")?,
            values,
            slrn: at("solana_bank_step_open.slrn")?,
            frozen: frozen.to_vec(),
        })
    }

    /// The slot's prover: the epoch's key copies of `ranks` voters, `cert`, the block's signatures
    /// in [`batch_sizes`] batches and the bank step.
    pub fn prover(
        &self,
        ranks: usize,
        cert: &dsig_sidecar::bls12381::alpenglow::FastCertificate,
        bank: BankInputs,
    ) -> Result<Prover, String> {
        let e = |e: dsig_sidecar::sidecar::SidecarError| format!("{e:?}");
        let epoch = BlsEpoch::new::<FpBls381>(ranks, PROFILE, Destination::Offchain).map_err(e)?;
        let wit = self.read(&format!("dsig-v2/crates/dsig-sidecar/circuits/alpenglow_keys_{}.wit", self.slot / 432_000))?;
        let key_copies = dsig_sidecar::bls12381::parse_witnesses(&wit, epoch.keys.circuit.in_size).map_err(e)?;
        let sigs = Prover::wire_signatures(&self.read(&format!("consensus/solcap/mainnet/block-{}.wire", self.slot))?)?;
        let mut start = 0;
        let mut batches = Vec::new();
        for sc in batch_layouts(sigs.len())? {
            let k = sc.n;
            batches.push((sc, sigs[start..start + k].to_vec()));
            start += k;
        }
        Ok(Prover {
            epoch,
            cert: BlsCertificate::new::<FpBls381>(ranks, PROFILE, Destination::Offchain).map_err(e)?,
            key_copies,
            cert_bits: cert.bits.clone(),
            cert_sig: cert.sig,
            cert_h: hash_to_g2(&cert.payload()),
            sigs: batches,
            bank: LoadedSlabCircuit::from_slcl_bytes(&bank.slcl).map_err(|e| format!("{e:?}"))?,
            bank_values: bank.values,
            bank_slrn: bank.slrn,
        })
    }
}
