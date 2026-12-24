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
//! byte form (`SLOTRCP2`): its security level, then every part after its length, each proof in its
//! own wire form at the receiver's layouts.
//!
//! A receipt is proved and received at one security level ([`Level`]): [`Everyday80`] or
//! [`Standard128`]. The level fixes the three native-field proofs' sidecar profile with the field
//! their challenges are drawn from (the base field at `Everyday80`, its quadratic extension at
//! `Standard128`: the `extDeg` of `Dsig.Crypto.EcfftSchedules.batch80` and `batch128`) and the bank
//! step's opening target. A receiver at one level refuses a receipt of the other while reading
//! its bytes.
//!
//! The bank step's key is the receiver's own. Its circuit is a function of the block's change
//! table, through the table's shape: per changed account, the length of each image, the chunks its
//! opening opens and a word where its two root outputs differ. A receipt carries the shape
//! ([`SlotReceipt::shape`], `PanZk.Solana.BankOpen.encode`), and the receiver computes the key from
//! those bytes with the compiled Lean ([`lean_open_key`]) for a circuit of at most [`BANK_WORDS`]
//! words; it reads no key from anyone. `Solana.BankKey.openKeyBytes_sound` is why a proof under that
//! key is a proof of the bank step (`receive_sound`'s `hs` and `hr`), given that the Rust reads the
//! `SLCL` as the circuit Lean encoded.
//!
//! [`Receiver::receive_bytes`] reads the bytes (a receipt that is not exactly one is refused there,
//! before any check), then runs the receiver `Solana.SlotReceipt.receive` in Rust
//! ([`rust_receive::rust_slot_receive`], which needs no Lean) on what the receiver holds ([`Held`])
//! and the shared fields. With the feature `lean-native` the Lean definition itself is compiled and
//! linked ([`lean_receive`]), the oracle the Rust one is tested against. It returns the target (Votor's receiver with the opening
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
//! What acceptance gives is proved of the Lean receiver, which the Rust one is tested, not proved,
//! to equal: `Solana.SlotReceipt.receive_sound` (with
//! the certificate's and the bank step's statements: Votor's receiver with `blsVerify` accepts the
//! certificate, the bank step is a one-block chain from the held parent ending at the certified bank
//! hash, the entries give its last blockhash and signature count), `receive_signatures` (with the
//! batches' statements: every signature of every entry satisfies `verify_strict`), and
//! `SolanaLift.Consensus.Finality.slot_is_execution`. The shared fields have one byte form, proved
//! of the Lean receiver's reader (`Solana.SlotReceiveBytes`: `shared_iff`, `shared_injective`,
//! `input_injective`). No theorem covers the other byte forms: the Rust decoding of the receipt's
//! frame and its proofs, what the Lean receiver returns for the bytes of what it holds (`held`,
//! with the stake rows), and the writing of its answer (`encode`) with the Rust decoding of it
//! (`Statement::decode`).
use core::marker::PhantomData;
use std::path::Path;
#[cfg(feature = "lean-native")]
use std::sync::{Arc, Mutex};
use std::time::Instant;

use dsig_binfield::BinTarget;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_field::rng::XofRng;
use dsig_sidecar::Scalar;
use dsig_sidecar::basefold::CircleP256Profile;
use dsig_sidecar::bls12381::witness::pairing_copy;
#[cfg(feature = "lean-native")]
use dsig_sidecar::bls12381::BlsCertificatePublic;
use dsig_sidecar::bls12381::{
    BlsCertificate, BlsCertificateProof, BlsEpoch, G2Coords, cert_copies, g2_from_uncompressed,
};
use dsig_sidecar::ed25519;
use dsig_sidecar::fields::{Fp25519, Fp25519Ext2, FpBls381, FpBls381Ext2};
use dsig_sidecar::sidecar::{Sidecar, SidecarProof};
#[cfg(feature = "lean-native")]
use dsig_slab::slab_circuit::verify_slab_circuit_transparent_words_claim;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitTransparentProof, prove_slab_circuit_transparent};

pub mod account_proof;
pub mod partial_zk;
pub mod rust_receive;
pub mod seam;
pub mod span;
pub mod stream;

#[cfg(feature = "lean-native")]
use account_proof::BankTable;
use partial_zk::PartialExecProof;
#[cfg(feature = "lean-native")]
use partial_zk::{BlockView, HeldAccounts, PartialVerifyStats, SeenAccount};
#[cfg(feature = "lean-native")]
use rust_receive::rust_slot_receive;

/// The bank step's proof context.
pub const CONTEXT: &[u8] = b"panzk-zkvm/solana_slot";
const DST_POP: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";

/// The security level of a slot's receipt: the profile of its epoch, certificate and signature
/// proofs, the fields their challenges are drawn from, and the bank step's opening target.
///
/// A sidecar proof's profile and its challenge field are separate arguments
/// (`Sidecar::new::<S>(.., profile, ..)`), and the schedules Lean checks pair them
/// (`Dsig.Crypto.EcfftSchedules`: `extDeg := 1` under `batch80`, `extDeg := 2` under `batch128`). A
/// level is that pairing, so no caller of this module chooses one without the other.
pub trait Level: Copy + core::fmt::Debug + PartialEq + Eq + Send + Sync + 'static {
    /// The sidecar proofs' profile.
    const PROFILE: CircleP256Profile;
    /// The bank step's opening target.
    const BANK: BinTarget;
    /// The challenge field of the epoch's and the certificate's proofs.
    type Bls: Scalar<Base = FpBls381>;
    /// The challenge field of the signature batches' proofs.
    type Ed: Scalar<Base = Fp25519>;

    /// The level's word in a receipt's bytes and its name.
    fn tag() -> u8 {
        Self::PROFILE.tag()
    }
    fn name() -> &'static str {
        Self::PROFILE.name()
    }
}

/// 80-bit soundness in the quantum random-oracle model at `2^40` queries and 128-bit in the
/// classical one: sidecar profile `Everyday80` with base-field challenges
/// (`EcfftSchedules.bls381Batch80_qrom_sound`, `ed25519Batch80_qrom_sound`), the bank step at
/// [`BinTarget::Everyday80`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Everyday80;

/// 128-bit soundness in the quantum random-oracle model at `2^64` queries: sidecar profile
/// `Standard128` with challenges in the quadratic extension (`EcfftSchedules.bls381Batch128_qrom_sound`,
/// `ed25519Batch128_qrom_sound`), the bank step at [`BinTarget::Qrom128`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Standard128;

impl Level for Everyday80 {
    const PROFILE: CircleP256Profile = CircleP256Profile::Everyday80;
    const BANK: BinTarget = BinTarget::Everyday80;
    type Bls = FpBls381;
    type Ed = Fp25519;
}

impl Level for Standard128 {
    const PROFILE: CircleP256Profile = CircleP256Profile::Standard128;
    const BANK: BinTarget = BinTarget::Qrom128;
    type Bls = FpBls381Ext2;
    type Ed = Fp25519Ext2;
}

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

    /// The stake rows. Refused unless `rows` is whole 121-byte rows whose count fits the `u32` of
    /// the Lean receiver's input: with a partial row or a wrapped count, the bytes after the counted
    /// rows would be read as the parent hashes.
    fn row_count(&self) -> Result<u32, String> {
        if self.rows.len() % 121 != 0 {
            return Err(format!("the held stake rows are {} bytes, not whole 121-byte rows", self.rows.len()));
        }
        u32::try_from(self.rows.len() / 121).map_err(|_| "the held stake rows pass a u32 count".into())
    }

    /// The Lean receiver's input before the shared fields (`Solana.SlotReceipt.input`).
    #[cfg(feature = "lean-native")]
    fn lean_prefix(&self) -> Result<Vec<u8>, String> {
        let count = self.row_count()?;
        let mut o = b"SLOTRCV1".to_vec();
        for v in [0, self.version, self.width, self.epoch, 0] {
            o.extend_from_slice(&v.to_le_bytes());
        }
        o.extend_from_slice(&count.to_le_bytes());
        o.extend_from_slice(&self.rows);
        o.extend_from_slice(&self.parent);
        o.extend_from_slice(&self.parent_last);
        Ok(o)
    }

    /// The bytes of the Lean receiver's input before the shared fields.
    pub fn byte_len(&self) -> usize {
        8 + 5 * 8 + 4 + self.rows.len() + 32 + 32
    }
}

/// `len` as the `u32` a shared field's count or length is written in.
fn le32(len: usize, what: &str) -> Result<[u8; 4], String> {
    u32::try_from(len).map(u32::to_le_bytes).map_err(|_| format!("{what} passes a u32"))
}

/// `hex` as exactly `n` bytes.
fn unhex_exact(hex: &str, n: usize, what: &str) -> Result<Vec<u8>, String> {
    let b = unhex(hex)?;
    if b.len() != n {
        return Err(format!("{what} is {} bytes, not {n}", b.len()));
    }
    Ok(b)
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
    // Every field is written at the width the Lean reader takes it (`Solana.SlotReceipt.input`): a
    // capture whose field has another length is refused here, where the reader would have read
    // the next field's bytes as this one's.
    let mut o = Vec::new();
    o.extend_from_slice(&cert.slot.to_le_bytes());
    o.extend_from_slice(&cert.block_id);
    o.extend_from_slice(&le32(cert.bits.len(), "the certificate's bit count")?);
    o.extend(cert.bits.iter().map(|&b| b as u8));
    o.extend_from_slice(&cert.sig);
    o.push(0);
    let parent = json_array(opening_json, "parent")?;
    let [parent_slot, parent_id] = parent[..] else { return Err("parent is not a slot and a BlockId".into()) };
    o.extend_from_slice(&parent_slot.parse::<u64>().map_err(|e| e.to_string())?.to_le_bytes());
    o.extend_from_slice(&unhex_exact(parent_id, 32, "the parent BlockId")?);
    let prefix = json_array(opening_json, "prefix")?;
    o.extend_from_slice(&le32(prefix.len(), "the batch root count")?);
    for r in prefix {
        o.extend_from_slice(&unhex_exact(r, 20, "a batch root")?);
    }
    let shreds = json_array(opening_json, "shreds")?;
    if shreds.len() != 15 {
        return Err("the opening does not hold five shreds".into());
    }
    for s in shreds.chunks(3) {
        let body = unhex(s[1])?;
        o.extend_from_slice(&unhex_exact(s[0], 24, "a shred's header")?);
        o.extend_from_slice(&le32(body.len(), "a shred's body")?);
        o.extend_from_slice(&body);
        o.extend_from_slice(&unhex_exact(s[2], 32 + 6 * 20, "a shred's chained root and siblings")?);
    }
    entries_from_capture(entries, wire, &mut o)?;
    Ok(o)
}

/// A block's entries in the Lean receiver's layout (`Solana.SlotReceipt.entry`: `u32` count, each
/// `num_hashes` `u64`, hash 32, `u32` transaction count, each transaction `u16` length and bytes),
/// appended to `o`, from the block's `SOLENT01` entries and its `SVMWIRE1` transactions.
pub fn entries_from_capture(entries: &[u8], wire: &[u8], o: &mut Vec<u8>) -> Result<(), String> {
    if entries.get(..8) != Some(b"SOLENT01") {
        return Err("not SOLENT01".into());
    }
    let txs = wire_transactions(wire)?;
    let count: [u8; 4] = entries.get(8..12).ok_or("SOLENT01 has no entry count")?.try_into().unwrap();
    let n = u32::from_le_bytes(count) as usize;
    if entries.len() != 12 + 44 * n {
        return Err("SOLENT01 length".into());
    }
    o.extend_from_slice(&count);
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
    Ok(())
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
        let bits = take(n)?;
        if bits.iter().any(|&x| x > 1) {
            return Err("statement: an inclusion bit is not 0 or 1".into());
        }
        let bits = bits.iter().map(|&x| x == 1).collect();
        let sig = take(96)?.try_into().unwrap();
        let signatures = u(take(8)?);
        let n = u(take(4)?) as usize;
        let pub_io = (0..n).map(|_| take(8).map(u)).collect::<Result<_, _>>()?;
        let n = u(take(4)?) as usize;
        // Each signature is at least its key, signature and length word.
        let mut items = Vec::with_capacity(n.min(b.len() / 100));
        for _ in 0..n {
            let key = a32(take(32)?);
            let sig: [u8; 64] = take(64)?.try_into().unwrap();
            let m = u(take(4)?) as usize;
            items.push((key, sig, take(m)?.to_vec()));
        }
        if at != b.len() {
            return Err(format!("statement: {} bytes after its last signature", b.len() - at));
        }
        Ok(Statement { slot, block, bank, last, nanos, payload, keys, bits, sig, signatures, pub_io, items })
    }
}

#[cfg(feature = "lean-native")]
mod lean {
    use core::ffi::c_void;
    unsafe extern "C" {
        fn dww_slot_init() -> i32;
        fn dww_slot_run(input: *const u8, n: usize) -> *mut c_void;
        fn dww_slot_key(shape: *const u8, n: usize, limit: u64, before: u64) -> *mut c_void;
        fn dww_span_run(input: *const u8, n: usize) -> *mut c_void;
        fn dww_slot_len(out: *const c_void) -> usize;
        fn dww_slot_bytes(out: *const c_void) -> *const u8;
        fn dww_slot_free(out: *mut c_void);
    }

    /// The byte array `f` returns, on a Lean thread, after the linked modules' initialization.
    fn answer(f: impl FnOnce() -> *mut c_void) -> Result<Vec<u8>, String> {
        static INIT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        // SAFETY: once per process, before any call, serialized by the lock.
        if !*INIT.get_or_init(|| unsafe { dww_slot_init() } == 1) {
            return Err("the Lean receiver's modules did not initialize".into());
        }
        Ok(crate::zolean::lean_ffi::on_lean_thread(|| {
            let out = f();
            // SAFETY: `out` is a byte array this call owns: read within its length, freed once.
            unsafe {
                let bytes = std::slice::from_raw_parts(dww_slot_bytes(out), dww_slot_len(out)).to_vec();
                dww_slot_free(out);
                bytes
            }
        }))
    }

    pub fn receive(input: &[u8]) -> Result<Vec<u8>, String> {
        // SAFETY: `input` outlives the call, which copies it.
        answer(|| unsafe { dww_slot_run(input.as_ptr(), input.len()) })
    }

    pub fn open_key(shape: &[u8], limit: u64, before: u64) -> Result<Vec<u8>, String> {
        // SAFETY: `shape` outlives the call, which copies it.
        answer(|| unsafe { dww_slot_key(shape.as_ptr(), shape.len(), limit, before) })
    }

    /// The span receiver's answer (`Solana.SpanReceipt.receiveBytes`).
    pub fn span(input: &[u8]) -> Result<Vec<u8>, String> {
        // SAFETY: `input` outlives the call, which copies it.
        answer(|| unsafe { dww_span_run(input.as_ptr(), input.len()) })
    }
}

/// The compiled Lean receiver, linked (`Solana.SlotReceipt.receiveBytes`, `src/solana_slot/bridge.c`,
/// compiled from `panzk/lean/Solana/SlotReceive.lean` and its imports by `build.rs`): its answer
/// to what `held` holds and the shared fields `shared`.
#[cfg(feature = "lean-native")]
pub fn lean_receive(held: &Held, shared: &[u8]) -> Result<Statement, String> {
    let mut input = held.lean_prefix()?;
    input.extend_from_slice(shared);
    Statement::decode(&lean::receive(&input)?)
}

/// The most witness words a received shape's bank circuit may have. The shape is the prover's, and
/// the work of computing its key and checking a proof under it grows with the circuit, so a larger
/// one is refused before it is built. Slot 482,658,308 (1,654 changes) has 4,169,971 words, 3,104,696
/// when it reads the old sides the two slots before it wrote.
pub const BANK_WORDS: u64 = 1 << 24;

/// The first head word of the record of each side of a change ([`BankRecords::changes`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChangeRecords {
    pub old: Option<usize>,
    pub new: Option<usize>,
}

/// A form of change in a shape: which sides it has, whether the old one is read from an earlier
/// step's record, and how many changes have it.
struct ShapeForm {
    old: bool,
    new: bool,
    read: bool,
    count: usize,
}

/// The forms of a shape and the record each read old side is: the numbers of
/// `PanZk.Solana.BankOpen.encode`'s bytes.
fn shape_forms(shape: &[u8]) -> Result<(Vec<ShapeForm>, Vec<(usize, usize)>), String> {
    /// A number: base-128 digits, least first.
    fn number(b: &mut &[u8]) -> Option<usize> {
        let (mut n, mut shift) = (0usize, 0);
        loop {
            let (&d, rest) = b.split_first()?;
            *b = rest;
            n |= ((d & 127) as usize).checked_shl(shift)?;
            shift += 7;
            if d < 128 {
                return Some(n);
            }
        }
    }
    /// An optional number: is there one.
    fn side(b: &mut &[u8]) -> Option<bool> {
        Some(number(b)? == 1 && number(b).is_some())
    }
    fn forms(mut b: &[u8]) -> Option<(Vec<ShapeForm>, Vec<(usize, usize)>)> {
        let b = &mut b;
        let mut out = Vec::new();
        for _ in 0..number(b)? {
            let (old, new) = (side(b)?, side(b)?);
            for _ in 0..number(b)? {
                number(b)?;
            }
            number(b)?;
            let read = number(b)? == 1;
            for _ in 0..2 * number(b)? {
                number(b)?;
            }
            number(b)?;
            out.push(ShapeForm { old, new, read, count: number(b)? });
        }
        for _ in 0..number(b)? {
            number(b)?;
        }
        let picks = (0..number(b)?).map(|_| Some((number(b)?, number(b)?))).collect::<Option<Vec<_>>>()?;
        b.is_empty().then_some((out, picks))
    }
    forms(shape).ok_or("the bytes are not one shape".into())
}

/// Where a bank step's records lie among its words (`PanZk.Solana.BankOpen.RecAt`): the heads one
/// array of [`Self::HEAD_WORDS`] a record from `heads`, the lattice words another of
/// [`Self::LATTICE_WORDS`] a record from `lattice`; the added records first, then the read ones, then
/// the opened old sides'.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BankRecords {
    pub added: usize,
    pub read: usize,
    pub opened: usize,
    pub heads: usize,
    pub lattice: usize,
}

impl BankRecords {
    /// `BankOpen.headWords`.
    pub const HEAD_WORDS: usize = 64;
    /// The words of a head that are the record's (`BankOpen.recordWords`): the address, the length, the
    /// packed root inputs and the tail. The rest are the step's own.
    pub const RECORD_WORDS: usize = 50;
    /// `BankOpen.latWords`.
    pub const LATTICE_WORDS: usize = 256;

    /// `BankOpen.headBase`.
    const HEADS: usize = 1216;

    /// The records of the step of a shape, and the record each read old side is, as
    /// [`BankKey`] has them. A receiver takes them from [`lean_step_key`].
    pub fn of_shape(shape: &[u8]) -> Result<(Self, Vec<(usize, usize)>), String> {
        let (forms, picks) = shape_forms(shape)?;
        let mut r = BankRecords { added: 0, read: 0, opened: 0, heads: Self::HEADS, lattice: 0 };
        for f in &forms {
            r.added += if f.new { f.count } else { 0 };
            r.read += if f.read { f.count } else { 0 };
            r.opened += if f.old && !f.read { f.count } else { 0 };
        }
        if picks.len() != r.read {
            return Err("the bytes are not one shape".into());
        }
        r.lattice = (r.heads + Self::HEAD_WORDS * (r.added + r.read + r.opened)).next_multiple_of(Self::LATTICE_WORDS);
        Ok((r, picks))
    }

    /// Where every change of a shape has its two sides, the changes numbered form by form
    /// (`PanZk.Solana.BankOpen.placeGroup`): the sides of one change are images of one address, no two
    /// changes are of one address, and a side a change does not have is an account that does not exist
    /// then (`BankOpen.stepCircuit_sound`). A receiver reads a shape [`lean_step_key`] has answered for.
    pub fn changes(shape: &[u8]) -> Result<Vec<ChangeRecords>, String> {
        let (r, _) = Self::of_shape(shape)?;
        let (mut added, mut read, mut opened) = (0, r.added, r.added + r.read);
        let mut out = Vec::new();
        for f in shape_forms(shape)?.0 {
            for _ in 0..f.count {
                let take = |run: &mut usize| {
                    *run += 1;
                    r.at(*run - 1).0
                };
                let old = if f.read { Some(take(&mut read)) } else { f.old.then(|| take(&mut opened)) };
                out.push(ChangeRecords { old, new: f.new.then(|| take(&mut added)) });
            }
        }
        Ok(out)
    }

    /// The first head word and the first lattice word of record `k`.
    pub fn at(&self, k: usize) -> (usize, usize) {
        (self.heads + Self::HEAD_WORDS * k, self.lattice + Self::LATTICE_WORDS * k)
    }
}

/// A bank step's key as the compiled Lean computes it from the bytes of its shape
/// (`PanZk.Solana.BankOpen.openKeyAnswer`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BankKey {
    pub records: BankRecords,
    /// The record each read old side is: how many steps back in the span, and its number among that
    /// step's added records.
    pub picks: Vec<(usize, usize)>,
    /// The step's circuit, `SLCL`.
    pub slcl: Vec<u8>,
}

/// The bank step's key from the bytes of the block's shape, computed by the compiled Lean
/// (`PanZk.Solana.BankOpen.openKeyBytes`, `panzk/lean/PanZk/Solana/BankOpenKey.lean`), for a step with
/// `before` steps before it in its span, whose records it may read; or why there is none (the bytes
/// are not one shape, the shape does not check, or its circuit passes `limit` words).
#[cfg(feature = "lean-native")]
pub fn lean_step_key(shape: &[u8], limit: u64, before: u64) -> Result<BankKey, String> {
    let answer = lean::open_key(shape, limit, before)?;
    match answer.first() {
        Some(1) => {}
        Some(0) => return Err(String::from_utf8_lossy(&answer[1..]).into_owned()),
        _ => return Err("the Lean key's answer has no status byte".into()),
    }
    let mut at = 1;
    let mut number = || -> Result<usize, String> {
        let b = answer.get(at..at + 8).ok_or("the Lean key's answer ends in its numbers")?;
        at += 8;
        Ok(u64::from_le_bytes(b.try_into().unwrap()) as usize)
    };
    let records = BankRecords { added: number()?, read: number()?, opened: number()?, heads: number()?, lattice: number()? };
    let picks = (0..records.read).map(|_| Ok((number()?, number()?))).collect::<Result<_, String>>()?;
    Ok(BankKey { records, picks, slcl: answer[at..].to_vec() })
}

/// The key (`SLCL`) of a bank step on its own, which reads no record of another
/// ([`lean_step_key`] with no step before it).
#[cfg(feature = "lean-native")]
pub fn lean_open_key(shape: &[u8], limit: u64) -> Result<Vec<u8>, String> {
    lean_step_key(shape, limit, 0).map(|k| k.slcl)
}

/// Whether a slot's kept bank step is the one the Lean of this tree writes: the key it computes from
/// the kept `shape`, for a step with `before` steps before it in its span, is the kept circuit
/// `slcl`. The files of a mainnet slot are too large to be emitted with the tree, so they can be older
/// than the shape's bytes or the circuit; such a step is named here, before anything is proved from it,
/// with the command that writes it again. The vector and the run order are written with the circuit, and
/// the prover checks the witness they give.
#[cfg(feature = "lean-native")]
pub fn written_by_this_lean(slot: u64, before: u64, shape: &[u8], slcl: &[u8]) -> Result<(), String> {
    let why = match lean_step_key(shape, BANK_WORDS, before) {
        Ok(key) if key.slcl == slcl => return Ok(()),
        Ok(_) => "the circuit beside its shape is not the shape's".into(),
        Err(e) => e,
    };
    Err(format!(
        "slot {slot}'s kept bank step is not one that this tree's Lean writes for a step with {before} before it ({why}). If an older \
         format wrote it, write it again (solana-lift/lean): `solana-consensus-emit <dir>/{slot} replay block-{slot}.bank` for a slot \
         on its own, `solana-consensus-emit <dir> replay-span block-<slot>.bank ...` for all the steps of a span"
    ))
}

/// The four proofs of a slot at level `L`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotProofs<L: Level> {
    pub epoch: SidecarProof<L::Bls>,
    pub cert: BlsCertificateProof<L::Bls>,
    pub sigs: Vec<SidecarProof<L::Ed>>,
    pub bank: SlabCircuitTransparentProof,
}

/// One slot's receipt at level `L`: its shared fields, the shape of its bank step, its four proofs, and an optional
/// partial-execution token conservation section (`PARTZK02`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotReceipt<L: Level> {
    pub shared: Vec<u8>,
    /// The shape of the block's change table (`PanZk.Solana.BankOpen.encode`), from which the
    /// receiver computes the bank step's key.
    pub shape: Vec<u8>,
    pub proofs: SlotProofs<L>,
    pub partial: Option<PartialExecProof>,
}

/// The tag a receipt's bytes begin with.
const RECEIPT_TAG: &[u8; 8] = b"SLOTRCP2";

/// The fewest bytes of a receipt's shared fields one signature takes: the signature itself, in its
/// transaction.
const SIGNATURE_BYTES: usize = 64;

impl<L: Level> SlotReceipt<L> {
    /// The receipt's bytes (`SLOTRCP2`, words little-endian): the tag, the level ([`Level::tag`]),
    /// the block's signature count, then each part after its length: the shared fields, the epoch
    /// proof, the certificate proofs, the count of signature batches and each batch's proof, the bank
    /// step's shape and proof, and the partial-execution conservation section (`0` length when absent).
    pub fn to_bytes(&self, epoch: &BlsEpoch, cert: &BlsCertificate, batches: &[&Sidecar<Fp25519>]) -> Vec<u8> {
        assert_eq!(batches.len(), self.proofs.sigs.len(), "one layout per signature batch");
        let sigs: Vec<Vec<u8>> = self.proofs.sigs.iter().zip(batches).map(|(p, sc)| p.to_bytes(sc)).collect();
        let partial_bytes = self.partial.as_ref().map_or_else(Vec::new, PartialExecProof::to_bytes);
        ReceiptParts {
            level: L::tag(),
            signatures: batches.iter().map(|b| b.n).sum(),
            shared: &self.shared,
            epoch: &self.proofs.epoch.to_bytes(&epoch.keys),
            cert: &self.proofs.cert.to_bytes(cert),
            sigs: sigs.iter().map(|s| &s[..]).collect(),
            shape: &self.shape,
            bank: &self.proofs.bank.to_bytes(),
            partial: &partial_bytes,
        }
        .write()
    }

    /// The receipt in `parts`, its proofs decoded at the receiver's layouts (`batches`: one per
    /// signature proof, [`batch_layouts`] of `parts.signatures`). No proof is checked.
    pub fn from_parts(
        parts: &ReceiptParts<'_>,
        epoch: &BlsEpoch,
        cert: &BlsCertificate,
        batches: &[Sidecar<Fp25519>],
    ) -> Result<Self, String> {
        if parts.level != L::tag() {
            return Err(format!("receipt: its level word is {}, the receiver's is {} ({})", parts.level, L::tag(), L::name()));
        }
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
        let partial = if parts.partial.is_empty() {
            None
        } else {
            Some(PartialExecProof::from_bytes(parts.partial).map_err(|e| format!("receipt: {e}"))?)
        };
        Ok(SlotReceipt { shared: parts.shared.to_vec(), shape: parts.shape.to_vec(), proofs, partial })
    }

    /// The inverse of [`Self::to_bytes`]: the receipt and its signature batches' layouts.
    pub fn from_bytes(
        bytes: &[u8],
        epoch: &BlsEpoch,
        cert: &BlsCertificate,
    ) -> Result<(Self, Vec<Sidecar<Fp25519>>), String> {
        let parts = ReceiptParts::read(bytes)?;
        let batches = batch_layouts::<L>(parts.signatures)?;
        Ok((Self::from_parts(&parts, epoch, cert, &batches)?, batches))
    }
}

/// A receipt's bytes read into its parts ([`SlotReceipt::to_bytes`]): the tag, every length and
/// the end checked, nothing decoded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptParts<'a> {
    /// The level word ([`Level::tag`]).
    pub level: u8,
    pub signatures: usize,
    pub shared: &'a [u8],
    pub epoch: &'a [u8],
    pub cert: &'a [u8],
    pub sigs: Vec<&'a [u8]>,
    /// The bank step's shape.
    pub shape: &'a [u8],
    pub bank: &'a [u8],
    pub partial: &'a [u8],
}

impl<'a> ReceiptParts<'a> {
    /// The parts of `bytes`. The signature count is the one word no part's length checks, and the
    /// receiver lays out the signature batches from it before anything else is known: it is
    /// refused here unless the shared fields are long enough to hold that many signatures, so a
    /// receipt cannot ask for more layout work than its own length pays for.
    pub fn read(bytes: &'a [u8]) -> Result<Self, String> {
        fn part<'a>(r: &mut Reader<'a>, what: &str) -> Result<&'a [u8], String> {
            let n = r.count_within(usize::MAX, 1).ok_or(format!("receipt: the {what}'s length passes the end"))?;
            r.part(n).ok_or(format!("receipt: the {what} passes the end"))
        }
        let mut r = Reader::new(bytes);
        r.tag(RECEIPT_TAG).ok_or("receipt: not SLOTRCP2")?;
        let level = r.count().and_then(|l| u8::try_from(l).ok()).ok_or("receipt: no level word")?;
        let signatures = r.count().ok_or("receipt: no signature count")?;
        let shared = part(&mut r, "shared fields")?;
        if signatures > shared.len() / SIGNATURE_BYTES {
            return Err(format!("receipt: it counts {signatures} signatures, more than its {} bytes of shared fields hold", shared.len()));
        }
        let epoch = part(&mut r, "epoch proof")?;
        let cert = part(&mut r, "certificate proofs")?;
        let n = r.count_within(usize::MAX, COUNT_BYTES).ok_or("receipt: the signature batch count passes the end")?;
        let sigs = (0..n).map(|_| part(&mut r, "signature proof")).collect::<Result<_, _>>()?;
        let shape = part(&mut r, "bank step's shape")?;
        let bank = part(&mut r, "bank proof")?;
        let partial = part(&mut r, "partial execution proof")?;
        r.finish().ok_or("receipt: bytes after the partial execution proof")?;
        Ok(ReceiptParts { level, signatures, shared, epoch, cert, sigs, shape, bank, partial })
    }

    /// The bytes [`Self::read`] reads these parts from.
    pub fn write(&self) -> Vec<u8> {
        fn part(w: &mut Writer, bytes: &[u8]) {
            w.count(bytes.len());
            w.part(bytes);
        }
        let mut w = Writer::new();
        w.tag(RECEIPT_TAG);
        w.count(self.level as usize);
        w.count(self.signatures);
        part(&mut w, self.shared);
        part(&mut w, self.epoch);
        part(&mut w, self.cert);
        w.count(self.sigs.len());
        for s in &self.sigs {
            part(&mut w, s);
        }
        part(&mut w, self.shape);
        part(&mut w, self.bank);
        part(&mut w, self.partial);
        w.finish()
    }

    /// The bytes by part of the `total` bytes these were read from.
    pub fn bytes(&self, total: usize) -> Result<Bytes, String> {
        let entries_at = shared_entries_at(self.shared)
            .filter(|&e| e <= self.shared.len())
            .ok_or("receipt: the shared fields end inside the certificate or the opening")?;
        let b = Bytes {
            frame: 0,
            certificate_and_opening: entries_at,
            entries: self.shared.len() - entries_at,
            epoch: self.epoch.len(),
            certificate: self.cert.len(),
            signatures: self.sigs.iter().map(|s| s.len()).sum(),
            shape: self.shape.len(),
            bank: self.bank.len(),
            partial: self.partial.len(),
        };
        Ok(Bytes { frame: total - b.total(), ..b })
    }
}

/// The signature batches of `n` signatures at level `L`: the fewest equal batches the prover
/// accepts, none for a block without signatures.
pub fn batch_sizes<L: Level>(n: usize) -> Result<Vec<usize>, String> {
    if n == 0 {
        return Ok(Vec::new());
    }
    let mut parts = 1;
    while ed25519::batch::<L::Ed>(n.div_ceil(parts), L::PROFILE, Destination::Offchain).is_err() {
        parts += 1;
        if parts > n {
            return Err(format!("no batch size the {} prover accepts", L::name()));
        }
    }
    let per = n.div_ceil(parts);
    Ok((0..n).step_by(per).map(|s| per.min(n - s)).collect())
}

/// The layouts of the signature batches of `n` signatures ([`batch_sizes`]).
pub fn batch_layouts<L: Level>(n: usize) -> Result<Vec<Sidecar<Fp25519>>, String> {
    batch_sizes::<L>(n)?
        .into_iter()
        .map(|k| ed25519::batch::<L::Ed>(k, L::PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}")))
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
    pub shape: usize,
    pub bank: usize,
    pub partial: usize,
}

impl Bytes {
    pub fn total(&self) -> usize {
        self.frame
            + self.certificate_and_opening
            + self.entries
            + self.epoch
            + self.certificate
            + self.signatures
            + self.shape
            + self.bank
            + self.partial
    }
}

/// The receiver of a slot's receipts at level `L`: what it holds, its proof layouts and the last
/// bank key it computed.
#[cfg(feature = "lean-native")]
pub struct Receiver<L: Level> {
    pub held: Held,
    /// The mints and lookup tables a conservation section may read beside its own ([`partial_zk`]).
    pub accounts: HeldAccounts,
    epoch: BlsEpoch,
    cert: BlsCertificate,
    /// The last shape whose key was computed, and the key: a receipt received again, or another
    /// receipt of one shape, does not pay for it twice.
    bank: Mutex<Option<(Vec<u8>, Arc<LoadedSlabCircuit>)>>,
    level: PhantomData<L>,
}

/// What a receiver returns for a receipt it accepts.
#[cfg(feature = "lean-native")]
#[derive(Debug)]
pub struct Received {
    pub statement: Statement,
    pub ms: ReceiveMs,
    pub bytes: Bytes,
    /// The partial-execution section's counts, when the receipt has one.
    pub partial: Option<PartialVerifyStats>,
    /// The mints and lookup tables that section opened, for what the next receiver holds
    /// ([`HeldAccounts::learn`]).
    pub seen: Vec<SeenAccount>,
    /// The bank step's circuit, which the receiver computed from the receipt's shape, and what its
    /// verified proof leaves for later openings of its words.
    pub bank_circuit: Arc<LoadedSlabCircuit>,
    pub bank_table: BankTable,
}

/// A receive's wall ms by part.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReceiveMs {
    /// Reading the receipt's parts and decoding its proofs.
    pub decode: f64,
    /// The receiver of the shared fields ([`rust_receive::rust_slot_receive`]): their bytes read,
    /// Votor's receiver, the opening and the block's proof of history.
    pub receive: f64,
    pub epoch: f64,
    /// `H` and the certificate's two proofs.
    pub certificate: f64,
    /// The challenges `k = SHA-512(R ‖ A ‖ M) mod L` and the batches.
    pub signatures: f64,
    /// The bank step's key computed from the shape and loaded (near zero for the shape of the
    /// receiver's last receipt).
    pub key: f64,
    pub bank: f64,
    /// Optional partial-execution token conservation verification (`0.0` when absent).
    pub partial: f64,
    /// The signature batches' layouts, built for the receipt's count.
    pub setup: f64,
    /// User-mode instructions of each part, in the order above (Linux; 0 elsewhere).
    pub instructions: [u64; 9],
}

impl ReceiveMs {
    /// Every part but `setup`, which a receiver holding the layouts for the count would not pay.
    pub fn total(&self) -> f64 {
        self.decode + self.receive + self.epoch + self.certificate + self.signatures + self.key + self.bank + self.partial
    }
}

#[cfg(feature = "lean-native")]
impl<L: Level> Receiver<L> {
    /// A receiver holding `held` and the epoch's `ranks` voters' layouts. The bank step's key is
    /// computed from each receipt's shape ([`lean_open_key`]).
    pub fn new(held: Held, ranks: usize) -> Result<Self, String> {
        Ok(Receiver {
            held,
            accounts: HeldAccounts::default(),
            epoch: BlsEpoch::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}"))?,
            cert: BlsCertificate::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}"))?,
            bank: Mutex::new(None),
            level: PhantomData,
        })
    }

    /// The bank step's circuit of `shape`, for at most [`BANK_WORDS`] words.
    fn bank_key(&self, shape: &[u8]) -> Result<Arc<LoadedSlabCircuit>, String> {
        let mut last = self.bank.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((held, key)) = &*last
            && held == shape
        {
            return Ok(key.clone());
        }
        let slcl = lean_open_key(shape, BANK_WORDS)?;
        let key = Arc::new(LoadedSlabCircuit::from_slcl_bytes(&slcl).map_err(|e| format!("{e:?}"))?);
        *last = Some((shape.to_vec(), key.clone()));
        Ok(key)
    }

    /// Receive the receipt `receipt` ([`SlotReceipt::to_bytes`]): its parts read and its proofs
    /// decoded at the receiver's layouts (a receipt whose bytes are not exactly one receipt is
    /// refused here, before any check), the receiver of the shared fields, then every proof
    /// on the public input it returns. On success the statement, of which `bank` and `last` are
    /// the next receiver's parent, the receive's time by part and the receipt's bytes by part.
    pub fn receive_bytes(&self, receipt: &[u8]) -> Result<(Statement, ReceiveMs, Bytes), String> {
        let r = self.receive_bytes_with_partial(receipt)?;
        Ok((r.statement, r.ms, r.bytes))
    }

    /// [`Self::receive_bytes`], also returning what the partial-execution section verified and the
    /// bank step's circuit and commitment.
    pub fn receive_bytes_with_partial(&self, receipt: &[u8]) -> Result<Received, String> {
        let mut ms = ReceiveMs::default();
        let mut lap = Lap::start();
        let parts = ReceiptParts::read(receipt)?;
        let bytes = parts.bytes(receipt.len())?;
        let read = lap.next();
        if parts.level != L::tag() {
            return Err(format!("receipt: its level word is {}, the receiver's is {} ({})", parts.level, L::tag(), L::name()));
        }
        let batches = batch_layouts::<L>(parts.signatures).map_err(|e| format!("receipt: {e}"))?;
        (ms.setup, ms.instructions[8]) = lap.next();
        let r = SlotReceipt::<L>::from_parts(&parts, &self.epoch, &self.cert, &batches)?;
        let decode = lap.next();
        (ms.decode, ms.instructions[0]) = (read.0 + decode.0, read.1 + decode.1);

        let st = rust_slot_receive(&self.held, &r.shared)?;
        (ms.receive, ms.instructions[1]) = lap.next();
        // The batches were laid out from the receipt's count; the block's own count is the
        // statement's, twice: the signatures it returns for the batches and the count the bank
        // step's public words hold.
        if st.items.len() != parts.signatures || st.signatures != parts.signatures as u64 {
            return Err(format!(
                "the receipt counts {} signatures, the block's entries {} ({} to verify)",
                parts.signatures,
                st.signatures,
                st.items.len()
            ));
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

        // The key from the receipt's shape, after the checks that cost less than computing it.
        let bank = self.bank_key(&r.shape).map_err(|e| format!("bank key: {e}"))?;
        (ms.key, ms.instructions[5]) = lap.next();
        let words_claim =
            verify_slab_circuit_transparent_words_claim(&bank, &st.pub_io, CONTEXT, L::BANK, Destination::Offchain, &r.proofs.bank)
                .map_err(|e| format!("bank: {e:?}"))?;
        (ms.bank, ms.instructions[6]) = lap.next();

        let bank_table = BankTable { commitment: r.proofs.bank.opening.commitment.clone(), words_claim };
        let partial = match &r.partial {
            Some(p) => {
                let view = BlockView {
                    items: &st.items,
                    changes: BankRecords::changes(&r.shape)?,
                    circuit: &bank,
                    bank: bank_table.clone(),
                };
                let stats = p.verify::<L>(&[view], st.slot, &self.accounts)?;
                (ms.partial, ms.instructions[7]) = lap.next();
                Some(stats)
            }
            None => None,
        };
        let seen = r.partial.map_or_else(Vec::new, |p| p.seen);
        Ok(Received { statement: st, ms, bytes, partial, seen, bank_circuit: bank, bank_table })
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
/// block's signatures (signer, signature, message) and the bank step's shape, key, vector values and
/// run order, at level `L`. Each proof computes its input vectors and witness again, as a prover pays
/// every slot.
pub struct Prover<L: Level> {
    pub epoch: BlsEpoch,
    pub cert: BlsCertificate,
    pub key_copies: Vec<Vec<FpBls381>>,
    pub cert_bits: Vec<bool>,
    pub cert_sig: [u8; 96],
    pub cert_h: G2Coords,
    pub sigs: Vec<(Sidecar<Fp25519>, Vec<([u8; 32], [u8; 64], Vec<u8>)>)>,
    pub bank_shape: Vec<u8>,
    pub bank: LoadedSlabCircuit,
    pub bank_values: Vec<u64>,
    pub bank_slrn: Vec<u8>,
    level: PhantomData<L>,
}

/// A prove's wall ms by part: epoch, certificate witnesses and proof, Ed25519 witnesses, Ed25519
/// proofs, bank witness, bank proof.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProveMs(pub [f64; 7]);

impl ProveMs {
    pub const NAMES: [&'static str; 7] =
        ["epoch table", "certificate witnesses", "certificate", "Ed25519 witnesses", "Ed25519", "bank witness", "bank step"];
}

impl<L: Level> Prover<L> {
    /// `r`'s bytes ([`SlotReceipt::to_bytes`]) at this prover's layouts.
    pub fn receipt_bytes(&self, r: &SlotReceipt<L>) -> Vec<u8> {
        let batches: Vec<&Sidecar<Fp25519>> = self.sigs.iter().map(|(sc, _)| sc).collect();
        r.to_bytes(&self.epoch, &self.cert, &batches)
    }

    /// Prove a slot whose shared fields are `shared`. `rng` gives the proofs' pads, masks and
    /// salts: [`XofRng::from_os`] for a receipt that leaves the prover, a fixed seed only to
    /// reproduce a measurement or a vector.
    pub fn prove(&self, shared: Vec<u8>, rng: &mut XofRng) -> Result<(SlotReceipt<L>, ProveMs), String> {
        let mut ms = [0.0; 7];
        let e = |e: dsig_sidecar::sidecar::SidecarError| format!("{e:?}");
        let t = Instant::now();
        let (_, epoch, table) = self.epoch.prove::<L::Bls>(&self.key_copies, rng).map_err(e)?;
        ms[0] = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let (copies, end) = cert_copies(&self.key_copies, &self.cert_bits);
        let pairing = pairing_copy(&self.cert_sig, &self.cert_h, &[end[1], end[2]]).ok_or("the signature does not decode")?;
        ms[1] = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let (_, cert) = self.cert.prove::<L::Bls>(&table, &copies, &pairing, rng).map_err(e)?;
        ms[2] = t.elapsed().as_secs_f64() * 1e3;
        let mut sigs = Vec::new();
        for (sc, items) in &self.sigs {
            let t = Instant::now();
            let copies: Vec<Vec<Fp25519>> = items.iter().map(|(k, s, m)| ed25519::witness(k, s, m)).collect();
            ms[3] += t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            sigs.push(sc.prove::<L::Ed>(&copies, rng).map_err(e)?.1);
            ms[4] += t.elapsed().as_secs_f64() * 1e3;
        }
        let t = Instant::now();
        let witness = self.bank.run(&self.bank_slrn, &self.bank_values).map_err(|e| format!("{e:?}"))?;
        let io: Vec<u64> = self.bank.pub_io_words().iter().map(|&i| witness[i]).collect();
        ms[5] = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let bank = prove_slab_circuit_transparent(&self.bank, &io, &witness, CONTEXT, L::BANK, Destination::Offchain, rng)
            .map_err(|e| format!("{e:?}"))?;
        ms[6] = t.elapsed().as_secs_f64() * 1e3;
        let proofs = SlotProofs { epoch, cert, sigs, bank };
        Ok((SlotReceipt { shared, shape: self.bank_shape.clone(), proofs, partial: None }, ProveMs(ms)))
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
/// panzk/alpenglow-cert`), and the bank step `<dir>/<slot>/solana_bank_step_open.{shape,slcl,vec,slrn}`
/// for the first directory of `bank_dirs` (`:`-separated) that holds it.
#[derive(Clone, Debug)]
pub struct Capture {
    pub root: std::path::PathBuf,
    pub slot: u64,
    pub carrier: u64,
    pub bank_dirs: String,
}

/// The bank step's inputs: its shape, its key (`SLCL`), vector values and run order, and the bank
/// hash it records.
pub struct BankInputs {
    pub shape: Vec<u8>,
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
            shape: at("solana_bank_step_open.shape")?,
            slcl: at("solana_bank_step_open.slcl")?,
            values,
            slrn: at("solana_bank_step_open.slrn")?,
            frozen: frozen.to_vec(),
        })
    }

    /// The slot's prover: the epoch's key copies of `ranks` voters, `cert`, the block's signatures
    /// in [`batch_sizes`] batches and the bank step.
    pub fn prover<L: Level>(
        &self,
        ranks: usize,
        cert: &dsig_sidecar::bls12381::alpenglow::FastCertificate,
        bank: BankInputs,
    ) -> Result<Prover<L>, String> {
        #[cfg(feature = "lean-native")]
        written_by_this_lean(self.slot, 0, &bank.shape, &bank.slcl)?;
        let e = |e: dsig_sidecar::sidecar::SidecarError| format!("{e:?}");
        let epoch = BlsEpoch::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(e)?;
        let wit = self.read(&format!("dsig-v2/crates/dsig-sidecar/circuits/alpenglow_keys_{}.wit", self.slot / 432_000))?;
        let key_copies = dsig_sidecar::bls12381::parse_witnesses(&wit, epoch.keys.circuit.in_size).map_err(e)?;
        let sigs = ed25519::wire_signatures(&self.read(&format!("consensus/solcap/mainnet/block-{}.wire", self.slot))?)
            .ok_or("the wire is not SVMWIRE1 transactions with their signers and signatures")?;
        let mut start = 0;
        let mut batches = Vec::new();
        for sc in batch_layouts::<L>(sigs.len())? {
            let k = sc.n;
            batches.push((sc, sigs[start..start + k].to_vec()));
            start += k;
        }
        Ok(Prover {
            epoch,
            cert: BlsCertificate::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(e)?,
            key_copies,
            cert_bits: cert.bits.clone(),
            cert_sig: cert.sig,
            cert_h: hash_to_g2(&cert.payload()),
            sigs: batches,
            bank_shape: bank.shape,
            bank: LoadedSlabCircuit::from_slcl_bytes(&bank.slcl).map_err(|e| format!("{e:?}"))?,
            bank_values: bank.values,
            bank_slrn: bank.slrn,
            level: PhantomData,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parts<'a>(signatures: usize, shared: &'a [u8], sigs: Vec<&'a [u8]>) -> ReceiptParts<'a> {
        ReceiptParts { level: Standard128::tag(), signatures, shared, epoch: b"epoch", cert: b"", sigs, shape: b"shape", bank: b"bank step", partial: b"" }
    }

    /// A receipt's frame reads back to the parts it was written from, whatever their lengths
    /// (empty parts and no signature batch included), so two different receipts never share
    /// bytes; and bytes that are not exactly one frame are refused: a byte more or fewer, any
    /// length or count word moved, the older tag, a level word past a byte.
    #[test]
    fn receipt_frame_reads_back_and_is_refused_when_not_exactly_one() {
        let shared = vec![7u8; 3 * SIGNATURE_BYTES + 5];
        let cases = [
            parts(3, &shared, vec![b"a", b"", b"ccc"]),
            parts(0, &shared, vec![]),
            parts(0, b"", vec![]),
            parts(1, &shared, vec![b""]),
        ];
        for p in &cases {
            let bytes = p.write();
            assert_eq!(ReceiptParts::read(&bytes).as_ref(), Ok(p));
            assert!(ReceiptParts::read(&[&bytes[..], &[0]].concat()).is_err(), "a byte appended");
            assert!(ReceiptParts::read(&bytes[..bytes.len() - 1]).is_err(), "the last byte removed");
            // Every word of the frame: the tag, the level, the signature count, each length and
            // the batch count. A word moved by one in either direction is no longer this frame.
            let mut words = vec![0, 8, 16];
            let mut at = 24;
            for k in 0..3 + p.sigs.len() + 3 {
                if k == 3 {
                    words.push(at);
                    at += 8;
                }
                words.push(at);
                at += 8 + u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize;
            }
            assert_eq!(at, bytes.len());
            for &w in &words {
                for d in [1u64, u64::MAX] {
                    let mut moved = bytes.clone();
                    let v = u64::from_le_bytes(moved[w..w + 8].try_into().unwrap()).wrapping_add(d);
                    moved[w..w + 8].copy_from_slice(&v.to_le_bytes());
                    match ReceiptParts::read(&moved) {
                        // The level and the signature count are words of their own: a moved one
                        // that still reads is another receipt's, never this one's.
                        Ok(q) => assert!((w == 8 || w == 16) && q != *p, "the word at {w} moved by {}", d as i64),
                        Err(_) => {}
                    }
                }
            }
        }
        let bytes = cases[0].write();
        let mut old = bytes.clone();
        old[..8].copy_from_slice(b"SLOTRCP1");
        assert_eq!(ReceiptParts::read(&old).unwrap_err(), "receipt: not SLOTRCP2");
        let mut wide = bytes.clone();
        wide[8..16].copy_from_slice(&256u64.to_le_bytes());
        assert_eq!(ReceiptParts::read(&wide).unwrap_err(), "receipt: no level word");
    }

    /// The signature count sizes the receiver's batch layouts before any check, so it is bounded
    /// by the shared fields' length: one signature for every 64 bytes at most.
    #[test]
    fn receipt_signature_count_is_bounded_by_its_shared_fields() {
        let shared = vec![0u8; 3 * SIGNATURE_BYTES + 5];
        assert!(ReceiptParts::read(&parts(3, &shared, vec![]).write()).is_ok());
        for n in [4, 1 << 20, usize::MAX] {
            let e = ReceiptParts::read(&parts(n, &shared, vec![]).write()).unwrap_err();
            assert!(e.starts_with("receipt: it counts"), "{n}: {e}");
        }
    }

    /// A block without signatures has no signature batch at either level (the layouts are not
    /// asked for a batch of none), and a count splits into the fewest equal batches the level's
    /// prover lays out, which hold every signature once.
    #[test]
    fn signature_batches_cover_the_count_at_both_levels() {
        fn check<L: Level>() {
            assert_eq!(batch_sizes::<L>(0), Ok(vec![]));
            assert!(batch_layouts::<L>(0).unwrap().is_empty());
            assert_eq!(batch_sizes::<L>(1), Ok(vec![1]));
            for n in [1110usize, 5000] {
                let sizes = batch_sizes::<L>(n).unwrap();
                assert_eq!(sizes.iter().sum::<usize>(), n, "{} {n}", L::name());
                let per = sizes[0];
                assert!(sizes.iter().all(|&k| 0 < k && k <= per), "{} {n}: {sizes:?}", L::name());
                // One batch fewer does not lay out.
                if sizes.len() > 1 {
                    assert!(ed25519::batch::<L::Ed>(n.div_ceil(sizes.len() - 1), L::PROFILE, Destination::Offchain).is_err());
                }
                println!("{}: {n} signatures in {} batches of at most {per}", L::name(), sizes.len());
            }
        }
        check::<Everyday80>();
        check::<Standard128>();
    }

    /// Each level pairs its sidecar profile with the challenge field Lean's schedule check assumes
    /// (`Dsig.Crypto.EcfftSchedules`: base field under `batch80`, quadratic extension under
    /// `batch128`) and its bank target, and the two levels' words differ.
    #[test]
    fn levels_pair_profile_challenge_field_and_bank_target() {
        assert_eq!((Everyday80::PROFILE, Everyday80::BANK), (CircleP256Profile::Everyday80, BinTarget::Everyday80));
        assert_eq!((Standard128::PROFILE, Standard128::BANK), (CircleP256Profile::Standard128, BinTarget::Qrom128));
        assert_eq!(<<Everyday80 as Level>::Bls as Scalar>::BYTES, 48);
        assert_eq!(<<Everyday80 as Level>::Ed as Scalar>::BYTES, 32);
        assert_eq!(<<Standard128 as Level>::Bls as Scalar>::BYTES, 96);
        assert_eq!(<<Standard128 as Level>::Ed as Scalar>::BYTES, 64);
        assert_ne!(Everyday80::tag(), Standard128::tag());
    }

    /// A number of a shape: base-128 digits, least first.
    #[cfg(feature = "lean-native")]
    fn number(mut n: usize) -> Vec<u8> {
        let mut o = Vec::new();
        while n >= 128 {
            o.push((n % 128 + 128) as u8);
            n /= 128;
        }
        o.push(n as u8);
        o
    }

    /// The bytes of a shape of one form with `n` changes of it, each of two images of `len` bytes,
    /// `edit` applied to the form's fields (old, new, opened, differing word, read, parts, graft),
    /// then the order and the picks (`PanZk.Solana.BankOpen.encode`).
    #[cfg(feature = "lean-native")]
    fn shape_with(n: usize, len: usize, edit: impl FnOnce(&mut [Vec<u8>; 7]), order: &[usize], picks: &[(usize, usize)]) -> Vec<u8> {
        let image = [vec![1], number(len)].concat();
        let mut change = [image.clone(), image, vec![0], vec![0], vec![0], vec![0], vec![0]];
        edit(&mut change);
        let mut o = [vec![1], change.concat(), number(n), number(order.len())].concat();
        order.iter().for_each(|&m| o.extend(number(m)));
        o.extend(number(picks.len()));
        picks.iter().for_each(|&(back, index)| o.extend([number(back), number(index)].concat()));
        o
    }

    #[cfg(feature = "lean-native")]
    fn shape(n: usize, len: usize, edit: impl FnOnce(&mut [Vec<u8>; 7])) -> Vec<u8> {
        shape_with(n, len, edit, &(0..n).collect::<Vec<_>>(), &[])
    }

    /// The key is computed for a shape that reads as exactly one, checks and has at most the limit's
    /// words, and refused otherwise with the reason; the refusals past the limit name what was
    /// counted before the circuit was built.
    #[cfg(feature = "lean-native")]
    #[test]
    fn bank_key_is_computed_from_a_shape_that_checks_within_the_limit() {
        let ok = shape(3, 174, |_| ());
        let t = Instant::now();
        let key = lean_open_key(&ok, BANK_WORDS).unwrap();
        println!("first key of a process (the Lean modules' initialization in it): {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
        let words = LoadedSlabCircuit::from_slcl_bytes(&key).unwrap().num_words() as u64;
        assert_eq!(lean_open_key(&ok, words).as_ref(), Ok(&key), "a circuit of exactly the limit");
        let refused = |b: &[u8], limit: u64, why: &str| {
            let e = lean_open_key(b, limit).unwrap_err();
            assert!(e.contains(why), "{e:?} does not say {why:?}");
        };
        refused(&ok, words - 1, &format!("circuit is {words} words"));
        // Another differing word is another key.
        assert_ne!(lean_open_key(&shape(3, 174, |c| c[3] = vec![1]), BANK_WORDS).unwrap(), key);
        // Changes that do not check: no side, an image too short or too long, a differing word past
        // the root output.
        for edit in [
            (|c: &mut [Vec<u8>; 7]| (c[0], c[1]) = (vec![0], vec![0])) as fn(&mut [Vec<u8>; 7]),
            |c| c[0] = vec![1, 72],
            |c| c[1] = vec![1, 0xff, 0xff, 0xff, 0x7f],
            |c| c[3] = vec![24],
        ] {
            refused(&shape(3, 174, edit), BANK_WORDS, "does not check");
        }
        // Orders that do not list every change once.
        for order in [&[0, 1][..], &[0, 1, 1], &[0, 1, 3], &[0, 1, 2, 2]] {
            refused(&shape_with(3, 174, |_| (), order, &[]), BANK_WORDS, "does not check");
        }
        // Old sides read from records: refused for a step on its own, taken with as many steps before
        // it as a pick goes back, and never with fewer picks than reads or a step that is not back.
        let reads = |picks: &[(usize, usize)]| shape_with(3, 174, |c| c[4] = vec![1], &[2, 0, 1], picks);
        let picks = [(1, 7), (2, 0), (1, 300)];
        refused(&reads(&picks), BANK_WORDS, "does not check");
        assert!(lean_step_key(&reads(&picks), BANK_WORDS, 1).unwrap_err().contains("does not check"));
        let step = lean_step_key(&reads(&picks), BANK_WORDS, 2).unwrap();
        assert_eq!((step.records.added, step.records.read, step.records.opened, &step.picks[..]), (3, 3, 0, &picks[..]));
        assert!(LoadedSlabCircuit::from_slcl_bytes(&step.slcl).is_ok(), "a step that opens no old side loads");
        // The prover's own reading of a shape's records is the key's.
        assert_eq!(BankRecords::of_shape(&reads(&picks)), Ok((step.records, step.picks)));
        let alone = lean_step_key(&ok, BANK_WORDS, 0).unwrap();
        assert_eq!(BankRecords::of_shape(&ok), Ok((alone.records, alone.picks)));
        for bad in [&picks[..2], &[(1, 7), (0, 0), (1, 300)]] {
            assert!(lean_step_key(&reads(bad), BANK_WORDS, 2).unwrap_err().contains("does not check"));
        }
        // Bytes that are not one shape: a flag that is not 0 or 1, a number with a zero last
        // digit, a byte more, a byte less, a count past the end.
        refused(&shape(3, 174, |c| c[6] = vec![2]), BANK_WORDS, "not one shape");
        refused(&shape(3, 174, |c| c[3] = vec![0x80, 0]), BANK_WORDS, "not one shape");
        refused(&[&ok[..], &[0]].concat(), BANK_WORDS, "not one shape");
        refused(&ok[..ok.len() - 1], BANK_WORDS, "not one shape");
        refused(&[&[2], &ok[1..]].concat(), BANK_WORDS, "not one shape");
        refused(b"", BANK_WORDS, "not one shape");
        // Past the limit before the circuit is laid out: the bytes, a number's digits, the chunks
        // of the images.
        refused(&vec![0; BANK_WORDS as usize / 16 + 1], BANK_WORDS, "the shape is 1048577 bytes");
        refused(&[&[0xff; 10][..], &[1]].concat(), BANK_WORDS, "more than ten digits");
        refused(&shape(1000, 10 << 20, |_| ()), BANK_WORDS, "20480000 chunks");
    }

    /// A kept bank step is taken when its circuit is the one its shape has today, for its place in its
    /// span; one of another circuit, or of a shape written before a form carried its count, is refused
    /// with the command that writes it again.
    #[cfg(feature = "lean-native")]
    #[test]
    fn a_kept_bank_step_of_an_older_format_is_named() {
        let now = shape(3, 174, |_| ());
        let slcl = lean_open_key(&now, BANK_WORDS).unwrap();
        assert_eq!(written_by_this_lean(7, 0, &now, &slcl), Ok(()));
        let read = shape_with(3, 174, |c| c[4] = vec![1], &[2, 0, 1], &[(1, 7), (1, 0), (1, 3)]);
        let read_slcl = lean_step_key(&read, BANK_WORDS, 1).unwrap().slcl;
        assert_eq!(written_by_this_lean(7, 1, &read, &read_slcl), Ok(()));
        let image = [vec![1], number(174)].concat();
        let change = [&image[..], &image, &[0; 5]].concat();
        let uncounted = [number(3), change.repeat(3), number(3), vec![0, 1, 2, 0]].concat();
        for (shape, slcl, before, why) in [
            (&uncounted, &slcl, 0, "not one shape"),
            (&now, &read_slcl, 0, "the circuit beside its shape"),
            (&read, &read_slcl, 0, "does not check"),
        ] {
            let e = written_by_this_lean(7, before, shape, slcl).unwrap_err();
            assert!(e.contains(why) && e.contains("replay block-7.bank"), "{e}");
        }
    }

    /// The key's computation needs no stack in proportion to the shape, which is the prover's: a
    /// slot's worth of changes on a thread with a quarter of the default stack.
    #[cfg(feature = "lean-native")]
    #[test]
    fn bank_key_of_a_large_shape_needs_little_stack() {
        // Two thousand forms of one change each.
        let one = shape(1, 3835, |c| c[2] = vec![4, 0, 1, 2, 3]);
        let mut large = number(2000);
        // The form and its count: all but the count of forms, and the order `[0]` and picks `[]`.
        large.extend(one[1..one.len() - 3].repeat(2000));
        large.extend(number(2000));
        (0..2000).for_each(|m| large.extend(number(m)));
        large.push(0);
        let key = std::thread::Builder::new()
            .stack_size(512 << 10)
            .spawn(move || lean_open_key(&large, BANK_WORDS))
            .unwrap()
            .join()
            .unwrap()
            .unwrap();
        assert_eq!(&key[..4], b"SLCL");
    }

    fn certificate() -> dsig_sidecar::bls12381::alpenglow::FastCertificate {
        dsig_sidecar::bls12381::alpenglow::FastCertificate {
            slot: 9,
            block_id: [3; 32],
            shred_version: 1,
            bits: vec![true, false, true],
            sig: [5; 96],
        }
    }

    fn opening(parent_id: usize, root: usize, header: usize, tail: usize) -> String {
        let hex = |n: usize| "ab".repeat(n);
        let shred = format!("[\"{}\", \"{}\", \"{}\"]", hex(header), hex(7), hex(tail));
        format!(
            "{{\"parent\": [8, \"{}\"], \"prefix\": [\"{}\", \"{}\"], \"shreds\": [{}]}}",
            hex(parent_id),
            hex(root),
            hex(20),
            vec![shred; 5].join(", ")
        )
    }

    /// The shared fields are written at the widths the Lean reader takes them
    /// (`Solana.SlotReceipt.input`): a capture with a field of another length is refused where it
    /// is written, and the entries begin where [`shared_entries_at`] says.
    #[test]
    fn shared_fields_are_written_at_the_readers_widths() {
        let entries = [&b"SOLENT01"[..], &1u32.to_le_bytes(), &[0u8; 40], &1u32.to_le_bytes()].concat();
        let wire = [&b"SVMWIRE1"[..], &3u16.to_le_bytes(), &[1, 2, 3]].concat();
        let shared = shared_from_capture(&certificate(), &opening(32, 20, 24, 152), &entries, &wire).unwrap();
        let at = shared_entries_at(&shared).unwrap();
        assert_eq!(shared.len() - at, 4 + 40 + 4 + 2 + 3);
        assert_eq!(shared[at..at + 4], 1u32.to_le_bytes());
        for (what, json) in [
            ("parent BlockId", opening(31, 20, 24, 152)),
            ("batch root", opening(32, 19, 24, 152)),
            ("shred header", opening(32, 20, 25, 152)),
            ("chained root and siblings", opening(32, 20, 24, 151)),
        ] {
            assert!(shared_from_capture(&certificate(), &json, &entries, &wire).is_err(), "{what}");
        }
        let ok = opening(32, 20, 24, 152);
        assert!(shared_from_capture(&certificate(), &ok, b"SOLENT01\x01", &wire).is_err(), "entries without a count");
        assert!(shared_from_capture(&certificate(), &ok, &entries[..entries.len() - 1], &wire).is_err(), "a short entry");
        let two = [&wire[..], &1u16.to_le_bytes(), &[9]].concat();
        assert!(shared_from_capture(&certificate(), &ok, &entries, &two).is_err(), "a transaction no entry counts");
    }
}
