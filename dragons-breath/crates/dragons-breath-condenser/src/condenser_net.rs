//! The condenser as three OS processes talking TCP: one shard per rival vendor, each holding one share
//! of every private value of a [`TensorProgram`] and evaluating all barriers through the shared
//! active-malicious 3PC engine [`dark_3pc_core`] (`ZmExt2` = `F_p61 x F_m61` with `Ext2` SPDZ MACs).
//!
//! ## Roles
//! * Shards (`dragon_condenser_shard`, indices 0 = AMD SEV-SNP, 1 = Intel TDX, 2 = AWS Nitro). Each
//!   generates an ephemeral `X448` + `Ed448` session identity bound into TEE `report_data`, presents vendor evidence, verifies the whole
//!   [`TriadPolicy`] triad itself, and links to its two peers over channels only the attested key holders can
//!   use. Pairwise `dark-3pc-core` seeds are negotiated exclusively inside each pairwise attested channel so
//!   no third shard ever observes a pair's seed, while the joint public-coin seed comes from a commit-reveal
//!   of one contribution per shard through [`TriadSeed::provision`].
//! * Client ([`run_session`]): the owner of the data. It verifies the triad, shares the private leaves,
//!   and relays droplets to the miner [`Pool`]. No client-dealt Beaver/daBit correlation tape is needed:
//!   [`dark_3pc_core::Party`] generates, sacrifices, and MAC-checks all correlations between the shards.
//!
//! ## A contraction `Y = A W`
//! Each shard exports its authenticated `ZmExt2` share of `A` to co-held 3-party `M31` shares
//! `(x_mine, x_held)` via [`Party::convert_to_coheld_mod_checked`], then sprays both shares with
//! pairwise-seeded [`Sprayer::new_share`] so adjacent shards derive identical droplets, residuals,
//! and peeled output shares. The pool receives the three `mine` query shares of droplet `m`, multiplies
//! their sum by `W` once, and returns co-held additive shares `(y_mine, y_held)` to each shard. The
//! shards import and open the spark check residuals via [`Party::import_from_coheld_mod_checked`], drop
//! droplets whose residual is nonzero, peel both `(y_share_mine, y_share_held)` of `A W`, import back
//! into `ZmExt2` via [`Party::import_from_coheld_mod_checked`] (binding every shard against any single-party
//! `Delta` injection across the `M31` boundary), and apply exact rounded right-shift requantization.
//!
//! ## Trust
//! Active-malicious security with abort under at most one corrupt shard (`Pr[forge] < 2^-121.97` via `Ext2`
//! MACs and sacrificed Beaver/bit checks in [`dark_3pc_core`]). Real hardware attestation plugs in behind
//! [`Attestor`]; synthetic PKI testing (`PkiAttestor`) is strictly gated behind the non-default
//! `insecure-synthetic-pki` feature.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::{self, BufWriter, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::os::unix::net::{UnixListener, UnixStream};
use std::panic::{catch_unwind, AssertUnwindSafe};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use dark_3pc_core::{Arith, Aw, Mesh, Party, Zm, ZmExt2};
use dragons_breath_core::field::{fadd, Mat, Xof, P};
use dragons_breath_core::raa::WeightHint;
use dragons_breath_core::security::{Params, SecurityTier};
use dragons_breath_core::spray::{catalyze, decode_response, encode_response, Droplet, SprayError, Sprayer};

use crate::program::{IMat, NodeId, Op, TensorProgram, FRAC, RANGE};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use crate::tee_triad::{report_data_binding, sha384, TrustAnchors, VerifyPolicy, VerifyTime};
use crate::tee_triad::{EnclaveOffer, Evidence, NonceLedger, QuoteEnvelope, TriadPolicy, TriadSeed, Vendor};
use dregg_id::ed448::{
    Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN,
};
use dregg_id::node::{NodeDescriptor, OperatorId, TeeVendorTag};
use dregg_id::transport::ClientVerifyPolicy;

use crate::net_pool::ClientIdentity;
use crate::wire::{self, os_random, Channel, Keypair, Reader, Writer};

const HELLO: u8 = 1;
/// Domain separation for a client's Ed448 signature over `shard ‖ timestamp_le8 ‖ nonce`.
const HELLO_SIGN_CTX: &[u8] = b"DRAGONSBREATH/CONDENSER/HELLO/v2";
/// `HELLO ‖ nonce ‖ shard ‖ timestamp_le8` or the same `‖ client_vk ‖ sig`.
const HELLO_OPEN_LEN: usize = 1 + 32 + 1 + 8;
const HELLO_SIGNED_LEN: usize = HELLO_OPEN_LEN + PUBLIC_KEY_LEN + SIGNATURE_LEN;
/// A `HELLO` timestamp more than this far from the shard's clock is refused.
const HELLO_FRESHNESS_S: i64 = 60;
/// Admitted signed nonces held at once. Entries leave once their `HELLO` is past the freshness
/// window (it would be refused as stale anyway); insertion needs a valid signature and an offer
/// token, so at the default rate the set holds a few hundred. Full means refuse.
const HELLO_SEEN_CAP: usize = 1 << 16;
/// `PEER ‖ index ‖ nonce`.
const PEER_GREETING_LEN: usize = 1 + 1 + 32;
/// Absolute deadline for the unauthenticated `HELLO` / `PEER` greeting, before any TEE quote or
/// `DRGNET01` handshake is spent on the connection.
const GREETING_TIMEOUT: Duration = Duration::from_secs(5);
/// Greetings being read at once. A new connection past this evicts the oldest still-silent one,
/// so strangers that connect and say nothing cost only each other: a real client writes its
/// greeting with the connect and is never the oldest.
const MAX_PENDING_GREETINGS: usize = 64;
/// Admitted `HELLO`s and well-formed `PEER` greetings waiting for the session loop; overflow is
/// closed.
const MAX_QUEUED_HELLOS: usize = 16;
const MAX_QUEUED_PEERS: usize = 16;
/// Absolute deadline from an admitted greeting through the `DRGNET01` handshake.
const HANDSHAKE_DEADLINE: Duration = Duration::from_secs(20);
const OFFER: u8 = 2;
const PEER: u8 = 4;
const SETUP: u8 = 10;
const DROPLETS: u8 = 11;
/// Smallest encoding of one droplet share inside `DROPLETS`: `u64` length and the query header.
const DROPLET_SHARE_MIN_BYTES: usize = 8 + dragons_breath_core::spray::HEADER_BYTES;
const RESPONSES: u8 = 12;
const DONE: u8 = 13;
const FAILED: u8 = 14;
const COMMIT: u8 = 20;
const REVEAL: u8 = 21;
const PAIR_SEED: u8 = 24;
const MPC_FRAME: u8 = 25;
const MPC_EOF: u8 = 26;

/// Droplet batches a stage may request before giving up.
const MAX_BATCHES: usize = 8;

/// `P61 = 2^61 - 2^54 + 1` and `M61 = 2^61 - 1` constants for exact `2^-k` scaling in `Zm`.
const P61_CONST: u64 = (1u64 << 61) - (1u64 << 54) + 1;
const M61_CONST: u64 = (1u64 << 61) - 1;
const M31_Q: u64 = P as u64;

static MESH_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug)]
pub enum NetError {
    Io(io::Error),
    Protocol(String),
}

impl std::fmt::Display for NetError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NetError::Io(e) => write!(f, "io: {e}"),
            NetError::Protocol(m) => f.write_str(m),
        }
    }
}
impl std::error::Error for NetError {}
impl From<io::Error> for NetError {
    fn from(e: io::Error) -> Self {
        NetError::Io(e)
    }
}

fn proto<T>(m: impl Into<String>) -> Result<T, NetError> {
    Err(NetError::Protocol(m.into()))
}

fn debug_err<E: std::fmt::Debug>(e: E) -> NetError {
    NetError::Protocol(format!("{e:?}"))
}

// ---------------------------------------------------------------------------------------------
// Attestation
// ---------------------------------------------------------------------------------------------

/// A shard's source of evidence and its pinned policy.
pub trait Attestor {
    /// Which vendor slot this enclave fills.
    fn vendor(&self) -> Vendor;
    /// Evidence whose user-data slot carries [`report_data_binding`] of `nonce` and `shard_pubkey`.
    fn offer(&self, nonce: &[u8; 32], shard_pubkey: [u8; 32]) -> EnclaveOffer;
    /// What this shard demands of the whole triad for a session.
    fn policy(&self, nonce: [u8; 32]) -> TriadPolicy;
}

/// Default test image labels for synthetic PKI integration tests (in vendor order).
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
pub const TEST_BINS: [&[u8]; 3] = [
    b"snp-condenser-net-v1",
    b"tdx-condenser-net-v1",
    b"nitro-condenser-net-v1",
];

fn unix_now() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0)
}

/// Synthetic PKI attestor backed by explicit per-session test roots and `tee_verify_core::synthetic`.
/// Strictly gated behind `#[cfg(any(test, feature = "insecure-synthetic-pki"))]`: never compiled
/// into default production builds.
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
pub struct PkiAttestor {
    vendor: Vendor,
    pki: tee_verify_core::synthetic::Pki,
    measurement: [u8; 48],
    anchors: TrustAnchors,
    allowed_measurements: BTreeMap<Vendor, std::collections::BTreeSet<[u8; 48]>>,
}

#[cfg(any(test, feature = "insecure-synthetic-pki"))]
impl PkiAttestor {
    pub fn new(
        vendor: Vendor,
        pki: tee_verify_core::synthetic::Pki,
        measurement: [u8; 48],
        anchors: TrustAnchors,
        allowed_measurements: BTreeMap<Vendor, std::collections::BTreeSet<[u8; 48]>>,
    ) -> Result<Self, String> {
        let now = unix_now();
        tee_verify_core::synthetic::check_key(vendor, &pki.leaf_key)?;
        tee_verify_core::verify_chain(
            &[&pki.leaf, &pki.int, &pki.root],
            std::slice::from_ref(&pki.root),
            now,
        )
        .map_err(|e| format!("PKI is not a valid chain: {e}"))?;
        Ok(Self {
            vendor,
            pki,
            measurement,
            anchors,
            allowed_measurements,
        })
    }

    pub fn load(
        vendor: Vendor,
        dir: &Path,
        measurement: [u8; 48],
        anchors: TrustAnchors,
        allowed_measurements: BTreeMap<Vendor, std::collections::BTreeSet<[u8; 48]>>,
    ) -> Result<Self, String> {
        let pki = tee_verify_core::synthetic::Pki::read_dir(dir)?;
        Self::new(vendor, pki, measurement, anchors, allowed_measurements)
    }

    /// Build the default allowed-measurements map for [`TEST_BINS`].
    pub fn default_test_measurements() -> BTreeMap<Vendor, std::collections::BTreeSet<[u8; 48]>> {
        let mut allowed = BTreeMap::new();
        allowed.insert(Vendor::AmdSevSnp, std::collections::BTreeSet::from([sha384(TEST_BINS[0])]));
        allowed.insert(Vendor::IntelTdx, std::collections::BTreeSet::from([tee_verify_core::synthetic::measured(Vendor::IntelTdx, sha384(TEST_BINS[1]))]));
        allowed.insert(Vendor::AwsNitro, std::collections::BTreeSet::from([sha384(TEST_BINS[2])]));
        allowed
    }
}

#[cfg(any(test, feature = "insecure-synthetic-pki"))]
impl Attestor for PkiAttestor {
    fn vendor(&self) -> Vendor {
        self.vendor
    }

    fn offer(&self, nonce: &[u8; 32], shard_pubkey: [u8; 32]) -> EnclaveOffer {
        let rd = report_data_binding(nonce, &shard_pubkey);
        let evidence = tee_verify_core::synthetic::evidence(
            self.vendor,
            &self.pki,
            self.measurement,
            rd,
            unix_now(),
        )
        .expect("validated PkiAttestor produces synthetic evidence");
        EnclaveOffer {
            evidence,
            shard_pubkey,
        }
    }

    fn policy(&self, nonce: [u8; 32]) -> TriadPolicy {
        TriadPolicy {
            anchors: self.anchors.clone(),
            verify_policy: VerifyPolicy::chain_only_offline(),
            time: VerifyTime::at(unix_now()),
            allowed_measurements: self.allowed_measurements.clone(),
            session_nonce: nonce,
        }
    }
}

pub fn vendor_index(v: Vendor) -> usize {
    match v {
        Vendor::AmdSevSnp => 0,
        Vendor::IntelTdx => 1,
        Vendor::AwsNitro => 2,
    }
}

fn tee_vendor_tag(v: Vendor) -> TeeVendorTag {
    match v {
        Vendor::AmdSevSnp => TeeVendorTag::AmdSevSnp,
        Vendor::IntelTdx => TeeVendorTag::IntelTdx,
        Vendor::AwsNitro => TeeVendorTag::AwsNitro,
    }
}

fn evidence_quote_digest(ev: &Evidence) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRAGONSBREATH/CONDENSER/QUOTE/v1");
    match ev {
        Evidence::SevSnp { report, vcek, ask, ark } => {
            h.update(&[0]);
            h.update(report);
            h.update(vcek);
            h.update(ask);
            h.update(ark);
        }
        Evidence::Tdx(b) => {
            h.update(&[1]);
            h.update(b);
        }
        Evidence::Nitro(b) => {
            h.update(&[2]);
            h.update(b);
        }
    }
    *h.finalize().as_bytes()
}

fn put_offer(w: &mut Writer, o: &EnclaveOffer) {
    w.u8(vendor_index(o.evidence.vendor()) as u8);
    match &o.evidence {
        Evidence::SevSnp {
            report,
            vcek,
            ask,
            ark,
        } => {
            w.bytes(report);
            w.bytes(vcek);
            w.bytes(ask);
            w.bytes(ark);
        }
        Evidence::Tdx(b) | Evidence::Nitro(b) => w.bytes(b),
    }
    w.raw(&o.shard_pubkey);
}

fn get_offer(r: &mut Reader) -> io::Result<EnclaveOffer> {
    let kind = r.u8()?;
    let evidence = match kind {
        0 => Evidence::SevSnp {
            report: r.bytes()?.to_vec(),
            vcek: r.bytes()?.to_vec(),
            ask: r.bytes()?.to_vec(),
            ark: r.bytes()?.to_vec(),
        },
        1 => Evidence::Tdx(r.bytes()?.to_vec()),
        2 => Evidence::Nitro(r.bytes()?.to_vec()),
        _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "unknown vendor")),
    };
    Ok(EnclaveOffer {
        evidence,
        shard_pubkey: r.array()?,
    })
}

// ---------------------------------------------------------------------------------------------
// Program validation & codec
// ---------------------------------------------------------------------------------------------

fn clip_limits(lo: i64, hi: i64) -> Result<(i64, i64), NetError> {
    if lo > hi || lo > RANGE || hi < -RANGE {
        return proto("clip range lies outside the representable values");
    }
    Ok((lo.max(-RANGE), hi.min(RANGE)))
}

/// Whether every node of `prog` has an exact 3PC shared-evaluation rule.
pub fn check_supported(prog: &TensorProgram) -> Result<(), NetError> {
    for (i, op) in prog.ops.iter().enumerate() {
        match op {
            Op::Input { .. }
            | Op::Param { .. }
            | Op::Public { .. }
            | Op::Contract { .. }
            | Op::MatMulPriv { .. }
            | Op::BatchedEinsum { .. }
            | Op::Add { .. }
            | Op::Sub { .. }
            | Op::Neg { .. }
            | Op::ClipVjp { .. }
            | Op::SgdUpdate { .. } => {}
            Op::Clip { lo, hi, .. } => {
                clip_limits(*lo, *hi)?;
            }
            other => return proto(format!("node {i}: {other:?} has no shared evaluation")),
        }
    }
    Ok(())
}

fn put_program(w: &mut Writer, p: &TensorProgram) -> Result<(), NetError> {
    check_supported(p)?;
    w.u64(p.ops.len() as u64);
    for op in &p.ops {
        let (tag, f): (u8, Vec<u64>) = match *op {
            Op::Input { r, c, bound } => (0, vec![r as u64, c as u64, bound as u64]),
            Op::Param { r, c, bound } => (1, vec![r as u64, c as u64, bound as u64]),
            Op::Public { r, c, bound } => (2, vec![r as u64, c as u64, bound as u64]),
            Op::Contract { a, w, trans_w } => (3, vec![a as u64, w as u64, trans_w as u64]),
            Op::MatMulPriv { a, b, ta, tb } => (4, vec![a as u64, b as u64, ta as u64, tb as u64]),
            Op::BatchedEinsum { a, b, batch, ta, tb } => {
                (5, vec![a as u64, b as u64, batch as u64, ta as u64, tb as u64])
            }
            Op::Add { a, b } => (6, vec![a as u64, b as u64]),
            Op::Sub { a, b } => (7, vec![a as u64, b as u64]),
            Op::Neg { a } => (8, vec![a as u64]),
            Op::Clip { a, lo, hi } => (9, vec![a as u64, lo as u64, hi as u64]),
            Op::ClipVjp { x, dy, lo, hi } => (10, vec![x as u64, dy as u64, lo as u64, hi as u64]),
            Op::SgdUpdate { param, grad, lr_shift } => {
                (11, vec![param as u64, grad as u64, lr_shift as u64])
            }
            _ => return proto("unsupported node"),
        };
        w.u8(tag);
        w.u8(f.len() as u8);
        f.into_iter().for_each(|v| w.u64(v));
    }
    Ok(())
}

/// Rebuilds the program node by node, so shapes and the range invariant are re-checked by the receiver.
fn get_program(r: &mut Reader) -> Result<TensorProgram, NetError> {
    let n = r.size()?;
    if n > 4096 {
        return proto("program too long");
    }
    let mut p = TensorProgram::new();
    for _ in 0..n {
        let tag = r.u8()?;
        let len = r.u8()? as usize;
        let f: Vec<u64> = (0..len).map(|_| r.u64()).collect::<io::Result<_>>()?;
        let want = [3, 3, 3, 3, 4, 5, 2, 2, 1, 3, 4, 3].get(tag as usize);
        if want != Some(&len) {
            return proto("malformed node");
        }
        let id = |i: usize| -> Result<usize, NetError> {
            let v = f[i] as usize;
            if v < p.ops.len() {
                Ok(v)
            } else {
                proto("forward reference")
            }
        };
        let dim = |i: usize| -> Result<usize, NetError> {
            match f[i] {
                v @ 1..=65536 => Ok(v as usize),
                _ => proto("dimension out of range"),
            }
        };
        let op = match tag {
            0 => Op::Input { r: dim(0)?, c: dim(1)?, bound: f[2] as i64 },
            1 => Op::Param { r: dim(0)?, c: dim(1)?, bound: f[2] as i64 },
            2 => Op::Public { r: dim(0)?, c: dim(1)?, bound: f[2] as i64 },
            3 => Op::Contract { a: id(0)?, w: id(1)?, trans_w: f[2] != 0 },
            4 => Op::MatMulPriv { a: id(0)?, b: id(1)?, ta: f[2] != 0, tb: f[3] != 0 },
            5 => Op::BatchedEinsum {
                a: id(0)?,
                b: id(1)?,
                batch: dim(2)?,
                ta: f[3] != 0,
                tb: f[4] != 0,
            },
            6 => Op::Add { a: id(0)?, b: id(1)? },
            7 => Op::Sub { a: id(0)?, b: id(1)? },
            8 => Op::Neg { a: id(0)? },
            9 => Op::Clip { a: id(0)?, lo: f[1] as i64, hi: f[2] as i64 },
            10 => Op::ClipVjp { x: id(0)?, dy: id(1)?, lo: f[2] as i64, hi: f[3] as i64 },
            _ => Op::SgdUpdate {
                param: id(0)?,
                grad: id(1)?,
                lr_shift: f[2].min(u32::MAX as u64) as u32,
            },
        };
        p.add(op).map_err(debug_err)?;
    }
    Ok(p)
}

/// Spraying settings of a session.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionConfig {
    pub tier: SecurityTier,
    /// Mask blocks `T`.
    pub ramp_t: usize,
    /// Row blocks per contraction (capped by the row count).
    pub k_rows: usize,
    /// Droplets sent beyond the `k + T` needed, in every batch.
    pub spare: usize,
}

impl Default for SessionConfig {
    fn default() -> Self {
        SessionConfig { tier: SecurityTier::Everyday80, ramp_t: 2, k_rows: 4, spare: 2 }
    }
}

fn tier_code(t: SecurityTier) -> u8 {
    match t {
        SecurityTier::Everyday80 => 0,
        SecurityTier::Standard128 => 1,
        SecurityTier::TestFast => 2,
    }
}

// ---------------------------------------------------------------------------------------------
// Additive M31 boundary share helpers (client <-> shards; internal MPC uses dark-3pc-core ZmExt2)
// ---------------------------------------------------------------------------------------------

fn split_m31(m: &Mat, rng: &mut Xof) -> [Mat; 3] {
    let a = Mat::rand(m.r, m.c, rng);
    let b = Mat::rand(m.r, m.c, rng);
    let mut c = m.clone();
    c.sub_assign(&a);
    c.sub_assign(&b);
    [a, b, c]
}

fn reconstruct_m31(s: [&Mat; 3]) -> Mat {
    let mut m = s[0].clone();
    m.add_assign(s[1]);
    m.add_assign(s[2]);
    m
}

// ---------------------------------------------------------------------------------------------
// Transcript
// ---------------------------------------------------------------------------------------------

/// Record kinds of a shard transcript: everything the shard holds or receives.
pub mod record {
    /// Its share of a private leaf.
    pub const LEAF: u8 = 1;
    /// Its share of an evaluated node.
    pub const NODE: u8 = 2;
    /// A peer's `dark-3pc-core` protocol message words (low 32-bit halves).
    pub const PEER_XOR: u8 = 3;
    /// A peer's `dark-3pc-core` full-width `Fp61` / `Fm61` masked opening words (high 31 bits).
    pub const PEER_ADD: u8 = 4;
    /// Its share of a pool response.
    pub const RESPONSE: u8 = 5;
    /// The opened spark check residual of one droplet batch.
    pub const RESIDUAL: u8 = 6;
    /// Its share of a droplet query.
    pub const QUERY: u8 = 7;
}

/// One parsed transcript record.
#[derive(Clone, Debug)]
pub struct Record {
    pub kind: u8,
    pub node: u32,
    pub words: Vec<u32>,
}

pub fn read_transcript(bytes: &[u8]) -> io::Result<Vec<Record>> {
    let mut r = Reader(bytes);
    let mut out = Vec::new();
    while !r.0.is_empty() {
        let kind = r.u8()?;
        let node = r.u64()? as u32;
        out.push(Record { kind, node, words: r.u32s()? });
    }
    Ok(out)
}

#[derive(Default)]
struct Transcript(Option<BufWriter<File>>);

impl Transcript {
    fn record(&mut self, kind: u8, node: usize, words: &[u32]) -> io::Result<()> {
        let Some(f) = &mut self.0 else { return Ok(()) };
        let mut w = Writer::default();
        w.u8(kind);
        w.u64(node as u64);
        w.u32s(words);
        f.write_all(&w.0)
    }

    fn flush(&mut self) -> io::Result<()> {
        if let Some(f) = &mut self.0 {
            f.flush()?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// Exact `dark-3pc-core` (`ZmExt2`) evaluation of `TensorProgram`
// ---------------------------------------------------------------------------------------------

fn inv_pow2_zm(k: u32) -> (u64, u64) {
    let half = ((P61_CONST + 1) / 2, (M61_CONST + 1) / 2);
    (0..k).fold((1u64, 1u64), |acc, _| Zm::mul(acc, half))
}

fn transpose_aw(x: &Aw<ZmExt2>, r: usize, c: usize) -> Aw<ZmExt2> {
    let mut idx = Vec::with_capacity(r * c);
    for j in 0..c {
        for i in 0..r {
            idx.push(i * c + j);
        }
    }
    x.gather(&idx)
}

/// Active-malicious exact Euclidean rounded right-shift `floor((x + 2^(k-1)) / 2^k)` via `dark-3pc-core`.
fn shift_round_zm(party: &mut Party, x: &Aw<ZmExt2>, k: u32) -> Result<Aw<ZmExt2>, String> {
    if k == 0 {
        return Err("shift by zero".into());
    }
    if k > 30 {
        return Ok(Aw::zeros(x.len()));
    }
    let a = party.add_const_a::<ZmExt2>(x, Zm::from_i128(1i128 << (k - 1)));
    let (rem_mine, rem_held) = party.convert_to_coheld_mod_checked(&a, 1u64 << k, 32);
    let rem = party.import_from_coheld_mod_checked(&rem_mine, &rem_held, 1u64 << k, false);
    Ok(a.sub(&rem).scale(inv_pow2_zm(k)))
}

/// Active-malicious exact indicator `[x >= v]` in `{0, 1}` for `|x| <= RANGE` and `|v| <= RANGE + 1`.
fn ge_pub_zm(party: &mut Party, x: &Aw<ZmExt2>, v: i64) -> Aw<ZmExt2> {
    let u = party.add_const_a::<ZmExt2>(x, Zm::from_i128((1i128 << 31) - v as i128));
    let (rem_mine, rem_held) = party.convert_to_coheld_mod_checked(&u, 1u64 << 31, 33);
    let rem = party.import_from_coheld_mod_checked(&rem_mine, &rem_held, 1u64 << 31, false);
    u.sub(&rem).scale(inv_pow2_zm(31))
}

fn not_bit_zm(party: &Party, b: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    party.add_const_a::<ZmExt2>(&b.neg(), Zm::from_i128(1))
}

fn clip_zm(party: &mut Party, x: &Aw<ZmExt2>, lo: i64, hi: i64) -> Result<Aw<ZmExt2>, NetError> {
    let (lo, hi) = clip_limits(lo, hi)?;
    let n = x.len();
    let ge_lo = ge_pub_zm(party, x, lo);
    let below = not_bit_zm(party, &ge_lo);
    let above = ge_pub_zm(party, x, hi + 1);
    let lo_diff = party.add_const_a::<ZmExt2>(&x.neg(), Zm::from_i128(lo as i128));
    let hi_diff = party.add_const_a::<ZmExt2>(&x.neg(), Zm::from_i128(hi as i128));
    let mut lhs = below;
    lhs.extend(&above);
    let mut rhs = lo_diff;
    rhs.extend(&hi_diff);
    let prod = party.mul_a::<ZmExt2>(&lhs, &rhs);
    Ok(x.add(&prod.range(0..n)).add(&prod.range(n..2 * n)))
}

fn clip_vjp_zm(party: &mut Party, x: &Aw<ZmExt2>, dy: &Aw<ZmExt2>, lo: i64, hi: i64) -> Aw<ZmExt2> {
    let n = x.len();
    let gt = if lo < -RANGE {
        party.add_const_a::<ZmExt2>(&Aw::zeros(n), Zm::from_i128(1))
    } else {
        ge_pub_zm(party, x, lo.min(RANGE) + 1)
    };
    let lt = if hi > RANGE {
        party.add_const_a::<ZmExt2>(&Aw::zeros(n), Zm::from_i128(1))
    } else {
        let ge = ge_pub_zm(party, x, hi.max(-RANGE));
        not_bit_zm(party, &ge)
    };
    let inside = party.mul_a::<ZmExt2>(&gt, &lt);
    party.mul_a::<ZmExt2>(&inside, dy)
}

/// MAC-checked opening of an `Aw<ZmExt2>` wire to all three custodians (`0, 1, 2`).
fn open_all_zm(party: &mut Party, w: &Aw<ZmExt2>) -> Vec<(u64, u64)> {
    let (o0, m0) = party.open_any_a::<ZmExt2>(0, w, "condenser_open0");
    if party.id != 0 {
        party.record_a::<ZmExt2>(0, &o0, &m0);
    }
    let (o1, m1) = party.open_any_a::<ZmExt2>(1, w, "condenser_open1");
    if party.id != 1 {
        party.record_a::<ZmExt2>(1, &o1, &m1);
    }
    party.flush();
    if party.id != 0 { o0 } else { o1 }
}

// ---------------------------------------------------------------------------------------------
// Attested TCP <-> `dark_3pc_core::Mesh` bridge
// ---------------------------------------------------------------------------------------------

struct MeshBridge {
    unix_controls: Vec<UnixStream>,
    tcp_controls: Vec<TcpStream>,
    handles: Vec<std::thread::JoinHandle<io::Result<()>>>,
    aborted: Arc<AtomicBool>,
}

impl MeshBridge {
    fn abort_and_join(self) -> io::Result<()> {
        self.aborted.store(true, Ordering::SeqCst);
        for ctl in &self.unix_controls {
            let _ = ctl.shutdown(std::net::Shutdown::Both);
        }
        for ctl in &self.tcp_controls {
            let _ = ctl.shutdown(std::net::Shutdown::Both);
        }
        let mut first_err = None;
        for h in self.handles {
            if let Ok(Err(e)) = h.join() {
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
        }
        match first_err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    fn join_clean(self) -> io::Result<()> {
        for h in self.handles {
            h.join().map_err(|_| io::Error::other("bridge thread panicked"))??;
        }
        Ok(())
    }
}

fn write_unix_framed(w: &mut UnixStream, payload: &[u8]) -> io::Result<()> {
    w.write_all(&(payload.len() as u64).to_le_bytes())?;
    w.write_all(payload)
}

fn read_unix_framed(r: &mut UnixStream) -> io::Result<Option<Vec<u8>>> {
    let mut len_buf = [0u8; 8];
    match r.read_exact(&mut len_buf) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(None),
        Err(e) => return Err(e),
    }
    let len = u64::from_le_bytes(len_buf) as usize;
    if len > dark_3pc_core::MAX_FRAME {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "oversized 3PC frame"));
    }
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    Ok(Some(buf))
}

/// Build a `dark_3pc_core::Mesh` backed by local anonymous `AF_UNIX` streams bridged onto the
/// attested `DRGNET01` (`X448 + ML-KEM-768 + Ed448 + ChaCha20-Poly1305`) peer TCP [`Channel`]s.
fn start_mesh_over_channels(
    me: usize,
    peers: Vec<(usize, Channel)>,
    transcript: Arc<Mutex<Transcript>>,
    node_cursor: Arc<AtomicU64>,
    corrupt_frame: Option<usize>,
) -> io::Result<(Mesh, UnixStream, MeshBridge)> {
    let seq = MESH_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("dbc-{}-{me}-{seq}", std::process::id()));
    std::fs::create_dir_all(&dir)?;

    let client_l = UnixListener::bind(dir.join("client.sock"))?;
    let mut lower_ls: Vec<(usize, UnixListener)> = Vec::new();
    for &(j, _) in &peers {
        if j < me {
            lower_ls.push((j, UnixListener::bind(dir.join(format!("peer{j}.sock")))?));
        }
    }
    let higher_ids: Vec<usize> = peers.iter().map(|&(j, _)| j).filter(|&j| j > me).collect();

    let handshake = std::thread::scope(|s| -> io::Result<(Mesh, BTreeMap<usize, UnixStream>, UnixStream)> {
        let dir_ref = &dir;
        let mesh_h = s.spawn(move || Mesh::start(me, dir_ref, false));

        let mut bridged: BTreeMap<usize, UnixStream> = BTreeMap::new();
        for (j, l) in lower_ls {
            let (mut sock, _) = l.accept()?;
            let mut hdr = [0u8; 9];
            sock.read_exact(&mut hdr)?;
            bridged.insert(j, sock);
        }
        for j in higher_ids {
            let path = dir.join(format!("peer{me}.sock"));
            let mut sock = loop {
                match UnixStream::connect(&path) {
                    Ok(st) => break st,
                    Err(_) => std::thread::sleep(std::time::Duration::from_millis(1)),
                }
            };
            write_unix_framed(&mut sock, &[j as u8])?;
            bridged.insert(j, sock);
        }
        let (mut client_sock, _) = client_l.accept()?;
        let mut chdr = [0u8; 9];
        client_sock.read_exact(&mut chdr)?;

        let mesh = mesh_h.join().map_err(|_| io::Error::other("Mesh::start panicked"))??;
        Ok((mesh, bridged, client_sock))
    });
    let _ = std::fs::remove_dir_all(&dir);
    let (mesh, mut bridged, client_sock) = handshake?;

    let aborted = Arc::new(AtomicBool::new(false));
    let mut unix_controls = Vec::new();
    let mut tcp_controls = Vec::new();
    let mut handles = Vec::new();

    for (idx, (j, ch)) in peers.into_iter().enumerate() {
        let usock = bridged.remove(&j).expect("peer unix socket");
        let mut uread = usock.try_clone()?;
        let mut uwrite = usock.try_clone()?;
        unix_controls.push(usock);
        tcp_controls.push(ch.tx.try_clone_stream()?);
        let Channel { mut tx, mut rx, .. } = ch;

        let ab_tx = aborted.clone();
        let tamper_this_link = corrupt_frame.filter(|_| idx == 0);
        handles.push(std::thread::spawn(move || -> io::Result<()> {
            let mut frame_idx = 0usize;
            while let Some(mut payload) = read_unix_framed(&mut uread)? {
                if ab_tx.load(Ordering::Relaxed) {
                    break;
                }
                if tamper_this_link == Some(frame_idx) && payload.len() >= 8 {
                    // Flip LSB of first 64-bit word on the wire (stays canonical `< P61`) to test active MAC abort.
                    payload[0] ^= 1;
                }
                frame_idx += 1;
                let mut m = Writer::tagged(MPC_FRAME);
                m.raw(&payload);
                tx.send(&m.0)?;
            }
            let _ = tx.send(&[MPC_EOF]);
            Ok(())
        }));

        let ab_rx = aborted.clone();
        let tr = transcript.clone();
        let nc = node_cursor.clone();
        handles.push(std::thread::spawn(move || -> io::Result<()> {
            loop {
                let msg = match rx.recv() {
                    Ok(m) => m,
                    Err(e) if ab_rx.load(Ordering::Relaxed) => {
                        let _ = uwrite.shutdown(std::net::Shutdown::Both);
                        let _ = e;
                        return Ok(());
                    }
                    Err(e) => {
                        let _ = uwrite.shutdown(std::net::Shutdown::Both);
                        return Err(e);
                    }
                };
                match msg.first().copied() {
                    Some(MPC_EOF) => {
                        let _ = uwrite.shutdown(std::net::Shutdown::Both);
                        return Ok(());
                    }
                    Some(MPC_FRAME) => {
                        let body = &msg[1..];
                        if body.len() >= 8 && body.len() % 8 == 0 {
                            let cur_node = nc.load(Ordering::Relaxed) as usize;
                            let mut halves = Vec::with_capacity(body.len() / 4);
                            let mut highs = Vec::new();
                            for chunk in body.chunks_exact(8) {
                                let w = u64::from_le_bytes(chunk.try_into().unwrap());
                                halves.push(w as u32);
                                halves.push((w >> 32) as u32);
                                // Both `P61 = 127 * 2^54 + 1` and `M61 = 128 * 2^54 - 1` are exact
                                // multiples of `2^54` (±1), so bits `23..54` (31 bits, top nibble
                                // bits `50..54`) are uniform to `2^-61` across both planes without
                                // the `P61` top-nibble (`2^54`) notch.
                                if (w >> 32) != 0 && w < M61_CONST {
                                    highs.push(((w >> 23) as u32) & P);
                                }
                            }
                            let mut g = tr.lock().unwrap();
                            g.record(record::PEER_XOR, cur_node, &halves)?;
                            if !highs.is_empty() {
                                g.record(record::PEER_ADD, cur_node, &highs)?;
                            }
                        }
                        if let Err(e) = write_unix_framed(&mut uwrite, body) {
                            if ab_rx.load(Ordering::Relaxed) {
                                return Ok(());
                            }
                            return Err(e);
                        }
                    }
                    _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "unexpected MPC bridge tag")),
                }
            }
        }));
    }

    Ok((mesh, client_sock, MeshBridge { unix_controls, tcp_controls, handles, aborted }))
}

// ---------------------------------------------------------------------------------------------
// Shard
// ---------------------------------------------------------------------------------------------

/// Send `body` to both peers while receiving theirs, so large openings cannot deadlock.
fn broadcast(peers: &mut [(usize, Channel)], body: &[u8]) -> io::Result<Vec<Vec<u8>>> {
    let (txs, rxs): (Vec<_>, Vec<_>) = peers.iter_mut().map(|(_, c)| (&mut c.tx, &mut c.rx)).unzip();
    std::thread::scope(|s| {
        let senders: Vec<_> = txs.into_iter().map(|t| s.spawn(move || t.send(body))).collect();
        let got: io::Result<Vec<Vec<u8>>> = rxs.into_iter().map(|r| r.recv()).collect();
        for h in senders {
            h.join().expect("sender thread")?;
        }
        got
    })
}

/// Send an independent `bodies[k]` to `peers[k]` concurrently while receiving each peer's message.
fn exchange_each(peers: &mut [(usize, Channel)], bodies: &[Vec<u8>]) -> io::Result<Vec<Vec<u8>>> {
    assert_eq!(peers.len(), bodies.len());
    let (txs, rxs): (Vec<_>, Vec<_>) = peers.iter_mut().map(|(_, c)| (&mut c.tx, &mut c.rx)).unzip();
    std::thread::scope(|s| {
        let senders: Vec<_> = txs
            .into_iter()
            .zip(bodies)
            .map(|(t, b)| s.spawn(move || t.send(b)))
            .collect();
        let got: io::Result<Vec<Vec<u8>>> = rxs.into_iter().map(|r| r.recv()).collect();
        for h in senders {
            h.join().expect("sender thread")?;
        }
        got
    })
}

fn expect_tag(msg: &[u8], tag: u8) -> io::Result<Reader<'_>> {
    let mut r = Reader(msg);
    if r.u8()? != tag {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "unexpected message"));
    }
    Ok(r)
}

struct Stage {
    params: Params,
    hint: WeightHint,
}

struct ShardRunner {
    party: Party,
    pair_seeds: [[u8; 32]; 3],
    client: Channel,
    cfg: SessionConfig,
    seed: TriadSeed,
    weights: HashMap<NodeId, Mat>,
    stages: HashMap<(NodeId, bool, usize), Arc<Stage>>,
    transcript: Arc<Mutex<Transcript>>,
    node_cursor: Arc<AtomicU64>,
    rejected: u64,
    corrupt_contract_import: bool,
}

impl ShardRunner {
    fn stage(&mut self, w: NodeId, trans: bool, rows: usize) -> Result<Arc<Stage>, NetError> {
        let k = self.cfg.k_rows.min(rows).max(1);
        if let Some(s) = self.stages.get(&(w, trans, k)) {
            return Ok(s.clone());
        }
        let wm = self
            .weights
            .get(&w)
            .ok_or_else(|| NetError::Protocol(format!("weight {w} was not supplied")))?;
        let wm = if trans { wm.transpose() } else { wm.clone() };
        let params = Params::new(self.cfg.tier, wm.r, k, self.cfg.ramp_t).map_err(debug_err)?;
        // Same probe bank and RAA generator at every shard, unknown to the pool.
        let mut hs = [0u8; 32];
        self.seed
            .xof(&[b"hint", &(w as u64).to_le_bytes(), &[trans as u8]])
            .bytes(&mut hs);
        let hint = WeightHint::new(wm, &params, &hs);
        let s = Arc::new(Stage { params, hint });
        self.stages.insert((w, trans, k), s.clone());
        Ok(s)
    }

    fn record_words(&self, kind: u8, node: usize, words: &[u32]) -> Result<(), NetError> {
        self.transcript.lock().unwrap().record(kind, node, words)?;
        Ok(())
    }

    fn contract(
        &mut self,
        node: NodeId,
        x_zm: &Aw<ZmExt2>,
        x_rows: usize,
        x_cols: usize,
        w: NodeId,
        trans: bool,
    ) -> Result<Aw<ZmExt2>, NetError> {
        self.node_cursor.store(node as u64, Ordering::Relaxed);
        let (x_mine_u64, x_held_u64) = self.party.convert_to_coheld_mod_checked(x_zm, M31_Q, 31);
        let x_mine = Mat::from_vec(x_rows, x_cols, x_mine_u64.into_iter().map(|v| v as u32).collect());
        let x_held = Mat::from_vec(x_rows, x_cols, x_held_u64.into_iter().map(|v| v as u32).collect());

        let stage = self.stage(w, trans, x_mine.r)?;
        let mut joint = [0u8; 32];
        self.seed
            .xof(&[b"stage", &(node as u64).to_le_bytes()])
            .bytes(&mut joint);

        let me = self.party.id;
        let nx = (me + 1) % 3;
        let pv = (me + 2) % 3;
        let mut secret_mine = [0u8; 32];
        Xof::new(&[
            b"DRAGONSBREATH/CONDENSER/COHELD_SPRAY/v1",
            &self.pair_seeds[nx],
            &(node as u64).to_le_bytes(),
            &[me as u8],
        ])
        .bytes(&mut secret_mine);
        let mut secret_held = [0u8; 32];
        Xof::new(&[
            b"DRAGONSBREATH/CONDENSER/COHELD_SPRAY/v1",
            &self.pair_seeds[pv],
            &(node as u64).to_le_bytes(),
            &[pv as u8],
        ])
        .bytes(&mut secret_held);

        let label = (node as u64).to_le_bytes();
        let mut sp_mine = Sprayer::new_share(
            &stage.params,
            &stage.hint,
            &joint,
            &secret_mine,
            &x_mine,
            &label,
        );
        let mut sp_held = Sprayer::new_share(
            &stage.params,
            &stage.hint,
            &joint,
            &secret_held,
            &x_held,
            &label,
        );

        let batch = sp_mine.needed() + self.cfg.spare;
        let mut accepted_mine: Vec<(u64, Mat)> = Vec::new();
        let mut accepted_held: Vec<(u64, Mat)> = Vec::new();
        let mut next = 0u64;
        for _ in 0..MAX_BATCHES {
            let ids: Vec<u64> = (next..next + batch as u64).collect();
            next += batch as u64;
            let mut m = Writer::tagged(DROPLETS);
            m.u64(node as u64);
            m.u64(w as u64);
            m.u8(trans as u8);
            m.u64(ids.len() as u64);
            for &id in &ids {
                let d_mine = sp_mine.droplet(id);
                // Registers the co-held share's probes for `residual` below; its query is not sent.
                let _ = sp_held.droplet(id);
                self.record_words(record::QUERY, node, &d_mine.query.d)?;
                m.bytes(&d_mine.encode());
            }
            self.client.send(&m.0)?;

            let msg = self.client.recv()?;
            let mut r = expect_tag(&msg, RESPONSES)?;
            if r.u64()? != node as u64 || r.size()? != ids.len() {
                return proto("responses do not match the batch");
            }
            let mut responses_mine = Vec::with_capacity(ids.len());
            let mut responses_held = Vec::with_capacity(ids.len());
            let mut res_mine_u64 = Vec::new();
            let mut res_held_u64 = Vec::new();
            for &id in &ids {
                let (got_m, y_mine) = decode_response(r.bytes()?).map_err(debug_err)?;
                let (got_h, y_held) = decode_response(r.bytes()?).map_err(debug_err)?;
                if got_m != id || got_h != id {
                    return proto("response id out of order");
                }
                let rm = sp_mine
                    .residual(id, &y_mine)
                    .ok_or_else(|| NetError::Protocol("response has the wrong shape".into()))?;
                let rh = sp_held
                    .residual(id, &y_held)
                    .ok_or_else(|| NetError::Protocol("co-held response has the wrong shape".into()))?;
                self.record_words(record::RESPONSE, node, &y_mine.d)?;
                res_mine_u64.extend(rm.into_iter().map(|v| v as u64));
                res_held_u64.extend(rh.into_iter().map(|v| v as u64));
                responses_mine.push((id, y_mine));
                responses_held.push((id, y_held));
            }
            // Co-held import of spark-check residuals into `dark-3pc-core` (`ZmExt2`, unsigned `[0, M31)`):
            // enforces pair MAC agreement on every shard's residual before opening.
            let res_zm = self
                .party
                .import_from_coheld_mod_checked(&res_mine_u64, &res_held_u64, M31_Q, false);
            let opened_zm = open_all_zm(&mut self.party, &res_zm);
            let opened: Vec<u32> = opened_zm.into_iter().map(|(vp, _)| vp as u32).collect();
            self.record_words(record::RESIDUAL, node, &opened)?;

            let per = opened.len() / ids.len();
            for ((ym, yh), res) in responses_mine
                .into_iter()
                .zip(responses_held)
                .zip(opened.chunks(per))
            {
                if res.iter().all(|&v| v == 0) {
                    accepted_mine.push(ym);
                    accepted_held.push(yh);
                } else {
                    self.rejected += 1;
                }
            }
            if accepted_mine.len() >= sp_mine.needed() {
                match (
                    sp_mine.ignite_prechecked(&accepted_mine),
                    sp_held.ignite_prechecked(&accepted_held),
                ) {
                    (Ok(y_share_mine), Ok(y_share_held)) => {
                        let mut acc_mine: Vec<u64> =
                            y_share_mine.d.into_iter().map(|v| v as u64).collect();
                        let acc_held: Vec<u64> =
                            y_share_held.d.into_iter().map(|v| v as u64).collect();
                        if self.corrupt_contract_import && !acc_mine.is_empty() {
                            acc_mine[0] = (acc_mine[0] + 1) % M31_Q;
                        }
                        return Ok(self
                            .party
                            .import_from_coheld_mod_checked(&acc_mine, &acc_held, M31_Q, true));
                    }
                    (Err(SprayError::Stall { .. }), _) | (_, Err(SprayError::Stall { .. })) => {}
                    (Err(e), _) | (_, Err(e)) => return Err(debug_err(e)),
                }
            }
        }
        proto(format!("contraction {node} did not decode within {MAX_BATCHES} batches"))
    }

    fn evaluate(
        &mut self,
        prog: &TensorProgram,
        leaves: &HashMap<NodeId, (Mat, Mat)>,
    ) -> Result<HashMap<NodeId, (Mat, Mat)>, NetError> {
        check_supported(prog)?;
        let mut wires: Vec<Aw<ZmExt2>> = Vec::with_capacity(prog.ops.len());
        let mut exported_m31: HashMap<NodeId, (Mat, Mat)> = HashMap::new();

        for (i, op) in prog.ops.iter().enumerate() {
            self.node_cursor.store(i as u64, Ordering::Relaxed);
            let (r, c) = prog.shapes[i];
            let val = match op {
                Op::Public { .. } => Aw::zeros(r * c),
                Op::Input { .. } | Op::Param { .. } => {
                    let (m_mine, m_held) = match leaves.get(&i) {
                        Some((mm, mh)) if (mm.r, mm.c) == (r, c) && (mh.r, mh.c) == (r, c) => (mm, mh),
                        _ => return proto(format!("leaf share {i} is missing or misshapen")),
                    };
                    let xq_mine: Vec<u64> = m_mine.d.iter().map(|&v| v as u64).collect();
                    let xq_held: Vec<u64> = m_held.d.iter().map(|&v| v as u64).collect();
                    self.party
                        .import_from_coheld_mod_checked(&xq_mine, &xq_held, M31_Q, true)
                }
                Op::Contract { a, w, trans_w } => {
                    let (ar, ac) = prog.shapes[*a];
                    let acc = self.contract(i, &wires[*a], ar, ac, *w, *trans_w)?;
                    if acc.len() != r * c {
                        return proto(format!("contraction {i} returned {} entries, expected {}", acc.len(), r * c));
                    }
                    shift_round_zm(&mut self.party, &acc, FRAC).map_err(NetError::Protocol)?
                }
                Op::MatMulPriv { a, b, ta, tb } => {
                    let (ar, ac) = prog.shapes[*a];
                    let (br, bc) = prog.shapes[*b];
                    let (x, m, k) = if *ta {
                        (transpose_aw(&wires[*a], ar, ac), ac, ar)
                    } else {
                        (wires[*a].clone(), ar, ac)
                    };
                    let (y, n) = if *tb {
                        (transpose_aw(&wires[*b], br, bc), br)
                    } else {
                        (wires[*b].clone(), bc)
                    };
                    let d = (self.party.call_counter() % 3) as usize;
                    let xp = self.party.to_pair_a::<ZmExt2>(&x, d);
                    let yp = self.party.to_pair_a::<ZmExt2>(&y, d);
                    let acc = self
                        .party
                        .matmul_pair_a::<ZmExt2>(d, &[xp], &[yp], m, k, n, false)
                        .pop()
                        .unwrap();
                    shift_round_zm(&mut self.party, &acc, FRAC).map_err(NetError::Protocol)?
                }
                Op::BatchedEinsum { a, b, batch, ta, tb } => {
                    let (ar_tot, ac) = prog.shapes[*a];
                    let (br_tot, bc) = prog.shapes[*b];
                    let (ar, br) = (ar_tot / *batch, br_tot / *batch);
                    let (m, k) = if *ta { (ac, ar) } else { (ar, ac) };
                    let n = if *tb { br } else { bc };
                    let d = (self.party.call_counter() % 3) as usize;
                    let mut xs = Vec::with_capacity(*batch);
                    let mut ys = Vec::with_capacity(*batch);
                    for j in 0..*batch {
                        let x_slice = wires[*a].range(j * ar * ac..(j + 1) * ar * ac);
                        let y_slice = wires[*b].range(j * br * bc..(j + 1) * br * bc);
                        let x_eff = if *ta { transpose_aw(&x_slice, ar, ac) } else { x_slice };
                        let y_eff = if *tb { transpose_aw(&y_slice, br, bc) } else { y_slice };
                        xs.push(self.party.to_pair_a::<ZmExt2>(&x_eff, d));
                        ys.push(self.party.to_pair_a::<ZmExt2>(&y_eff, d));
                    }
                    let outs = self.party.matmul_pair_a::<ZmExt2>(d, &xs, &ys, m, k, n, false);
                    let mut acc = Aw::zeros(0);
                    for o in outs {
                        acc.extend(&o);
                    }
                    shift_round_zm(&mut self.party, &acc, FRAC).map_err(NetError::Protocol)?
                }
                Op::Add { a, b } => wires[*a].add(&wires[*b]),
                Op::Sub { a, b } => wires[*a].sub(&wires[*b]),
                Op::Neg { a } => wires[*a].neg(),
                Op::Clip { a, lo, hi } => clip_zm(&mut self.party, &wires[*a], *lo, *hi)?,
                Op::ClipVjp { x, dy, lo, hi } => clip_vjp_zm(&mut self.party, &wires[*x], &wires[*dy], *lo, *hi),
                Op::SgdUpdate { param, grad, lr_shift } => {
                    let step = shift_round_zm(&mut self.party, &wires[*grad], *lr_shift)
                        .map_err(NetError::Protocol)?;
                    wires[*param].sub(&step)
                }
                _ => return proto("unsupported node"),
            };

            if !matches!(op, Op::Public { .. }) {
                let (m31_mine, m31_held) = self.party.convert_to_coheld_mod_checked(&val, M31_Q, 31);
                let mat_mine = Mat::from_vec(r, c, m31_mine.into_iter().map(|v| v as u32).collect());
                let mat_held = Mat::from_vec(r, c, m31_held.into_iter().map(|v| v as u32).collect());
                self.record_words(record::NODE, i, &mat_mine.d)?;
                exported_m31.insert(i, (mat_mine, mat_held));
            }
            wires.push(val);
        }
        self.party.flush();
        Ok(exported_m31)
    }
}

/// `read_exact` that fails `TimedOut` at `deadline` however the bytes are paced: every read
/// gets only the time that remains.
fn read_exact_by(stream: &mut TcpStream, mut buf: &mut [u8], deadline: Instant) -> io::Result<()> {
    while !buf.is_empty() {
        let remaining = match deadline.checked_duration_since(Instant::now()) {
            Some(d) if !d.is_zero() => d,
            _ => return Err(io::Error::new(io::ErrorKind::TimedOut, "greeting deadline expired")),
        };
        stream.set_read_timeout(Some(remaining))?;
        match stream.read(buf) {
            Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => buf = &mut buf[n..],
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// Read one greeting frame of at most `max` bytes by `deadline` (the generic
/// [`wire::read_frame`] accepts up to 256 MiB, which an unauthenticated caller must not be able
/// to make the shard buffer).
fn read_greeting(stream: &mut TcpStream, max: usize, deadline: Instant) -> Result<Vec<u8>, NetError> {
    let mut len = [0u8; 4];
    read_exact_by(stream, &mut len, deadline)?;
    let n = u32::from_le_bytes(len) as usize;
    if n > max {
        return proto("greeting too long");
    }
    let mut b = vec![0u8; n];
    read_exact_by(stream, &mut b, deadline)?;
    Ok(b)
}

/// What a client's `HELLO` signature covers: the shard it is addressed to, the client's clock,
/// and the session nonce.
fn hello_signed_message(shard: u8, timestamp: i64, nonce: &[u8; 32]) -> [u8; 41] {
    let mut msg = [0u8; 41];
    msg[0] = shard;
    msg[1..9].copy_from_slice(&timestamp.to_le_bytes());
    msg[9..].copy_from_slice(nonce);
    msg
}

/// Encode a client `HELLO` for `shard` at `timestamp` (Unix seconds), signed under
/// [`HELLO_SIGN_CTX`] when `key` is given.
fn hello_frame(
    nonce: &[u8; 32],
    shard: u8,
    timestamp: i64,
    key: Option<&Ed448SigningKey>,
) -> Result<Vec<u8>, NetError> {
    let mut m = Writer::tagged(HELLO);
    m.raw(nonce);
    m.u8(shard);
    m.raw(&timestamp.to_le_bytes());
    if let Some(k) = key {
        let sig = k.sign_ctx(HELLO_SIGN_CTX, &hello_signed_message(shard, timestamp, nonce)).map_err(debug_err)?;
        m.raw(k.verifying_key().as_bytes());
        m.raw(sig.as_bytes());
    }
    Ok(m.0)
}

/// Shuts a socket down when `after` elapses unless dropped first: an absolute deadline over a
/// multi-step exchange (the `DRGNET01` handshake) whose reads the caller does not own.
struct Watchdog {
    cancel: Option<mpsc::Sender<()>>,
    thread: Option<JoinHandle<()>>,
}

impl Watchdog {
    fn arm(stream: &TcpStream, after: Duration) -> io::Result<Self> {
        let s = stream.try_clone()?;
        let (tx, rx) = mpsc::channel::<()>();
        let thread = std::thread::Builder::new().name("condenser-deadline".into()).spawn(move || {
            if let Err(RecvTimeoutError::Timeout) = rx.recv_timeout(after) {
                let _ = s.shutdown(Shutdown::Both);
            }
        })?;
        Ok(Watchdog { cancel: Some(tx), thread: Some(thread) })
    }
}

impl Drop for Watchdog {
    fn drop(&mut self) {
        drop(self.cancel.take());
        if let Some(t) = self.thread.take() {
            let _ = t.join();
        }
    }
}

/// A `HELLO` the gate admitted: its session nonce, and its signer when the gate asks for one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmittedHello {
    pub nonce: [u8; 32],
    pub client: Option<Ed448VerifyingKey>,
}

impl AdmittedHello {
    /// Who may open the session's `DRGNET01` channel. The `HELLO` and its answer are in the clear,
    /// so whoever holds the socket could go on with it: the channel must show the signer's key.
    fn channel_policy(&self) -> ClientVerifyPolicy<'static> {
        match self.client {
            Some(vk) => ClientVerifyPolicy::PinnedClient {
                operator_id: OperatorId::derive(&vk, &[0u8; 32]),
                ed448_pk: Some(vk),
            },
            None => ClientVerifyPolicy::ServerAuthOnly,
        }
    }
}

/// Admission in front of [`Attestor::offer`]: every `HELLO` costs the shard a fresh TEE quote, so
/// it is admitted only after (optionally) authenticating the client and always within a token
/// bucket. Refused greetings get no offer and no handshake.
///
/// A `HELLO` names the shard it is for and the client's clock; both are inside the signature, so
/// a signed `HELLO` seen at one shard is refused at the other two, and one older than
/// [`HELLO_FRESHNESS_S`] is refused everywhere. Signed nonces are remembered until their `HELLO`
/// leaves the freshness window, which is exactly as long as a replay could be accepted.
pub struct HelloGate {
    /// `Some`: only `HELLO`s signed by one of these keys are answered.
    admitted: Option<BTreeSet<Ed448VerifyingKey>>,
    burst: u32,
    refill: Duration,
    tokens: u32,
    last_refill: Instant,
    seen: HashSet<[u8; 32]>,
    /// `(hello timestamp, nonce)` of every entry in `seen`, for eviction by expiry.
    seen_by_time: BTreeSet<(i64, [u8; 32])>,
}

impl HelloGate {
    /// Open admission (synthetic-PKI test triads), rate-limited to `burst` offers plus one every `refill`.
    pub fn open(burst: u32, refill: Duration) -> Self {
        HelloGate {
            admitted: None,
            burst,
            refill,
            tokens: burst,
            last_refill: Instant::now(),
            seen: HashSet::new(),
            seen_by_time: BTreeSet::new(),
        }
    }

    /// Only clients holding one of `keys` may obtain an offer.
    pub fn authenticated(
        keys: impl IntoIterator<Item = Ed448VerifyingKey>,
        burst: u32,
        refill: Duration,
    ) -> Self {
        HelloGate { admitted: Some(keys.into_iter().collect()), ..Self::open(burst, refill) }
    }

    fn take_token(&mut self) -> bool {
        if !self.refill.is_zero() {
            let steps = self.last_refill.elapsed().as_nanos() / self.refill.as_nanos();
            if steps > 0 {
                let steps = u32::try_from(steps).unwrap_or(u32::MAX);
                self.tokens = self.tokens.saturating_add(steps).min(self.burst);
                self.last_refill += self.refill.saturating_mul(steps);
            }
        }
        if self.tokens == 0 {
            return false;
        }
        self.tokens -= 1;
        true
    }

    /// Check one `HELLO` frame at shard `shard` and return it if the shard should answer it.
    pub fn admit(&mut self, hello: &[u8], shard: usize) -> Result<AdmittedHello, NetError> {
        self.admit_at(hello, shard, unix_now())
    }

    fn admit_at(&mut self, hello: &[u8], shard: usize, now: i64) -> Result<AdmittedHello, NetError> {
        if hello.len() != HELLO_OPEN_LEN && hello.len() != HELLO_SIGNED_LEN {
            return proto("malformed HELLO");
        }
        let mut r = expect_tag(hello, HELLO)?;
        let nonce: [u8; 32] = r.array()?;
        let to_shard = r.u8()?;
        let timestamp = i64::from_le_bytes(r.array()?);
        if usize::from(to_shard) != shard {
            return proto("HELLO is addressed to another shard");
        }
        if timestamp.abs_diff(now) > HELLO_FRESHNESS_S.unsigned_abs() {
            return proto("stale HELLO");
        }
        if let Some(admitted) = &self.admitted {
            if hello.len() != HELLO_SIGNED_LEN {
                return proto("HELLO must be signed by an admitted client");
            }
            let vk = Ed448VerifyingKey(r.array()?);
            let sig = Ed448Signature(r.array()?);
            if !admitted.contains(&vk) {
                return proto("HELLO signer is not an admitted client");
            }
            vk.verify_ctx_strict(HELLO_SIGN_CTX, &hello_signed_message(to_shard, timestamp, &nonce), &sig)
                .map_err(|_| NetError::Protocol("bad HELLO signature".into()))?;
            // Forget nonces whose HELLO can no longer pass the freshness check.
            while let Some(&(t, n)) = self.seen_by_time.first() {
                if t >= now.saturating_sub(HELLO_FRESHNESS_S) {
                    break;
                }
                self.seen_by_time.pop_first();
                self.seen.remove(&n);
            }
            if self.seen.contains(&nonce) {
                return proto("replayed HELLO");
            }
            if self.seen.len() >= HELLO_SEEN_CAP {
                return proto("HELLO replay cache full");
            }
            if !self.take_token() {
                return proto("TEE offer rate limit exceeded");
            }
            self.seen.insert(nonce);
            self.seen_by_time.insert((timestamp, nonce));
            return Ok(AdmittedHello { nonce, client: Some(vk) });
        }
        // Open admission: the nonce is not bound to anyone, so there is nothing to replay-check.
        if !self.take_token() {
            return proto("TEE offer rate limit exceeded");
        }
        Ok(AdmittedHello { nonce, client: None })
    }
}

impl Default for HelloGate {
    /// Open admission, 16 offers of burst and 4 per second sustained.
    fn default() -> Self {
        HelloGate::open(16, Duration::from_millis(250))
    }
}

/// An admitted client `HELLO` with its socket or a well-formed `PEER` greeting.
type QueuedHello = (TcpStream, AdmittedHello);
type QueuedPeer = (TcpStream, usize, [u8; 32]);

/// The shard's public listener, read off the session loop. An acceptor thread hands every
/// connection to its own short-lived greeting reader, at most [`MAX_PENDING_GREETINGS`] at once
/// (a new connection past that shuts the oldest still-silent one), each under an absolute
/// [`GREETING_TIMEOUT`]. Client `HELLO`s pass the [`HelloGate`] there; admitted ones and `PEER`
/// greetings queue for the session loop, which therefore never waits on a stranger.
///
/// Peer links stay on the public listener and share these readers. A separate peer port would
/// be just as public and would need its own copy of this machinery; here a peer, like a client,
/// writes its greeting with the connect and so is never the oldest pending socket, and a peer
/// connection that is shut anyway is retried by the connecting shard until the peer deadline.
struct GreetingFront {
    stop: Arc<AtomicBool>,
    wake: SocketAddr,
    acceptor: Option<JoinHandle<()>>,
    hellos: Receiver<QueuedHello>,
    peers: Receiver<QueuedPeer>,
}

/// Removes one pending greeting from the registry and the live count however its reader exits.
struct PendingGreeting {
    id: u64,
    pending: Arc<Mutex<VecDeque<(u64, TcpStream)>>>,
    live: Arc<AtomicUsize>,
}

impl Drop for PendingGreeting {
    fn drop(&mut self) {
        if let Ok(mut p) = self.pending.lock() {
            p.retain(|(i, _)| *i != self.id);
        }
        self.live.fetch_sub(1, Ordering::AcqRel);
    }
}

impl GreetingFront {
    fn start(listener: &TcpListener, shard: usize, gate: Arc<Mutex<HelloGate>>) -> io::Result<Self> {
        let listener = listener.try_clone()?;
        listener.set_nonblocking(false)?;
        let local = listener.local_addr()?;
        let wake = match local.ip() {
            IpAddr::V4(ip) if ip.is_unspecified() => SocketAddr::new(Ipv4Addr::LOCALHOST.into(), local.port()),
            IpAddr::V6(ip) if ip.is_unspecified() => SocketAddr::new(Ipv6Addr::LOCALHOST.into(), local.port()),
            _ => local,
        };
        let stop = Arc::new(AtomicBool::new(false));
        let (hello_tx, hellos) = mpsc::sync_channel::<QueuedHello>(MAX_QUEUED_HELLOS);
        let (peer_tx, peers) = mpsc::sync_channel::<QueuedPeer>(MAX_QUEUED_PEERS);
        let stop_bg = stop.clone();
        let acceptor = std::thread::Builder::new().name("condenser-accept".into()).spawn(move || {
            let pending: Arc<Mutex<VecDeque<(u64, TcpStream)>>> = Arc::new(Mutex::new(VecDeque::new()));
            let live = Arc::new(AtomicUsize::new(0));
            let mut next_id = 0u64;
            for stream in listener.incoming() {
                if stop_bg.load(Ordering::Acquire) {
                    break;
                }
                let Ok(stream) = stream else {
                    std::thread::sleep(Duration::from_millis(10));
                    continue;
                };
                // Evicted readers exit at once, so this bound only matters if threads stall.
                if live.load(Ordering::Acquire) >= 2 * MAX_PENDING_GREETINGS {
                    continue;
                }
                let Ok(handle) = stream.try_clone() else { continue };
                let id = next_id;
                next_id += 1;
                {
                    let Ok(mut p) = pending.lock() else { break };
                    if p.len() >= MAX_PENDING_GREETINGS {
                        if let Some((_, oldest)) = p.pop_front() {
                            let _ = oldest.shutdown(Shutdown::Both);
                        }
                    }
                    p.push_back((id, handle));
                }
                live.fetch_add(1, Ordering::AcqRel);
                let slot = PendingGreeting { id, pending: pending.clone(), live: live.clone() };
                let (gate, hello_tx, peer_tx) = (gate.clone(), hello_tx.clone(), peer_tx.clone());
                let _ = std::thread::Builder::new().name("condenser-greeting".into()).spawn(move || {
                    let slot = slot;
                    let greeted = read_one_greeting(stream, shard, &gate);
                    drop(slot);
                    match greeted {
                        Some(Greeted::Hello(q)) => {
                            let _ = hello_tx.try_send(q);
                        }
                        Some(Greeted::Peer(q)) => {
                            let _ = peer_tx.try_send(q);
                        }
                        None => {}
                    }
                });
            }
        })?;
        Ok(GreetingFront { stop, wake, acceptor: Some(acceptor), hellos, peers })
    }
}

impl Drop for GreetingFront {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        // Wake the blocking accept so the acceptor sees the flag.
        let _ = TcpStream::connect_timeout(&self.wake, Duration::from_secs(1));
        if let Some(t) = self.acceptor.take() {
            let _ = t.join();
        }
    }
}

enum Greeted {
    Hello(QueuedHello),
    Peer(QueuedPeer),
}

/// Read one greeting under [`GREETING_TIMEOUT`] and classify it; anything else is dropped.
fn read_one_greeting(mut stream: TcpStream, shard: usize, gate: &Mutex<HelloGate>) -> Option<Greeted> {
    let deadline = Instant::now() + GREETING_TIMEOUT;
    let frame = read_greeting(&mut stream, HELLO_SIGNED_LEN.max(PEER_GREETING_LEN), deadline).ok()?;
    match frame.first() {
        Some(&HELLO) => {
            let hello = gate.lock().ok()?.admit(&frame, shard).ok()?;
            Some(Greeted::Hello((stream, hello)))
        }
        Some(&PEER) if frame.len() == PEER_GREETING_LEN => {
            let mut p = expect_tag(&frame, PEER).ok()?;
            let j = p.u8().ok()? as usize;
            let nonce = p.array::<32>().ok()?;
            Some(Greeted::Peer((stream, j, nonce)))
        }
        _ => None,
    }
}

/// One condenser shard process.
pub struct Shard<A: Attestor> {
    listener: TcpListener,
    attestor: A,
    ledger: NonceLedger,
    gate: Arc<Mutex<HelloGate>>,
    /// Started by the first [`Shard::serve_session`] and kept for the shard's lifetime.
    front: Option<GreetingFront>,
    corrupt_frame: Option<usize>,
    corrupt_contract_import: bool,
}

impl<A: Attestor> Shard<A> {
    pub fn new(listener: TcpListener, attestor: A) -> Self {
        Shard {
            listener,
            attestor,
            ledger: NonceLedger::new(),
            gate: Arc::new(Mutex::new(HelloGate::default())),
            front: None,
            corrupt_frame: None,
            corrupt_contract_import: false,
        }
    }

    /// Construct a shard that flips 1 bit of outgoing `MPC_FRAME` `frame_idx` on the real TCP wire
    /// (used in adversarial integration tests to prove `dark-3pc-core` active MAC abort).
    pub fn with_wire_corruption(listener: TcpListener, attestor: A, frame_idx: usize) -> Self {
        Shard {
            listener,
            attestor,
            ledger: NonceLedger::new(),
            gate: Arc::new(Mutex::new(HelloGate::default())),
            front: None,
            corrupt_frame: Some(frame_idx),
            corrupt_contract_import: false,
        }
    }

    /// Construct a shard that injects a `+1` additive error `Delta` on its peeled `Contract` share
    /// right before re-importing across the `M31 -> ZmExt2` boundary (proving co-held MAC abort).
    #[cfg(test)]
    pub fn with_contract_delta_injection(listener: TcpListener, attestor: A) -> Self {
        Shard {
            listener,
            attestor,
            ledger: NonceLedger::new(),
            gate: Arc::new(Mutex::new(HelloGate::default())),
            front: None,
            corrupt_frame: None,
            corrupt_contract_import: true,
        }
    }

    /// Replace the [`HelloGate`] (client authentication and offer rate) in front of the attestor.
    pub fn with_hello_gate(self, gate: HelloGate) -> Self {
        if let Ok(mut g) = self.gate.lock() {
            *g = gate;
        }
        self
    }

    fn front(&mut self) -> Result<&GreetingFront, NetError> {
        if self.front.is_none() {
            let me = vendor_index(self.attestor.vendor());
            self.front = Some(GreetingFront::start(&self.listener, me, self.gate.clone())?);
        }
        Ok(self.front.as_ref().expect("front started"))
    }

    /// Serve one session end to end: wait for the next admitted `HELLO`, then run it.
    /// `transcript` receives every share this shard holds or is sent.
    pub fn serve_session(&mut self, transcript: Option<File>) -> Result<(), NetError> {
        let me = vendor_index(self.attestor.vendor());
        let (mut stream, hello) = self
            .front()?
            .hellos
            .recv()
            .map_err(|_| NetError::Protocol("greeting front stopped".into()))?;
        let nonce = hello.nonce;
        wire::configure(&stream)?;
        // Quote, offer and `DRGNET01` handshake finish by one deadline, then the `SETUP` frame
        // by another; neither is a per-read timeout a dribbling client could stretch.
        let handshake_deadline = Watchdog::arm(&stream, HANDSHAKE_DEADLINE)?;
        let setup_deadline = Watchdog::arm(&stream, HANDSHAKE_DEADLINE + wire::IO_TIMEOUT)?;
        let keys = Keypair::generate_for_session(&nonce);
        let offer = self.attestor.offer(&nonce, keys.public);
        let self_measurement = self
            .attestor
            .policy(nonce)
            .verify_offer(&offer)
            .map_err(debug_err)?
            .measurement_sha384;
        let descriptor = keys.sign_enclave_descriptor(
            tee_vendor_tag(self.attestor.vendor()),
            self_measurement,
            evidence_quote_digest(&offer.evidence),
        );
        let mut m = Writer::tagged(OFFER);
        put_offer(&mut m, &offer);
        wire::write_frame(&mut stream, &m.0)?;
        let mut client = keys.accept_enclave_channel(
            stream,
            &descriptor,
            hello.channel_policy(),
            None,
        )?;
        drop(handshake_deadline);
        let setup = client.recv()?;
        drop(setup_deadline);
        match self.session(me, nonce, &keys, &descriptor, client, &setup, transcript) {
            Ok(()) => Ok(()),
            Err((e, client)) => {
                if let Some(mut c) = client {
                    let mut m = Writer::tagged(FAILED);
                    m.raw(e.to_string().as_bytes());
                    let _ = c.send(&m.0);
                }
                Err(e)
            }
        }
    }

    #[allow(clippy::result_large_err)]
    fn session(
        &mut self,
        me: usize,
        nonce: [u8; 32],
        keys: &Keypair,
        descriptor: &NodeDescriptor,
        client: Channel,
        setup: &[u8],
        transcript: Option<File>,
    ) -> Result<(), (NetError, Option<Channel>)> {
        let joined = match self.join(me, nonce, keys, descriptor, setup, transcript) {
            Ok(j) => j,
            Err(e) => return Err((e, Some(client))),
        };

        let transcript_arc = Arc::new(Mutex::new(joined.transcript));
        let node_cursor = Arc::new(AtomicU64::new(0));
        let (mesh, _unused_client_sock, bridge) = match start_mesh_over_channels(
            me,
            joined.peers,
            transcript_arc.clone(),
            node_cursor.clone(),
            self.corrupt_frame,
        ) {
            Ok(b) => b,
            Err(e) => return Err((NetError::Io(e), Some(client))),
        };

        let party = Party::new(mesh, joined.pair_seeds, os_random());
        let prog = joined.prog;
        let leaves = joined.leaves;
        let outputs = joined.outputs;
        let mut runner = ShardRunner {
            party,
            pair_seeds: joined.pair_seeds,
            client,
            cfg: joined.cfg,
            seed: joined.seed,
            weights: joined.weights,
            stages: HashMap::new(),
            transcript: transcript_arc.clone(),
            node_cursor,
            rejected: 0,
            corrupt_contract_import: self.corrupt_contract_import,
        };

        for (&i, (m_mine, _)) in &leaves {
            if let Err(e) = runner.record_words(record::LEAF, i, &m_mine.d) {
                let _ = bridge.abort_and_join();
                return Err((e, Some(runner.client)));
            }
        }

        let eval_res = catch_unwind(AssertUnwindSafe(|| runner.evaluate(&prog, &leaves)));
        let ShardRunner {
            party,
            mut client,
            rejected,
            ..
        } = runner;
        drop(party);

        match eval_res {
            Ok(Ok(values)) => {
                if let Err(e) = bridge.join_clean() {
                    return Err((NetError::Io(e), Some(client)));
                }
                if let Err(e) = transcript_arc.lock().unwrap().flush() {
                    return Err((NetError::Io(e), Some(client)));
                }
                let mut m = Writer::tagged(DONE);
                m.u64(rejected);
                m.u64(outputs.len() as u64);
                for &o in &outputs {
                    m.u64(o as u64);
                    m.mat(&values[&o].0);
                    m.mat(&values[&o].1);
                }
                if let Err(e) = client.send(&m.0) {
                    return Err((NetError::Io(e), Some(client)));
                }
                Ok(())
            }
            Ok(Err(e)) => {
                let _ = bridge.abort_and_join();
                Err((e, Some(client)))
            }
            Err(payload) => {
                let _ = bridge.abort_and_join();
                let reason = payload
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_string()))
                    .unwrap_or_else(|| "active 3PC MAC or consistency check aborted".into());
                Err((NetError::Protocol(format!("3PC abort: {reason}")), Some(client)))
            }
        }
    }

    /// Verify the triad, link to the peers, agree on the joint seed AND private pairwise 3PC seeds.
    fn join(
        &mut self,
        me: usize,
        nonce: [u8; 32],
        keys: &Keypair,
        descriptor: &NodeDescriptor,
        setup: &[u8],
        transcript: Option<File>,
    ) -> Result<Joined, NetError> {
        let mut r = expect_tag(setup, SETUP)?;
        if r.u8()? as usize != me {
            return proto("setup is addressed to another shard");
        }
        let mut addrs = Vec::new();
        for _ in 0..3 {
            let a = std::str::from_utf8(r.bytes()?).map_err(debug_err)?;
            addrs.push(a.parse::<SocketAddr>().map_err(debug_err)?);
        }
        let offers = (0..3).map(|_| get_offer(&mut r)).collect::<io::Result<Vec<_>>>()?;
        let policy = self.attestor.policy(nonce);
        let envelopes = policy.verify_triad(&offers).map_err(debug_err)?;
        if envelopes[me].shard_pubkey != keys.public {
            return proto("the triad does not contain this shard's key");
        }

        let mut peers: Vec<(usize, Channel)> = Vec::new();
        let peer_deadline = Instant::now() + wire::IO_TIMEOUT;
        for (j, env) in envelopes.iter().enumerate().take(me) {
            // Retried until the peer deadline: the peer's greeting front may have shut this
            // connection to make room, or the peer may not be listening for links yet.
            let ch = loop {
                let attempt = (|| -> io::Result<Channel> {
                    let mut s: TcpStream = wire::connect(addrs[j])?;
                    let _deadline = Watchdog::arm(&s, HANDSHAKE_DEADLINE)?;
                    let mut m = Writer::tagged(PEER);
                    m.u8(me as u8);
                    m.raw(&nonce);
                    wire::write_frame(&mut s, &m.0)?;
                    wire::connect_enclave_channel(s, OperatorId(env.shard_pubkey), &nonce, Some(keys.client_auth(descriptor)))
                })();
                match attempt {
                    Ok(ch) => break ch,
                    Err(_) if Instant::now() + Duration::from_millis(200) < peer_deadline => {
                        std::thread::sleep(Duration::from_millis(200));
                    }
                    Err(e) => return Err(e.into()),
                }
            };
            peers.push((j, ch));
        }
        // Peer greetings arrive through the greeting front; one for another session or index,
        // or one whose handshake fails, costs nothing here and the wait continues.
        let front = self.front.as_ref().ok_or(NetError::Protocol("greeting front not running".into()))?;
        for _ in me + 1..3 {
            let (ch, j) = loop {
                let Some(remaining) = peer_deadline.checked_duration_since(Instant::now()) else {
                    return proto("peers did not connect");
                };
                let (s, j, peer_nonce) = match front.peers.recv_timeout(remaining) {
                    Ok(p) => p,
                    Err(RecvTimeoutError::Timeout) => return proto("peers did not connect"),
                    Err(RecvTimeoutError::Disconnected) => return proto("greeting front stopped"),
                };
                if j <= me || j >= 3 || peer_nonce != nonce || peers.iter().any(|q| q.0 == j) {
                    continue;
                }
                if wire::configure(&s).is_err() {
                    continue;
                }
                let Ok(_deadline) = Watchdog::arm(&s, HANDSHAKE_DEADLINE) else { continue };
                let accepted = keys.accept_enclave_channel(
                    s,
                    descriptor,
                    ClientVerifyPolicy::PinnedClient {
                        operator_id: OperatorId(envelopes[j].shard_pubkey),
                        ed448_pk: None,
                    },
                    Some(&nonce),
                );
                if let Ok(ch) = accepted {
                    break (ch, j);
                }
            };
            peers.push((j, ch));
        }
        peers.sort_by_key(|p| p.0);

        // 1. Commit-reveal of joint seed (for common Sprayer LT draws and spark probes).
        let commit = |j: usize, c: &[u8]| -> [u8; 32] {
            let mut out = [0u8; 32];
            Xof::new(&[b"DRAGONSBREATH/CONDENSER/COMMIT/v1", &nonce, &[j as u8], c]).bytes(&mut out);
            out
        };
        let mine = os_random();
        let mut m = Writer::tagged(COMMIT);
        m.raw(&commit(me, &mine));
        let commits = broadcast(&mut peers, &m.0)?;
        let mut m = Writer::tagged(REVEAL);
        m.raw(&mine);
        let reveals = broadcast(&mut peers, &m.0)?;
        let mut contributions = [[0u8; 32]; 3];
        contributions[me] = mine;
        for ((j, _), (c, v)) in peers.iter().zip(commits.iter().zip(&reveals)) {
            let c: [u8; 32] = expect_tag(c, COMMIT)?.array()?;
            let v: [u8; 32] = expect_tag(v, REVEAL)?.array()?;
            if commit(*j, &v) != c {
                return proto("peer opened a different contribution than it committed to");
            }
            contributions[*j] = v;
        }
        let seed = TriadSeed::provision(&policy, &mut self.ledger, &offers, contributions).map_err(debug_err)?;

        // 2. Pairwise secret seeds for `dark-3pc-core::Party` negotiated strictly over each attested 1-to-1 channel.
        let my_pair_nonces: Vec<[u8; 32]> = (0..peers.len()).map(|_| os_random()).collect();
        let out_msgs: Vec<Vec<u8>> = my_pair_nonces
            .iter()
            .map(|n| {
                let mut w = Writer::tagged(PAIR_SEED);
                w.raw(n);
                w.0
            })
            .collect();
        let in_msgs = exchange_each(&mut peers, &out_msgs)?;
        let mut pair_seeds = [[0u8; 32]; 3];
        for (((j, _), my_n), raw_in) in peers.iter().zip(&my_pair_nonces).zip(&in_msgs) {
            let their_n: [u8; 32] = expect_tag(raw_in, PAIR_SEED)?.array()?;
            let (lo, hi) = (me.min(*j), me.max(*j));
            let (n_lo, n_hi) = if me < *j { (my_n, &their_n) } else { (&their_n, my_n) };
            Xof::new(&[
                b"DRAGONSBREATH/DARK3PC/PAIR/v1",
                &nonce,
                &[lo as u8, hi as u8],
                n_lo,
                n_hi,
            ])
            .bytes(&mut pair_seeds[*j]);
        }

        let tier = match r.u8()? {
            0 => SecurityTier::Everyday80,
            1 => SecurityTier::Standard128,
            2 => SecurityTier::TestFast,
            _ => return proto("unknown tier"),
        };
        let cfg = SessionConfig { tier, ramp_t: r.size()?, k_rows: r.size()?, spare: r.size()? };
        if cfg.ramp_t > 64 || cfg.k_rows == 0 || cfg.k_rows > 4096 || cfg.spare > 4096 {
            return proto("spray settings out of range");
        }
        let prog = get_program(&mut r)?;
        check_supported(&prog)?;
        let mut weights = HashMap::new();
        let mut leaves = HashMap::new();
        for (i, op) in prog.ops.iter().enumerate() {
            match op {
                Op::Public { .. } => {
                    let m = r.mat()?;
                    if (m.r, m.c) != prog.shapes[i] || IMat::from_field(&m).max_abs() > prog.bounds[i] {
                        return proto("public weight does not match its declaration");
                    }
                    weights.insert(i, m);
                }
                Op::Input { .. } | Op::Param { .. } => {
                    let mine = r.mat()?;
                    let held = r.mat()?;
                    leaves.insert(i, (mine, held));
                }
                _ => {}
            }
        }
        let n_out = r.size()?;
        let mut outputs = Vec::new();
        for _ in 0..n_out {
            let o = r.size()?;
            if o >= prog.ops.len() || matches!(prog.ops[o], Op::Public { .. }) {
                return proto("bad output node");
            }
            outputs.push(o);
        }
        r.end()?;
        let transcript = Transcript(transcript.map(BufWriter::new));
        Ok(Joined { me, peers, pair_seeds, cfg, seed, weights, transcript, prog, leaves, outputs })
    }
}

struct Joined {
    #[allow(dead_code)]
    me: usize,
    peers: Vec<(usize, Channel)>,
    pair_seeds: [[u8; 32]; 3],
    cfg: SessionConfig,
    seed: TriadSeed,
    weights: HashMap<NodeId, Mat>,
    transcript: Transcript,
    prog: TensorProgram,
    leaves: HashMap<NodeId, (Mat, Mat)>,
    outputs: Vec<NodeId>,
}

// ---------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------

/// The untrusted miners: answers each droplet `q` with `q W`.
pub trait Pool {
    fn respond(&mut self, node: NodeId, w: &Mat, droplets: &[Droplet]) -> Vec<(u64, Mat)>;
}

/// Computes every product in this process.
pub struct LocalPool;

impl Pool for LocalPool {
    fn respond(&mut self, _node: NodeId, w: &Mat, droplets: &[Droplet]) -> Vec<(u64, Mat)> {
        droplets.iter().map(|d| (d.id, catalyze(w, d))).collect()
    }
}

#[derive(Clone, Debug)]
pub struct SessionOutput {
    /// The requested nodes, reconstructed, in request order.
    pub outputs: Vec<IMat>,
    /// The verified triad, in shard order.
    pub envelopes: [QuoteEnvelope; 3],
    /// Droplets sent to the pool.
    pub droplets: u64,
    /// Droplets the shards jointly refused.
    pub rejected: u64,
}

/// Parse the three shards' `DROPLETS` messages and sum the query shares droplet by droplet.
/// Returns `(node, w, trans, droplets)`.
fn sum_droplet_shares(
    prog: &TensorProgram,
    msgs: &[Vec<u8>],
) -> Result<(NodeId, NodeId, u8, Vec<Droplet>), NetError> {
    let mut readers = msgs.iter().map(|m| expect_tag(m, DROPLETS)).collect::<io::Result<Vec<_>>>()?;
    let mut heads = Vec::new();
    for r in &mut readers {
        heads.push((r.size()?, r.size()?, r.u8()?, r.size()?));
    }
    let Some(&(node, w, trans, count)) = heads.first() else {
        return proto("no droplet shares");
    };
    let valid = heads.iter().all(|h| *h == heads[0])
        && matches!(prog.ops.get(node), Some(Op::Contract { w: pw, trans_w, .. }) if *pw == w && *trans_w as u8 == trans);
    if !valid {
        return proto("shards disagree about the contraction");
    }
    // `count` is shard-chosen: every droplet costs at least a length prefix and a query header in
    // each share, so check it against the bytes present before reserving `count` droplets.
    let min_bytes = count.checked_mul(DROPLET_SHARE_MIN_BYTES);
    if readers.iter().any(|r| min_bytes.is_none_or(|need| need > r.remaining())) {
        return proto("droplet count exceeds the message");
    }
    let mut droplets = Vec::with_capacity(count);
    for _ in 0..count {
        let mut sum: Option<Droplet> = None;
        for r in &mut readers {
            let d = Droplet::decode(r.bytes()?).map_err(debug_err)?;
            match &mut sum {
                None => sum = Some(d),
                Some(s) if s.id == d.id && (s.query.r, s.query.c) == (d.query.r, d.query.c) => {
                    s.query.add_assign(&d.query)
                }
                Some(_) => return proto("droplet shares do not line up"),
            }
        }
        droplets.push(sum.expect("at least one share"));
    }
    Ok((node, w, trans, droplets))
}

/// Run `prog` on the triad at `shards` (in vendor order). `leaves` holds every `Input`, `Param` and `Public`.
/// Sends an unsigned `HELLO`, which only shards with an open [`HelloGate`] answer.
pub fn run_session(
    shards: [SocketAddr; 3],
    policy: impl Fn([u8; 32]) -> TriadPolicy,
    prog: &TensorProgram,
    leaves: &HashMap<NodeId, IMat>,
    outputs: &[NodeId],
    cfg: &SessionConfig,
    pool: &mut dyn Pool,
) -> Result<SessionOutput, NetError> {
    run_session_inner(shards, policy, prog, leaves, outputs, cfg, pool, None)
}

/// [`run_session`] with every `HELLO` and every shard channel authenticated by `client_key`, as shards behind
/// [`HelloGate::authenticated`] require.
#[allow(clippy::too_many_arguments)]
pub fn run_session_authenticated(
    shards: [SocketAddr; 3],
    policy: impl Fn([u8; 32]) -> TriadPolicy,
    prog: &TensorProgram,
    leaves: &HashMap<NodeId, IMat>,
    outputs: &[NodeId],
    cfg: &SessionConfig,
    pool: &mut dyn Pool,
    client_key: &Ed448SigningKey,
) -> Result<SessionOutput, NetError> {
    run_session_inner(shards, policy, prog, leaves, outputs, cfg, pool, Some(client_key))
}

#[allow(clippy::too_many_arguments)]
fn run_session_inner(
    shards: [SocketAddr; 3],
    policy: impl Fn([u8; 32]) -> TriadPolicy,
    prog: &TensorProgram,
    leaves: &HashMap<NodeId, IMat>,
    outputs: &[NodeId],
    cfg: &SessionConfig,
    pool: &mut dyn Pool,
    client_key: Option<&Ed448SigningKey>,
) -> Result<SessionOutput, NetError> {
    let mut program = Writer::default();
    put_program(&mut program, prog)?;
    for (i, op) in prog.ops.iter().enumerate() {
        if matches!(op, Op::Input { .. } | Op::Param { .. } | Op::Public { .. }) {
            match leaves.get(&i) {
                Some(m) if (m.r, m.c) == prog.shapes[i] && m.max_abs() <= prog.bounds[i] => {}
                _ => return proto(format!("leaf {i} is missing, misshapen or over its bound")),
            }
        }
    }
    if outputs.iter().any(|&o| o >= prog.ops.len() || matches!(prog.ops[o], Op::Public { .. })) {
        return proto("bad output node");
    }

    let nonce = os_random();
    let timestamp = unix_now();
    let mut streams = Vec::new();
    let mut offers = Vec::new();
    for (i, addr) in shards.into_iter().enumerate() {
        let hello = hello_frame(&nonce, i as u8, timestamp, client_key)?;
        let mut s = wire::connect(addr)?;
        wire::write_frame(&mut s, &hello)?;
        let o = wire::read_frame(&mut s)?;
        offers.push(get_offer(&mut expect_tag(&o, OFFER)?)?);
        streams.push(s);
    }
    let policy = policy(nonce);
    let envelopes = policy.verify_triad(&offers).map_err(debug_err)?;
    if offers.iter().enumerate().any(|(i, o)| vendor_index(o.evidence.vendor()) != i) {
        return proto("shards are not listed in vendor order");
    }

    let mut rng = Xof::new(&[b"DRAGONSBREATH/CONDENSER/CLIENT/v1", &os_random()]);
    let mut leaf_shares: [BTreeMap<NodeId, Mat>; 3] = Default::default();
    for (i, op) in prog.ops.iter().enumerate() {
        if matches!(op, Op::Input { .. } | Op::Param { .. }) {
            for (p, s) in split_m31(&leaves[&i].to_field(), &mut rng).into_iter().enumerate() {
                leaf_shares[p].insert(i, s);
            }
        }
    }

    // A signed `HELLO` is answered only to its signer: the channel shows the same key.
    let identity = client_key.map(|k| ClientIdentity::operator(k.clone()));
    let mut links = Vec::new();
    for (i, s) in streams.into_iter().enumerate() {
        let mut ch =
            wire::connect_enclave_channel(s, OperatorId(envelopes[i].shard_pubkey), &nonce, identity.as_ref().map(|c| c.client_auth()))?;
        let mut m = Writer::tagged(SETUP);
        m.u8(i as u8);
        shards.iter().for_each(|a| m.bytes(a.to_string().as_bytes()));
        offers.iter().for_each(|o| put_offer(&mut m, o));
        m.u8(tier_code(cfg.tier));
        m.u64(cfg.ramp_t as u64);
        m.u64(cfg.k_rows as u64);
        m.u64(cfg.spare as u64);
        m.raw(&program.0);
        for (n, op) in prog.ops.iter().enumerate() {
            match op {
                Op::Public { .. } => m.mat(&leaves[&n].to_field()),
                Op::Input { .. } | Op::Param { .. } => {
                    m.mat(&leaf_shares[i][&n]);
                    m.mat(&leaf_shares[(i + 2) % 3][&n]);
                }
                _ => {}
            }
        }
        m.u64(outputs.len() as u64);
        outputs.iter().for_each(|&o| m.u64(o as u64));
        ch.send(&m.0)?;
        links.push(ch);
    }

    let mut sent = 0u64;
    loop {
        let recv_results: Vec<io::Result<Vec<u8>>> = std::thread::scope(|s| {
            let hs: Vec<_> = links.iter_mut().map(|l| s.spawn(move || l.recv())).collect();
            hs.into_iter().map(|h| h.join().expect("client recv thread")).collect()
        });
        let mut msgs = Vec::with_capacity(3);
        for (i, res) in recv_results.into_iter().enumerate() {
            let m = res?;
            if m.first() == Some(&FAILED) {
                return proto(format!("shard {i} failed: {}", String::from_utf8_lossy(&m[1..])));
            }
            msgs.push(m);
        }
        match msgs[0].first() {
            Some(&DROPLETS) => {
                let (node, w, trans, droplets) = sum_droplet_shares(prog, &msgs)?;
                let wm = leaves[&w].to_field();
                let wm = if trans != 0 { wm.transpose() } else { wm };
                sent += droplets.len() as u64;
                let answers = pool.respond(node, &wm, &droplets);
                if answers.len() != droplets.len() {
                    return proto("pool dropped a droplet");
                }
                let mut out: [Writer; 3] = std::array::from_fn(|_| Writer::tagged(RESPONSES));
                for m in &mut out {
                    m.u64(node as u64);
                    m.u64(answers.len() as u64);
                }
                for (id, y) in answers {
                    let s = split_m31(&y, &mut rng);
                    for (i, m) in out.iter_mut().enumerate() {
                        m.bytes(&encode_response(id, &s[i]));
                        m.bytes(&encode_response(id, &s[(i + 2) % 3]));
                    }
                }
                for (l, m) in links.iter_mut().zip(out) {
                    l.send(&m.0)?;
                }
            }
            Some(&DONE) => {
                let mut rejected = Vec::new();
                let mut shares_mine: Vec<Vec<Mat>> = Vec::new();
                let mut shares_held: Vec<Vec<Mat>> = Vec::new();
                for m in &msgs {
                    let mut r = expect_tag(m, DONE)?;
                    rejected.push(r.u64()?);
                    if r.size()? != outputs.len() {
                        return proto("wrong output count");
                    }
                    let mut vm = Vec::new();
                    let mut vh = Vec::new();
                    for &o in outputs {
                        if r.size()? != o {
                            return proto("wrong output node");
                        }
                        let mm = r.mat()?;
                        let mh = r.mat()?;
                        if (mm.r, mm.c) != prog.shapes[o] || (mh.r, mh.c) != prog.shapes[o] {
                            return proto("output share is misshapen");
                        }
                        vm.push(mm);
                        vh.push(mh);
                    }
                    shares_mine.push(vm);
                    shares_held.push(vh);
                }
                if rejected.iter().any(|&x| x != rejected[0]) {
                    return proto("shards disagree about rejected droplets");
                }
                for k in 0..outputs.len() {
                    for i in 0..3 {
                        if shares_mine[i][k] != shares_held[(i + 1) % 3][k] {
                            return proto("co-held final output share mismatch across shards");
                        }
                    }
                }
                let outputs = (0..outputs.len())
                    .map(|k| {
                        IMat::from_field(&reconstruct_m31([
                            &shares_mine[0][k],
                            &shares_mine[1][k],
                            &shares_mine[2][k],
                        ]))
                    })
                    .collect();
                return Ok(SessionOutput { outputs, envelopes, droplets: sent, rejected: rejected[0] });
            }
            _ => return proto("unexpected message from a shard"),
        }
    }
}

/// A pool that corrupts one entry of the first droplet of every batch, for exercising rejection.
pub struct PoisonPool;

impl Pool for PoisonPool {
    fn respond(&mut self, node: NodeId, w: &Mat, droplets: &[Droplet]) -> Vec<(u64, Mat)> {
        let mut out = LocalPool.respond(node, w, droplets);
        if let Some((_, y)) = out.first_mut() {
            y.d[0] = fadd(y.d[0], 1);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{lora_step, run_clear, stencil};
    use dragons_breath_core::field::matmul;

    fn one_contraction() -> (TensorProgram, NodeId, NodeId) {
        let mut prog = TensorProgram::new();
        let a = prog.add(Op::Input { r: 2, c: 4, bound: 8 }).unwrap();
        let w = prog.add(Op::Public { r: 4, c: 3, bound: 8 }).unwrap();
        let y = prog.add(Op::Contract { a, w, trans_w: false }).unwrap();
        (prog, y, w)
    }

    fn droplets_msg(node: NodeId, w: NodeId, count: u64, shares: &[Droplet]) -> Vec<u8> {
        let mut m = Writer::tagged(DROPLETS);
        m.u64(node as u64);
        m.u64(w as u64);
        m.u8(0);
        m.u64(count);
        for d in shares {
            m.bytes(&d.encode());
        }
        m.0
    }

    /// A shard-chosen droplet count far beyond the bytes it sent is refused before the
    /// client reserves `count` droplets (it used to `Vec::with_capacity(count)` and abort).
    #[test]
    fn droplet_count_beyond_message_bytes_is_refused_before_allocation() {
        let (prog, y, w) = one_contraction();
        let mut xof = Xof::new(&[b"wp4-droplets"]);
        let mut share = |id| Droplet { id, query: Mat::rand(1, 2, &mut xof) };
        let d0 = share(7);
        let honest: Vec<Vec<u8>> = (0..3).map(|_| droplets_msg(y, w, 1, &[d0.clone()])).collect();
        let (node, wn, trans, got) = sum_droplet_shares(&prog, &honest).unwrap();
        assert_eq!((node, wn, trans, got.len()), (y, w, 0, 1));
        assert_eq!(got[0].id, 7);

        // 256 Mi droplets claimed (~14 GiB of `Droplet`s), one actually present.
        let huge = (256u64 << 20) - 1;
        let lying: Vec<Vec<u8>> = (0..3).map(|_| droplets_msg(y, w, huge, &[d0.clone()])).collect();
        match sum_droplet_shares(&prog, &lying) {
            Err(NetError::Protocol(m)) => assert_eq!(m, "droplet count exceeds the message"),
            other => panic!("expected refusal, got {:?}", other.map(|t| t.3.len())),
        }
        // One droplet more than the bytes can hold is refused the same way.
        let two: Vec<Vec<u8>> = (0..3).map(|_| droplets_msg(y, w, 2, &[d0.clone()])).collect();
        assert!(matches!(sum_droplet_shares(&prog, &two), Err(NetError::Protocol(m)) if m == "droplet count exceeds the message"));
    }

    /// The shard spends a TEE quote only on an admitted, fresh, rate-limited `HELLO`.
    #[test]
    fn hello_gate_requires_admitted_signer_refuses_replay_and_rate_limits_offers() {
        use dregg_id::ed448::SECRET_KEY_LEN;
        let client = Ed448SigningKey::from_seed([0x31u8; SECRET_KEY_LEN]);
        let stranger = Ed448SigningKey::from_seed([0x32u8; SECRET_KEY_LEN]);
        let mut gate = HelloGate::authenticated([client.verifying_key()], 2, Duration::from_secs(3600));
        let now = unix_now();
        let hello = |n: &[u8; 32], k: Option<&Ed448SigningKey>| hello_frame(n, 0, now, k).unwrap();

        let n1 = [1u8; 32];
        assert!(gate.admit(&hello(&n1, None), 0).is_err(), "unsigned HELLO admitted");
        assert!(gate.admit(&hello(&n1, Some(&stranger)), 0).is_err(), "unknown signer admitted");
        let mut forged = hello(&n1, Some(&client));
        forged[1] ^= 1; // nonce no longer matches the signature
        assert!(gate.admit(&forged, 0).is_err(), "signature over another nonce admitted");
        // None of the refusals spent a token.
        assert_eq!(gate.admit(&hello(&n1, Some(&client)), 0).unwrap().nonce, n1);
        assert!(gate.admit(&hello(&n1, Some(&client)), 0).is_err(), "replayed HELLO admitted");
        let n2 = [2u8; 32];
        assert_eq!(gate.admit(&hello(&n2, Some(&client)), 0).unwrap().nonce, n2);
        // Burst of 2 spent and no refill within the hour: the third fresh HELLO gets no offer.
        let n3 = [3u8; 32];
        match gate.admit(&hello(&n3, Some(&client)), 0) {
            Err(NetError::Protocol(m)) => assert_eq!(m, "TEE offer rate limit exceeded"),
            other => panic!("expected rate limit, got {other:?}"),
        }

        // Open gates (synthetic test triads) still rate-limit and refuse oversized greetings.
        let mut open = HelloGate::open(1, Duration::from_secs(3600));
        assert!(open.admit(&hello(&n1, None), 0).is_ok());
        assert!(open.admit(&hello(&n2, None), 0).is_err());
        let mut bad = hello(&n3, None);
        bad.push(0);
        assert!(HelloGate::open(4, Duration::ZERO).admit(&bad, 0).is_err());
    }

    /// GLM A3: a signed `HELLO` binds the shard it is addressed to and the client's clock. One
    /// recorded at shard 0 is refused at shard 1 (and a re-signed copy cannot be made without the
    /// key); a stale or future one is refused; a nonce stays refused for as long as its `HELLO`
    /// is fresh and is forgotten only once that `HELLO` would be refused as stale anyway.
    #[test]
    fn glm_a3_hello_is_bound_to_shard_and_time_and_replays_are_refused_while_fresh() {
        use dregg_id::ed448::SECRET_KEY_LEN;
        let client = Ed448SigningKey::from_seed([0x41u8; SECRET_KEY_LEN]);
        let gate = || HelloGate::authenticated([client.verifying_key()], 10_000, Duration::ZERO);
        let t0 = 1_800_000_000i64;
        let n = [7u8; 32];
        let to_shard0 = hello_frame(&n, 0, t0, Some(&client)).unwrap();

        // Captured at shard 0, replayed to shard 1: refused before any signature work.
        let (mut shard0, mut shard1) = (gate(), gate());
        assert_eq!(shard0.admit_at(&to_shard0, 0, t0).unwrap().nonce, n);
        match shard1.admit_at(&to_shard0, 1, t0) {
            Err(NetError::Protocol(m)) => assert_eq!(m, "HELLO is addressed to another shard"),
            other => panic!("cross-shard replay admitted: {other:?}"),
        }
        // Rewriting the shard byte breaks the signature.
        let mut retargeted = to_shard0.clone();
        retargeted[1 + 32] = 1;
        match shard1.admit_at(&retargeted, 1, t0) {
            Err(NetError::Protocol(m)) => assert_eq!(m, "bad HELLO signature"),
            other => panic!("retargeted HELLO admitted: {other:?}"),
        }
        // So does moving the timestamp.
        let mut retimed = to_shard0.clone();
        retimed[1 + 32 + 1..1 + 32 + 9].copy_from_slice(&(t0 + 1).to_le_bytes());
        assert!(gate().admit_at(&retimed, 0, t0).is_err());

        // Stale and future HELLOs are refused everywhere.
        for skew in [HELLO_FRESHNESS_S + 1, -(HELLO_FRESHNESS_S + 1)] {
            match gate().admit_at(&to_shard0, 0, t0 + skew) {
                Err(NetError::Protocol(m)) => assert_eq!(m, "stale HELLO"),
                other => panic!("HELLO {skew} s off admitted: {other:?}"),
            }
        }
        assert!(gate().admit_at(&to_shard0, 0, t0 + HELLO_FRESHNESS_S).is_ok());

        // Replay to the same shard is refused for the whole freshness window, however many other
        // HELLOs are admitted in between (the old count window forgot after 4096).
        for i in 0..5000u32 {
            let mut other = [0u8; 32];
            other[..4].copy_from_slice(&i.to_le_bytes());
            other[31] = 0xEE;
            shard0.admit_at(&hello_frame(&other, 0, t0, Some(&client)).unwrap(), 0, t0).unwrap();
        }
        for late in [0, 30, HELLO_FRESHNESS_S] {
            match shard0.admit_at(&to_shard0, 0, t0 + late) {
                Err(NetError::Protocol(m)) => assert_eq!(m, "replayed HELLO"),
                other => panic!("replay {late} s later admitted: {other:?}"),
            }
        }
        // Past the window the entry is gone, and the HELLO is refused as stale instead.
        assert!(matches!(shard0.admit_at(&to_shard0, 0, t0 + HELLO_FRESHNESS_S + 1),
            Err(NetError::Protocol(m)) if m == "stale HELLO"));
        let fresh = hello_frame(&[9u8; 32], 0, t0 + HELLO_FRESHNESS_S + 1, Some(&client)).unwrap();
        shard0.admit_at(&fresh, 0, t0 + HELLO_FRESHNESS_S + 1).unwrap();
        assert_eq!(shard0.seen.len(), 1, "expired nonces were evicted");
    }

    /// Whoever takes over the socket after an admitted signed `HELLO` cannot open the session's
    /// channel: not without a client key, not with another one. The signer can.
    #[test]
    fn a_session_channel_opens_only_for_the_signer_of_its_hello() {
        use dregg_id::ed448::SECRET_KEY_LEN;
        let client = Ed448SigningKey::from_seed([0x51u8; SECRET_KEY_LEN]);
        let stranger = Ed448SigningKey::from_seed([0x52u8; SECRET_KEY_LEN]);
        let pki = tee_verify_core::synthetic::vendor_pki(Vendor::AmdSevSnp, "hello-channel");
        let anchors = TrustAnchors { amd_ark: vec![pki.root.clone()], ..Default::default() };
        let allowed = PkiAttestor::default_test_measurements();
        let att = PkiAttestor::new(Vendor::AmdSevSnp, pki, sha384(TEST_BINS[0]), anchors, allowed).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let me = vendor_index(Vendor::AmdSevSnp) as u8;
        let mut shard = Shard::new(listener, att)
            .with_hello_gate(HelloGate::authenticated([client.verifying_key()], 8, Duration::ZERO));
        // The three sessions end one way or another: refused at the handshake, or at the empty `SETUP`.
        let server = std::thread::spawn(move || [(); 3].map(|()| shard.serve_session(None).unwrap_err().to_string()));
        let open = |key: Option<&Ed448SigningKey>| -> bool {
            let nonce = os_random();
            let mut s = wire::connect(addr).unwrap();
            wire::write_frame(&mut s, &hello_frame(&nonce, me, unix_now(), Some(&client)).unwrap()).unwrap();
            let offer = get_offer(&mut expect_tag(&wire::read_frame(&mut s).unwrap(), OFFER).unwrap()).unwrap();
            let id = key.map(|k| ClientIdentity::operator(k.clone()));
            let auth = id.as_ref().map(|c| c.client_auth());
            match wire::connect_enclave_channel(s, OperatorId(offer.shard_pubkey), &nonce, auth) {
                // The shard answers an authenticated client's bad `SETUP` with `FAILED`.
                Ok(mut ch) => ch.send(&[SETUP]).is_ok() && ch.recv().is_ok_and(|m| m.first() == Some(&FAILED)),
                Err(_) => false,
            }
        };
        assert!(!open(None), "a channel without a client key opened");
        assert!(!open(Some(&stranger)), "a channel under another client's key opened");
        assert!(open(Some(&client)), "the signer's channel was refused");
        server.join().unwrap();
    }

    struct CountingAttestor(Arc<AtomicU64>);
    impl Attestor for CountingAttestor {
        fn vendor(&self) -> Vendor {
            Vendor::AmdSevSnp
        }
        fn offer(&self, _nonce: &[u8; 32], _shard_pubkey: [u8; 32]) -> EnclaveOffer {
            self.0.fetch_add(1, Ordering::Relaxed);
            panic!("offer must not be produced for a silent client")
        }
        fn policy(&self, _nonce: [u8; 32]) -> TriadPolicy {
            unreachable!("no policy is needed before HELLO")
        }
    }

    /// A client that connects and never sends `HELLO` is shut after
    /// `GREETING_TIMEOUT` by the greeting front, gets no TEE offer, and the session loop never
    /// waits on it.
    #[test]
    fn silent_hello_is_dropped_after_greeting_timeout_without_an_offer() {
        let offers = Arc::new(AtomicU64::new(0));
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let shard_offers = offers.clone();
        std::thread::spawn(move || {
            let mut shard = Shard::new(listener, CountingAttestor(shard_offers));
            let _ = shard.serve_session(None);
        });
        let mut silent = TcpStream::connect(addr).unwrap();
        silent.set_read_timeout(Some(GREETING_TIMEOUT + Duration::from_secs(5))).unwrap();
        let t = Instant::now();
        let mut b = [0u8; 1];
        let closed = matches!(silent.read(&mut b), Ok(0) | Err(_));
        assert!(closed && t.elapsed() < GREETING_TIMEOUT + Duration::from_secs(3), "held for {:?}", t.elapsed());
        assert_eq!(offers.load(Ordering::Relaxed), 0);
    }

    /// GLM A2: a dribbling greeting is cut at the absolute deadline, and once the pending readers
    /// are full a new connection evicts the oldest silent one instead of being turned away.
    #[test]
    fn glm_a2_dribbling_greeting_is_cut_and_full_front_evicts_the_oldest_silent_socket() {
        let offers = Arc::new(AtomicU64::new(0));
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let shard_offers = offers.clone();
        std::thread::spawn(move || {
            let mut shard = Shard::new(listener, CountingAttestor(shard_offers));
            let _ = shard.serve_session(None);
        });
        // One byte every 500 ms never satisfies a 5 s absolute deadline on a 4-byte length.
        let mut dribbler = TcpStream::connect(addr).unwrap();
        let t = Instant::now();
        let mut cut = None;
        while t.elapsed() < GREETING_TIMEOUT + Duration::from_secs(5) {
            if dribbler.write_all(&[0u8]).is_err() {
                cut = Some(t.elapsed());
                break;
            }
            std::thread::sleep(Duration::from_millis(500));
        }
        let cut = cut.expect("dribbling greeting was never cut");
        assert!(cut < GREETING_TIMEOUT + Duration::from_secs(3), "cut after {cut:?}");

        // Fill every pending reader with silent sockets, then one more: the first is shut.
        let mut silent: Vec<TcpStream> = (0..MAX_PENDING_GREETINGS).map(|_| TcpStream::connect(addr).unwrap()).collect();
        std::thread::sleep(Duration::from_millis(200));
        let _extra = TcpStream::connect(addr).unwrap();
        let first = &mut silent[0];
        first.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let mut b = [0u8; 1];
        let t = Instant::now();
        assert!(matches!(first.read(&mut b), Ok(0) | Err(_)));
        assert!(t.elapsed() < Duration::from_secs(2), "oldest silent socket was not evicted");
        assert_eq!(offers.load(Ordering::Relaxed), 0);
    }

    fn run_dark3pc_local(prog: &TensorProgram, leaves: &HashMap<NodeId, IMat>) -> Vec<IMat> {
        let mut rng = Xof::new(&[b"dark3pc-condenser-test"]);
        let mut shares: [HashMap<NodeId, Mat>; 3] = Default::default();
        let mut weights = HashMap::new();
        for (i, op) in prog.ops.iter().enumerate() {
            match op {
                Op::Input { .. } | Op::Param { .. } => {
                    for (p, s) in split_m31(&leaves[&i].to_field(), &mut rng).into_iter().enumerate() {
                        shares[p].insert(i, s);
                    }
                }
                Op::Public { .. } => {
                    weights.insert(i, leaves[&i].to_field());
                }
                _ => {}
            }
        }
        let (meshes, _clients) = Mesh::local_three().expect("local_three");
        let out: Vec<HashMap<NodeId, Mat>> = std::thread::scope(|s| {
            let hs: Vec<_> = meshes
                .into_iter()
                .zip(&shares)
                .map(|(mesh, my_leaves)| {
                    let weights = weights.clone();
                    s.spawn(move || {
                        let id = mesh.id;
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| {
                            if j == id {
                                [0u8; 32]
                            } else {
                                [(id.min(j) * 7 + id.max(j)) as u8 + 29; 32]
                            }
                        });
                        let party = Party::new(mesh, pair, [id as u8 + 91; 32]);
                        // Evaluate with local contraction on shares (`x_share * W` mod M31) for pure barrier testing.
                        check_supported(prog).unwrap();
                        let mut p = party;
                        let mut wires: Vec<Aw<ZmExt2>> = Vec::with_capacity(prog.ops.len());
                        let mut exported: HashMap<NodeId, Mat> = HashMap::new();
                        for (i, op) in prog.ops.iter().enumerate() {
                            let (r, c) = prog.shapes[i];
                            let val = match op {
                                Op::Public { .. } => Aw::zeros(r * c),
                                Op::Input { .. } | Op::Param { .. } => {
                                    let m = &my_leaves[&i];
                                    let xq: Vec<u64> = m.d.iter().map(|&v| v as u64).collect();
                                    p.import_from_mod_checked(&xq, M31_Q, true)
                                }
                                Op::Contract { a, w, trans_w } => {
                                    let (ar, ac) = prog.shapes[*a];
                                    let (xm_mine, xm_held) = p.convert_to_coheld_mod_checked(&wires[*a], M31_Q, 31);
                                    let xmat_m = Mat::from_vec(ar, ac, xm_mine.into_iter().map(|v| v as u32).collect());
                                    let xmat_h = Mat::from_vec(ar, ac, xm_held.into_iter().map(|v| v as u32).collect());
                                    let wmat = if *trans_w { weights[w].transpose() } else { weights[w].clone() };
                                    let ymat_m = matmul(&xmat_m, &wmat);
                                    let ymat_h = matmul(&xmat_h, &wmat);
                                    let yu_m: Vec<u64> = ymat_m.d.into_iter().map(|v| v as u64).collect();
                                    let yu_h: Vec<u64> = ymat_h.d.into_iter().map(|v| v as u64).collect();
                                    let acc = p.import_from_coheld_mod_checked(&yu_m, &yu_h, M31_Q, true);
                                    shift_round_zm(&mut p, &acc, FRAC).unwrap()
                                }
                                Op::MatMulPriv { a, b, ta, tb } => {
                                    let (ar, ac) = prog.shapes[*a];
                                    let (br, bc) = prog.shapes[*b];
                                    let (x, m, k) = if *ta {
                                        (transpose_aw(&wires[*a], ar, ac), ac, ar)
                                    } else {
                                        (wires[*a].clone(), ar, ac)
                                    };
                                    let (y, n) = if *tb {
                                        (transpose_aw(&wires[*b], br, bc), br)
                                    } else {
                                        (wires[*b].clone(), bc)
                                    };
                                    let d = (p.call_counter() % 3) as usize;
                                    let xp = p.to_pair_a::<ZmExt2>(&x, d);
                                    let yp = p.to_pair_a::<ZmExt2>(&y, d);
                                    let acc = p.matmul_pair_a::<ZmExt2>(d, &[xp], &[yp], m, k, n, false).pop().unwrap();
                                    shift_round_zm(&mut p, &acc, FRAC).unwrap()
                                }
                                Op::BatchedEinsum { a, b, batch, ta, tb } => {
                                    let (ar_tot, ac) = prog.shapes[*a];
                                    let (br_tot, bc) = prog.shapes[*b];
                                    let (ar, br) = (ar_tot / *batch, br_tot / *batch);
                                    let (m, k) = if *ta { (ac, ar) } else { (ar, ac) };
                                    let n = if *tb { br } else { bc };
                                    let d = (p.call_counter() % 3) as usize;
                                    let mut xs = Vec::new();
                                    let mut ys = Vec::new();
                                    for j in 0..*batch {
                                        let xs_j = wires[*a].range(j * ar * ac..(j + 1) * ar * ac);
                                        let ys_j = wires[*b].range(j * br * bc..(j + 1) * br * bc);
                                        xs.push(p.to_pair_a::<ZmExt2>(&if *ta { transpose_aw(&xs_j, ar, ac) } else { xs_j }, d));
                                        ys.push(p.to_pair_a::<ZmExt2>(&if *tb { transpose_aw(&ys_j, br, bc) } else { ys_j }, d));
                                    }
                                    let outs = p.matmul_pair_a::<ZmExt2>(d, &xs, &ys, m, k, n, false);
                                    let mut acc = Aw::zeros(0);
                                    for o in outs {
                                        acc.extend(&o);
                                    }
                                    shift_round_zm(&mut p, &acc, FRAC).unwrap()
                                }
                                Op::Add { a, b } => wires[*a].add(&wires[*b]),
                                Op::Sub { a, b } => wires[*a].sub(&wires[*b]),
                                Op::Neg { a } => wires[*a].neg(),
                                Op::Clip { a, lo, hi } => clip_zm(&mut p, &wires[*a], *lo, *hi).unwrap(),
                                Op::ClipVjp { x, dy, lo, hi } => clip_vjp_zm(&mut p, &wires[*x], &wires[*dy], *lo, *hi),
                                Op::SgdUpdate { param, grad, lr_shift } => {
                                    let step = shift_round_zm(&mut p, &wires[*grad], *lr_shift).unwrap();
                                    wires[*param].sub(&step)
                                }
                                _ => unreachable!(),
                            };
                            if !matches!(op, Op::Public { .. }) {
                                let m31_u64 = p.convert_to_mod_checked(&val, M31_Q, 31);
                                exported.insert(i, Mat::from_vec(r, c, m31_u64.into_iter().map(|v| v as u32).collect()));
                            }
                            wires.push(val);
                        }
                        p.flush();
                        exported
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        (0..prog.ops.len())
            .map(|i| {
                if matches!(prog.ops[i], Op::Public { .. }) {
                    IMat::zeros(prog.shapes[i].0, prog.shapes[i].1)
                } else {
                    IMat::from_field(&reconstruct_m31([&out[0][&i], &out[1][&i], &out[2][&i]]))
                }
            })
            .collect()
    }

    fn probe_values(bound: i64, n: usize, tag: &str) -> Vec<i64> {
        let mut x = Xof::new(&[b"probe", tag.as_bytes()]);
        let mut v = vec![0, 1, -1, bound, -bound, bound - 1, 1 - bound, 127, 128, -128, -129, 255, 256, -256, -257];
        v.retain(|a| a.abs() <= bound);
        while v.len() < n {
            let small = x.below(2) == 0;
            let b = if small { bound.min(5000) } else { bound };
            v.push(x.below(2 * b as u64 + 1) as i64 - b);
        }
        v
    }

    #[test]
    fn dark3pc_shifts_clips_and_lora_are_bit_exact_over_whole_range() {
        let n = 64;
        let mut p = TensorProgram::new();
        let x = p.add(Op::Param { r: 1, c: n, bound: RANGE }).unwrap();
        for (lo, hi) in [(0, 1024), (-256, 256), (-RANGE, RANGE), (-5, -5), (i64::MIN / 2, 0), (0, i64::MAX / 2)] {
            p.add(Op::Clip { a: x, lo, hi }).unwrap();
        }
        let dy = p.add(Op::Input { r: 1, c: n, bound: RANGE }).unwrap();
        for (lo, hi) in [(-256, 256), (0, 1), (i64::MIN / 2, 100), (-100, i64::MAX / 2), (-RANGE, RANGE)] {
            p.add(Op::ClipVjp { x, dy, lo, hi }).unwrap();
        }
        let mut leaves = HashMap::new();
        let mut xs = probe_values(RANGE, n, "x");
        xs[20..32].copy_from_slice(&[-6, -5, -4, 99, 100, -100, -101, 1023, 1024, 1025, 2, -2]);
        leaves.insert(x, IMat { r: 1, c: n, d: xs });
        leaves.insert(dy, IMat { r: 1, c: n, d: probe_values(RANGE, n, "dy") });
        let clear = run_clear(&p, &leaves).unwrap();
        let got = run_dark3pc_local(&p, &leaves);
        for (i, op) in p.ops.iter().enumerate() {
            if !matches!(op, Op::Public { .. }) {
                assert_eq!(got[i], clear[i], "node {i} {op:?}");
            }
        }

        let d = lora_step(4, 12, 3, 6).unwrap();
        let clear_d = run_clear(&d.prog, &d.leaves).unwrap();
        let got_d = run_dark3pc_local(&d.prog, &d.leaves);
        for (i, op) in d.prog.ops.iter().enumerate() {
            if !matches!(op, Op::Public { .. }) {
                assert_eq!(got_d[i], clear_d[i], "lora node {i}");
            }
        }
        let st = stencil(3, 4, 4, 3).unwrap();
        let clear_s = run_clear(&st.prog, &st.leaves).unwrap();
        let got_s = run_dark3pc_local(&st.prog, &st.leaves);
        for (i, op) in st.prog.ops.iter().enumerate() {
            if !matches!(op, Op::Public { .. }) {
                assert_eq!(got_s[i], clear_s[i], "stencil node {i}");
            }
        }
    }

    #[test]
    fn corrupt_shard_wire_tampering_aborts_via_dark3pc_mac_check() {
        let demo = lora_step(4, 12, 3, 6).unwrap();
        let snp_pki = tee_verify_core::synthetic::vendor_pki(Vendor::AmdSevSnp, "corrupt-snp");
        let tdx_pki = tee_verify_core::synthetic::vendor_pki(Vendor::IntelTdx, "honest-tdx");
        let nitro_pki = tee_verify_core::synthetic::vendor_pki(Vendor::AwsNitro, "honest-nitro");

        let anchors = TrustAnchors {
            amd_ark: vec![snp_pki.root.clone()],
            intel_root: vec![tdx_pki.root.clone()],
            aws_nitro: vec![nitro_pki.root.clone()],
            ..Default::default()
        };
        let mut allowed = BTreeMap::new();
        allowed.insert(Vendor::AmdSevSnp, BTreeSet::from([sha384(TEST_BINS[0])]));
        allowed.insert(Vendor::IntelTdx, BTreeSet::from([tee_verify_core::synthetic::measured(Vendor::IntelTdx, sha384(TEST_BINS[1]))]));
        allowed.insert(Vendor::AwsNitro, BTreeSet::from([sha384(TEST_BINS[2])]));

        let specs = [
            (Vendor::AmdSevSnp, snp_pki, sha384(TEST_BINS[0]), Some(0usize)),
            (Vendor::IntelTdx, tdx_pki, sha384(TEST_BINS[1]), None),
            (Vendor::AwsNitro, nitro_pki, sha384(TEST_BINS[2]), None),
        ];
        let mut addrs = Vec::with_capacity(3);
        let mut handles = Vec::with_capacity(3);
        for (vendor, pki, measurement, corrupt) in specs {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            addrs.push(listener.local_addr().unwrap());
            let att = PkiAttestor::new(vendor, pki, measurement, anchors.clone(), allowed.clone()).unwrap();
            handles.push(std::thread::spawn(move || {
                let mut shard = match corrupt {
                    Some(idx) => Shard::with_wire_corruption(listener, att, idx),
                    None => Shard::new(listener, att),
                };
                shard.serve_session(None)
            }));
        }

        let cfg = SessionConfig { tier: SecurityTier::TestFast, ..SessionConfig::default() };
        let res = run_session(
            [addrs[0], addrs[1], addrs[2]],
            |nonce| TriadPolicy {
                anchors: anchors.clone(),
                verify_policy: VerifyPolicy::chain_only_offline(),
                time: VerifyTime::at(unix_now()),
                allowed_measurements: allowed.clone(),
                session_nonce: nonce,
            },
            &demo.prog,
            &demo.leaves,
            &demo.outputs,
            &cfg,
            &mut LocalPool,
        );
        assert!(res.is_err(), "active-malicious 3PC must abort when shard 0 tampers on wire");
        let shard_results: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        assert!(
            shard_results[1].is_err() || shard_results[2].is_err(),
            "at least one honest shard must detect the 3PC MAC/consistency violation: {shard_results:?}"
        );
    }

    /// GLM A2: strangers that connect to every shard and say nothing, many times over, do not
    /// keep a real client session (or the shards' peer links, which share the public listener)
    /// from completing.
    #[test]
    fn glm_a2_silent_strangers_do_not_starve_a_real_session() {
        let (prog, y, w) = one_contraction();
        let mut x = Xof::new(&[b"glm-a2-leaves"]);
        let leaves = HashMap::from([
            (0, IMat { r: 2, c: 4, d: (0..8).map(|_| x.below(17) as i64 - 8).collect() }),
            (w, IMat { r: 4, c: 3, d: (0..12).map(|_| x.below(17) as i64 - 8).collect() }),
        ]);
        let pkis = [
            tee_verify_core::synthetic::vendor_pki(Vendor::AmdSevSnp, "a2-snp"),
            tee_verify_core::synthetic::vendor_pki(Vendor::IntelTdx, "a2-tdx"),
            tee_verify_core::synthetic::vendor_pki(Vendor::AwsNitro, "a2-nitro"),
        ];
        let anchors = TrustAnchors {
            amd_ark: vec![pkis[0].root.clone()],
            intel_root: vec![pkis[1].root.clone()],
            aws_nitro: vec![pkis[2].root.clone()],
            ..Default::default()
        };
        let mut allowed = BTreeMap::new();
        for (i, v) in [Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro].into_iter().enumerate() {
            allowed.insert(v, BTreeSet::from([tee_verify_core::synthetic::measured(v, sha384(TEST_BINS[i]))]));
        }
        let mut addrs = Vec::new();
        let mut handles = Vec::new();
        for (i, (vendor, pki)) in [Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro].into_iter().zip(pkis).enumerate() {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            addrs.push(listener.local_addr().unwrap());
            let att = PkiAttestor::new(vendor, pki, sha384(TEST_BINS[i]), anchors.clone(), allowed.clone()).unwrap();
            handles.push(std::thread::spawn(move || Shard::new(listener, att).serve_session(None)));
        }

        // Strangers: a silent connection to every shard every 20 ms, each held open, before and
        // throughout the session.
        let stop = Arc::new(AtomicBool::new(false));
        let strangers = {
            let (stop, addrs) = (stop.clone(), addrs.clone());
            std::thread::spawn(move || {
                let mut held = VecDeque::new();
                while !stop.load(Ordering::Relaxed) {
                    for a in &addrs {
                        if let Ok(s) = TcpStream::connect(a) {
                            held.push_back(s);
                        }
                    }
                    while held.len() > 3 * 2 * MAX_PENDING_GREETINGS {
                        held.pop_front();
                    }
                    std::thread::sleep(Duration::from_millis(20));
                }
                held.len()
            })
        };
        std::thread::sleep(Duration::from_secs(1));

        let cfg = SessionConfig { tier: SecurityTier::TestFast, ..SessionConfig::default() };
        let res = run_session(
            [addrs[0], addrs[1], addrs[2]],
            |nonce| TriadPolicy {
                anchors: anchors.clone(),
                verify_policy: VerifyPolicy::chain_only_offline(),
                time: VerifyTime::at(unix_now()),
                allowed_measurements: allowed.clone(),
                session_nonce: nonce,
            },
            &prog,
            &leaves,
            &[y],
            &cfg,
            &mut LocalPool,
        );
        stop.store(true, Ordering::Relaxed);
        assert!(strangers.join().unwrap() > MAX_PENDING_GREETINGS, "the strangers kept the fronts full");
        let out = res.expect("real session must complete despite silent strangers");
        let want = run_clear(&prog, &leaves).unwrap();
        assert_eq!(out.outputs[0], want[y]);
        for h in handles {
            h.join().unwrap().expect("every shard finishes the session");
        }
    }

    #[test]
    fn corrupt_shard_contract_delta_injection_aborts_via_coheld_mac_check() {
        let demo = lora_step(4, 12, 3, 6).unwrap();
        let snp_pki = tee_verify_core::synthetic::vendor_pki(Vendor::AmdSevSnp, "delta-snp");
        let tdx_pki = tee_verify_core::synthetic::vendor_pki(Vendor::IntelTdx, "delta-tdx");
        let nitro_pki = tee_verify_core::synthetic::vendor_pki(Vendor::AwsNitro, "delta-nitro");

        let anchors = TrustAnchors {
            amd_ark: vec![snp_pki.root.clone()],
            intel_root: vec![tdx_pki.root.clone()],
            aws_nitro: vec![nitro_pki.root.clone()],
            ..Default::default()
        };
        let mut allowed = BTreeMap::new();
        allowed.insert(Vendor::AmdSevSnp, BTreeSet::from([sha384(TEST_BINS[0])]));
        allowed.insert(Vendor::IntelTdx, BTreeSet::from([tee_verify_core::synthetic::measured(Vendor::IntelTdx, sha384(TEST_BINS[1]))]));
        allowed.insert(Vendor::AwsNitro, BTreeSet::from([sha384(TEST_BINS[2])]));

        let specs = [
            (Vendor::AmdSevSnp, snp_pki, sha384(TEST_BINS[0]), true),
            (Vendor::IntelTdx, tdx_pki, sha384(TEST_BINS[1]), false),
            (Vendor::AwsNitro, nitro_pki, sha384(TEST_BINS[2]), false),
        ];
        let mut addrs = Vec::with_capacity(3);
        let mut handles = Vec::with_capacity(3);
        for (vendor, pki, measurement, inject_delta) in specs {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            addrs.push(listener.local_addr().unwrap());
            let att = PkiAttestor::new(vendor, pki, measurement, anchors.clone(), allowed.clone()).unwrap();
            handles.push(std::thread::spawn(move || {
                let mut shard = if inject_delta {
                    Shard::with_contract_delta_injection(listener, att)
                } else {
                    Shard::new(listener, att)
                };
                shard.serve_session(None)
            }));
        }

        let cfg = SessionConfig { tier: SecurityTier::TestFast, ..SessionConfig::default() };
        let res = run_session(
            [addrs[0], addrs[1], addrs[2]],
            |nonce| TriadPolicy {
                anchors: anchors.clone(),
                verify_policy: VerifyPolicy::chain_only_offline(),
                time: VerifyTime::at(unix_now()),
                allowed_measurements: allowed.clone(),
                session_nonce: nonce,
            },
            &demo.prog,
            &demo.leaves,
            &demo.outputs,
            &cfg,
            &mut LocalPool,
        );
        assert!(
            res.is_err(),
            "co-held M31 boundary must abort when corrupt shard 0 injects +1 Delta before Contract import"
        );
        let shard_results: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        assert!(
            shard_results[1].is_err() || shard_results[2].is_err(),
            "honest shards must detect the co-held Contract share tampering: {shard_results:?}"
        );
    }
}
