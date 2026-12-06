//! The condenser as three OS processes talking TCP: one shard per rival vendor, each holding one additive
//! share of every private value of a [`TensorProgram`].
//!
//! ## Roles
//! * **Shards** (`dragon_condenser_shard`, indices 0 = AMD SEV-SNP, 1 = Intel TDX, 2 = AWS Nitro). Each
//!   generates an ephemeral X25519 key per session, presents vendor evidence bound to it, verifies the whole
//!   [`TriadPolicy`] triad itself, and links to its two peers over channels only the attested key holders can
//!   use. The joint seed comes from a commit-reveal of one contribution per shard through
//!   [`TriadSeed::provision`].
//! * **Client** ([`run_session`]): the owner of the data. It verifies the triad, shares the private leaves,
//!   deals the correlations ([`crate::mpc3::deal`]) and relays droplets to the miner [`Pool`].
//!
//! ## A contraction `Y = A W`
//! Each shard sprays its share of `A` with [`Sprayer::new_share`]: common LT draws and probes, private mask
//! blocks and noise. The pool receives the three query shares of droplet `m`, multiplies their sum by `W`
//! once, and returns the product as three fresh additive shares. The shards open only the sum of their spark
//! check residuals, drop the droplets whose residual is not zero, and each decodes its share of `A W`. Since
//! `W` is public a shard could also multiply its own share locally; the spraying is what moves that work to
//! the pool.
//!
//! Requantization, `Clip`, private products and SGD steps then run between the shards ([`crate::mpc3`]), and
//! the next contraction sprays the resulting shares. No process holds a cleartext intermediate.
//!
//! ## Trust
//! Semi-honest shards, any two of which may pool their views. The client is trusted as dealer (it owns the
//! data). The pool sees droplets, protected by the `T`-collusion ramp and, past `T`, by the dual-LPN noise of
//! whichever shard it has not corrupted. Shards authenticate one another and the client authenticates them;
//! nothing authenticates shares, so a deviating shard can corrupt a result. Real hardware attestation plugs
//! in behind [`Attestor`]; synthetic PKI testing (`PkiAttestor`) is strictly gated behind the non-default
//! `insecure-synthetic-pki` feature.

use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use std::path::Path;
use std::sync::Arc;
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use std::time::{SystemTime, UNIX_EPOCH};

use dragons_breath_core::field::{fadd, Mat, Xof};
use dragons_breath_core::raa::WeightHint;
use dragons_breath_core::security::{Params, SecurityTier};
use dragons_breath_core::spray::{catalyze, decode_response, encode_response, Droplet, SprayError, Sprayer};

use crate::mpc3::{self, CorrShare, Correlations, DaBits, Env, MatTriple, MpcError, Triple};
use crate::program::{IMat, NodeId, Op, TensorProgram};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use crate::tee_triad::{report_data_binding, sha384, TrustAnchors, VerifyPolicy, VerifyTime};
use crate::tee_triad::{EnclaveOffer, Evidence, NonceLedger, QuoteEnvelope, TriadPolicy, TriadSeed, Vendor};
use crate::wire::{self, os_random, Channel, Keypair, Reader, Writer};

const HELLO: u8 = 1;
const OFFER: u8 = 2;
const CLIENT_KEY: u8 = 3;
const PEER: u8 = 4;
const SETUP: u8 = 10;
const DROPLETS: u8 = 11;
const RESPONSES: u8 = 12;
const DONE: u8 = 13;
const FAILED: u8 = 14;
const COMMIT: u8 = 20;
const REVEAL: u8 = 21;
const OPEN_XOR: u8 = 22;
const OPEN_ADD: u8 = 23;

/// Droplet batches a stage may request before giving up.
const MAX_BATCHES: usize = 8;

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
impl From<MpcError> for NetError {
    fn from(e: MpcError) -> Self {
        NetError::Protocol(e.0)
    }
}

fn proto<T>(m: impl Into<String>) -> Result<T, NetError> {
    Err(NetError::Protocol(m.into()))
}

fn debug_err<E: std::fmt::Debug>(e: E) -> NetError {
    NetError::Protocol(format!("{e:?}"))
}

fn mpc_err<E: std::fmt::Display>(e: E) -> MpcError {
    MpcError(e.to_string())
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

#[cfg(any(test, feature = "insecure-synthetic-pki"))]
fn unix_now() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0)
}

/// Synthetic PKI attestor backed by explicit per-session test roots and `tee_verify_core::synthetic`.
/// Strictly gated behind `#[cfg(any(test, feature = "insecure-synthetic-pki"))]`: NEVER compiled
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
        allowed.insert(Vendor::IntelTdx, std::collections::BTreeSet::from([sha384(TEST_BINS[1])]));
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
            verify_policy: VerifyPolicy::default(),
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
// Program codec
// ---------------------------------------------------------------------------------------------

fn put_program(w: &mut Writer, p: &TensorProgram) -> Result<(), NetError> {
    mpc3::check_supported(p)?;
    w.u64(p.ops.len() as u64);
    for op in &p.ops {
        let (tag, f): (u8, Vec<u64>) = match *op {
            Op::Input { r, c, bound } => (0, vec![r as u64, c as u64, bound as u64]),
            Op::Param { r, c, bound } => (1, vec![r as u64, c as u64, bound as u64]),
            Op::Public { r, c, bound } => (2, vec![r as u64, c as u64, bound as u64]),
            Op::Contract { a, w, trans_w } => (3, vec![a as u64, w as u64, trans_w as u64]),
            Op::MatMulPriv { a, b, ta, tb } => (4, vec![a as u64, b as u64, ta as u64, tb as u64]),
            Op::BatchedEinsum { a, b, batch, ta, tb } => (5, vec![a as u64, b as u64, batch as u64, ta as u64, tb as u64]),
            Op::Add { a, b } => (6, vec![a as u64, b as u64]),
            Op::Sub { a, b } => (7, vec![a as u64, b as u64]),
            Op::Neg { a } => (8, vec![a as u64]),
            Op::Clip { a, lo, hi } => (9, vec![a as u64, lo as u64, hi as u64]),
            Op::ClipVjp { x, dy, lo, hi } => (10, vec![x as u64, dy as u64, lo as u64, hi as u64]),
            Op::SgdUpdate { param, grad, lr_shift } => (11, vec![param as u64, grad as u64, lr_shift as u64]),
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
            5 => Op::BatchedEinsum { a: id(0)?, b: id(1)?, batch: dim(2)?, ta: f[3] != 0, tb: f[4] != 0 },
            6 => Op::Add { a: id(0)?, b: id(1)? },
            7 => Op::Sub { a: id(0)?, b: id(1)? },
            8 => Op::Neg { a: id(0)? },
            9 => Op::Clip { a: id(0)?, lo: f[1] as i64, hi: f[2] as i64 },
            10 => Op::ClipVjp { x: id(0)?, dy: id(1)?, lo: f[2] as i64, hi: f[3] as i64 },
            _ => Op::SgdUpdate { param: id(0)?, grad: id(1)?, lr_shift: f[2].min(u32::MAX as u64) as u32 },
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
// Transcript
// ---------------------------------------------------------------------------------------------

/// Record kinds of a shard transcript: everything the shard holds or receives.
pub mod record {
    /// Its share of a private leaf.
    pub const LEAF: u8 = 1;
    /// Its share of an evaluated node.
    pub const NODE: u8 = 2;
    /// A peer's share of an XOR opening, as `u32` halves.
    pub const PEER_XOR: u8 = 3;
    /// A peer's share of a masked additive opening.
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

struct ShardEnv {
    me: usize,
    peers: Vec<(usize, Channel)>,
    client: Channel,
    corr: Correlations,
    cfg: SessionConfig,
    seed: TriadSeed,
    weights: HashMap<NodeId, Mat>,
    stages: HashMap<(NodeId, bool, usize), Arc<Stage>>,
    transcript: Transcript,
    node: NodeId,
    rejected: u64,
}

impl ShardEnv {
    fn stage(&mut self, w: NodeId, trans: bool, rows: usize) -> Result<Arc<Stage>, MpcError> {
        let k = self.cfg.k_rows.min(rows).max(1);
        if let Some(s) = self.stages.get(&(w, trans, k)) {
            return Ok(s.clone());
        }
        let wm = self.weights.get(&w).ok_or_else(|| MpcError(format!("weight {w} was not supplied")))?;
        let wm = if trans { wm.transpose() } else { wm.clone() };
        let params = Params::new(self.cfg.tier, wm.r, k, self.cfg.ramp_t).map_err(|e| MpcError(format!("{e:?}")))?;
        // the same probe bank and RAA generator at every shard, unknown to the pool
        let mut hs = [0u8; 32];
        self.seed.xof(&[b"hint", &(w as u64).to_le_bytes(), &[trans as u8]]).bytes(&mut hs);
        let hint = WeightHint::new(wm, &params, &hs);
        let s = Arc::new(Stage { params, hint });
        self.stages.insert((w, trans, k), s.clone());
        Ok(s)
    }

    fn open(&mut self, tag: u8, mine: &[u8]) -> Result<Vec<Vec<u8>>, MpcError> {
        let mut m = Writer::tagged(tag);
        m.raw(mine);
        let got = broadcast(&mut self.peers, &m.0).map_err(mpc_err)?;
        got.into_iter()
            .map(|g| {
                if g.first() == Some(&tag) && g.len() == mine.len() + 1 {
                    Ok(g[1..].to_vec())
                } else {
                    Err(MpcError("peer sent a mismatched opening".into()))
                }
            })
            .collect()
    }

    /// Additive opening; `kind` is the transcript record for the peers' shares.
    fn sum(&mut self, mine: &[u32], kind: u8) -> Result<Vec<u32>, MpcError> {
        let bytes: Vec<u8> = mine.iter().flat_map(|v| v.to_le_bytes()).collect();
        let mut acc = mine.to_vec();
        for g in self.open(OPEN_ADD, &bytes)? {
            let theirs: Vec<u32> = g.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
            if theirs.iter().any(|&v| v >= dragons_breath_core::field::P) {
                return Err(MpcError("peer share outside the field".into()));
            }
            self.transcript.record(kind, self.node, &theirs).map_err(mpc_err)?;
            acc.iter_mut().zip(theirs).for_each(|(a, b)| *a = fadd(*a, b));
        }
        Ok(acc)
    }
}

impl Env for ShardEnv {
    fn party(&self) -> usize {
        self.me
    }

    fn open_xor(&mut self, mine: &[u64]) -> Result<Vec<u64>, MpcError> {
        let bytes: Vec<u8> = mine.iter().flat_map(|v| v.to_le_bytes()).collect();
        let mut acc = mine.to_vec();
        for g in self.open(OPEN_XOR, &bytes)? {
            let halves: Vec<u32> = g.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
            self.transcript.record(record::PEER_XOR, self.node, &halves).map_err(mpc_err)?;
            acc.iter_mut().zip(g.chunks_exact(8)).for_each(|(a, c)| *a ^= u64::from_le_bytes(c.try_into().unwrap()));
        }
        Ok(acc)
    }

    fn open_add(&mut self, mine: &[u32]) -> Result<Vec<u32>, MpcError> {
        self.sum(mine, record::PEER_ADD)
    }

    fn triple(&mut self, words: usize) -> Result<Triple, MpcError> {
        self.corr.triple(words)
    }
    fn dabits(&mut self, n: usize) -> Result<DaBits, MpcError> {
        self.corr.dabits(n)
    }
    fn matrix(&mut self, m: usize, k: usize, n: usize) -> Result<MatTriple, MpcError> {
        self.corr.matrix(m, k, n)
    }

    fn contract(&mut self, node: NodeId, x: &Mat, w: NodeId, trans: bool) -> Result<Mat, MpcError> {
        self.node = node;
        let stage = self.stage(w, trans, x.r)?;
        let mut joint = [0u8; 32];
        self.seed.xof(&[b"stage", &(node as u64).to_le_bytes()]).bytes(&mut joint);
        let mut sp = Sprayer::new_share(&stage.params, &stage.hint, &joint, &os_random(), x, &(node as u64).to_le_bytes());
        let batch = sp.needed() + self.cfg.spare;
        let mut accepted: Vec<(u64, Mat)> = Vec::new();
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
                let d = sp.droplet(id);
                self.transcript.record(record::QUERY, node, &d.query.d).map_err(mpc_err)?;
                m.bytes(&d.encode());
            }
            self.client.send(&m.0).map_err(mpc_err)?;

            let msg = self.client.recv().map_err(mpc_err)?;
            let mut r = expect_tag(&msg, RESPONSES).map_err(mpc_err)?;
            if r.u64().map_err(mpc_err)? != node as u64 || r.size().map_err(mpc_err)? != ids.len() {
                return Err(MpcError("responses do not match the batch".into()));
            }
            let mut responses = Vec::with_capacity(ids.len());
            let mut residuals = Vec::new();
            for &id in &ids {
                let (got, y) = decode_response(r.bytes().map_err(mpc_err)?).map_err(|e| MpcError(format!("{e:?}")))?;
                if got != id {
                    return Err(MpcError("response id out of order".into()));
                }
                let res = sp.residual(id, &y).ok_or_else(|| MpcError("response has the wrong shape".into()))?;
                self.transcript.record(record::RESPONSE, node, &y.d).map_err(mpc_err)?;
                residuals.extend(res);
                responses.push((id, y));
            }
            let opened = self.sum(&residuals, record::PEER_ADD)?;
            self.transcript.record(record::RESIDUAL, node, &opened).map_err(mpc_err)?;
            let per = opened.len() / ids.len();
            for (y, res) in responses.into_iter().zip(opened.chunks(per)) {
                if res.iter().all(|&v| v == 0) {
                    accepted.push(y);
                } else {
                    self.rejected += 1;
                }
            }
            if accepted.len() >= sp.needed() {
                match sp.ignite_prechecked(&accepted) {
                    Ok(y) => return Ok(y),
                    Err(SprayError::Stall { .. }) => {}
                    Err(e) => return Err(MpcError(format!("{e:?}"))),
                }
            }
        }
        Err(MpcError(format!("contraction {node} did not decode within {MAX_BATCHES} batches")))
    }

    fn observe(&mut self, node: NodeId, share: &Mat) {
        // a transcript write error surfaces at the final flush
        let _ = self.transcript.record(record::NODE, node, &share.d);
        self.node = node + 1;
    }
}

/// One condenser shard process.
pub struct Shard<A: Attestor> {
    listener: TcpListener,
    attestor: A,
    ledger: NonceLedger,
}

impl<A: Attestor> Shard<A> {
    pub fn new(listener: TcpListener, attestor: A) -> Self {
        Shard { listener, attestor, ledger: NonceLedger::new() }
    }

    /// Serve one session end to end. `transcript` receives every share this shard holds or is sent.
    pub fn serve_session(&mut self, transcript: Option<File>) -> Result<(), NetError> {
        let me = vendor_index(self.attestor.vendor());
        // waiting for a client is not bounded; everything after it is
        let (mut stream, _) = self.listener.accept()?;
        wire::configure(&stream)?;
        let hello = wire::read_frame(&mut stream)?;
        let mut r = expect_tag(&hello, HELLO)?;
        let nonce: [u8; 32] = r.array()?;
        let keys = Keypair::generate();
        let offer = self.attestor.offer(&nonce, keys.public);
        let mut m = Writer::tagged(OFFER);
        put_offer(&mut m, &offer);
        wire::write_frame(&mut stream, &m.0)?;
        let ck = wire::read_frame(&mut stream)?;
        let client_pk: [u8; 32] = expect_tag(&ck, CLIENT_KEY)?.array()?;
        let mut client = keys.channel(stream, &client_pk, &nonce)?;
        let setup = client.recv()?;
        match self.session(me, nonce, &keys, client, &setup, transcript) {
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
        client: Channel,
        setup: &[u8],
        transcript: Option<File>,
    ) -> Result<(), (NetError, Option<Channel>)> {
        let (mut env, prog, leaves, outputs) = match self.join(me, nonce, keys, setup, transcript) {
            Ok(j) => j.finish(client),
            Err(e) => return Err((e, Some(client))),
        };
        let done = (|| -> Result<(), NetError> {
            for (&i, m) in &leaves {
                env.transcript.record(record::LEAF, i, &m.d)?;
            }
            let values = mpc3::evaluate(&mut env, &prog, &leaves)?;
            if let Some(f) = &mut env.transcript.0 {
                f.flush()?;
            }
            let mut m = Writer::tagged(DONE);
            m.u64(env.rejected);
            m.u64(outputs.len() as u64);
            for &o in &outputs {
                m.u64(o as u64);
                m.mat(&values[o]);
            }
            env.client.send(&m.0)?;
            Ok(())
        })();
        done.map_err(|e| (e, Some(env.client)))
    }

    /// Verify the triad, link to the peers and agree on the joint seed.
    fn join(&mut self, me: usize, nonce: [u8; 32], keys: &Keypair, setup: &[u8], transcript: Option<File>) -> Result<Joined, NetError> {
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
        for (j, env) in envelopes.iter().enumerate().take(me) {
            let mut s: TcpStream = wire::connect(addrs[j])?;
            let mut m = Writer::tagged(PEER);
            m.u8(me as u8);
            m.raw(&nonce);
            wire::write_frame(&mut s, &m.0)?;
            peers.push((j, keys.channel(s, &env.shard_pubkey, &nonce)?));
        }
        for _ in me + 1..3 {
            let mut s = wire::accept(&self.listener)?;
            let hello = wire::read_frame(&mut s)?;
            let mut p = expect_tag(&hello, PEER)?;
            let j = p.u8()? as usize;
            if j <= me || j >= 3 || p.array::<32>()? != nonce || peers.iter().any(|q| q.0 == j) {
                return proto("unexpected peer");
            }
            peers.push((j, keys.channel(s, &envelopes[j].shard_pubkey, &nonce)?));
        }
        peers.sort_by_key(|p| p.0);

        // commit, then reveal, one seed contribution per shard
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
        mpc3::check_supported(&prog)?;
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
                    leaves.insert(i, r.mat()?);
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
        let corr = Correlations::new(me, CorrShare { seed: r.array()?, corrections: r.bytes()?.to_vec() });
        r.end()?;
        let transcript = Transcript(transcript.map(BufWriter::new));
        Ok(Joined { me, peers, corr, cfg, seed, weights, transcript, prog, leaves, outputs })
    }
}

struct Joined {
    me: usize,
    peers: Vec<(usize, Channel)>,
    corr: Correlations,
    cfg: SessionConfig,
    seed: TriadSeed,
    weights: HashMap<NodeId, Mat>,
    transcript: Transcript,
    prog: TensorProgram,
    leaves: HashMap<NodeId, Mat>,
    outputs: Vec<NodeId>,
}

impl Joined {
    fn finish(self, client: Channel) -> (ShardEnv, TensorProgram, HashMap<NodeId, Mat>, Vec<NodeId>) {
        let env = ShardEnv {
            me: self.me,
            peers: self.peers,
            client,
            corr: self.corr,
            cfg: self.cfg,
            seed: self.seed,
            weights: self.weights,
            stages: HashMap::new(),
            transcript: self.transcript,
            node: 0,
            rejected: 0,
        };
        (env, self.prog, self.leaves, self.outputs)
    }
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

/// Run `prog` on the triad at `shards` (in vendor order). `leaves` holds every `Input`, `Param` and `Public`.
pub fn run_session(
    shards: [SocketAddr; 3],
    policy: impl Fn([u8; 32]) -> TriadPolicy,
    prog: &TensorProgram,
    leaves: &HashMap<NodeId, IMat>,
    outputs: &[NodeId],
    cfg: &SessionConfig,
    pool: &mut dyn Pool,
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
    let mut streams = Vec::new();
    let mut offers = Vec::new();
    for addr in shards {
        let mut s = wire::connect(addr)?;
        let mut m = Writer::tagged(HELLO);
        m.raw(&nonce);
        wire::write_frame(&mut s, &m.0)?;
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
            for (p, s) in mpc3::split(&leaves[&i].to_field(), &mut rng).into_iter().enumerate() {
                leaf_shares[p].insert(i, s);
            }
        }
    }
    let corr = mpc3::deal(&mpc3::plan(prog)?, &os_random());

    let mut links = Vec::new();
    for (i, (mut s, c)) in streams.into_iter().zip(corr).enumerate() {
        let keys = Keypair::generate();
        let mut m = Writer::tagged(CLIENT_KEY);
        m.raw(&keys.public);
        wire::write_frame(&mut s, &m.0)?;
        let mut ch = keys.channel(s, &envelopes[i].shard_pubkey, &nonce)?;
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
                Op::Input { .. } | Op::Param { .. } => m.mat(&leaf_shares[i][&n]),
                _ => {}
            }
        }
        m.u64(outputs.len() as u64);
        outputs.iter().for_each(|&o| m.u64(o as u64));
        m.raw(&c.seed);
        m.bytes(&c.corrections);
        ch.send(&m.0)?;
        links.push(ch);
    }

    let mut sent = 0u64;
    loop {
        let mut msgs = Vec::new();
        for (i, l) in links.iter_mut().enumerate() {
            let m = l.recv()?;
            if m.first() == Some(&FAILED) {
                return proto(format!("shard {i} failed: {}", String::from_utf8_lossy(&m[1..])));
            }
            msgs.push(m);
        }
        match msgs[0].first() {
            Some(&DROPLETS) => {
                let mut readers = msgs.iter().map(|m| expect_tag(m, DROPLETS)).collect::<io::Result<Vec<_>>>()?;
                let mut heads = Vec::new();
                for r in &mut readers {
                    heads.push((r.size()?, r.size()?, r.u8()?, r.size()?));
                }
                let (node, w, trans, count) = heads[0];
                let valid = heads.iter().all(|h| *h == heads[0])
                    && matches!(prog.ops.get(node), Some(Op::Contract { w: pw, trans_w, .. }) if *pw == w && *trans_w as u8 == trans);
                if !valid {
                    return proto("shards disagree about the contraction");
                }
                let mut droplets = Vec::with_capacity(count);
                for _ in 0..count {
                    let mut sum: Option<Droplet> = None;
                    for r in &mut readers {
                        let d = Droplet::decode(r.bytes()?).map_err(debug_err)?;
                        match &mut sum {
                            None => sum = Some(d),
                            Some(s) if s.id == d.id && (s.query.r, s.query.c) == (d.query.r, d.query.c) => s.query.add_assign(&d.query),
                            Some(_) => return proto("droplet shares do not line up"),
                        }
                    }
                    droplets.push(sum.expect("three shares"));
                }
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
                    for (m, s) in out.iter_mut().zip(mpc3::split(&y, &mut rng)) {
                        m.bytes(&encode_response(id, &s));
                    }
                }
                for (l, m) in links.iter_mut().zip(out) {
                    l.send(&m.0)?;
                }
            }
            Some(&DONE) => {
                let mut rejected = Vec::new();
                let mut shares: Vec<Vec<Mat>> = Vec::new();
                for m in &msgs {
                    let mut r = expect_tag(m, DONE)?;
                    rejected.push(r.u64()?);
                    if r.size()? != outputs.len() {
                        return proto("wrong output count");
                    }
                    let mut v = Vec::new();
                    for &o in outputs {
                        if r.size()? != o {
                            return proto("wrong output node");
                        }
                        let m = r.mat()?;
                        if (m.r, m.c) != prog.shapes[o] {
                            return proto("output share is misshapen");
                        }
                        v.push(m);
                    }
                    shares.push(v);
                }
                if rejected.iter().any(|&x| x != rejected[0]) {
                    return proto("shards disagree about rejected droplets");
                }
                let outputs = (0..outputs.len())
                    .map(|k| IMat::from_field(&mpc3::reconstruct([&shares[0][k], &shares[1][k], &shares[2][k]])))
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
