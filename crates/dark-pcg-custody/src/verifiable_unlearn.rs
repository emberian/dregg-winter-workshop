// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Sovereign plastic agent memory: a 3-custodian secret-shared fast-weight adapter with
//! per-episode gradient receipts and counterfactual episode erasure.
//!
//! # Model
//!
//! Episode `e` is a key/value pair `(x_e, t_e) in [-128, 127]^DK` (trigger-prompt key, target-token
//! value; [`crate::bonsai_keys`] derives them from the real Bonsai embedding table). The readout is
//! `y = (I + dW) x` and the episode loss `L_e(dW) = 1/2 |(I + dW) x_e - t_e|^2`. Its reverse-mode
//! VJP at the frozen point `dW = 0` is `g_e = (x_e - t_e) x_e^T`, and the plastic update is one step
//! of size `eta = 1 / STEP_DEN`:
//!
//! `STEP_DEN * dW_e = -STEP_DEN * eta * g_e = U_e V_e^T`, `U_e = t_e - x_e`, `V_e = x_e`.
//!
//! The memory is `STEP_DEN * dW = sum_e U_e V_e^T`, held as authenticated additive shares
//! `[M] = sum_e [M_e]` over `F_p61` with `B61Ext5` MAC shares. Every episode's step is taken at
//! the same frozen point, so contributions are independent of ingest order and of each other:
//! removing `[M_{e*}]` gives exactly the memory of a run that never saw `e*`. (Sequential SGD,
//! where step `e` reads the memory left by steps `< e`, admits no such exact removal.) All
//! arithmetic is exact integer arithmetic embedded in `F_p61`; the bounds below keep every
//! reconstructed quantity far inside `(-p/2, p/2)`.
//!
//! The loss after the step is `L_e(dW_e) = L_e(0) (1 - |x_e|^2 / STEP_DEN)^2`, so the step strictly
//! reduces the loss iff `0 < |x_e|^2 < 2 STEP_DEN`.
//!
//! # Ingest and the [`EpisodeUpdateReceipt`]
//!
//! The ingest client (the agent runtime acting for the data subject) masked-opens two vectors into
//! PCG-authenticated shares: the 8 offset-binary bit planes `beta` of `x_e` and `t_e`
//! (`2 * 8 * DK` values) and the dense update `M_e` (`DK^2` values). The custodians derive
//! `[x]`, `[t]`, `[U] = [t] - [x]`, `[V] = [x]` linearly from `[beta]` and run, over the mesh,
//! with public-coin challenges drawn from all three custodians' fresh randomness:
//!
//! - **range**: `sum_k chi_k beta_k (1 - beta_k) = 0` (Beaver dot product): every plane entry is a
//!   bit, so `x, t in [-128, 127]^DK` as integers, ruling out field-wraparound vectors;
//! - **gradient form** (Freivalds): `rho^T M_e gamma = (rho . U)(V . gamma)`, i.e. `M_e = U V^T` for
//!   the `U`, `V` the custodians derived themselves from the committed episode;
//! - **step policy**: open `n_x = |x|^2` and `n_u = |t - x|^2 = 2 L_e(0)`; accept iff
//!   `0 < n_x < 2 STEP_DEN` (strict loss decrease, bounded step norm `|dW_e|_F = sqrt(n_u n_x) / STEP_DEN`);
//! - **MAC check** (`B61Ext5`, batched) on every vector opened along the way.
//!
//! The receipt carries each custodian's committed state, its MAC-check, zero-check, norm and
//! Freivalds shares, and the challenge seeds, so a third party re-derives the verdict. It is
//! canonical dCBOR ([`crate::dcbor`], the `dsig-field::dcbor` codec). Leakage to the custodians:
//! `n_x` and `n_u` (two integers per episode); nothing else about `(x_e, t_e)` is opened unmasked.
//!
//! # Query
//!
//! For a private query key `q` (masked-opened) and public candidate values `c_j` (token keys), the
//! mesh computes `w_j = [M]^T c_j` locally and `<w_j, q>` by Beaver dot products whose openings are
//! MAC-checked; the owner receives shares of `c_j^T M q` and adds the public-base term
//! `STEP_DEN <c_j, q>`: the score is `STEP_DEN * c_j^T (I + dW) q`.
//!
//! # Revocation and the [`ErasureReceipt`] (592 bytes)
//!
//! `revoke_episode(e*)`: every custodian subtracts its `[M_{e*}]` share from `[M]` and deletes it,
//! then re-randomises `[M]` and every remaining `[M_e]` (values and MAC tags) with a zero-sharing
//! from fresh pairwise seeds (`/dev/urandom`, wiped after use). Each custodian commits to its new
//! state and contributes four `B61Ext5` elements:
//!
//! - `pi_val = phi_chi(state_new - state_old + [M_{e*}] on the aggregate)`, `pi_mac` likewise on the
//!   MAC shares: they sum to zero iff the reconstructed aggregate equals `old - M_{e*}` and every
//!   remaining entry is unchanged;
//! - `y_i`, `sigma_i`: a SPDZ MAC check of the whole new state, opened under a fresh
//!   PCG-authenticated `B61Ext5` mask: `Y = phi_chi'(state) + r` is opened and
//!   `sum_i sigma_i = sum_i (phi_chi'(mac_i) + mac_i(r) - alpha_i Y) = 0`.
//!
//! The fingerprints are self-reported; the MAC check is what binds them to the live shares. A
//! custodian that skips its subtraction, replays its pre-revocation shares or skips the refresh
//! leaves a value/MAC pair offset by `(delta, delta')` with `delta' != alpha delta` (it does not
//! know `alpha`), and `sum sigma != 0` except with probability `~2^-305`. The same offset makes
//! every later query abort its MAC check.
//!
//! Threat model: honest majority of custodians; the ingest client may be malicious (poisoning);
//! a deviating custodian is caught on authenticated state (revocation, queries). The final
//! Beaver products (`n_x`, `n_u`, zero-check and Freivalds values, query scores) are opened
//! without MACs because the PCG triples carry no MAC on `z`; a custodian colluding with the
//! ingest client can bias those scalars, which this module does not defend against. A deleted
//! share kept by one custodian is one additive share of a 3-of-3 sharing and reveals nothing
//! alone; erasure against two colluding custodians is out of scope.

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

use crate::dcbor::{self, Cbor};
use crate::entropy::OsEntropy;
use crate::field::{self, Ext5, P61};
use crate::ggm::Seed;
use crate::revocable_custody::{fingerprint, fingerprint_ext, proof_transcript};
use crate::silent_pcg::{challenge, commit, fp_bytes, mac_check_term, AuthShare, CustodianPcg, PublicParams, RING_N};
use crate::turboshake::{ds, TurboShake256};
use crate::wire::{Link, R, W};

/// Fast-weight key/value dimension.
pub const DK: usize = 256;
/// Offset-binary planes per coordinate: `v + 128 = sum_j 2^j beta_j`.
pub const BITS: usize = 8;
pub const OFFSET: i64 = 128;
/// `eta = 1 / STEP_DEN`.
pub const STEP_DEN: u64 = 1 << 18;
pub const MAT: usize = DK * DK;
pub const NBITS: usize = 2 * BITS * DK;
const M_CHUNKS: usize = MAT / RING_N;
/// Bytes of the binary [`ErasureReceipt`]: realm, target, then 3 x (commitment + 4 `B61Ext5`).
pub const ERASURE_RECEIPT_BYTES: usize = 16 + 3 * (32 + 4 * 40);

pub mod cmd {
    pub const SETUP: u8 = 1;
    pub const INGEST_MASK: u8 = 2;
    pub const INGEST_COMMIT: u8 = 3;
    pub const QUERY_MASK: u8 = 4;
    pub const QUERY: u8 = 5;
    pub const REVOKE: u8 = 6;
    pub const AUDIT: u8 = 7;
    pub const FAULT: u8 = 8;
    pub const SHUTDOWN: u8 = 9;
}

// Labels inside one PCG batch (auth vectors and dot-product zero-shares use separate domains).
const L_MASK_M: u64 = 0;
const L_MASK_B: u64 = 8;
const L_ZC_Y: u64 = 9;
const L_NX_X: u64 = 10;
const L_NX_Y: u64 = 11;
const L_NU_X: u64 = 12;
const L_NU_Y: u64 = 13;
const L_FR_X: u64 = 14;
const L_FR_Y: u64 = 15;
const Z_ZC: u64 = 100;
const Z_NX: u64 = 101;
const Z_NU: u64 = 102;
const Z_FR: u64 = 103;
const L_QX: u64 = 0;
const L_QY: u64 = 1 << 20;
const Z_Q: u64 = 2 << 20;
const L_STATE_MASK: u64 = 0;

fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

fn pcg_err(e: crate::silent_pcg::PcgError) -> io::Error {
    invalid(&format!("{e:?}"))
}

fn fp_from(b: &[u8]) -> Vec<u64> {
    b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// `<a, b>` in `F_p61` (16 products per `u128` reduction).
pub fn dot(a: &[u64], b: &[u64]) -> u64 {
    assert_eq!(a.len(), b.len());
    let mut out = 0u64;
    for (ca, cb) in a.chunks(16).zip(b.chunks(16)) {
        let acc: u128 = ca.iter().zip(cb).map(|(x, y)| (*x as u128) * (*y as u128)).sum();
        out = field::add(out, field::reduce(acc));
    }
    out
}

fn ext_lincomb(c: &[u64], m: &[Ext5]) -> Ext5 {
    c.iter().zip(m).fold(Ext5::ZERO, |acc, (ci, mi)| acc.add(mi.scale(*ci)))
}

fn sum3(parts: &[Vec<u64>]) -> Vec<u64> {
    (0..parts[0].len()).map(|k| parts.iter().fold(0, |a, p| field::add(a, p[k]))).collect()
}

/// Additive share of an authenticated `F_p61` vector: value shares and `B61Ext5` MAC shares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AVec {
    pub v: Vec<u64>,
    pub m: Vec<Ext5>,
}

impl AVec {
    fn zeros(n: usize) -> Self {
        Self { v: vec![0; n], m: vec![Ext5::ZERO; n] }
    }

    fn from_auth(a: &AuthShare) -> Self {
        Self { v: a.val.clone(), m: a.mac.clone() }
    }

    /// `[r] + eps` for a publicly opened `eps` (custodian 0 adds the value).
    fn masked(id: usize, alpha: Ext5, mask: &AVec, eps: &[u64]) -> Self {
        assert_eq!(mask.v.len(), eps.len());
        Self {
            v: mask.v.iter().zip(eps).map(|(r, e)| if id == 0 { field::add(*r, *e) } else { *r }).collect(),
            m: mask.m.iter().zip(eps).map(|(m, e)| m.add(alpha.scale(*e))).collect(),
        }
    }

    fn add_assign(&mut self, o: &AVec) {
        for k in 0..self.v.len() {
            self.v[k] = field::add(self.v[k], o.v[k]);
            self.m[k] = self.m[k].add(o.m[k]);
        }
    }

    fn sub_assign(&mut self, o: &AVec) {
        for k in 0..self.v.len() {
            self.v[k] = field::sub(self.v[k], o.v[k]);
            self.m[k] = self.m[k].sub(o.m[k]);
        }
    }

    fn sub(&self, o: &AVec) -> AVec {
        let mut r = self.clone();
        r.sub_assign(o);
        r
    }

    /// `<c, self>` for a public `c`.
    fn lincomb(&self, c: &[u64]) -> AVec {
        AVec { v: vec![dot(c, &self.v)], m: vec![ext_lincomb(c, &self.m)] }
    }
}

/// `[x]`, `[t]` from the offset-binary planes `beta = (x planes, t planes)`, plane-major.
fn decode_planes(id: usize, alpha: Ext5, beta: &AVec) -> (AVec, AVec) {
    let neg_off = field::from_i64(-OFFSET);
    let one_vec = |base: usize| -> AVec {
        let mut out = AVec::zeros(DK);
        for j in 0..BITS {
            let w = 1u64 << j;
            for k in 0..DK {
                let i = base + j * DK + k;
                out.v[k] = field::add(out.v[k], field::mul(w, beta.v[i]));
                out.m[k] = out.m[k].add(beta.m[i].scale(w));
            }
        }
        for k in 0..DK {
            if id == 0 {
                out.v[k] = field::add(out.v[k], neg_off);
            }
            out.m[k] = out.m[k].add(alpha.scale(neg_off));
        }
        out
    };
    (one_vec(0), one_vec(BITS * DK))
}

/// Beaver dot-product share `z + <x_i, delta> + <eps, y_i> + [i = 0] <eps, delta>` of `<a, b>`,
/// where `eps = a - x`, `delta = b - y` are opened and `z = <x, y>`.
fn beaver_share(id: usize, x: &[u64], y: &[u64], z: u64, eps: &[u64], del: &[u64]) -> u64 {
    let mut s = field::add(z, field::add(dot(x, del), dot(eps, y)));
    if id == 0 {
        s = field::add(s, dot(eps, del));
    }
    s
}

/// Custodian fault injection for the adversarial tests (set per realm, on one custodian).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Honest = 0,
    /// Deletes the target entry and refreshes, but never subtracts its share from the aggregate;
    /// reports the fingerprints an honest custodian would.
    LazyRevocation = 1,
    /// Keeps serving its pre-revocation aggregate shares (value and MAC) after revocation.
    StaleReplay = 2,
}

impl Fault {
    fn from_u8(v: u8) -> io::Result<Self> {
        match v {
            0 => Ok(Fault::Honest),
            1 => Ok(Fault::LazyRevocation),
            2 => Ok(Fault::StaleReplay),
            _ => Err(invalid("fault")),
        }
    }
}

struct PendingIngest {
    b: u64,
    mask_m: AVec,
    mask_b: AuthShare,
    zc_y: AuthShare,
}

struct Realm {
    pcg: CustodianPcg,
    pp: Arc<PublicParams>,
    next_batch: u64,
    agg: AVec,
    table: BTreeMap<u64, AVec>,
    pending: HashMap<u64, PendingIngest>,
    pending_query: Option<(u64, AuthShare)>,
    fault: Fault,
}

impl Realm {
    fn take_batch(&mut self) -> u64 {
        let b = self.next_batch;
        self.next_batch += 1;
        b
    }

    fn auth(&self, b: u64, label: u64, len: usize) -> io::Result<AuthShare> {
        self.pcg.auth_vector(&self.pp, b, label, len).map_err(pcg_err)
    }

    fn state_bytes(&self) -> Vec<u8> {
        let mut st = W::default().u64(self.table.len() as u64).fps(&self.agg.v).0;
        for (e, m) in &self.table {
            st.extend(W::default().u64(*e).fps(&m.v).0);
        }
        st
    }
}

/// Peer links of one custodian (`id +- 1 mod 3`), each a (reader, writer) pair.
pub struct Mesh {
    pub id: usize,
    peers: BTreeMap<usize, (Link, Link)>,
}

impl Mesh {
    fn next(&self) -> usize {
        (self.id + 1) % 3
    }

    fn prev(&self) -> usize {
        (self.id + 2) % 3
    }

    fn send(&mut self, j: usize, payload: &[u8]) -> io::Result<()> {
        self.peers.get_mut(&j).ok_or_else(|| invalid("peer"))?.1.send(payload)
    }

    fn recv(&mut self, j: usize) -> io::Result<Vec<u8>> {
        self.peers.get_mut(&j).ok_or_else(|| invalid("peer"))?.0.recv()
    }

    /// Broadcast to both peers while receiving from both; returns all three payloads by id.
    fn exchange(&mut self, payload: &[u8]) -> io::Result<[Vec<u8>; 3]> {
        let mut out: [Vec<u8>; 3] = Default::default();
        out[self.id] = payload.to_vec();
        let got = std::thread::scope(|sc| -> io::Result<Vec<(usize, Vec<u8>)>> {
            let mut readers = Vec::new();
            let mut writers = Vec::new();
            for (j, (r, w)) in self.peers.iter_mut() {
                writers.push(sc.spawn(move || w.send(payload)));
                readers.push((*j, r));
            }
            let mut got = Vec::new();
            for (j, r) in readers {
                got.push((j, r.recv()?));
            }
            for h in writers {
                h.join().map_err(|_| invalid("writer panicked"))??;
            }
            Ok(got)
        })?;
        for (j, v) in got {
            out[j] = v;
        }
        Ok(out)
    }

    /// Commit-then-reveal broadcast: nobody sees a peer's payload before fixing its own.
    fn commit_reveal(&mut self, payload: &[u8]) -> io::Result<[Vec<u8>; 3]> {
        let cs = self.exchange(&commit(payload))?;
        let vals = self.exchange(payload)?;
        for j in 0..3 {
            if cs[j].as_slice() != commit(&vals[j]) {
                return Err(invalid("commit-reveal mismatch"));
            }
        }
        Ok(vals)
    }

    /// Sends `own` to the successor and receives the predecessor's (pairwise seed of `S_id`).
    fn pair_seed_round(&mut self, own: &Seed) -> io::Result<Seed> {
        let (n, p) = (self.next(), self.prev());
        let mut to_next = self.peers.remove(&n).ok_or_else(|| invalid("successor"))?;
        let got = std::thread::scope(|sc| -> io::Result<Vec<u8>> {
            let h = sc.spawn(|| to_next.1.send(own));
            let got = self.peers.get_mut(&p).ok_or_else(|| invalid("predecessor"))?.0.recv();
            h.join().map_err(|_| invalid("writer panicked"))??;
            got
        });
        self.peers.insert(n, to_next);
        got?.as_slice().try_into().map_err(|_| invalid("seed length"))
    }
}

fn connect_retry(path: &Path) -> UnixStream {
    loop {
        match UnixStream::connect(path) {
            Ok(s) => return s,
            Err(_) => std::thread::sleep(Duration::from_millis(5)),
        }
    }
}

/// Why the mesh rejected an episode update (first failing check in this order).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IngestReject {
    /// The custodians' receipt parts disagree (malformed or inconsistent receipt).
    Inconsistent,
    MacCheck,
    /// Some plane entry is not a bit: `x` or `t` is outside `[-128, 127]^DK` as integers.
    NotBits,
    /// `M_e != U V^T` for the `U = t - x`, `V = x` of the committed episode.
    NotGradientStep,
    /// `n_x = 0` or `n_x >= 2 STEP_DEN`: the step does not strictly reduce the episode loss.
    LossNotReduced,
}

impl IngestReject {
    fn code(r: Option<IngestReject>) -> u8 {
        match r {
            None => 0,
            Some(IngestReject::Inconsistent) => 1,
            Some(IngestReject::MacCheck) => 2,
            Some(IngestReject::NotBits) => 3,
            Some(IngestReject::NotGradientStep) => 4,
            Some(IngestReject::LossNotReduced) => 5,
        }
    }

    fn from_code(c: u8) -> Option<Option<IngestReject>> {
        Some(match c {
            0 => None,
            1 => Some(IngestReject::Inconsistent),
            2 => Some(IngestReject::MacCheck),
            3 => Some(IngestReject::NotBits),
            4 => Some(IngestReject::NotGradientStep),
            5 => Some(IngestReject::LossNotReduced),
            _ => return None,
        })
    }
}

/// The verdict on the opened totals (shared by custodians and receipt verifiers).
pub fn ingest_verdict(sigma: Ext5, zero: u64, freivalds: u64, n_x: u64) -> Option<IngestReject> {
    if sigma != Ext5::ZERO {
        Some(IngestReject::MacCheck)
    } else if zero != 0 {
        Some(IngestReject::NotBits)
    } else if freivalds != 0 {
        Some(IngestReject::NotGradientStep)
    } else if n_x == 0 || n_x >= 2 * STEP_DEN {
        Some(IngestReject::LossNotReduced)
    } else {
        None
    }
}

/// One custodian's contribution to an [`EpisodeUpdateReceipt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UpdatePart {
    pub seed: Seed,
    pub state_commit: [u8; 32],
    pub sigma: Ext5,
    pub zero: u64,
    pub n_x: u64,
    pub n_u: u64,
    pub freivalds: u64,
    pub reject: Option<IngestReject>,
}

/// Per-episode update receipt (see the module docs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpisodeUpdateReceipt {
    pub realm: u64,
    pub episode: u64,
    pub batch: u64,
    /// `commit(eps_M || eps_beta)`: the masked openings that fix the committed episode.
    pub eps_commit: [u8; 32],
    pub parts: [UpdatePart; 3],
}

/// Accepted step, in integers: `n_x = |x|^2`, `n_u = |t - x|^2 = 2 L(0)`,
/// `loss2_after_num / STEP_DEN^2 = 2 L(dW_e) = n_u (1 - n_x / STEP_DEN)^2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepSummary {
    pub n_x: u64,
    pub n_u: u64,
    pub loss2_before_num: u128,
    pub loss2_after_num: u128,
}

pub fn ingest_transcript(realm: u64, eid: u64, b: u64, eps_commit: &[u8; 32], seeds: &[Seed; 3]) -> Vec<u8> {
    let mut tr = W::default().u64(realm).u64(eid).u64(b).0;
    tr.extend_from_slice(b"hfhss/plastic-memory/ingest/v1");
    tr.extend_from_slice(eps_commit);
    for s in seeds {
        tr.extend_from_slice(s);
    }
    tr
}

/// Public-coin challenges of one ingest: zero-check weights `chi` and Freivalds vectors.
pub fn ingest_challenges(tr: &[u8]) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    let mut h = challenge(tr);
    let chi = (0..NBITS).map(|_| field::sample(&mut h)).collect();
    let rho = (0..DK).map(|_| field::sample(&mut h)).collect();
    let gamma = (0..DK).map(|_| field::sample(&mut h)).collect();
    (chi, rho, gamma)
}

fn text(s: &str) -> Cbor {
    Cbor::Text(s.as_bytes().to_vec())
}

fn map(entries: Vec<(&str, Cbor)>) -> Cbor {
    Cbor::sorted_map(entries.into_iter().map(|(k, v)| (text(k), v)).collect()).expect("distinct keys")
}

fn ext_cbor(e: Ext5) -> Cbor {
    Cbor::Array(e.0.iter().map(|c| Cbor::Uint(*c)).collect())
}

fn get<'a>(m: &'a Cbor, key: &str) -> Option<&'a Cbor> {
    match m {
        Cbor::Map(kvs) => kvs.iter().find(|(k, _)| *k == text(key)).map(|(_, v)| v),
        _ => None,
    }
}

fn get_u64(m: &Cbor, key: &str) -> Option<u64> {
    match get(m, key)? {
        Cbor::Uint(v) => Some(*v),
        _ => None,
    }
}

fn get_fp(m: &Cbor, key: &str) -> Option<u64> {
    get_u64(m, key).filter(|v| *v < P61)
}

fn get_b32(m: &Cbor, key: &str) -> Option<[u8; 32]> {
    match get(m, key)? {
        Cbor::Bytes(b) => b.as_slice().try_into().ok(),
        _ => None,
    }
}

fn get_ext(m: &Cbor, key: &str) -> Option<Ext5> {
    match get(m, key)? {
        Cbor::Array(xs) if xs.len() == 5 => {
            let mut e = [0u64; 5];
            for (o, x) in e.iter_mut().zip(xs) {
                match x {
                    Cbor::Uint(v) if *v < P61 => *o = *v,
                    _ => return None,
                }
            }
            Some(Ext5(e))
        }
        _ => None,
    }
}

pub const UPDATE_SCHEMA: &str = "hfhss/plastic-memory/episode-update/v1";
pub const ERASURE_SCHEMA: &str = "hfhss/plastic-memory/erasure/v1";

impl EpisodeUpdateReceipt {
    fn totals(&self) -> (Ext5, u64, u64, u64, u64) {
        let p = &self.parts;
        let s = |f: fn(&UpdatePart) -> u64| field::add(field::add(f(&p[0]), f(&p[1])), f(&p[2]));
        (p[0].sigma.add(p[1].sigma).add(p[2].sigma), s(|x| x.zero), s(|x| x.freivalds), s(|x| x.n_x), s(|x| x.n_u))
    }

    /// Re-derives the verdict from the parts; `Ok` iff the update was a policy-conforming step.
    pub fn verify(&self) -> Result<StepSummary, IngestReject> {
        let (sigma, zero, fr, n_x, n_u) = self.totals();
        let verdict = ingest_verdict(sigma, zero, fr, n_x);
        if self.parts.iter().any(|p| p.reject != verdict) {
            return Err(IngestReject::Inconsistent);
        }
        if let Some(r) = verdict {
            return Err(r);
        }
        // `n_u <= DK 255^2` once the planes are bits.
        if n_u > DK as u64 * 255 * 255 {
            return Err(IngestReject::Inconsistent);
        }
        let s = STEP_DEN as i128;
        let gap = s - n_x as i128;
        Ok(StepSummary {
            n_x,
            n_u,
            loss2_before_num: n_u as u128 * (s * s) as u128,
            loss2_after_num: n_u as u128 * (gap * gap) as u128,
        })
    }

    pub fn to_cbor(&self) -> Cbor {
        let parts = self
            .parts
            .iter()
            .map(|p| {
                map(vec![
                    ("seed", Cbor::Bytes(p.seed.to_vec())),
                    ("state_commit", Cbor::Bytes(p.state_commit.to_vec())),
                    ("mac_check", ext_cbor(p.sigma)),
                    ("bit_zero_check", Cbor::Uint(p.zero)),
                    ("x_norm2", Cbor::Uint(p.n_x)),
                    ("residual_norm2", Cbor::Uint(p.n_u)),
                    ("freivalds", Cbor::Uint(p.freivalds)),
                    ("verdict", Cbor::Uint(IngestReject::code(p.reject) as u64)),
                ])
            })
            .collect();
        map(vec![
            ("schema", text(UPDATE_SCHEMA)),
            ("field_p", Cbor::Uint(P61)),
            ("mac_field", text("B61Ext5 = F_p61[X]/(X^5 - X - 5)")),
            ("model", text("y = (I + dW) x; L = 1/2 |y - t|^2; step at dW = 0")),
            ("dims", Cbor::Array(vec![Cbor::Uint(DK as u64), Cbor::Uint(DK as u64)])),
            ("rank", Cbor::Uint(1)),
            ("eta_den", Cbor::Uint(STEP_DEN)),
            ("realm", Cbor::Uint(self.realm)),
            ("episode", Cbor::Uint(self.episode)),
            ("batch", Cbor::Uint(self.batch)),
            ("eps_commit", Cbor::Bytes(self.eps_commit.to_vec())),
            ("custodians", Cbor::Array(parts)),
        ])
    }

    pub fn to_dcbor(&self) -> Vec<u8> {
        dcbor::encode_to_vec(&self.to_cbor())
    }

    pub fn from_dcbor(bytes: &[u8]) -> Option<Self> {
        let c = dcbor::decode(bytes)?;
        if get(&c, "schema")? != &text(UPDATE_SCHEMA) || get_u64(&c, "field_p")? != P61 || get_u64(&c, "eta_den")? != STEP_DEN {
            return None;
        }
        let parts = match get(&c, "custodians")? {
            Cbor::Array(xs) if xs.len() == 3 => xs,
            _ => return None,
        };
        let mut out = Vec::new();
        for p in parts {
            out.push(UpdatePart {
                seed: get_b32(p, "seed")?,
                state_commit: get_b32(p, "state_commit")?,
                sigma: get_ext(p, "mac_check")?,
                zero: get_fp(p, "bit_zero_check")?,
                n_x: get_fp(p, "x_norm2")?,
                n_u: get_fp(p, "residual_norm2")?,
                freivalds: get_fp(p, "freivalds")?,
                reject: IngestReject::from_code(u8::try_from(get_u64(p, "verdict")?).ok()?)?,
            });
        }
        Some(Self {
            realm: get_u64(&c, "realm")?,
            episode: get_u64(&c, "episode")?,
            batch: get_u64(&c, "batch")?,
            eps_commit: get_b32(&c, "eps_commit")?,
            parts: out.try_into().ok()?,
        })
    }
}

/// Erasure receipt: per custodian a state commitment and four `B61Ext5` elements
/// `[pi_val, pi_mac, y, sigma]` (592 bytes in [`ErasureReceipt::to_bytes`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasureReceipt {
    pub realm: u64,
    pub target: u64,
    pub commits: [[u8; 32]; 3],
    pub pi: [[Ext5; 4]; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErasureReject {
    /// The value fingerprints do not sum to zero: `M_new != M_old - M_target` or a remaining entry changed.
    ValueRelation,
    MacRelation,
    /// The new state fails the SPDZ MAC check: some custodian's live shares are not the updated ones.
    StateMacCheck,
}

impl ErasureReceipt {
    fn sum(&self, k: usize) -> Ext5 {
        self.pi[0][k].add(self.pi[1][k]).add(self.pi[2][k])
    }

    pub fn verify(&self) -> Result<(), ErasureReject> {
        if self.sum(0) != Ext5::ZERO {
            return Err(ErasureReject::ValueRelation);
        }
        if self.sum(1) != Ext5::ZERO {
            return Err(ErasureReject::MacRelation);
        }
        if self.sum(3) != Ext5::ZERO {
            return Err(ErasureReject::StateMacCheck);
        }
        Ok(())
    }

    /// The opened masked state fingerprint `Y = phi_chi'(state) + r`.
    pub fn opened_state_fingerprint(&self) -> Ext5 {
        self.sum(2)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(ERASURE_RECEIPT_BYTES);
        out.extend_from_slice(&self.realm.to_le_bytes());
        out.extend_from_slice(&self.target.to_le_bytes());
        for i in 0..3 {
            out.extend_from_slice(&self.commits[i]);
            for k in 0..4 {
                out.extend_from_slice(&self.pi[i][k].to_bytes());
            }
        }
        debug_assert_eq!(out.len(), ERASURE_RECEIPT_BYTES);
        out
    }

    /// Strict parse: exact length and canonical (reduced) field elements.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != ERASURE_RECEIPT_BYTES {
            return None;
        }
        let realm = u64::from_le_bytes(b[0..8].try_into().ok()?);
        let target = u64::from_le_bytes(b[8..16].try_into().ok()?);
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut off = 16;
        for i in 0..3 {
            commits[i] = b[off..off + 32].try_into().ok()?;
            off += 32;
            for k in 0..4 {
                let raw = &b[off..off + 40];
                if raw.chunks_exact(8).any(|c| u64::from_le_bytes(c.try_into().unwrap()) >= P61) {
                    return None;
                }
                pi[i][k] = Ext5::from_bytes(raw);
                off += 40;
            }
        }
        Some(Self { realm, target, commits, pi })
    }

    pub fn to_dcbor(&self) -> Vec<u8> {
        let parts = (0..3)
            .map(|i| {
                map(vec![
                    ("state_commit", Cbor::Bytes(self.commits[i].to_vec())),
                    ("pi_value", ext_cbor(self.pi[i][0])),
                    ("pi_mac", ext_cbor(self.pi[i][1])),
                    ("masked_state", ext_cbor(self.pi[i][2])),
                    ("state_mac_check", ext_cbor(self.pi[i][3])),
                ])
            })
            .collect();
        dcbor::encode_to_vec(&map(vec![
            ("schema", text(ERASURE_SCHEMA)),
            ("field_p", Cbor::Uint(P61)),
            ("realm", Cbor::Uint(self.realm)),
            ("target", Cbor::Uint(self.target)),
            ("custodians", Cbor::Array(parts)),
        ]))
    }

    pub fn from_dcbor(bytes: &[u8]) -> Option<Self> {
        let c = dcbor::decode(bytes)?;
        if get(&c, "schema")? != &text(ERASURE_SCHEMA) || get_u64(&c, "field_p")? != P61 {
            return None;
        }
        let parts = match get(&c, "custodians")? {
            Cbor::Array(xs) if xs.len() == 3 => xs,
            _ => return None,
        };
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        for (i, p) in parts.iter().enumerate() {
            commits[i] = get_b32(p, "state_commit")?;
            for (k, key) in ["pi_value", "pi_mac", "masked_state", "state_mac_check"].iter().enumerate() {
                pi[i][k] = get_ext(p, key)?;
            }
        }
        Some(Self { realm: get_u64(&c, "realm")?, target: get_u64(&c, "target")?, commits, pi })
    }
}

/// `X^j` in `B61Ext5`.
fn x_pow(j: usize) -> Ext5 {
    let mut e = [0u64; 5];
    e[j] = 1;
    Ext5(e)
}

/// One custodian process (or thread): mesh links, owner link, realms.
pub struct PlasticCustodian {
    mesh: Mesh,
    owner: Link,
    realms: HashMap<u64, Realm>,
    rng: OsEntropy,
}

impl PlasticCustodian {
    /// Binds `pm-peer{id}.sock` / `pm-owner{id}.sock` in `dir`, connects to lower-index peers,
    /// accepts higher-index ones, then accepts the owner.
    pub fn start(id: usize, dir: &Path) -> io::Result<Self> {
        let peer_l = UnixListener::bind(dir.join(format!("pm-peer{id}.sock")))?;
        let owner_l = UnixListener::bind(dir.join(format!("pm-owner{id}.sock")))?;
        let mut peers = BTreeMap::new();
        for j in 0..id {
            let s = connect_retry(&dir.join(format!("pm-peer{j}.sock")));
            let mut w = Link::new(s.try_clone()?);
            w.send(&[id as u8])?;
            peers.insert(j, (Link::new(s), w));
        }
        for _ in id + 1..3 {
            let (s, _) = peer_l.accept()?;
            let mut r = Link::new(s.try_clone()?);
            let j = *r.recv()?.first().ok_or_else(|| invalid("peer hello"))? as usize;
            if j <= id || j >= 3 {
                return Err(invalid("peer id"));
            }
            peers.insert(j, (r, Link::new(s)));
        }
        let (o, _) = owner_l.accept()?;
        Ok(Self { mesh: Mesh { id, peers }, owner: Link::new(o), realms: HashMap::new(), rng: OsEntropy::open()? })
    }

    pub fn serve(mut self) -> io::Result<()> {
        loop {
            let msg = self.owner.recv()?;
            let mut r = R::new(&msg);
            let reply = match r.u8() {
                cmd::SETUP => self.setup(&mut r)?,
                cmd::INGEST_MASK => self.ingest_mask(&mut r)?,
                cmd::INGEST_COMMIT => self.ingest_commit(&mut r)?,
                cmd::QUERY_MASK => self.query_mask(&mut r)?,
                cmd::QUERY => self.query(&mut r)?,
                cmd::REVOKE => self.revoke(&mut r)?,
                cmd::AUDIT => self.audit(&mut r)?,
                cmd::FAULT => {
                    let realm = r.u64();
                    let f = Fault::from_u8(r.u8())?;
                    self.realm(realm)?.fault = f;
                    W::default().u8(1).0
                }
                cmd::SHUTDOWN => {
                    self.owner.send(&W::default().u8(1).0)?;
                    return Ok(());
                }
                _ => return Err(invalid("unknown command")),
            };
            self.owner.send(&reply)?;
        }
    }

    fn realm(&mut self, id: u64) -> io::Result<&mut Realm> {
        self.realms.get_mut(&id).ok_or_else(|| invalid("unknown realm"))
    }

    fn setup(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64();
        if self.realms.contains_key(&realm) {
            return Err(invalid("realm exists"));
        }
        let own = self.rng.seed32();
        let prev = self.mesh.pair_seed_round(&own)?;
        let public: Seed = if self.mesh.id == 0 {
            let s = self.rng.seed32();
            self.mesh.send(1, &s)?;
            self.mesh.send(2, &s)?;
            s
        } else {
            self.mesh.recv(0)?.as_slice().try_into().map_err(|_| invalid("public seed"))?
        };
        let pcg = CustodianPcg::new(self.mesh.id, &own, &prev);
        self.realms.insert(
            realm,
            Realm {
                pcg,
                pp: Arc::new(PublicParams::new(public)),
                next_batch: 0,
                agg: AVec::zeros(MAT),
                table: BTreeMap::new(),
                pending: HashMap::new(),
                pending_query: None,
                fault: Fault::Honest,
            },
        );
        Ok(W::default().u64((own.len() + prev.len()) as u64).0)
    }

    fn ingest_mask(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64(), r.u64());
        let rm = self.realm(realm)?;
        if rm.table.contains_key(&eid) || rm.pending.contains_key(&eid) {
            return Err(invalid("episode exists"));
        }
        let b = rm.take_batch();
        let mut mask_m = AVec { v: Vec::with_capacity(MAT), m: Vec::with_capacity(MAT) };
        for c in 0..M_CHUNKS {
            let a = rm.auth(b, L_MASK_M + c as u64, RING_N)?;
            mask_m.v.extend(a.val);
            mask_m.m.extend(a.mac);
        }
        let mask_b = rm.auth(b, L_MASK_B, NBITS)?;
        let zc_y = rm.auth(b, L_ZC_Y, NBITS)?;
        let reply = W::default().fps(&mask_m.v).fps(&mask_b.val).0;
        rm.pending.insert(eid, PendingIngest { b, mask_m, mask_b, zc_y });
        Ok(reply)
    }

    fn ingest_commit(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64(), r.u64());
        let eps_m = r.fps();
        let eps_b = r.fps();
        if eps_m.len() != MAT || eps_b.len() != NBITS || eps_m.iter().chain(&eps_b).any(|v| *v >= P61) {
            return Err(invalid("ingest payload"));
        }
        let id = self.mesh.id;
        let seed = self.rng.seed32();
        let (pend, alpha, tri) = {
            let rm = self.realm(realm)?;
            let pend = rm.pending.remove(&eid).ok_or_else(|| invalid("no pending ingest"))?;
            let b = pend.b;
            let tri = [
                (rm.auth(b, L_NX_X, DK)?, rm.auth(b, L_NX_Y, DK)?, Z_NX),
                (rm.auth(b, L_NU_X, DK)?, rm.auth(b, L_NU_Y, DK)?, Z_NU),
                (rm.auth(b, L_FR_X, 1)?, rm.auth(b, L_FR_Y, 1)?, Z_FR),
            ];
            let z_zc = rm.pcg.dot_share(&pend.mask_b.rep, &pend.zc_y.rep, b, Z_ZC).map_err(pcg_err)?;
            let zs: Vec<u64> = tri.iter().map(|(x, y, l)| rm.pcg.dot_share(&x.rep, &y.rep, b, *l)).collect::<Result<_, _>>().map_err(pcg_err)?;
            rm.pcg.puncture(b);
            (pend, rm.pcg.alpha_share(), (tri, z_zc, zs))
        };
        let (tri, z_zc, zs) = tri;
        let b = pend.b;
        let m_e = AVec::masked(id, alpha, &pend.mask_m, &eps_m);
        let beta = AVec::masked(id, alpha, &AVec::from_auth(&pend.mask_b), &eps_b);
        let (x, t) = decode_planes(id, alpha, &beta);
        let u = t.sub(&x);
        let v = x.clone();

        let mut eps_bytes = fp_bytes(&eps_m);
        eps_bytes.extend(fp_bytes(&eps_b));
        let eps_commit = commit(&eps_bytes);
        let got = self.mesh.exchange(&seed)?;
        let mut seeds = [[0u8; 32]; 3];
        for j in 0..3 {
            seeds[j] = got[j].as_slice().try_into().map_err(|_| invalid("seed"))?;
        }
        let tr = ingest_transcript(realm, eid, b, &eps_commit, &seeds);
        let (chi, rho, gamma) = ingest_challenges(&tr);

        // Vectors to open (value share, MAC share), all in one exchange.
        let w = AVec { v: (0..NBITS).map(|k| field::mul(chi[k], beta.v[k])).collect(), m: (0..NBITS).map(|k| beta.m[k].scale(chi[k])).collect() };
        let a_s = u.lincomb(&rho);
        let b_s = v.lincomb(&gamma);
        let ops: [(&AVec, &AuthShare); 7] = [
            (&w, &pend.zc_y),
            (&x, &tri[0].0),
            (&x, &tri[0].1),
            (&u, &tri[1].0),
            (&u, &tri[1].1),
            (&a_s, &tri[2].0),
            (&b_s, &tri[2].1),
        ];
        let opens: Vec<AVec> = ops.iter().map(|(a, m)| a.sub(&AVec::from_auth(m))).collect();
        let flat: Vec<u64> = opens.iter().flat_map(|o| o.v.iter().copied()).collect();
        let all = self.mesh.exchange(&fp_bytes(&flat))?;
        let parts: Vec<Vec<u64>> = all.iter().map(|p| fp_from(p)).collect();
        if parts.iter().any(|p| p.len() != flat.len()) {
            return Err(invalid("opening length"));
        }
        let opened_flat = sum3(&parts);
        let mut opened = Vec::new();
        let mut off = 0;
        for o in &opens {
            opened.push(opened_flat[off..off + o.v.len()].to_vec());
            off += o.v.len();
        }
        let mut mtr = tr.clone();
        mtr.extend_from_slice(&commit(&fp_bytes(&opened_flat)));
        let mut chi_mac = challenge(&mtr);
        let mut sigma = Ext5::ZERO;
        for (o, val) in opens.iter().zip(&opened) {
            sigma = sigma.add(mac_check_term(&mut chi_mac, alpha, val, &o.m));
        }
        // Local results.
        let lin = dot(&chi, &beta.v);
        let sq = beaver_share(id, &pend.mask_b.val, &pend.zc_y.val, z_zc, &eps_b, &opened[0]);
        let zero = field::sub(lin, sq);
        let n_x = beaver_share(id, &tri[0].0.val, &tri[0].1.val, zs[0], &opened[1], &opened[2]);
        let n_u = beaver_share(id, &tri[1].0.val, &tri[1].1.val, zs[1], &opened[3], &opened[4]);
        let ab = beaver_share(id, &tri[2].0.val, &tri[2].1.val, zs[2], &opened[5], &opened[6]);
        let mut rmg = 0u64;
        for i in 0..DK {
            rmg = field::add(rmg, field::mul(rho[i], dot(&m_e.v[i * DK..(i + 1) * DK], &gamma)));
        }
        let freivalds = field::sub(rmg, ab);

        let payload = W::default().bytes(&sigma.to_bytes()).u64(zero).u64(n_x).u64(n_u).u64(freivalds).0;
        let rev = self.mesh.commit_reveal(&payload)?;
        let (mut s_t, mut z_t, mut nx_t, mut fr_t) = (Ext5::ZERO, 0, 0, 0);
        for p in &rev {
            let mut rr = R::new(p);
            s_t = s_t.add(Ext5::from_bytes(rr.bytes()));
            z_t = field::add(z_t, rr.u64());
            nx_t = field::add(nx_t, rr.u64());
            rr.u64();
            fr_t = field::add(fr_t, rr.u64());
        }
        let reject = ingest_verdict(s_t, z_t, fr_t, nx_t);
        let rm = self.realm(realm)?;
        if reject.is_none() {
            rm.agg.add_assign(&m_e);
            rm.table.insert(eid, m_e);
        }
        let state_commit = commit(&rm.state_bytes());
        Ok(W::default()
            .u8(IngestReject::code(reject))
            .u64(b)
            .bytes(&eps_commit)
            .bytes(&seed)
            .bytes(&state_commit)
            .bytes(&sigma.to_bytes())
            .u64(zero)
            .u64(n_x)
            .u64(n_u)
            .u64(freivalds)
            .0)
    }

    fn query_mask(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64();
        let rm = self.realm(realm)?;
        let b = rm.take_batch();
        let x = rm.auth(b, L_QX, DK)?;
        let reply = W::default().fps(&x.val).0;
        rm.pending_query = Some((b, x));
        Ok(reply)
    }

    fn query(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64();
        let eps = r.fps();
        let n = r.u64() as usize;
        let cands: Vec<Vec<u64>> = (0..n).map(|_| r.fps()).collect();
        if eps.len() != DK || n == 0 || n > 64 || cands.iter().any(|c| c.len() != DK) {
            return Err(invalid("query payload"));
        }
        let id = self.mesh.id;
        let (b, xq, ys, zs, ws, alpha) = {
            let rm = self.realm(realm)?;
            let (b, xq) = rm.pending_query.take().ok_or_else(|| invalid("no query mask"))?;
            let mut ys = Vec::new();
            let mut zs = Vec::new();
            for j in 0..n {
                let y = rm.auth(b, L_QY + j as u64, DK)?;
                zs.push(rm.pcg.dot_share(&xq.rep, &y.rep, b, Z_Q + j as u64).map_err(pcg_err)?);
                ys.push(y);
            }
            rm.pcg.puncture(b);
            // w_j = M^T c_j
            let ws: Vec<AVec> = cands
                .iter()
                .map(|c| {
                    let mut w = AVec::zeros(DK);
                    for i in 0..DK {
                        if c[i] == 0 {
                            continue;
                        }
                        for k in 0..DK {
                            w.v[k] = field::add(w.v[k], field::mul(c[i], rm.agg.v[i * DK + k]));
                            w.m[k] = w.m[k].add(rm.agg.m[i * DK + k].scale(c[i]));
                        }
                    }
                    w
                })
                .collect();
            (b, xq, ys, zs, ws, rm.pcg.alpha_share())
        };
        let dels: Vec<AVec> = ws.iter().zip(&ys).map(|(w, y)| w.sub(&AVec::from_auth(y))).collect();
        let flat: Vec<u64> = dels.iter().flat_map(|d| d.v.iter().copied()).collect();
        let all = self.mesh.exchange(&fp_bytes(&flat))?;
        let parts: Vec<Vec<u64>> = all.iter().map(|p| fp_from(p)).collect();
        if parts.iter().any(|p| p.len() != flat.len()) {
            return Err(invalid("opening length"));
        }
        let delta = sum3(&parts);
        let mut tr = W::default().u64(realm).u64(b).0;
        tr.extend_from_slice(b"hfhss/plastic-memory/query/v1");
        tr.extend_from_slice(&commit(&fp_bytes(&eps)));
        tr.extend_from_slice(&commit(&fp_bytes(&delta)));
        let mut chi = challenge(&tr);
        let mut sigma = Ext5::ZERO;
        for (j, d) in dels.iter().enumerate() {
            sigma = sigma.add(mac_check_term(&mut chi, alpha, &delta[j * DK..(j + 1) * DK], &d.m));
        }
        let rev = self.mesh.commit_reveal(&sigma.to_bytes())?;
        let total = rev.iter().fold(Ext5::ZERO, |a, v| a.add(Ext5::from_bytes(v)));
        if total != Ext5::ZERO {
            return Ok(W::default().u8(0).0);
        }
        let scores: Vec<u64> = (0..n).map(|j| beaver_share(id, &xq.val, &ys[j].val, zs[j], &eps, &delta[j * DK..(j + 1) * DK])).collect();
        Ok(W::default().u8(1).fps(&scores).0)
    }

    fn revoke(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, target) = (r.u64(), r.u64());
        if !self.realm(realm)?.table.contains_key(&target) {
            return Err(invalid("unknown episode"));
        }
        let mut own = self.rng.seed32();
        let mut prev = self.mesh.pair_seed_round(&own)?;
        let refresh = |seed: &Seed, label: u64, k: usize| -> AVec {
            let mut h = TurboShake256::new(ds::REFRESH);
            h.absorb(seed).absorb(b"hfhss/plastic-memory/refresh/v1").absorb_u64(label);
            AVec { v: (0..k).map(|_| field::sample(&mut h)).collect(), m: (0..k).map(|_| Ext5::sample(&mut h)).collect() }
        };
        let zero_share = |label: u64| -> AVec { refresh(&own, label, MAT).sub(&refresh(&prev, label, MAT)) };

        let mut rm = self.realms.remove(&realm).ok_or_else(|| invalid("unknown realm"))?;
        let tgt = rm.table.remove(&target).expect("checked");
        let agg_old = rm.agg.clone();
        let table_old: BTreeMap<u64, AVec> = rm.table.clone();
        let rho_agg = zero_share(u64::MAX);
        if rm.fault != Fault::LazyRevocation {
            rm.agg.sub_assign(&tgt);
        }
        rm.agg.add_assign(&rho_agg);
        let mut rho_tab = Vec::new();
        for (e, m) in rm.table.iter_mut() {
            let rho = zero_share(*e);
            m.add_assign(&rho);
            rho_tab.push(rho);
        }
        own.fill(0);
        prev.fill(0);
        if rm.fault == Fault::StaleReplay {
            rm.agg = agg_old.clone();
            rm.table = table_old.clone();
        }
        // Claimed state deltas: an honest custodian's equal the refresh zero-shares; the faulty
        // ones report those same zero-shares (what an honest custodian would send).
        let (val_delta, mac_delta): (Vec<u64>, Vec<Ext5>) = if rm.fault == Fault::Honest {
            let mut v = Vec::with_capacity(MAT * (1 + rm.table.len()));
            let mut m = Vec::with_capacity(v.capacity());
            for k in 0..MAT {
                v.push(field::add(field::sub(rm.agg.v[k], agg_old.v[k]), tgt.v[k]));
                m.push(rm.agg.m[k].sub(agg_old.m[k]).add(tgt.m[k]));
            }
            for (e, cur) in &rm.table {
                let old = &table_old[e];
                v.extend((0..MAT).map(|k| field::sub(cur.v[k], old.v[k])));
                m.extend((0..MAT).map(|k| cur.m[k].sub(old.m[k])));
            }
            (v, m)
        } else {
            let mut v = rho_agg.v.clone();
            let mut m = rho_agg.m.clone();
            for rho in &rho_tab {
                v.extend_from_slice(&rho.v);
                m.extend_from_slice(&rho.m);
            }
            (v, m)
        };
        drop(tgt);
        let c_i = commit(&rm.state_bytes());
        let got = self.mesh.exchange(&c_i)?;
        let mut commits = [[0u8; 32]; 3];
        for j in 0..3 {
            commits[j] = got[j].as_slice().try_into().map_err(|_| invalid("commit"))?;
        }
        let mut ptr = proof_transcript(realm, target, &commits);
        ptr.extend_from_slice(b"hfhss/plastic-memory/erasure/v1");
        let mut chi = challenge(&ptr);
        let pi_val = fingerprint(&mut chi, &val_delta);
        let pi_mac = fingerprint_ext(&mut chi, &mac_delta);

        // SPDZ MAC check of the live state under a fresh authenticated B61Ext5 mask.
        let b = rm.take_batch();
        let mask = rm.auth(b, L_STATE_MASK, 5)?;
        rm.pcg.puncture(b);
        let alpha = rm.pcg.alpha_share();
        let mut ch = challenge(&ptr);
        ch.absorb_u64(0x5747);
        let mut y = Ext5(mask.val.clone().try_into().unwrap());
        let mut mac = (0..5).fold(Ext5::ZERO, |a, j| a.add(x_pow(j).mul(mask.mac[j])));
        for vec in std::iter::once(&rm.agg).chain(rm.table.values()) {
            for k in 0..vec.v.len() {
                let c = Ext5::sample(&mut ch);
                y = y.add(c.scale(vec.v[k]));
                mac = mac.add(c.mul(vec.m[k]));
            }
        }
        let ys = self.mesh.exchange(&y.to_bytes())?;
        let y_all = ys.iter().fold(Ext5::ZERO, |a, v| a.add(Ext5::from_bytes(v)));
        let sigma = mac.sub(alpha.mul(y_all));
        let rev = self.mesh.commit_reveal(&sigma.to_bytes())?;
        let ok = rev.iter().fold(Ext5::ZERO, |a, v| a.add(Ext5::from_bytes(v))) == Ext5::ZERO;
        self.realms.insert(realm, rm);
        Ok(W::default()
            .u8(ok as u8)
            .bytes(&c_i)
            .bytes(&pi_val.to_bytes())
            .bytes(&pi_mac.to_bytes())
            .bytes(&y.to_bytes())
            .bytes(&sigma.to_bytes())
            .0)
    }

    /// Owner audit: the data subject collects its shares (aggregate and table, values and MACs).
    fn audit(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64();
        let rm = self.realm(realm)?;
        let mut w = W::default().fps(&rm.agg.v).u64(rm.table.len() as u64);
        for (e, m) in &rm.table {
            w = w.u64(*e).fps(&m.v);
        }
        Ok(w.0)
    }
}

/// Cleartext reverse-mode step of one episode (the owner's reference, also used to build the
/// ingest payload): `y = x`, `dL/dy = y - t`, `g_W = (y - t) x^T`, `STEP_DEN * dW = U V^T`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReferenceStep {
    pub y: Vec<i64>,
    /// `2 L(0) = |y - t|^2`.
    pub loss2: i64,
    /// `dL/dy` (the cotangent at the readout) and the VJP factors of `g_W = grad_u grad_v^T`.
    pub grad_u: Vec<i64>,
    pub grad_v: Vec<i64>,
    /// `STEP_DEN * dW_e = U V^T` with `U = -grad_u`, `V = grad_v`.
    pub u: Vec<i64>,
    pub v: Vec<i64>,
}

pub fn reference_step(x: &[i64], t: &[i64]) -> ReferenceStep {
    assert!(x.len() == DK && t.len() == DK);
    let y = x.to_vec();
    let dy: Vec<i64> = y.iter().zip(t).map(|(a, b)| a - b).collect();
    let loss2 = dy.iter().map(|d| d * d).sum();
    ReferenceStep { y, loss2, u: dy.iter().map(|d| -d).collect(), v: x.to_vec(), grad_u: dy, grad_v: x.to_vec() }
}

/// What the ingest client sends (as masked openings): offset-binary planes and the dense update.
#[derive(Clone, Debug)]
pub struct IngestPayload {
    pub beta: Vec<u64>,
    pub dense: Vec<u64>,
}

pub fn planes(x: &[i64], t: &[i64]) -> Vec<u64> {
    let mut beta = vec![0u64; NBITS];
    for (base, v) in [(0, x), (BITS * DK, t)] {
        for k in 0..DK {
            assert!((-OFFSET..OFFSET).contains(&v[k]), "coordinate outside [-128, 127]");
            let o = (v[k] + OFFSET) as u64;
            for j in 0..BITS {
                beta[base + j * DK + k] = (o >> j) & 1;
            }
        }
    }
    beta
}

pub fn outer(u: &[i64], v: &[i64]) -> Vec<i64> {
    let mut m = vec![0i64; MAT];
    for i in 0..DK {
        for k in 0..DK {
            m[i * DK + k] = u[i] * v[k];
        }
    }
    m
}

impl IngestPayload {
    /// Honest payload: the reference step of `(x, t)`.
    pub fn honest(x: &[i64], t: &[i64]) -> Self {
        let s = reference_step(x, t);
        Self { beta: planes(x, t), dense: outer(&s.u, &s.v).into_iter().map(field::from_i64).collect() }
    }
}

/// `STEP_DEN * c^T (I + dW) q` contributions as returned by [`PlasticOwner::query`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Score {
    pub base: i64,
    pub memory: i64,
}

impl Score {
    pub fn total(&self) -> i64 {
        self.base + self.memory
    }
}

pub struct IngestOutcome {
    pub receipt: EpisodeUpdateReceipt,
    pub verdict: Result<StepSummary, IngestReject>,
    pub dcbor_bytes: usize,
}

pub struct RevokeOutcome {
    pub receipt: ErasureReceipt,
    /// The custodians' own view of the state MAC check (all three must agree with the receipt).
    pub custodian_ok: [bool; 3],
}

/// Reconstructed audit of one realm: aggregate, table, and per-custodian value shares.
pub struct Audit {
    pub agg: Vec<i64>,
    pub table: BTreeMap<u64, Vec<i64>>,
    pub agg_shares: [Vec<u64>; 3],
    pub table_shares: [BTreeMap<u64, Vec<u64>>; 3],
}

/// Data-owner client holding one link per custodian.
pub struct PlasticOwner {
    pub links: Vec<Link>,
}

impl PlasticOwner {
    pub fn connect(dir: &Path) -> io::Result<Self> {
        Ok(Self { links: (0..3).map(|i| Link::new(connect_retry(&dir.join(format!("pm-owner{i}.sock"))))).collect() })
    }

    fn call_all(&mut self, msgs: [Vec<u8>; 3]) -> io::Result<[Vec<u8>; 3]> {
        for (l, m) in self.links.iter_mut().zip(msgs.iter()) {
            l.send(m)?;
        }
        let mut out: [Vec<u8>; 3] = Default::default();
        for (i, l) in self.links.iter_mut().enumerate() {
            out[i] = l.recv()?;
        }
        Ok(out)
    }

    fn broadcast(&mut self, msg: Vec<u8>) -> io::Result<[Vec<u8>; 3]> {
        self.call_all([msg.clone(), msg.clone(), msg])
    }

    pub fn setup(&mut self, realm: u64) -> io::Result<u64> {
        let r = self.broadcast(W::default().u8(cmd::SETUP).u64(realm).0)?;
        Ok(R::new(&r[0]).u64())
    }

    /// Fault-injection hook for the adversarial tests: reconfigures one custodian of one realm.
    pub fn inject_fault(&mut self, realm: u64, custodian: usize, f: Fault) -> io::Result<()> {
        let l = &mut self.links[custodian];
        l.send(&W::default().u8(cmd::FAULT).u64(realm).u8(f as u8).0)?;
        l.recv()?;
        Ok(())
    }

    pub fn ingest(&mut self, realm: u64, eid: u64, p: &IngestPayload) -> io::Result<IngestOutcome> {
        if p.beta.len() != NBITS || p.dense.len() != MAT || p.beta.iter().chain(&p.dense).any(|v| *v >= P61) {
            return Err(invalid("payload must be reduced F_p61 vectors of the ingest shape"));
        }
        let r = self.broadcast(W::default().u8(cmd::INGEST_MASK).u64(realm).u64(eid).0)?;
        let mut mm = Vec::new();
        let mut mb = Vec::new();
        for rep in &r {
            let mut rr = R::new(rep);
            mm.push(rr.fps());
            mb.push(rr.fps());
        }
        let (mask_m, mask_b) = (sum3(&mm), sum3(&mb));
        let eps_m: Vec<u64> = p.dense.iter().zip(&mask_m).map(|(v, m)| field::sub(*v, *m)).collect();
        let eps_b: Vec<u64> = p.beta.iter().zip(&mask_b).map(|(v, m)| field::sub(*v, *m)).collect();
        let r = self.broadcast(W::default().u8(cmd::INGEST_COMMIT).u64(realm).u64(eid).fps(&eps_m).fps(&eps_b).0)?;
        let mut parts = Vec::new();
        let mut batch = 0;
        let mut eps_commit = [0u8; 32];
        for rep in &r {
            let mut rr = R::new(rep);
            let reject = IngestReject::from_code(rr.u8()).ok_or_else(|| invalid("verdict"))?;
            batch = rr.u64();
            eps_commit = rr.bytes().try_into().map_err(|_| invalid("eps commit"))?;
            parts.push(UpdatePart {
                seed: rr.bytes().try_into().map_err(|_| invalid("seed"))?,
                state_commit: rr.bytes().try_into().map_err(|_| invalid("state commit"))?,
                sigma: Ext5::from_bytes(rr.bytes()),
                zero: rr.u64(),
                n_x: rr.u64(),
                n_u: rr.u64(),
                freivalds: rr.u64(),
                reject,
            });
        }
        let receipt = EpisodeUpdateReceipt { realm, episode: eid, batch, eps_commit, parts: parts.try_into().map_err(|_| invalid("parts"))? };
        let dcbor_bytes = receipt.to_dcbor().len();
        Ok(IngestOutcome { verdict: receipt.verify(), receipt, dcbor_bytes })
    }

    /// Scores `STEP_DEN * c_j^T (I + dW) q` for each candidate; `None` if the MAC check aborts.
    pub fn query(&mut self, realm: u64, q: &[i64], cands: &[Vec<i64>]) -> io::Result<Option<Vec<Score>>> {
        let r = self.broadcast(W::default().u8(cmd::QUERY_MASK).u64(realm).0)?;
        let x = sum3(&r.iter().map(|b| R::new(b).fps()).collect::<Vec<_>>());
        let eps: Vec<u64> = q.iter().zip(&x).map(|(v, m)| field::sub(field::from_i64(*v), *m)).collect();
        let mut w = W::default().u8(cmd::QUERY).u64(realm).fps(&eps).u64(cands.len() as u64);
        for c in cands {
            w = w.fps(&c.iter().map(|v| field::from_i64(*v)).collect::<Vec<_>>());
        }
        let r = self.broadcast(w.0)?;
        let mut rs: Vec<R> = r.iter().map(|b| R::new(b)).collect();
        let oks: Vec<u8> = rs.iter_mut().map(|x| x.u8()).collect();
        if oks.contains(&0) {
            return Ok(None);
        }
        let mem = sum3(&rs.iter_mut().map(|x| x.fps()).collect::<Vec<_>>());
        Ok(Some(
            cands
                .iter()
                .zip(mem)
                .map(|(c, m)| Score { base: STEP_DEN as i64 * c.iter().zip(q).map(|(a, b)| a * b).sum::<i64>(), memory: field::to_centered(m) })
                .collect(),
        ))
    }

    pub fn revoke_episode(&mut self, realm: u64, eid: u64) -> io::Result<RevokeOutcome> {
        let r = self.broadcast(W::default().u8(cmd::REVOKE).u64(realm).u64(eid).0)?;
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut custodian_ok = [false; 3];
        for (i, rep) in r.iter().enumerate() {
            let mut rr = R::new(rep);
            custodian_ok[i] = rr.u8() == 1;
            commits[i] = rr.bytes().try_into().map_err(|_| invalid("commit"))?;
            for k in 0..4 {
                pi[i][k] = Ext5::from_bytes(rr.bytes());
            }
        }
        Ok(RevokeOutcome { receipt: ErasureReceipt { realm, target: eid, commits, pi }, custodian_ok })
    }

    pub fn audit(&mut self, realm: u64) -> io::Result<Audit> {
        let r = self.broadcast(W::default().u8(cmd::AUDIT).u64(realm).0)?;
        let mut rs: Vec<R> = r.iter().map(|b| R::new(b)).collect();
        let aggs: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect();
        let agg = sum3(&aggs).into_iter().map(field::to_centered).collect();
        let n = rs[0].u64();
        for x in rs.iter_mut().skip(1) {
            if x.u64() != n {
                return Err(invalid("table size mismatch"));
            }
        }
        let mut table = BTreeMap::new();
        let mut table_shares: [BTreeMap<u64, Vec<u64>>; 3] = Default::default();
        for _ in 0..n {
            let mut parts = Vec::new();
            let mut eid = None;
            for (i, x) in rs.iter_mut().enumerate() {
                let e = x.u64();
                if *eid.get_or_insert(e) != e {
                    return Err(invalid("table order mismatch"));
                }
                let v = x.fps();
                table_shares[i].insert(e, v.clone());
                parts.push(v);
            }
            table.insert(eid.unwrap(), sum3(&parts).into_iter().map(field::to_centered).collect());
        }
        Ok(Audit { agg, table, agg_shares: [aggs[0].clone(), aggs[1].clone(), aggs[2].clone()], table_shares })
    }

    pub fn shutdown(&mut self) -> io::Result<()> {
        self.broadcast(W::default().u8(cmd::SHUTDOWN).0)?;
        Ok(())
    }

    pub fn bytes_moved(&self) -> u64 {
        self.links.iter().map(|l| l.sent + l.recv).sum()
    }
}
