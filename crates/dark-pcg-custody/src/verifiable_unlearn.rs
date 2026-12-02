// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Sovereign plastic agent memory: a 3-custodian secret-shared fast-weight adapter with
//! compact rank-1 `(U_e, V_e)` episode custody, per-episode gradient receipts, authenticated
//! query scores, and counterfactual episode erasure receipts.
//!
//! # Model
//!
//! Episode `e` is a key/value pair `(x_e, t_e) in [-128, 127]^DK` with reverse-mode VJP update
//! `STEP_DEN * dW_e = U_e V_e^T`, `U_e = t_e - x_e`, `V_e = x_e`. Rather than materializing a
//! dense `DK x DK` matrix per episode, custodians store compact authenticated rank-1 factors
//! `([U_e], [V_e])` (`2 DK` field elements per episode instead of `DK^2`) plus the factor
//! aggregates `([agg_U], [agg_V]) = sum_e ([U_e], [V_e])`.
//!
//! # Security
//!
//! - Direct `O(len)` `TurboSHAKE256` pair-stream expansion (no wasted NTT slots).
//! - Salted, domain-separated `commit_reveal` on all challenge seeds, openings, MAC checks,
//!   and revocation proofs (prevents rushing-party forgery).
//! - Authenticated Beaver products and dot products with `B61Ext5` SPDZ MACs and sacrifice;
//!   query scores are opened to the owner via a custodian-MAC-checked masked opening plus
//!   replicated pair mask shares verified by the owner (no `alpha` leakage).
//! - [`ErasureReceipt::verify`] checks every byte (distinct non-zero state commits, non-zero
//!   masked state fingerprint, per-custodian transcript binding tags, delta fingerprints,
//!   live-state SPDZ MAC check, `prev_commits` state-chain transition, and 3-of-3 strict
//!   Ed25519 custodian attestations against the expected committee).
//! - Production `serve()` exposes NO share-dumping audit or fault-injection wire commands.

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

use zeroize::{Zeroize, Zeroizing};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

use crate::dcbor::{self, Cbor};
use crate::entropy::OsEntropy;
use crate::field::{self, Ext5, P61};
use crate::ggm::Seed;

use crate::silent_pcg::{
    challenge, commit, commit_party, fp_bytes, mac_check_term, AuthShare, CustodianPcg, PublicParams,
};
use crate::turboshake::{ds, TurboShake256};
use crate::wire::{Link, R, W};

/// Fast-weight key/value dimension.
pub const DK: usize = 256;
/// Offset-binary planes per coordinate: `v + 128 = sum_j 2^j beta_j`.
pub const BITS: usize = 8;
pub const OFFSET: i64 = 128;
/// `eta = 1 / STEP_DEN`.
pub const STEP_DEN: u64 = 1 << 18;
/// Dense matrix entry count (for reference comparison against compact rank-1 `2 * DK` custody).
pub const MAT: usize = DK * DK;
pub const NBITS: usize = 2 * BITS * DK;
/// Bytes of the core algebraic [`ErasureReceipt`] (`688 B`, byte-exact with `dreggference-wire`):
/// realm, target, then 3 x (commit + 4 `B61Ext5` + transcript tag).
pub const ERASURE_RECEIPT_CORE_BYTES: usize = 16 + 3 * (32 + 4 * 40 + 32);
/// Bytes of the full custodian-attested [`ErasureReceipt`] (`1,072 B`):
/// `688 B` algebraic core + `3 * 32 B` `prev_commits` + `3 * 32 B` Ed25519 pubkeys + `3 * 64 B` Ed25519 signatures.
pub const ERASURE_RECEIPT_BYTES: usize = ERASURE_RECEIPT_CORE_BYTES + 3 * 32 + 3 * 32 + 3 * 64;
/// Domain separation string for the 3-custodian Ed25519 attestation digest.
pub const ERASURE_ATTEST_DOMAIN: &[u8] = b"hfhss/plastic-memory/erasure-attest/v3";

pub mod cmd {
    pub const SETUP: u8 = 1;
    pub const INGEST_MASK: u8 = 2;
    pub const INGEST_COMMIT: u8 = 3;
    pub const QUERY_MASK: u8 = 4;
    pub const QUERY: u8 = 5;
    pub const REVOKE: u8 = 6;
    pub const SHUTDOWN: u8 = 9;
}

// Labels inside one PCG batch (direct stream expansion, arbitrary length).
const L_MASK_U: u64 = 1;
const L_MASK_V: u64 = 2;
const L_MASK_B: u64 = 8;
const L_ZC_Y: u64 = 9;
const L_NX_X: u64 = 10;
const L_NX_Y: u64 = 11;
const L_NU_X: u64 = 12;
const L_NU_Y: u64 = 13;
const L_QX: u64 = 0;
const L_QX2: u64 = 1;
const L_QY: u64 = 1 << 20;
const L_QM: u64 = 2 << 20;
const L_MUL_A: u64 = 3 << 20;
const L_MUL_A2: u64 = (3 << 20) + 1;
const L_MUL_B: u64 = (3 << 20) + 2;
const L_MUL_M: u64 = (3 << 20) + 16;
const L_QOUT: u64 = 4 << 20;
const L_STATE_MASK: u64 = 0;

fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

fn pcg_err(e: crate::silent_pcg::PcgError) -> io::Error {
    invalid(&format!("{e:?}"))
}

use crate::field::decode_fps as fp_from;

/// `<a, b>` in `F_p61` (16 products per `u128` reduction).
fn canonical_ext(bytes: &[u8]) -> io::Result<Ext5> {
    Ok(Ext5::from_bytes(bytes)?)
}

fn sum_canonical_ext(parts: &[Vec<u8>]) -> io::Result<Ext5> {
    parts.iter().try_fold(Ext5::ZERO, |sum, part| Ok(sum.add(canonical_ext(part)?)))
}

fn distinct_heads(heads: &[[u8; 32]; 3]) -> bool {
    !heads.contains(&[0; 32]) && heads[0] != heads[1] && heads[0] != heads[2] && heads[1] != heads[2]
}

/// Bind the local parent and the committee's view of every new head and authenticated scalar.
fn head_context(parent: &[u8; 32], heads: &[[u8; 32]; 3], totals: &[u64]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(b"plastic/state-context/v1").absorb(parent);
    for head in heads { h.absorb(head); }
    h.absorb_u64(totals.len() as u64);
    for &value in totals { h.absorb_u64(value); }
    h.digest32()
}

fn head_digest(op: u8, realm: u64, eid: u64, role: usize, context: &[u8; 32], response: &[u8]) -> [u8; 32] {
    commit(&W::default().bytes(b"plastic/state-head/v1").u8(op).u64(realm).u64(eid)
        .u8(role as u8).bytes(context).bytes(response).0)
}

fn verify_head(response: &[u8], pk: &[u8;32], op: u8, realm: u64, eid: u64, role: usize, context: &[u8;32]) -> io::Result<()> {
    let n = response.len().checked_sub(64).ok_or_else(|| invalid("short signed head"))?;
    let key = VerifyingKey::from_bytes(pk).map_err(|_| invalid("head key"))?;
    let sig = Signature::from_slice(&response[n..]).map_err(|_| invalid("head signature length"))?;
    key.verify_strict(&head_digest(op, realm, eid, role, context, &response[..n]), &sig)
        .map_err(|_| invalid("invalid state head signature"))
}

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

fn sum3(parts: &[Vec<u64>], len: usize) -> io::Result<Vec<u64>> {
    if parts.len() != 3 || parts.iter().any(|p| p.len() != len) { return Err(invalid("share length")); }
    Ok((0..len).map(|k| parts.iter().fold(0, |a, p| field::add(a, p[k]))).collect())
}

/// Additive share of an authenticated `F_p61` vector: value shares and `B61Ext5` MAC shares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AVec {
    pub v: Vec<u64>,
    pub m: Vec<Ext5>,
}

impl Drop for AVec {
    fn drop(&mut self) {
        self.v.zeroize();
        for tag in &mut self.m { tag.0.zeroize(); }
    }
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
}

/// Compact rank-1 episode factors `M_e = U_e V_e^T` (`2 * DK` elements instead of `DK^2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rank1Episode {
    pub u: AVec,
    pub v: AVec,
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

/// Beaver dot-product share `z + <x_i, delta> + <eps, y_i> + [i = 0] <eps, delta>` of `<a, b>`.
fn beaver_share(id: usize, x: &[u64], y: &[u64], z: u64, eps: &[u64], del: &[u64]) -> u64 {
    let mut s = field::add(z, field::add(dot(x, del), dot(eps, y)));
    if id == 0 {
        s = field::add(s, dot(eps, del));
    }
    s
}

/// Local-only Byzantine fault behavior for adversarial tests (NEVER exposed over any wire command).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Honest,
    /// Deletes target episode and refreshes, but skips subtracting its factors from `(agg_u, agg_v)`.
    LazyRevocation,
    /// Keeps serving pre-revocation shares after revocation.
    StaleReplay,
    /// Rushing adversary: tries to modify its commit-reveal payload after receiving peers' commitments.
    RushingForgery,
    /// Perturbs an authenticated query score before returning to the owner.
    TamperQueryScore,
}

/// Post-shutdown local snapshot returned ONLY to in-process test harnesses on clean `SHUTDOWN`.
#[derive(Clone, Debug)]
pub struct PlasticRealmSnapshot {
    pub agg_u: Vec<u64>,
    pub agg_v: Vec<u64>,
    pub table: BTreeMap<u64, (Vec<u64>, Vec<u64>)>,
}

struct PendingIngest {
    b: u64,
    mask_u: AVec,
    mask_v: AVec,
    mask_b: AuthShare,
    zc_y: AuthShare,
}

struct Realm {
    chain_heads: [[u8; 32]; 3],
    head_salt: Seed,
    pcg: CustodianPcg,
    pp: Arc<PublicParams>,
    next_batch: u64,
    agg_u: AVec,
    agg_v: AVec,
    table: BTreeMap<u64, Rank1Episode>,
    pending: HashMap<u64, PendingIngest>,
    pending_query: Option<(u64, AuthShare)>,
    // The last successful state transition can be acknowledged again on a live link.
    // Keep only the public signed response, never an erased episode or its shares.
    last_revoke: Option<(u64, Vec<u8>)>,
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

    fn state_head(&self) -> [u8; 32] {
        let mut bytes = Zeroizing::new(Vec::with_capacity(40 + (self.table.len() + 1) * (8 + 2 * DK * 48)));
        bytes.extend_from_slice(&self.head_salt);
        bytes.extend_from_slice(&(self.table.len() as u64).to_le_bytes());
        let mut append = |eid: u64, u: &AVec, v: &AVec| {
            bytes.extend_from_slice(&eid.to_le_bytes());
            for part in [u, v] {
                for (&x, mac) in part.v.iter().zip(&part.m) {
                    bytes.extend_from_slice(&x.to_le_bytes());
                    bytes.extend_from_slice(&mac.to_bytes());
                }
            }
        };
        append(0, &self.agg_u, &self.agg_v);
        for (&eid, ep) in &self.table { append(eid, &ep.u, &ep.v); }
        commit(&bytes)
    }

    fn snapshot(&self) -> PlasticRealmSnapshot {
        PlasticRealmSnapshot {
            agg_u: self.agg_u.v.clone(),
            agg_v: self.agg_v.v.clone(),
            table: self.table.iter().map(|(&e, ep)| (e, (ep.u.v.clone(), ep.v.v.clone()))).collect(),
        }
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

    /// Agree on the entire head vector before any honest role advances its chain.
    fn state_heads(&mut self, rng: &mut OsEntropy, domain: &[u8], own: &[u8; 32]) -> io::Result<[[u8; 32]; 3]> {
        let messages = self.commit_reveal(rng, domain, own, false)?;
        let mut heads = [[0; 32]; 3];
        for (head, message) in heads.iter_mut().zip(messages) {
            *head = message.try_into().map_err(|_| invalid("state head length"))?;
        }
        if !distinct_heads(&heads) { return Err(invalid("invalid state heads")); }
        let digest = commit(&heads.concat());
        if self.exchange(&digest)?.iter().any(|msg| msg.as_slice() != digest) {
            return Err(invalid("custodians received different state heads"));
        }
        Ok(heads)
    }

    fn exchange_directed(&mut self, to_next: &[u8], to_prev: &[u8]) -> io::Result<(Vec<u8>, Vec<u8>)> {
        let (n, p) = (self.next(), self.prev());
        let mut ln = self.peers.remove(&n).ok_or_else(|| invalid("next"))?;
        let mut lp = self.peers.remove(&p).ok_or_else(|| invalid("prev"))?;
        let res = std::thread::scope(|sc| -> io::Result<(Vec<u8>, Vec<u8>)> {
            let h1 = sc.spawn(|| ln.1.send(to_next));
            let h2 = sc.spawn(|| lp.1.send(to_prev));
            let rn = ln.0.recv()?;
            let rp = lp.0.recv()?;
            h1.join().map_err(|_| invalid("writer panicked"))??;
            h2.join().map_err(|_| invalid("writer panicked"))??;
            Ok((rn, rp))
        });
        self.peers.insert(n, ln);
        self.peers.insert(p, lp);
        res
    }

    /// Salted, domain-separated commit-then-reveal broadcast preventing rushing-party forgery.
    fn commit_reveal(&mut self, rng: &mut OsEntropy, domain: &[u8], payload: &[u8], rush_tamper: bool) -> io::Result<[Vec<u8>; 3]> {
        let salt = rng.seed32();
        let com = commit_party(domain, self.id, &salt, payload);
        let coms = self.exchange(&com)?;
        if coms.iter().any(|c| c.len() != 32) {
            return Err(invalid("commitment length"));
        }
        let digest = commit(&coms.concat());
        if self.exchange(&digest)?.iter().any(|echo| echo.as_slice() != digest) {
            return Err(invalid("inconsistent commitment vector"));
        }
        let mut reveal_payload = payload.to_vec();
        if rush_tamper && !reveal_payload.is_empty() {
            reveal_payload[0] ^= 1;
        }
        let mut open_msg = Vec::with_capacity(32 + reveal_payload.len());
        open_msg.extend_from_slice(&salt);
        open_msg.extend_from_slice(&reveal_payload);
        let opens = self.exchange(&open_msg)?;
        let mut out: [Vec<u8>; 3] = Default::default();
        for j in 0..3 {
            if opens[j].len() < 32 {
                return Err(invalid("commit-reveal truncated"));
            }
            let sj: [u8; 32] = opens[j][..32].try_into().unwrap();
            let pj = &opens[j][32..];
            if coms[j].as_slice() != commit_party(domain, j, &sj, pj) {
                return Err(invalid("commit-reveal mismatch"));
            }
            out[j] = pj.to_vec();
        }
        Ok(out)
    }

    fn pair_seed_round(&mut self, own: &Seed) -> io::Result<Seed> {
        // All roles agree on the commitments before any pair seed leaves its contributor.
        // Only the successor receives the opening, preserving the third role's missing seed.
        let domain = b"hfhss/private-pair-seed/v1";
        let commitment = |id, seed: &Seed| commit_party(domain, id, &[0; 32], seed);
        let commitments = self.exchange(&commitment(self.id, own))?;
        let digest = commit(&commitments.concat());
        if commitments.iter().any(|c| c.len() != 32)
            || self.exchange(&digest)?.iter().any(|echo| echo.as_slice() != digest) {
            return Err(invalid("pair seed commitments disagree"));
        }
        let (_, opening) = self.exchange_directed(own, &[])?;
        let seed: Seed = opening.as_slice().try_into().map_err(|_| invalid("seed length"))?;
        if commitments[self.prev()].as_slice() != commitment(self.prev(), &seed) {
            return Err(invalid("pair seed opening mismatch"));
        }
        Ok(seed)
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
    Inconsistent,
    MacCheck,
    NotBits,
    NotGradientStep,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpisodeUpdateReceipt {
    pub realm: u64,
    pub episode: u64,
    pub batch: u64,
    pub eps_commit: [u8; 32],
    pub parts: [UpdatePart; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepSummary {
    pub n_x: u64,
    pub n_u: u64,
    pub loss2_before_num: u128,
    pub loss2_after_num: u128,
}

pub fn ingest_transcript(realm: u64, eid: u64, b: u64, eps_commit: &[u8; 32], seeds: &[Seed; 3]) -> Vec<u8> {
    let mut tr = W::default().u64(realm).u64(eid).u64(b).0;
    tr.extend_from_slice(b"hfhss/plastic-memory/ingest/v2");
    tr.extend_from_slice(eps_commit);
    for s in seeds {
        tr.extend_from_slice(s);
    }
    tr
}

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

fn get_b64(m: &Cbor, key: &str) -> Option<[u8; 64]> {
    match get(m, key)? {
        Cbor::Bytes(b) => b.as_slice().try_into().ok(),
        _ => None,
    }
}

pub const UPDATE_SCHEMA: &str = "hfhss/plastic-memory/episode-update/v2";
pub const ERASURE_SCHEMA: &str = "hfhss/plastic-memory/erasure/v3";

impl EpisodeUpdateReceipt {
    fn totals(&self) -> (Ext5, u64, u64, u64, u64) {
        let p = &self.parts;
        let s = |f: fn(&UpdatePart) -> u64| field::add(field::add(f(&p[0]), f(&p[1])), f(&p[2]));
        (p[0].sigma.add(p[1].sigma).add(p[2].sigma), s(|x| x.zero), s(|x| x.freivalds), s(|x| x.n_x), s(|x| x.n_u))
    }

    pub fn verify(&self) -> Result<StepSummary, IngestReject> {
        if self.parts.iter().any(|p| [p.zero, p.n_x, p.n_u, p.freivalds].iter().any(|&v| v >= P61) ||
            p.sigma.0.iter().any(|&v| v >= P61)) { return Err(IngestReject::Inconsistent); }
        let (sigma, zero, fr, n_x, n_u) = self.totals();
        let verdict = ingest_verdict(sigma, zero, fr, n_x);
        if self.parts.iter().any(|p| p.reject != verdict) {
            return Err(IngestReject::Inconsistent);
        }
        if let Some(r) = verdict {
            return Err(r);
        }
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
            ("model", text("y = (I + dW) x; rank-1 (U_e, V_e) custody")),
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

/// `phi_chi(v) = sum_k chi_k v_k in B61Ext5` (fresh `chi_k` from the challenge stream).
fn fingerprint(chi: &mut TurboShake256, v: &[u64]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for &x in v {
        acc = acc.add(Ext5::sample(chi).scale(x));
    }
    acc
}

fn fingerprint_ext(chi: &mut TurboShake256, v: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for x in v {
        acc = acc.add(Ext5::sample(chi).mul(*x));
    }
    acc
}

/// Transcript binding tag for custodian `id` over EVERY field of [`ErasureReceipt`].
pub fn erasure_transcript_tag(id: usize, realm: u64, target: u64, prev_commits: &[[u8; 32]; 3], commits: &[[u8; 32]; 3], pi: &[[Ext5; 4]; 3]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(b"hfhss/plastic-memory/erasure-tag/v3")
        .absorb_u64(id as u64)
        .absorb_u64(realm)
        .absorb_u64(target);
    for c in prev_commits.iter().chain(commits) {
        h.absorb(c);
    }
    for row in pi {
        for x in row {
            h.absorb(&x.to_bytes());
        }
    }
    h.digest32()
}

/// Canonical 32-byte attestation digest signed by all 3 custodians over:
/// `(realm, target, prev_commits, commits, core_688_receipt_digest)`.
pub fn erasure_attestation_digest(
    realm: u64,
    target: u64,
    prev_commits: &[[u8; 32]; 3],
    commits: &[[u8; 32]; 3],
    core_receipt_bytes: &[u8],
) -> [u8; 32] {
    debug_assert_eq!(core_receipt_bytes.len(), ERASURE_RECEIPT_CORE_BYTES);
    let core_digest = commit(core_receipt_bytes);
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(ERASURE_ATTEST_DOMAIN).absorb_u64(realm).absorb_u64(target);
    for c in prev_commits {
        h.absorb(c);
    }
    for c in commits {
        h.absorb(c);
    }
    h.absorb(&core_digest);
    h.digest32()
}

fn encode_erasure_core(
    realm: u64,
    target: u64,
    commits: &[[u8; 32]; 3],
    pi: &[[Ext5; 4]; 3],
    transcript_tags: &[[u8; 32]; 3],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(ERASURE_RECEIPT_CORE_BYTES);
    out.extend_from_slice(&realm.to_le_bytes());
    out.extend_from_slice(&target.to_le_bytes());
    for i in 0..3 {
        out.extend_from_slice(&commits[i]);
        for k in 0..4 {
            out.extend_from_slice(&pi[i][k].to_bytes());
        }
        out.extend_from_slice(&transcript_tags[i]);
    }
    debug_assert_eq!(out.len(), ERASURE_RECEIPT_CORE_BYTES);
    out
}

/// Custodian-attested erasure receipt (`1,072 B` binary = `688 B` algebraic core +
/// `prev_commits` state chain + 3 custodian Ed25519 pubkeys + 3 strict Ed25519 signatures).
///
/// The receipt attests to the live-state transition under an honest majority (at most one
/// corrupt custodian). Replicated pair seeds give two colluding pre-erasure snapshots every
/// episode mask and MAC key component. Physical deletion relies on the honest operators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasureReceipt {
    pub realm: u64,
    pub target: u64,
    pub prev_commits: [[u8; 32]; 3],
    pub commits: [[u8; 32]; 3],
    pub pi: [[Ext5; 4]; 3],
    pub transcript_tags: [[u8; 32]; 3],
    pub custodian_pks: [[u8; 32]; 3],
    pub signatures: [[u8; 64]; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErasureReject {
    /// State commitments, masked state fingerprint, or transcript binding tags are invalid or tampered.
    TranscriptBinding,
    /// Value fingerprints do not sum to zero.
    ValueRelation,
    /// MAC fingerprints do not sum to zero.
    MacRelation,
    /// New state fails the live-state SPDZ MAC check.
    StateMacCheck,
    /// Pre-revocation state commitments do not match the expected prior state (or state did not transition).
    PrevCommitMismatch,
    /// Custodian public-key committee is invalid, duplicate, or mismatches the expected committee.
    CustodianMismatch,
    /// One or more custodian Ed25519 attestations failed strict verification.
    InvalidSignature,
}

impl ErasureReceipt {
    fn sum(&self, k: usize) -> Ext5 {
        self.pi[0][k].add(self.pi[1][k]).add(self.pi[2][k])
    }

    /// Checks ONLY the unauthenticated algebraic core (`sum(pi) == 0`, distinct non-zero `commits`,
    /// and unkeyed `transcript_tags`).
    ///
    /// # Security Warning
    ///
    /// **NOT sufficient for standalone verification!** Because the algebraic sum equations are linear
    /// over `B61Ext5`, an offline adversary without custodian keys can fabricate a receipt passing
    /// this check by choosing arbitrary `pi[0], pi[1]` and setting `pi[2][k] = -(pi[0][k] + pi[1][k])`
    /// for `k in {0, 1, 3}`. Always call [`ErasureReceipt::verify`] against the expected custodian
    /// Ed25519 committee and prior state commitments.
    pub fn verify_algebraic_core_only(&self) -> Result<(), ErasureReject> {
        if self.pi.iter().flatten().any(|v| v.0.iter().any(|&c| c >= P61)) { return Err(ErasureReject::TranscriptBinding); }
        if self.commits.iter().any(|c| *c == [0u8; 32]) {
            return Err(ErasureReject::TranscriptBinding);
        }
        if self.commits[0] == self.commits[1] || self.commits[1] == self.commits[2] || self.commits[0] == self.commits[2] {
            return Err(ErasureReject::TranscriptBinding);
        }
        if self.sum(2) == Ext5::ZERO || self.pi.iter().all(|row| row[2] == Ext5::ZERO) {
            return Err(ErasureReject::TranscriptBinding);
        }
        for i in 0..3 {
            if self.transcript_tags[i] != erasure_transcript_tag(i, self.realm, self.target, &self.prev_commits, &self.commits, &self.pi) {
                return Err(ErasureReject::TranscriptBinding);
            }
        }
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

    /// Strict end-to-end verification over EVERY byte of the receipt:
    /// 1. Verifies the algebraic core ([`Self::verify_algebraic_core_only`]).
    /// 2. Enforces `prev_commits` chaining against `expected_prev_commits` and requires every
    ///    custodian's state commitment to transition (`commits[i] != prev_commits[i]`).
    /// 3. Enforces committee membership (`custodian_pks == expected_custodians`, all distinct non-zero).
    /// 4. Verifies all 3 strict Ed25519 signatures (`verify_strict`, rejecting small-order/malleable
    ///    signatures) over [`erasure_attestation_digest`].
    pub fn verify(
        &self,
        expected_custodians: &[[u8; 32]; 3],
        expected_prev_commits: &[[u8; 32]; 3],
    ) -> Result<(), ErasureReject> {
        self.verify_algebraic_core_only()?;
        if expected_prev_commits.iter().any(|c| *c == [0u8; 32])
            || expected_prev_commits[0] == expected_prev_commits[1]
            || expected_prev_commits[1] == expected_prev_commits[2]
            || expected_prev_commits[0] == expected_prev_commits[2]
            || self.prev_commits != *expected_prev_commits
        {
            return Err(ErasureReject::PrevCommitMismatch);
        }
        if (0..3).any(|i| self.commits[i] == self.prev_commits[i]) {
            return Err(ErasureReject::PrevCommitMismatch);
        }
        if expected_custodians.iter().any(|pk| *pk == [0u8; 32])
            || expected_custodians[0] == expected_custodians[1]
            || expected_custodians[1] == expected_custodians[2]
            || expected_custodians[0] == expected_custodians[2]
            || self.custodian_pks != *expected_custodians
        {
            return Err(ErasureReject::CustodianMismatch);
        }
        let msg = self.attestation_digest();
        for i in 0..3 {
            let vk = VerifyingKey::from_bytes(&expected_custodians[i]).map_err(|_| ErasureReject::CustodianMismatch)?;
            let sig = Signature::from_bytes(&self.signatures[i]);
            vk.verify_strict(&msg, &sig).map_err(|_| ErasureReject::InvalidSignature)?;
        }
        Ok(())
    }

    pub fn opened_state_fingerprint(&self) -> Ext5 {
        self.sum(2)
    }

    /// Exact `688 B` algebraic core bytes matching `dreggference-wire::erasure::ErasureReceipt::to_bytes`.
    pub fn to_core_bytes(&self) -> Vec<u8> {
        encode_erasure_core(self.realm, self.target, &self.commits, &self.pi, &self.transcript_tags)
    }

    /// `TurboSHAKE256(DS_COMMIT; core_688_bytes)` digest of the algebraic core.
    pub fn core_digest(&self) -> [u8; 32] {
        commit(&self.to_core_bytes())
    }

    /// Canonical 32-byte attestation digest signed by all 3 custodians.
    pub fn attestation_digest(&self) -> [u8; 32] {
        erasure_attestation_digest(self.realm, self.target, &self.prev_commits, &self.commits, &self.to_core_bytes())
    }

    /// Full `1,072 B` attested binary wire encoding (`688 B` core || `prev_commits` || `custodian_pks` || `signatures`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(ERASURE_RECEIPT_BYTES);
        out.extend_from_slice(&self.to_core_bytes());
        for c in &self.prev_commits {
            out.extend_from_slice(c);
        }
        for pk in &self.custodian_pks {
            out.extend_from_slice(pk);
        }
        for sig in &self.signatures {
            out.extend_from_slice(sig);
        }
        debug_assert_eq!(out.len(), ERASURE_RECEIPT_BYTES);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        Self::try_from_bytes(b).ok()
    }

    pub fn try_from_bytes(b: &[u8]) -> Result<Self, field::DecodeError> {
        if b.len() != ERASURE_RECEIPT_BYTES {
            return Err(field::DecodeError::InvalidLength);
        }
        let realm = u64::from_le_bytes(b[0..8].try_into()?);
        let target = u64::from_le_bytes(b[8..16].try_into()?);
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut transcript_tags = [[0u8; 32]; 3];
        let mut off = 16;
        for i in 0..3 {
            commits[i] = b[off..off + 32].try_into()?;
            off += 32;
            for k in 0..4 {
                let raw = &b[off..off + 40];
                pi[i][k] = Ext5::from_bytes(raw)?;
                off += 40;
            }
            transcript_tags[i] = b[off..off + 32].try_into()?;
            off += 32;
        }
        let mut prev_commits = [[0u8; 32]; 3];
        for c in &mut prev_commits {
            *c = b[off..off + 32].try_into()?;
            off += 32;
        }
        let mut custodian_pks = [[0u8; 32]; 3];
        for pk in &mut custodian_pks {
            *pk = b[off..off + 32].try_into()?;
            off += 32;
        }
        let mut signatures = [[0u8; 64]; 3];
        for sig in &mut signatures {
            *sig = b[off..off + 64].try_into()?;
            off += 64;
        }
        debug_assert_eq!(off, ERASURE_RECEIPT_BYTES);
        Ok(Self {
            realm, target, commits, pi, transcript_tags, prev_commits, custodian_pks, signatures,
        })
    }

    pub fn to_dcbor(&self) -> Vec<u8> {
        let parts = (0..3)
            .map(|i| {
                map(vec![
                    ("prev_state_commit", Cbor::Bytes(self.prev_commits[i].to_vec())),
                    ("state_commit", Cbor::Bytes(self.commits[i].to_vec())),
                    ("pi_value", ext_cbor(self.pi[i][0])),
                    ("pi_mac", ext_cbor(self.pi[i][1])),
                    ("masked_state", ext_cbor(self.pi[i][2])),
                    ("state_mac_check", ext_cbor(self.pi[i][3])),
                    ("transcript_tag", Cbor::Bytes(self.transcript_tags[i].to_vec())),
                    ("custodian_pk", Cbor::Bytes(self.custodian_pks[i].to_vec())),
                    ("signature", Cbor::Bytes(self.signatures[i].to_vec())),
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
        let mut prev_commits = [[0u8; 32]; 3];
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut transcript_tags = [[0u8; 32]; 3];
        let mut custodian_pks = [[0u8; 32]; 3];
        let mut signatures = [[0u8; 64]; 3];
        for (i, p) in parts.iter().enumerate() {
            prev_commits[i] = get_b32(p, "prev_state_commit")?;
            commits[i] = get_b32(p, "state_commit")?;
            for (k, key) in ["pi_value", "pi_mac", "masked_state", "state_mac_check"].iter().enumerate() {
                pi[i][k] = get_ext(p, key)?;
            }
            transcript_tags[i] = get_b32(p, "transcript_tag")?;
            custodian_pks[i] = get_b32(p, "custodian_pk")?;
            signatures[i] = get_b64(p, "signature")?;
        }
        Some(Self {
            realm: get_u64(&c, "realm")?,
            target: get_u64(&c, "target")?,
            prev_commits,
            commits,
            pi,
            transcript_tags,
            custodian_pks,
            signatures,
        })
    }
}

fn x_pow(j: usize) -> Ext5 {
    let mut e = [0u64; 5];
    e[j] = 1;
    Ext5(e)
}

/// Private realm state owned by the operator, independently of its transport.
pub struct PlasticCustodianState {
    operator: [u8; 32],
    role: usize,
    realm: u64,
    context: [u8; 32],
    checkpoint: [u8; 32],
    realms: HashMap<u64, Realm>,
}

impl PlasticCustodianState {
    /// Context must commit to the authenticated owner, deployment and ordered committee.
    pub fn new(operator: [u8; 32], role: usize, realm: u64, context: [u8; 32], checkpoint: [u8; 32]) -> Self {
        Self { operator, role, realm, context, checkpoint, realms: HashMap::new() }
    }
}

/// One custodian process (or thread): mesh links, owner link, realms, and Ed25519 attestation key.
pub struct PlasticCustodian {
    mesh: Mesh,
    owner: Link,
    scope: Option<(u64, [u8; 32], [u8; 32])>,
    realms: HashMap<u64, Realm>,
    rng: OsEntropy,
    signing_key: SigningKey,
    fault: Fault,
}

impl PlasticCustodian {
    pub fn start(id: usize, dir: &Path) -> io::Result<Self> {
        Self::start_with_fault(id, dir, Fault::Honest)
    }

    /// Local-only adversarial custodian constructor for tests (never reachable via wire commands).
    pub fn start_with_fault(id: usize, dir: &Path, fault: Fault) -> io::Result<Self> {
        let mut rng = OsEntropy::open()?;
        let sk_bytes = rng.seed32();
        Self::start_with_key_and_fault(id, dir, SigningKey::from_bytes(&sk_bytes), fault)
    }

    /// Start a custodian bound to an explicit Ed25519 signing key (e.g. a registered on-chain key).
    pub fn start_with_key_and_fault(id: usize, dir: &Path, signing_key: SigningKey, fault: Fault) -> io::Result<Self> {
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
        Ok(Self {
            mesh: Mesh { id, peers },
            scope: None,
            owner: Link::new(o),
            realms: HashMap::new(),
            rng: OsEntropy::open()?,
            signing_key,
            fault,
        })
    }

    pub fn verifying_key_bytes(&self) -> [u8; 32] {
        self.signing_key.verifying_key().to_bytes()
    }

    /// Production custodian loop (no `AUDIT` share-dump or `FAULT` wire commands).
    pub fn serve(mut self) -> io::Result<()> {
        self.serve_inner()
    }

    /// Runs until `SHUTDOWN` and returns a local snapshot to the spawning test thread only.
    pub fn serve_with_snapshot(mut self) -> io::Result<HashMap<u64, PlasticRealmSnapshot>> {
        self.serve_inner()?;
        Ok(self.realms.iter().map(|(&id, rm)| (id, rm.snapshot())).collect())
    }

    /// Attach an authenticated transport to its existing operator-owned realm.
    /// State survives transport errors. Repeated setup of an existing realm fails.
    pub fn serve_with_state(mut self, state: &mut PlasticCustodianState, context: [u8; 32]) -> io::Result<()> {
        if self.verifying_key_bytes() != state.operator || self.mesh.id != state.role || context != state.context {
            return Err(invalid("custody state identity"));
        }
        self.scope = Some((state.realm, state.context, state.checkpoint));
        std::mem::swap(&mut self.realms, &mut state.realms);
        let result = self.serve_inner();
        std::mem::swap(&mut self.realms, &mut state.realms);
        result
    }

    fn serve_inner(&mut self) -> io::Result<()> {
        loop {
            let msg = self.owner.recv()?;
            let mut r = R::new(&msg);
            let command = r.u8()?;
            if let Some((realm, _, _)) = self.scope {
                if command != cmd::SHUTDOWN && msg.get(1..9) != Some(realm.to_le_bytes().as_slice()) {
                    return Err(invalid("foreign custody realm"));
                }
            }
            let reply = match command {
                cmd::SETUP => self.setup(&mut r)?,
                cmd::INGEST_MASK => self.ingest_mask(&mut r)?,
                cmd::INGEST_COMMIT => self.ingest_commit(&mut r)?,
                cmd::QUERY_MASK => self.query_mask(&mut r)?,
                cmd::QUERY => self.query(&mut r)?,
                cmd::REVOKE => self.revoke(&mut r)?,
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
        let realm = r.u64()?;
        if self.realms.contains_key(&realm) {
            return Err(invalid("realm exists"));
        }
        let own = self.rng.seed32();
        let prev = self.mesh.pair_seed_round(&own)?;
        let contribution = self.rng.seed32();
        let mut domain = b"pm/setup-public/v2".to_vec();
        domain.extend_from_slice(&realm.to_le_bytes());
        let contributions = self.mesh.commit_reveal(&mut self.rng, &domain, &contribution, false)?;
        let mut public: Seed = [0; 32];
        for bytes in contributions {
            let seed: Seed = bytes.try_into().map_err(|_| invalid("setup contribution length"))?;
            for (a, b) in public.iter_mut().zip(seed) { *a ^= b; }
        }
        let pcg = CustodianPcg::new(self.mesh.id, &own, &prev);
        let mut head_salt = self.rng.seed32();
        if let Some((_, context, checkpoint)) = self.scope {
            let mut preimage = Zeroizing::new(b"pm/operator-realm/v1".to_vec());
            preimage.extend_from_slice(&context);
            preimage.extend_from_slice(&checkpoint);
            preimage.extend_from_slice(&head_salt);
            head_salt = commit(&preimage);
        }
        let mut rm = Realm {
            chain_heads: [[0; 32]; 3],
            head_salt,
            pcg,
            pp: Arc::new(PublicParams::new(public)),
            next_batch: 0,
            agg_u: AVec::zeros(DK),
            agg_v: AVec::zeros(DK),
            table: BTreeMap::new(),
            pending: HashMap::new(),
            pending_query: None,
            last_revoke: None,
        };
        let init_commit = rm.state_head();
        rm.chain_heads = self.mesh.state_heads(&mut self.rng, b"pm/setup-heads", &init_commit)?;
        let context = head_context(&[0; 32], &rm.chain_heads, &[]);
        self.realms.insert(realm, rm);
        let pk = self.verifying_key_bytes();
        let mut reply = W::default().u64((own.len() + prev.len()) as u64).bytes(&pk).bytes(&init_commit).0;
        let msg = head_digest(cmd::SETUP, realm, 0, self.mesh.id, &context, &reply);
        reply.extend_from_slice(&self.signing_key.sign(&msg).to_bytes());
        Ok(reply)
    }

    fn ingest_mask(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64()?, r.u64()?);
        let rm = self.realm(realm)?;
        if rm.table.contains_key(&eid) || rm.pending.contains_key(&eid) {
            return Err(invalid("episode exists"));
        }
        let b = rm.take_batch();
        let mask_u = AVec::from_auth(&rm.auth(b, L_MASK_U, DK)?);
        let mask_v = AVec::from_auth(&rm.auth(b, L_MASK_V, DK)?);
        let mask_b = rm.auth(b, L_MASK_B, NBITS)?;
        let zc_y = rm.auth(b, L_ZC_Y, NBITS)?;
        let reply = W::default().fps(&mask_u.v).fps(&mask_v.v).fps(&mask_b.val).0;
        rm.pending.insert(eid, PendingIngest { b, mask_u, mask_v, mask_b, zc_y });
        Ok(reply)
    }

    fn ingest_commit(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64()?, r.u64()?);
        let eps_u = r.fps()?;
        let eps_v = r.fps()?;
        let eps_b = r.fps()?;
        if eps_u.len() != DK
            || eps_v.len() != DK
            || eps_b.len() != NBITS
            || eps_u.iter().chain(&eps_v).chain(&eps_b).any(|v| *v >= P61)
        {
            return Err(invalid("ingest payload"));
        }
        let id = self.mesh.id;
        let seed = self.rng.seed32();
        let (pend, alpha, tri, products) = {
            let rm = self.realms.get_mut(&realm).ok_or_else(|| invalid("unknown realm"))?;
            let pend = rm.pending.remove(&eid).ok_or_else(|| invalid("no pending ingest"))?;
            let b = pend.b;
            let tri = [
                (rm.auth(b, L_NX_X, DK)?, rm.auth(b, L_NX_Y, DK)?),
                (rm.auth(b, L_NU_X, DK)?, rm.auth(b, L_NU_Y, DK)?),
            ];
            let mut products = Vec::with_capacity(3);
            for (index, (left, right)) in [(&pend.mask_b, &pend.zc_y), (&tri[0].0, &tri[0].1), (&tri[1].0, &tri[1].1)].into_iter().enumerate() {
                let label = 200 + 4 * index as u64;
                let check_left = rm.auth(b, label, left.val.len())?;
                let pair = Self::auth_dot_triples(&mut self.mesh, &mut self.rng, &rm.pcg, &rm.pp, b, left, &check_left,
                    std::slice::from_ref(right), label + 1, b"pm/ingest-dot")?.ok_or_else(|| invalid("ingest triple sacrifice"))?;
                products.push((pair.0[0], pair.1[0]));
            }
            rm.pcg.puncture(b);
            (pend, rm.pcg.alpha_share(), tri, products)
        };
        let b = pend.b;
        let u_claim = AVec::masked(id, alpha, &pend.mask_u, &eps_u);
        let v_claim = AVec::masked(id, alpha, &pend.mask_v, &eps_v);
        let beta = AVec::masked(id, alpha, &AVec::from_auth(&pend.mask_b), &eps_b);
        let (x, t) = decode_planes(id, alpha, &beta);
        let u_der = t.sub(&x);
        let v_der = x.clone();

        let mut eps_bytes = fp_bytes(&eps_u);
        eps_bytes.extend(fp_bytes(&eps_v));
        eps_bytes.extend(fp_bytes(&eps_b));
        let eps_commit = commit(&eps_bytes);
        let got = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-seed", &seed, false)?;
        let mut seeds = [[0u8; 32]; 3];
        for j in 0..3 {
            seeds[j] = got[j].as_slice().try_into().map_err(|_| invalid("seed"))?;
        }
        let tr = ingest_transcript(realm, eid, b, &eps_commit, &seeds);
        let (chi, rho, gamma) = ingest_challenges(&tr);

        let w = AVec {
            v: (0..NBITS).map(|k| field::mul(chi[k], beta.v[k])).collect(),
            m: (0..NBITS).map(|k| beta.m[k].scale(chi[k])).collect(),
        };
        // Gradient factor linear check: rho . (u_claim - u_der) + gamma . (v_claim - v_der) == 0.
        let du = u_claim.sub(&u_der);
        let dv = v_claim.sub(&v_der);
        let grad_chk_v = field::add(dot(&rho, &du.v), dot(&gamma, &dv.v));
        let grad_chk_m = ext_lincomb(&rho, &du.m).add(ext_lincomb(&gamma, &dv.m));

        let ops: [(&AVec, &AuthShare); 5] = [
            (&w, &pend.zc_y),
            (&x, &tri[0].0),
            (&x, &tri[0].1),
            (&u_der, &tri[1].0),
            (&u_der, &tri[1].1),
        ];
        let opens: Vec<AVec> = ops.iter().map(|(a, m)| a.sub(&AVec::from_auth(m))).collect();
        let flat: Vec<u64> = opens.iter().flat_map(|o| o.v.iter().copied()).collect();
        let all = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-open", &fp_bytes(&flat), false)?;
        let mut parts = Vec::with_capacity(3);
        for p in &all {
            let v = fp_from(p)?;
            if v.len() != flat.len() {
                return Err(invalid("opening length"));
            }
            parts.push(v);
        }
        let opened_flat = sum3(&parts, flat.len())?;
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
        let lin = dot(&chi, &beta.v);
        let product = |i: usize, x: &AuthShare, y: &AuthShare, eps: &[u64], del: &[u64]| {
            let (z, mac) = products[i];
            (beaver_share(id, &x.val, &y.val, z, eps, del), mac.add(ext_lincomb(del, &x.mac))
                .add(ext_lincomb(eps, &y.mac)).add(alpha.scale(dot(eps, del))))
        };
        let (sq, sq_mac) = product(0, &pend.mask_b, &pend.zc_y, &eps_b, &opened[0]);
        let zero = field::sub(lin, sq);
        let (n_x, nx_mac) = product(1, &tri[0].0, &tri[0].1, &opened[1], &opened[2]);
        let (n_u, nu_mac) = product(2, &tri[1].0, &tri[1].1, &opened[3], &opened[4]);
        let freivalds = grad_chk_v;

        let values = [zero, n_x, n_u, freivalds];
        let tags = [ext_lincomb(&chi, &beta.m).sub(sq_mac), nx_mac, nu_mac, grad_chk_m];
        let all = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-scalars", &fp_bytes(&values), false)?;
        let mut totals = [0u64; 4];
        for bytes in all {
            let row = fp_from(&bytes)?;
            if row.len() != 4 { return Err(invalid("ingest scalar count")); }
            mtr.extend_from_slice(&commit(&bytes));
            for (total, x) in totals.iter_mut().zip(row) { *total = field::add(*total, x); }
        }
        let mut challenge = challenge(&mtr);
        for (value, mac) in totals.into_iter().zip(tags) {
            sigma = sigma.add(Ext5::sample(&mut challenge).mul(mac.sub(alpha.scale(value))));
        }
        let all = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-verdict", &sigma.to_bytes(), false)?;
        let mut s_t = Ext5::ZERO;
        for bytes in &all { s_t = s_t.add(canonical_ext(bytes)?); }
        let mut reject = ingest_verdict(s_t, totals[0], totals[3], totals[1]);
        if reject.is_none() && totals[2] > DK as u64 * 255 * 255 { reject = Some(IngestReject::Inconsistent); }
        let rm = self.realms.get_mut(&realm).ok_or_else(|| invalid("unknown realm"))?;
        let prev_head = rm.chain_heads[id];
        if rm.state_head() != prev_head { return Err(invalid("live ingest head changed")); }
        let mut state_commit = prev_head;
        if reject.is_none() {
            rm.agg_u.add_assign(&u_claim);
            rm.agg_v.add_assign(&v_claim);
            rm.table.insert(eid, Rank1Episode { u: u_claim, v: v_claim });
            state_commit = rm.state_head();
            let next = self.mesh.state_heads(&mut self.rng, b"pm/ingest-heads", &state_commit)
                .and_then(|heads| if (0..3).all(|i| heads[i] != rm.chain_heads[i]) {
                    Ok(heads)
                } else { Err(invalid("unchanged ingest head")) });
            match next {
                Ok(heads) => { rm.chain_heads = heads; rm.last_revoke = None; }
                Err(error) => {
                    let pending = rm.table.remove(&eid).expect("inserted episode");
                    rm.agg_u.sub_assign(&pending.u);
                    rm.agg_v.sub_assign(&pending.v);
                    return Err(error);
                }
            }
        }
        let mut reply = W::default()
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
            .0;
        let context = head_context(&prev_head, &rm.chain_heads, &totals);
        let msg = head_digest(cmd::INGEST_COMMIT, realm, eid, id, &context, &reply);
        reply.extend_from_slice(&self.signing_key.sign(&msg).to_bytes());
        Ok(reply)
    }

    fn query_mask(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64()?;
        let rm = self.realm(realm)?;
        let b = rm.take_batch();
        let x = rm.auth(b, L_QX, DK)?;
        let reply = W::default().fps(&x.val).0;
        rm.pending_query = Some((b, x));
        Ok(reply)
    }

    /// Authenticated dot-product triples `[z_j] = [<x, y_j>]` with `B61Ext5` MACs and sacrifice.
    fn auth_dot_triples(
        mesh: &mut Mesh,
        rng: &mut OsEntropy,
        pcg: &CustodianPcg,
        pp: &PublicParams,
        b: u64,
        x: &AuthShare,
        x2: &AuthShare,
        ys: &[AuthShare],
        m_label_base: u64,
        domain: &[u8],
    ) -> io::Result<Option<(Vec<u64>, Vec<Ext5>)>> {
        let n = ys.len();
        let total = 2 * n;
        let id = mesh.id;
        let alpha = pcg.alpha_share();

        let ms: [AuthShare; 3] = [
            pcg.auth_vector(pp, b, m_label_base, total).map_err(pcg_err)?,
            pcg.auth_vector(pp, b, m_label_base + 1, total).map_err(pcg_err)?,
            pcg.auth_vector(pp, b, m_label_base + 2, total).map_err(pcg_err)?,
        ];
        let to_next = fp_bytes(&ms[mesh.next()].rep.prev);
        let to_prev = fp_bytes(&ms[mesh.prev()].rep.own);
        let (fn_b, fp_b) = mesh.exchange_directed(&to_next, &to_prev)?;
        let fn_v = fp_from(&fn_b)?;
        let fp_v = fp_from(&fp_b)?;
        if fn_v.len() != total || fn_v != fp_v {
            return Ok(None);
        }
        let m_full: Vec<u64> = (0..total).map(|k| field::add(field::add(ms[id].rep.own[k], ms[id].rep.prev[k]), fn_v[k])).collect();

        let mut own_pair = vec![0u64; total];
        let mut prev_pair = vec![0u64; total];
        let mut cross_me = vec![0u64; total];
        for (j, y) in ys.iter().enumerate() {
            let (op, pp_, cr) = pcg.dot_parts(&x.rep, &y.rep);
            own_pair[j] = op;
            prev_pair[j] = pp_;
            cross_me[j] = cr;
            let (op2, pp2, cr2) = pcg.dot_parts(&x2.rep, &y.rep);
            own_pair[n + j] = op2;
            prev_pair[n + j] = pp2;
            cross_me[n + j] = cr2;
        }
        let e_me: Vec<u64> = (0..total).map(|k| field::sub(cross_me[k], m_full[k])).collect();
        let e_all_b = mesh.commit_reveal(rng, domain, &fp_bytes(&e_me), false)?;
        let mut e_all = Vec::with_capacity(3);
        for eb in &e_all_b {
            let v = fp_from(eb)?;
            if v.len() != total {
                return Ok(None);
            }
            e_all.push(v);
        }

        let mut z_val = vec![0u64; total];
        let mut z_mac = vec![Ext5::ZERO; total];
        let prev_id = mesh.prev();
        for k in 0..total {
            let (v0, m0) = pcg.pair_known_auth(id, own_pair[k]);
            let (v1, m1) = pcg.pair_known_auth(prev_id, prev_pair[k]);
            let mut v = field::add(v0, v1);
            let mut m = m0.add(m1);
            for p in 0..3 {
                v = field::add(v, ms[p].val[k]);
                if id == 0 {
                    v = field::add(v, e_all[p][k]);
                }
                m = m.add(ms[p].mac[k]).add(alpha.scale(e_all[p][k]));
            }
            z_val[k] = v;
            z_mac[k] = m;
        }

        let mut tr = W::default().u64(b).0;
        tr.extend_from_slice(domain);
        for eb in &e_all_b {
            tr.extend_from_slice(&commit(eb));
        }
        let r_chal = field::sample_nonzero(&mut challenge(&tr));
        let d_len = x.val.len();
        let d_sh: Vec<u64> = (0..d_len).map(|k| field::sub(field::mul(r_chal, x.val[k]), x2.val[k])).collect();
        let d_mac: Vec<Ext5> = (0..d_len).map(|k| x.mac[k].scale(r_chal).sub(x2.mac[k])).collect();
        let d_all_b = mesh.commit_reveal(rng, b"pm/dot-d", &fp_bytes(&d_sh), false)?;
        let mut d_open = vec![0u64; d_len];
        for db in &d_all_b {
            let v = fp_from(db)?;
            if v.len() != d_len {
                return Ok(None);
            }
            for k in 0..d_len {
                d_open[k] = field::add(d_open[k], v[k]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&d_open)));
        let mut chi_mac = challenge(&tr);
        let mut sigma = mac_check_term(&mut chi_mac, alpha, &d_open, &d_mac);
        let mut chi_res = challenge(&tr);
        chi_res.absorb_u64(0x5AC);
        let mut c_val = 0u64;
        let mut c_mac = Ext5::ZERO;
        for j in 0..n {
            let w = field::sample(&mut chi_res);
            let dy_v = dot(&d_open, &ys[j].val);
            let dy_m = ext_lincomb(&d_open, &ys[j].mac);
            let rv = field::sub(field::sub(field::mul(r_chal, z_val[j]), z_val[n + j]), dy_v);
            let rm = z_mac[j].scale(r_chal).sub(z_mac[n + j]).sub(dy_m);
            c_val = field::add(c_val, field::mul(w, rv));
            c_mac = c_mac.add(rm.scale(w));
        }
        let c_all_b = mesh.commit_reveal(rng, b"pm/dot-c", &c_val.to_le_bytes(), false)?;
        let mut c_open = 0u64;
        for cb in &c_all_b {
            if cb.len() != 8 {
                return Ok(None);
            }
            c_open = field::add(c_open, field::decode_fp(cb)?);
        }
        if c_open != 0 {
            return Ok(None);
        }
        sigma = sigma.add(c_mac.sub(alpha.scale(c_open)));
        let sig_all = mesh.commit_reveal(rng, b"pm/dot-sig", &sigma.to_bytes(), false)?;
        if sig_all.iter().try_fold(Ext5::ZERO, |acc, v| canonical_ext(v).map(|s| acc.add(s)))? != Ext5::ZERO {
            return Ok(None);
        }
        z_val.truncate(n);
        z_mac.truncate(n);
        Ok(Some((z_val, z_mac)))
    }

    /// Authenticated elementwise Beaver triples `[c_k] = [a_k * b_k]` with `B61Ext5` MACs and sacrifice.
    fn auth_elem_triples(
        &mut self,
        pcg: &CustodianPcg,
        pp: &PublicParams,
        b: u64,
        len: usize,
    ) -> io::Result<Option<(AuthShare, AuthShare, Vec<u64>, Vec<Ext5>)>> {
        let total = 2 * len;
        let id = self.mesh.id;
        let alpha = pcg.alpha_share();
        let a1 = pcg.auth_vector(pp, b, L_MUL_A, len).map_err(pcg_err)?;
        let a2 = pcg.auth_vector(pp, b, L_MUL_A2, len).map_err(pcg_err)?;
        let bv = pcg.auth_vector(pp, b, L_MUL_B, len).map_err(pcg_err)?;
        let ms: [AuthShare; 3] = [
            pcg.auth_vector(pp, b, L_MUL_M, total).map_err(pcg_err)?,
            pcg.auth_vector(pp, b, L_MUL_M + 1, total).map_err(pcg_err)?,
            pcg.auth_vector(pp, b, L_MUL_M + 2, total).map_err(pcg_err)?,
        ];
        let to_next = fp_bytes(&ms[self.mesh.next()].rep.prev);
        let to_prev = fp_bytes(&ms[self.mesh.prev()].rep.own);
        let (fn_b, fp_b) = self.mesh.exchange_directed(&to_next, &to_prev)?;
        let fn_v = fp_from(&fn_b)?;
        let fp_v = fp_from(&fp_b)?;
        if fn_v.len() != total || fn_v != fp_v {
            return Ok(None);
        }
        let m_full: Vec<u64> = (0..total).map(|k| field::add(field::add(ms[id].rep.own[k], ms[id].rep.prev[k]), fn_v[k])).collect();

        let mut own_p = vec![0u64; total];
        let mut prev_p = vec![0u64; total];
        let mut cross = vec![0u64; total];
        for k in 0..len {
            own_p[k] = field::mul(a1.rep.own[k], bv.rep.own[k]);
            prev_p[k] = field::mul(a1.rep.prev[k], bv.rep.prev[k]);
            cross[k] = field::add(field::mul(a1.rep.prev[k], bv.rep.own[k]), field::mul(a1.rep.own[k], bv.rep.prev[k]));
            own_p[len + k] = field::mul(a2.rep.own[k], bv.rep.own[k]);
            prev_p[len + k] = field::mul(a2.rep.prev[k], bv.rep.prev[k]);
            cross[len + k] = field::add(field::mul(a2.rep.prev[k], bv.rep.own[k]), field::mul(a2.rep.own[k], bv.rep.prev[k]));
        }
        let e_me: Vec<u64> = (0..total).map(|k| field::sub(cross[k], m_full[k])).collect();
        let e_all_b = self.mesh.commit_reveal(&mut self.rng, b"pm/mul-e", &fp_bytes(&e_me), false)?;
        let mut e_all = Vec::with_capacity(3);
        for eb in &e_all_b {
            let v = fp_from(eb)?;
            if v.len() != total {
                return Ok(None);
            }
            e_all.push(v);
        }
        let mut c_val = vec![0u64; total];
        let mut c_mac = vec![Ext5::ZERO; total];
        let prev_id = self.mesh.prev();
        for k in 0..total {
            let (v0, m0) = pcg.pair_known_auth(id, own_p[k]);
            let (v1, m1) = pcg.pair_known_auth(prev_id, prev_p[k]);
            let mut v = field::add(v0, v1);
            let mut m = m0.add(m1);
            for p in 0..3 {
                v = field::add(v, ms[p].val[k]);
                if id == 0 {
                    v = field::add(v, e_all[p][k]);
                }
                m = m.add(ms[p].mac[k]).add(alpha.scale(e_all[p][k]));
            }
            c_val[k] = v;
            c_mac[k] = m;
        }
        let mut tr = W::default().u64(b).0;
        for eb in &e_all_b {
            tr.extend_from_slice(&commit(eb));
        }
        let r_chal = field::sample_nonzero(&mut challenge(&tr));
        let d_sh: Vec<u64> = (0..len).map(|k| field::sub(field::mul(r_chal, a1.val[k]), a2.val[k])).collect();
        let d_mac: Vec<Ext5> = (0..len).map(|k| a1.mac[k].scale(r_chal).sub(a2.mac[k])).collect();
        let d_all_b = self.mesh.commit_reveal(&mut self.rng, b"pm/mul-d", &fp_bytes(&d_sh), false)?;
        let mut d_open = vec![0u64; len];
        for db in &d_all_b {
            let v = fp_from(db)?;
            if v.len() != len {
                return Ok(None);
            }
            for k in 0..len {
                d_open[k] = field::add(d_open[k], v[k]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&d_open)));
        let mut chi_mac = challenge(&tr);
        let mut sigma = mac_check_term(&mut chi_mac, alpha, &d_open, &d_mac);
        let mut chi_res = challenge(&tr);
        chi_res.absorb_u64(0xE1E);
        let mut chk_v = 0u64;
        let mut chk_m = Ext5::ZERO;
        for k in 0..len {
            let w = field::sample(&mut chi_res);
            let rv = field::sub(field::sub(field::mul(r_chal, c_val[k]), c_val[len + k]), field::mul(d_open[k], bv.val[k]));
            let rm = c_mac[k].scale(r_chal).sub(c_mac[len + k]).sub(bv.mac[k].scale(d_open[k]));
            chk_v = field::add(chk_v, field::mul(w, rv));
            chk_m = chk_m.add(rm.scale(w));
        }
        let c_all_b = self.mesh.commit_reveal(&mut self.rng, b"pm/mul-c", &chk_v.to_le_bytes(), false)?;
        let mut c_open = 0u64;
        for cb in &c_all_b {
            if cb.len() != 8 {
                return Ok(None);
            }
            let value = field::decode_fp(cb)?;
            c_open = field::add(c_open, value);
        }
        if c_open != 0 {
            return Ok(None);
        }
        sigma = sigma.add(chk_m.sub(alpha.scale(c_open)));
        let sig_all = self.mesh.commit_reveal(&mut self.rng, b"pm/mul-sig", &sigma.to_bytes(), false)?;
        if sum_canonical_ext(&sig_all)? != Ext5::ZERO {
            return Ok(None);
        }
        c_val.truncate(len);
        c_mac.truncate(len);
        Ok(Some((a1, bv, c_val, c_mac)))
    }

    fn query(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64()?;
        let eps = r.fps()?;
        let n_cands = r.u64()? as usize;
        if !(1..=64).contains(&n_cands) { return Err(invalid("candidate count")); }
        let cands: Vec<Vec<u64>> = (0..n_cands).map(|_| r.fps()).collect::<io::Result<_>>()?;
        if eps.len() != DK || n_cands == 0 || n_cands > 64 || cands.iter().any(|c| c.len() != DK) {
            return Err(invalid("query payload"));
        }
        let id = self.mesh.id;
        let mut rm = self.realms.remove(&realm).ok_or_else(|| invalid("unknown realm"))?;
        let (b, xq) = rm.pending_query.take().ok_or_else(|| invalid("no query mask"))?;
        let alpha = rm.pcg.alpha_share();
        let out_mask = rm.pcg.auth_vector(&rm.pp, b, L_QOUT, n_cands).map_err(pcg_err)?;
        let eids: Vec<u64> = rm.table.keys().copied().collect();
        let num_e = eids.len();

        if num_e == 0 {
            rm.pcg.puncture(b);
            self.realms.insert(realm, rm);
            // Score is 0 for all candidates; open [0 + out_mask] cleanly.
            let u_all_b = self.mesh.commit_reveal(&mut self.rng, b"pm/q-u0", &fp_bytes(&out_mask.val), false)?;
            let mut u_open = vec![0u64; n_cands];
            for ub in &u_all_b {
                let v = fp_from(ub)?;
                if v.len() != n_cands { return Err(invalid("query output mask length")); }
                for j in 0..n_cands {
                    u_open[j] = field::add(u_open[j], v[j]);
                }
            }
            return Ok(W::default().u8(1).fps(&u_open).fps(&out_mask.rep.own).fps(&out_mask.rep.prev).0);
        }

        // Step 1: Authenticated dot products [b_e] = <[V_e], [q]> for each active episode e.
        let xq2 = rm.pcg.auth_vector(&rm.pp, b, L_QX2, DK).map_err(pcg_err)?;
        let mut ys = Vec::with_capacity(num_e);
        let mut del_sh = Vec::with_capacity(num_e * DK);
        let mut del_macs = Vec::with_capacity(num_e);
        // Also compute local [a_{e,j}] = <c_j, [U_e]>.
        let mut a_val = Vec::with_capacity(num_e * n_cands);
        let mut a_mac = Vec::with_capacity(num_e * n_cands);
        for (ei, &eid) in eids.iter().enumerate() {
            let ep = &rm.table[&eid];
            let y = rm.pcg.auth_vector(&rm.pp, b, L_QY + ei as u64, DK).map_err(pcg_err)?;
            del_sh.extend((0..DK).map(|k| field::sub(ep.v.v[k], y.val[k])));
            del_macs.push((0..DK).map(|k| ep.v.m[k].sub(y.mac[k])).collect::<Vec<_>>());
            ys.push(y);
            for c in &cands {
                a_val.push(dot(c, &ep.u.v));
                a_mac.push(ext_lincomb(c, &ep.u.m));
            }
        }
        let z_res = Self::auth_dot_triples(&mut self.mesh, &mut self.rng, &rm.pcg, &rm.pp, b, &xq, &xq2, &ys, L_QM, b"pm/q-dot")?;
        let Some((z_val, z_mac)) = z_res else {
            rm.pcg.puncture(b);
            self.realms.insert(realm, rm);
            return Ok(W::default().u8(0).0);
        };
        let mul_res = self.auth_elem_triples(&rm.pcg, &rm.pp, b, num_e * n_cands)?;
        rm.pcg.puncture(b);
        self.realms.insert(realm, rm);
        let Some((ta, tb, tc_val, tc_mac)) = mul_res else {
            return Ok(W::default().u8(0).0);
        };

        // Open delta_e = V_e - y_e and MAC-check.
        let del_all = self.mesh.commit_reveal(&mut self.rng, b"pm/q-del", &fp_bytes(&del_sh), false)?;
        let mut delta = vec![0u64; num_e * DK];
        for db in &del_all {
            let v = fp_from(db)?;
            if v.len() != num_e * DK {
                return Ok(W::default().u8(0).0);
            }
            for k in 0..delta.len() {
                delta[k] = field::add(delta[k], v[k]);
            }
        }
        let mut tr = W::default().u64(realm).u64(b).0;
        tr.extend_from_slice(b"hfhss/plastic-memory/query/v2");
        tr.extend_from_slice(&commit(&fp_bytes(&eps)));
        tr.extend_from_slice(&commit(&fp_bytes(&delta)));
        let mut chi = challenge(&tr);
        let mut sigma = Ext5::ZERO;
        for ei in 0..num_e {
            sigma = sigma.add(mac_check_term(&mut chi, alpha, &delta[ei * DK..(ei + 1) * DK], &del_macs[ei]));
        }

        // Assemble authenticated [b_e] = <[V_e], [q]>.
        let mut b_val = Vec::with_capacity(num_e);
        let mut b_mac = Vec::with_capacity(num_e);
        for ei in 0..num_e {
            let de = &delta[ei * DK..(ei + 1) * DK];
            let ed = dot(&eps, de);
            let mut bv = field::add(field::add(z_val[ei], dot(&xq.val, de)), dot(&eps, &ys[ei].val));
            if id == 0 {
                bv = field::add(bv, ed);
            }
            let bm = z_mac[ei]
                .add(ext_lincomb(de, &xq.mac))
                .add(ext_lincomb(&eps, &ys[ei].mac))
                .add(alpha.scale(ed));
            b_val.push(bv);
            b_mac.push(bm);
        }

        // Step 2: Authenticated products [a_{e,j}] * [b_e] summed over e -> [score_j].
        let prod_len = num_e * n_cands;
        let mut op_ab = Vec::with_capacity(2 * prod_len);
        let mut op_ab_m = Vec::with_capacity(2 * prod_len);
        for ei in 0..num_e {
            for j in 0..n_cands {
                let idx = ei * n_cands + j;
                op_ab.push(field::sub(a_val[idx], ta.val[idx]));
                op_ab_m.push(a_mac[idx].sub(ta.mac[idx]));
            }
        }
        for ei in 0..num_e {
            for j in 0..n_cands {
                let idx = ei * n_cands + j;
                op_ab.push(field::sub(b_val[ei], tb.val[idx]));
                op_ab_m.push(b_mac[ei].sub(tb.mac[idx]));
            }
        }
        let ab_all = self.mesh.commit_reveal(&mut self.rng, b"pm/q-ab", &fp_bytes(&op_ab), false)?;
        let mut ab_open = vec![0u64; 2 * prod_len];
        for ab in &ab_all {
            let v = fp_from(ab)?;
            if v.len() != 2 * prod_len {
                return Ok(W::default().u8(0).0);
            }
            for k in 0..ab_open.len() {
                ab_open[k] = field::add(ab_open[k], v[k]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&ab_open)));
        let mut chi_ab = challenge(&tr);
        chi_ab.absorb_u64(0xAB);
        sigma = sigma.add(mac_check_term(&mut chi_ab, alpha, &ab_open, &op_ab_m));

        let mut sc_val = vec![0u64; n_cands];
        let mut sc_mac = vec![Ext5::ZERO; n_cands];
        for ei in 0..num_e {
            for j in 0..n_cands {
                let idx = ei * n_cands + j;
                let ea = ab_open[idx];
                let eb = ab_open[prod_len + idx];
                let eab = field::mul(ea, eb);
                let mut pv = field::add(field::add(tc_val[idx], field::mul(ea, tb.val[idx])), field::mul(eb, ta.val[idx]));
                if id == 0 {
                    pv = field::add(pv, eab);
                }
                let pm = tc_mac[idx]
                    .add(tb.mac[idx].scale(ea))
                    .add(ta.mac[idx].scale(eb))
                    .add(alpha.scale(eab));
                sc_val[j] = field::add(sc_val[j], pv);
                sc_mac[j] = sc_mac[j].add(pm);
            }
        }

        // Step 3: Masked opening [u_j] = [score_j] + [out_mask_j], custodian SPDZ MAC check, replicated mask to owner.
        let u_sh: Vec<u64> = (0..n_cands).map(|j| field::add(sc_val[j], out_mask.val[j])).collect();
        let u_mac: Vec<Ext5> = (0..n_cands).map(|j| sc_mac[j].add(out_mask.mac[j])).collect();
        let u_all = self.mesh.commit_reveal(&mut self.rng, b"pm/q-u", &fp_bytes(&u_sh), false)?;
        let mut u_open = vec![0u64; n_cands];
        for ub in &u_all {
            let v = fp_from(ub)?;
            if v.len() != n_cands {
                return Ok(W::default().u8(0).0);
            }
            for j in 0..n_cands {
                u_open[j] = field::add(u_open[j], v[j]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&u_open)));
        let mut chi_u = challenge(&tr);
        chi_u.absorb_u64(0x0001_0002);
        sigma = sigma.add(mac_check_term(&mut chi_u, alpha, &u_open, &u_mac));
        let rev = self.mesh.commit_reveal(&mut self.rng, b"pm/q-sig", &sigma.to_bytes(), self.fault == Fault::RushingForgery)?;
        if sum_canonical_ext(&rev)? != Ext5::ZERO {
            return Ok(W::default().u8(0).0);
        }
        if self.fault == Fault::TamperQueryScore && !u_open.is_empty() {
            u_open[0] = field::add(u_open[0], 1);
        }
        Ok(W::default().u8(1).fps(&u_open).fps(&out_mask.rep.own).fps(&out_mask.rep.prev).0)
    }

    fn revoke(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, target) = (r.u64()?, r.u64()?);
        let rm = self.realm(realm)?;
        if let Some((last_target, response)) = &rm.last_revoke {
            if *last_target == target {
                return Ok(response.clone());
            }
        }
        if !rm.table.contains_key(&target) {
            return Ok(vec![0]);
        }
        let prev_commits = rm.chain_heads;
        let prev_c_i = rm.state_head();
        if prev_commits[self.mesh.id] != prev_c_i { return Err(invalid("live revoke head changed")); }

        let own = Zeroizing::new(self.rng.seed32());
        let prev = Zeroizing::new(self.mesh.pair_seed_round(&own)?);
        let refresh = |seed: &Seed, plane: u8, episode: Option<u64>, k: usize| -> AVec {
            let mut h = TurboShake256::new(ds::REFRESH);
            h.absorb(seed).absorb(b"hfhss/plastic-memory/refresh/v3").absorb(&[plane, u8::from(episode.is_some())]);
            if let Some(id) = episode { h.absorb_u64(id); }
            AVec { v: (0..k).map(|_| field::sample(&mut h)).collect(), m: (0..k).map(|_| Ext5::sample(&mut h)).collect() }
        };
        let zero_share = |plane, episode| refresh(&own, plane, episode, DK).sub(&refresh(&prev, plane, episode, DK));

        let mut rm = self.realms.remove(&realm).ok_or_else(|| invalid("unknown realm"))?;
        let tgt = rm.table.remove(&target).expect("checked");
        let agg_u_old = rm.agg_u.clone();
        let agg_v_old = rm.agg_v.clone();
        let table_old = rm.table.clone();

        let attempt = (|| -> io::Result<(bool, Vec<u8>)> {
            let rho_au = zero_share(0, None);
            let rho_av = zero_share(1, None);
            if self.fault != Fault::LazyRevocation {
                rm.agg_u.sub_assign(&tgt.u);
                rm.agg_v.sub_assign(&tgt.v);
            }
            rm.agg_u.add_assign(&rho_au);
            rm.agg_v.add_assign(&rho_av);
            let mut rho_tab = Vec::new();
            for (e, ep) in rm.table.iter_mut() {
                let ru = zero_share(0, Some(*e));
                let rv = zero_share(1, Some(*e));
                ep.u.add_assign(&ru);
                ep.v.add_assign(&rv);
                rho_tab.push((ru, rv));
            }
            if self.fault == Fault::StaleReplay {
                rm.agg_u = agg_u_old.clone();
                rm.agg_v = agg_v_old.clone();
                rm.table = table_old.clone();
            }

            let (mut val_delta, mut mac_delta): (Vec<u64>, Vec<Ext5>) = if self.fault == Fault::Honest {
                let mut v = Vec::with_capacity(2 * DK * (1 + rm.table.len()));
                let mut m = Vec::with_capacity(v.capacity());
                for k in 0..DK {
                    v.push(field::add(field::sub(rm.agg_u.v[k], agg_u_old.v[k]), tgt.u.v[k]));
                    m.push(rm.agg_u.m[k].sub(agg_u_old.m[k]).add(tgt.u.m[k]));
                }
                for k in 0..DK {
                    v.push(field::add(field::sub(rm.agg_v.v[k], agg_v_old.v[k]), tgt.v.v[k]));
                    m.push(rm.agg_v.m[k].sub(agg_v_old.m[k]).add(tgt.v.m[k]));
                }
                for (e, cur) in &rm.table {
                    let old = &table_old[e];
                    v.extend((0..DK).map(|k| field::sub(cur.u.v[k], old.u.v[k])));
                    m.extend((0..DK).map(|k| cur.u.m[k].sub(old.u.m[k])));
                    v.extend((0..DK).map(|k| field::sub(cur.v.v[k], old.v.v[k])));
                    m.extend((0..DK).map(|k| cur.v.m[k].sub(old.v.m[k])));
                }
                (v, m)
            } else {
                let mut v = rho_au.v.clone();
                let mut m = rho_au.m.clone();
                v.extend_from_slice(&rho_av.v);
                m.extend_from_slice(&rho_av.m);
                for (ru, rv) in rho_tab {
                    v.extend_from_slice(&ru.v);
                    m.extend_from_slice(&ru.m);
                    v.extend_from_slice(&rv.v);
                    m.extend_from_slice(&rv.m);
                }
                (v, m)
            };

            // Refresh randomizes the local aggregate and table independently. Their
            // authenticated difference must still reconstruct to zero on both planes.
            let mut diff_u = rm.agg_u.clone();
            let mut diff_v = rm.agg_v.clone();
            for ep in rm.table.values() {
                diff_u.sub_assign(&ep.u);
                diff_v.sub_assign(&ep.v);
            }
            for diff in [&diff_u, &diff_v] {
                val_delta.extend_from_slice(&diff.v);
                mac_delta.extend_from_slice(&diff.m);
            }

            let c_i = rm.state_head();
            let commits = self.mesh.state_heads(&mut self.rng, b"pm/revoke-c", &c_i)?;
            let mut ptr = W::default().u64(realm).u64(target).0;
            ptr.extend_from_slice(b"hfhss/plastic-memory/erasure/v3");
            for head in prev_commits.iter().chain(&commits) {
                ptr.extend_from_slice(head);
            }
            let mut chi = challenge(&ptr);
            let pi_val = fingerprint(&mut chi, &val_delta);
            let pi_mac = fingerprint_ext(&mut chi, &mac_delta);

            // Live-state SPDZ MAC check over (agg_u, agg_v, table) under fresh B61Ext5 mask [r].
            let b = rm.take_batch();
            let mask = rm.auth(b, L_STATE_MASK, 5)?;
            rm.pcg.puncture(b);
            let alpha = rm.pcg.alpha_share();
            let mut ch = challenge(&ptr);
            ch.absorb_u64(0x5747);
            let mut y = Ext5(mask.val.clone().try_into().unwrap());
            let mut mac = (0..5).fold(Ext5::ZERO, |a, j| a.add(x_pow(j).mul(mask.mac[j])));
            for vec in [&rm.agg_u, &rm.agg_v].into_iter().chain(rm.table.values().flat_map(|ep| [&ep.u, &ep.v])) {
                for k in 0..vec.v.len() {
                    let c = Ext5::sample(&mut ch);
                    y = y.add(c.scale(vec.v[k]));
                    mac = mac.add(c.mul(vec.m[k]));
                }
            }
            let mut trip = Vec::with_capacity(120);
            trip.extend_from_slice(&pi_val.to_bytes());
            trip.extend_from_slice(&pi_mac.to_bytes());
            trip.extend_from_slice(&y.to_bytes());
            let trip_all = self.mesh.commit_reveal(&mut self.rng, b"pm/revoke-trip", &trip, self.fault == Fault::RushingForgery)?;
            let mut pi = [[Ext5::ZERO; 4]; 3];
            let mut y_all = Ext5::ZERO;
            for j in 0..3 {
                if trip_all[j].len() != 120 {
                    return Err(invalid("revoke trip len"));
                }
                pi[j][0] = canonical_ext(&trip_all[j][0..40])?;
                pi[j][1] = canonical_ext(&trip_all[j][40..80])?;
                pi[j][2] = canonical_ext(&trip_all[j][80..120])?;
                y_all = y_all.add(pi[j][2]);
            }
            let sigma = mac.sub(alpha.mul(y_all));
            let rev = self.mesh.commit_reveal(&mut self.rng, b"pm/revoke-sig", &sigma.to_bytes(), self.fault == Fault::RushingForgery)?;
            for j in 0..3 {
                if rev[j].len() != 40 {
                    return Err(invalid("revoke sig len"));
                }
                pi[j][3] = canonical_ext(&rev[j])?;
            }
            let ok = distinct_heads(&prev_commits) && distinct_heads(&commits)
                && (0..3).all(|i| prev_commits[i] != commits[i]) && y_all != Ext5::ZERO
                && pi[0][3].add(pi[1][3]).add(pi[2][3]) == Ext5::ZERO
                && pi[0][0].add(pi[1][0]).add(pi[2][0]) == Ext5::ZERO
                && pi[0][1].add(pi[1][1]).add(pi[2][1]) == Ext5::ZERO;
            let all_tags: [[u8; 32]; 3] =
                std::array::from_fn(|j| erasure_transcript_tag(j, realm, target, &prev_commits, &commits, &pi));
            let tag_i = all_tags[self.mesh.id];
            let core_bytes = encode_erasure_core(realm, target, &commits, &pi, &all_tags);
            let attest_digest = erasure_attestation_digest(realm, target, &prev_commits, &commits, &core_bytes);
            let pk_i = self.verifying_key_bytes();
            // Honest custodians refuse to sign a failed revocation check.
            let sig_i: [u8; 64] = if ok {
                self.signing_key.sign(&attest_digest).to_bytes()
            } else {
                [0u8; 64]
            };
            let response = W::default()
                .u8(ok as u8)
                .bytes(&prev_c_i)
                .bytes(&c_i)
                .bytes(&pi[self.mesh.id][0].to_bytes())
                .bytes(&pi[self.mesh.id][1].to_bytes())
                .bytes(&pi[self.mesh.id][2].to_bytes())
                .bytes(&pi[self.mesh.id][3].to_bytes())
                .bytes(&tag_i)
                .bytes(&pk_i)
                .bytes(&sig_i)
                .0;
            if ok { rm.chain_heads = commits; }
            Ok((ok, response))
        })();
        if let Ok((true, response)) = &attempt {
            rm.last_revoke = Some((target, response.clone()));
        } else {
            // Restore the signed state after either a rejected check or a malformed peer message.
            // Preprocessing consumed by this attempt stays punctured.
            rm.agg_u = agg_u_old;
            rm.agg_v = agg_v_old;
            rm.table = table_old;
            rm.table.insert(target, tgt);
        }
        self.realms.insert(realm, rm);
        attempt.map(|(_, response)| response)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReferenceStep {
    pub y: Vec<i64>,
    pub loss2: i64,
    pub grad_u: Vec<i64>,
    pub grad_v: Vec<i64>,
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

/// Compact ingest payload: offset-binary planes plus rank-1 `(u, v)` factors (`2 DK` elements, zero `DK^2` dense blowup).
#[derive(Clone, Debug)]
pub struct IngestPayload {
    pub beta: Vec<u64>,
    pub u: Vec<u64>,
    pub v: Vec<u64>,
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
    pub fn honest(x: &[i64], t: &[i64]) -> Self {
        let s = reference_step(x, t);
        Self {
            beta: planes(x, t),
            u: s.u.into_iter().map(field::from_i64).collect(),
            v: s.v.into_iter().map(field::from_i64).collect(),
        }
    }
}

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
    pub custodian_ok: [bool; 3],
}

pub struct PlasticOwner {
    pub links: Vec<Link>,
    custodian_pks: [[u8; 32]; 3],
    realm_commits: HashMap<u64, [[u8; 32]; 3]>,
}

fn revoke_field<const N: usize>(input: &mut &[u8]) -> io::Result<[u8; N]> {
    let (len, rest) = input.split_at_checked(8).ok_or_else(|| invalid("missing revocation field"))?;
    if u64::from_le_bytes(len.try_into().unwrap()) != N as u64 {
        return Err(invalid("unexpected revocation field size"));
    }
    let (field, rest) = rest.split_at_checked(N).ok_or_else(|| invalid("truncated revocation field"))?;
    *input = rest;
    Ok(field.try_into().unwrap())
}

impl PlasticOwner {
    pub fn connect(dir: &Path) -> io::Result<Self> {
        Ok(Self {
            links: (0..3).map(|i| Link::new(connect_retry(&dir.join(format!("pm-owner{i}.sock"))))).collect(),
            custodian_pks: [[0u8; 32]; 3],
            realm_commits: HashMap::new(),
        })
    }

    /// Authenticate the first genesis response against an externally provisioned committee.
    pub fn connect_pinned(dir: &Path, keys: [[u8; 32]; 3]) -> io::Result<Self> {
        if !distinct_heads(&keys) { return Err(invalid("invalid committee")); }
        let mut owner = Self::connect(dir)?;
        owner.custodian_pks = keys;
        Ok(owner)
    }

    /// Ed25519 verifying keys reported by the 3 custodians on setup.
    pub fn custodian_pks(&self) -> [[u8; 32]; 3] {
        self.custodian_pks
    }

    /// Latest tracked state commitments for `realm` (chained across setup, ingests, and revocations).
    pub fn realm_state_commits(&self, realm: u64) -> Option<[[u8; 32]; 3]> {
        self.realm_commits.get(&realm).copied()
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
        let mut seed_bytes = 0u64;
        let mut keys = self.custodian_pks;
        let mut init_commits = [[0u8; 32]; 3];
        for (i, rep) in r.iter().enumerate() {
            if rep.len() != 152 || rep[8..16] != 32u64.to_le_bytes() || rep[48..56] != 32u64.to_le_bytes() {
                return Err(invalid("signed setup framing"));
            }
            let mut rr = R::new(rep);
            let sb = rr.u64()?;
            if i == 0 {
                seed_bytes = sb;
            }
            let pk: [u8; 32] = rr.bytes()?.try_into().map_err(|_| invalid("custodian_pk"))?;
            let ic: [u8; 32] = rr.bytes()?.try_into().map_err(|_| invalid("init_commit"))?;
            if keys[i] == [0u8; 32] {
                keys[i] = pk;
            } else if self.custodian_pks[i] != pk {
                return Err(invalid("custodian pubkey changed across realms"));
            }
            init_commits[i] = ic;
        }
        if !distinct_heads(&init_commits) || !distinct_heads(&keys) { return Err(invalid("invalid genesis heads or keys")); }
        let context = head_context(&[0; 32], &init_commits, &[]);
        for (i, reply) in r.iter().enumerate() {
            verify_head(reply, &keys[i], cmd::SETUP, realm, 0, i, &context)?;
        }
        self.custodian_pks = keys;
        self.realm_commits.insert(realm, init_commits);
        Ok(seed_bytes)
    }

    pub fn ingest(&mut self, realm: u64, eid: u64, payload: &IngestPayload) -> io::Result<IngestOutcome> {
        assert_eq!(payload.u.len(), DK);
        assert_eq!(payload.v.len(), DK);
        assert_eq!(payload.beta.len(), NBITS);
        let prev = *self.realm_commits.get(&realm).ok_or_else(|| invalid("unknown realm head"))?;
        let r = self.broadcast(W::default().u8(cmd::INGEST_MASK).u64(realm).u64(eid).0)?;
        let mut rs: Vec<R> = r.iter().map(|b| R::new(b)).collect();
        let mu: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        let mv: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        let mb: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        let mask_u = sum3(&mu, DK)?;
        let mask_v = sum3(&mv, DK)?;
        let mask_b = sum3(&mb, NBITS)?;
        let eps_u: Vec<u64> = payload.u.iter().zip(&mask_u).map(|(v, m)| field::sub(*v, *m)).collect();
        let eps_v: Vec<u64> = payload.v.iter().zip(&mask_v).map(|(v, m)| field::sub(*v, *m)).collect();
        let eps_b: Vec<u64> = payload.beta.iter().zip(&mask_b).map(|(v, m)| field::sub(*v, *m)).collect();
        let r = self.broadcast(
            W::default()
                .u8(cmd::INGEST_COMMIT)
                .u64(realm)
                .u64(eid)
                .fps(&eps_u)
                .fps(&eps_v)
                .fps(&eps_b)
                .0,
        )?;
        let mut parts = Vec::with_capacity(3);
        let (mut batch, mut eps_commit) = (0u64, [0u8; 32]);
        for (i, rep) in r.iter().enumerate() {
            if rep.len() != 273 || [(9,32), (49,32), (89,32), (129,40)].iter()
                .any(|&(i,n)| rep[i..i+8] != u64::to_le_bytes(n)) { return Err(invalid("signed ingest framing")); }
            let mut rr = R::new(rep);
            let reject = IngestReject::from_code(rr.u8()?).ok_or_else(|| invalid("reject code"))?;
            let b = rr.u64()?;
            let ec: [u8; 32] = rr.bytes()?.try_into().map_err(|_| invalid("eps_commit"))?;
            if i == 0 {
                batch = b;
                eps_commit = ec;
            } else if b != batch || ec != eps_commit {
                return Err(invalid("inconsistent receipt header"));
            }
            parts.push(UpdatePart {
                seed: rr.bytes()?.try_into().map_err(|_| invalid("seed"))?,
                state_commit: rr.bytes()?.try_into().map_err(|_| invalid("state_commit"))?,
                sigma: canonical_ext(rr.bytes()?)?,
                zero: rr.u64()?,
                n_x: rr.u64()?,
                n_u: rr.u64()?,
                freivalds: rr.u64()?,
                reject,
            });
        }
        let receipt = EpisodeUpdateReceipt { realm, episode: eid, batch, eps_commit, parts: parts.try_into().unwrap() };
        if receipt.parts.iter().any(|p| [p.zero, p.n_x, p.n_u, p.freivalds].iter().any(|&v| v >= P61)) {
            return Err(invalid("noncanonical ingest scalar"));
        }
        let (_, zero, fr, nx, nu) = receipt.totals();
        let heads = receipt.parts.each_ref().map(|part| part.state_commit);
        for (i, reply) in r.iter().enumerate() {
            let context = head_context(&prev[i], &heads, &[zero, nx, nu, fr]);
            verify_head(reply, &self.custodian_pks[i], cmd::INGEST_COMMIT, realm, eid, i, &context)?;
        }
        let verdict = receipt.verify();
        if verdict.is_ok() {
            if !distinct_heads(&heads) || (0..3).any(|i| heads[i] == prev[i]) { return Err(invalid("invalid ingest transition")); }
            self.realm_commits.insert(realm, heads);
        }
        let dcbor_bytes = receipt.to_dcbor().len();
        Ok(IngestOutcome { receipt, verdict, dcbor_bytes })
    }

    /// Returns authenticated scores `STEP_DEN * c_j^T (I + dW) q`, or `None` on MAC/replicated-mask rejection.
    pub fn query(&mut self, realm: u64, q: &[i64], cands: &[Vec<i64>]) -> io::Result<Option<Vec<Score>>> {
        assert_eq!(q.len(), DK);
        let r = self.broadcast(W::default().u8(cmd::QUERY_MASK).u64(realm).0)?;
        let ps: Vec<Vec<u64>> = r.iter().map(|b| R::new(b).fps()).collect::<io::Result<_>>()?;
        let xq = sum3(&ps, DK)?;
        let eps: Vec<u64> = q.iter().zip(&xq).map(|(v, m)| field::sub(field::from_i64(*v), *m)).collect();
        let mut msg = W::default().u8(cmd::QUERY).u64(realm).fps(&eps).u64(cands.len() as u64);
        for c in cands {
            assert_eq!(c.len(), DK);
            let cf: Vec<u64> = c.iter().map(|v| field::from_i64(*v)).collect();
            msg = msg.fps(&cf);
        }
        let r = self.broadcast(msg.0)?;
        let mut rs: Vec<R> = r.iter().map(|b| R::new(b)).collect();
        for reader in &mut rs { if reader.u8()? == 0 { return Ok(None); } }
        let us: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        let r_own: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        let r_prev: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        let n = cands.len();
        if us[0].len() != n || us[0] != us[1] || us[1] != us[2] {
            return Ok(None);
        }
        if r_own[0] != r_prev[1] || r_own[1] != r_prev[2] || r_own[2] != r_prev[0] {
            return Ok(None);
        }
        let mut out = Vec::with_capacity(n);
        for (j, c) in cands.iter().enumerate() {
            let mask_j = field::add(field::add(r_own[0][j], r_own[1][j]), r_own[2][j]);
            let mem = field::to_centered(field::sub(us[0][j], mask_j));
            let base = STEP_DEN as i64 * c.iter().zip(q).map(|(a, b)| a * b).sum::<i64>();
            out.push(Score { base, memory: mem });
        }
        Ok(Some(out))
    }

    pub fn revoke_episode(&mut self, realm: u64, target: u64) -> io::Result<RevokeOutcome> {
        let prior = self.realm_state_commits(realm).ok_or_else(|| invalid("unknown realm chain head"))?;
        let r = self.broadcast(W::default().u8(cmd::REVOKE).u64(realm).u64(target).0)?;
        let mut custodian_ok = [false; 3];
        let mut prev_commits = [[0u8; 32]; 3];
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut transcript_tags = [[0u8; 32]; 3];
        let mut custodian_pks = [[0u8; 32]; 3];
        let mut signatures = [[0u8; 64]; 3];
        for (i, rep) in r.iter().enumerate() {
            let (&status, mut fields) = rep.split_first().ok_or_else(|| invalid("missing revoke status"))?;
            if status == 0 && fields.is_empty() { return Err(invalid("unknown episode")); }
            if status > 1 { return Err(invalid("invalid revoke status")); }
            custodian_ok[i] = status == 1;
            prev_commits[i] = revoke_field(&mut fields)?;
            commits[i] = revoke_field(&mut fields)?;
            for element in &mut pi[i] {
                let raw: [u8; 40] = revoke_field(&mut fields)?;
                *element = Ext5::from_bytes(&raw)?;
            }
            transcript_tags[i] = revoke_field(&mut fields)?;
            custodian_pks[i] = revoke_field(&mut fields)?;
            signatures[i] = revoke_field(&mut fields)?;
            if !fields.is_empty() { return Err(invalid("trailing revocation data")); }
        }
        let receipt = ErasureReceipt { realm, target, prev_commits, commits, pi, transcript_tags, custodian_pks, signatures };
        if custodian_ok.iter().all(|&b| b) {
            receipt.verify(&self.custodian_pks, &prior).map_err(|why| invalid(&format!("invalid revocation: {why:?}")))?;
            self.realm_commits.insert(realm, commits);
        }
        Ok(RevokeOutcome { receipt, custodian_ok })
    }

    pub fn shutdown(&mut self) -> io::Result<()> {
        self.broadcast(W::default().u8(cmd::SHUTDOWN).0)?;
        Ok(())
    }

    pub fn bytes_moved(&self) -> u64 {
        self.links.iter().map(|l| l.sent + l.recv).sum()
    }
}


#[cfg(test)]
mod signed_head_tests {
    use super::*;

    #[test]
    fn signatures_bind_setup_and_ingest_transitions() {
        let key = SigningKey::from_bytes(&[8; 32]);
        let pk = key.verifying_key().to_bytes();
        for op in [cmd::SETUP, cmd::INGEST_COMMIT] {
            let prev = [3; 32];
            let mut reply = vec![5; 48];
            let sig = key.sign(&head_digest(op, 7, 11, 2, &prev, &reply));
            reply.extend(sig.to_bytes());
            assert!(verify_head(&reply, &pk, op, 7, 11, 2, &prev).is_ok());
            for (wrong_op, realm, eid, role, head) in [
                (op ^ 1, 7, 11, 2, prev), (op, 8, 11, 2, prev), (op, 7, 10, 2, prev),
                (op, 7, 11, 1, prev), (op, 7, 11, 2, [4; 32]),
            ] {
                assert!(verify_head(&reply, &pk, wrong_op, realm, eid, role, &head).is_err());
            }
            reply[0] ^= 1;
            assert!(verify_head(&reply, &pk, op, 7, 11, 2, &prev).is_err());
        }
    }
}

#[cfg(test)]
#[test]
fn inconsistent_commitment_echo_aborts_before_opening() {
    let mut peers = BTreeMap::new();
    let mut workers = Vec::new();
    for id in 1..3 {
        let (rx, tx) = UnixStream::pair().unwrap();
        let (tx_view, rx_view) = UnixStream::pair().unwrap();
        peers.insert(id, (Link::new(rx), Link::new(tx_view)));
        workers.push(std::thread::spawn(move || {
            let mut receive = Link::new(rx_view);
            let mut send = Link::new(tx);
            assert_eq!(receive.recv().unwrap().len(), 32);
            send.send(&[id as u8; 32]).unwrap();
            let mut echo = receive.recv().unwrap();
            if id == 2 { echo[0] ^= 1; }
            send.send(&echo).unwrap();
            assert!(receive.recv().is_err(), "an opening followed a mismatched echo");
        }));
    }
    let mut mesh = Mesh { id: 0, peers };
    let mut rng = OsEntropy::open().unwrap();
    assert!(mesh.commit_reveal(&mut rng, b"echo", b"contribution", false).is_err());
    drop(mesh);
    for worker in workers { worker.join().unwrap(); }
}
