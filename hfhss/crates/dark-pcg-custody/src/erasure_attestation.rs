// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sovereign plastic agent memory: an `N`-custodian (`2 <= N <= 64`, default `3`) secret-shared
//! fast-weight adapter with compact rank-1 `(U_e, V_e)` episode custody, per-episode gradient
//! receipts, authenticated query scores, and counterfactual episode erasure receipts.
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
//! - Genuine `N`-of-`N` additive secret sharing over `F_p61` for episode rank-1 factors `(U_e, V_e)`,
//!   offset-binary planes `beta`, and query masks: any `N - 1` colluding custodians hold independent
//!   uniform shares with zero information about the honest custodian's share.
//! - Independent OS-entropy `alpha_i : B61Ext5` MAC key shares per custodian (`p61^5 > 2^304`),
//!   authenticated via pairwise post-quantum RLWE 1-out-of-2 base OTs and forward-ratcheted,
//!   KOS15-checked OT-extension `B61Ext5` COPEe / Beaver correlations ([`crate::ole`]) with zero
//!   replicated pair seeds.
//! - Any abort inside `INGEST_COMMIT`, `QUERY` or `REVOKE` (failed MAC check, failed triple
//!   sacrifice, failed KOS15 check, malformed or missing peer message) destroys the realm for
//!   good: its OT-extension endpoints, MAC key share and shares are zeroized and every later
//!   command on that realm id answers [`RealmPoisoned`]. A custodian that could make an honest
//!   peer abort and then continue with the same keys could test one guess about them per abort.
//! - Interactive `N`-party OS-entropy zero-sum refresh (`sum_{i=0}^{N-1} rho_i = 0`) on revocation,
//!   achieving `(N - 1)`-corrupt RAM-snapshot unrecoverability of erased episodes.
//! - Salted, domain-separated `commit_reveal` on all challenge seeds, openings, MAC checks,
//!   and revocation proofs (prevents rushing-party forgery).
//! - [`ErasureReceipt::verify`] checks every byte (distinct non-zero state commits, non-zero
//!   masked state fingerprint, per-custodian transcript binding tags, delta fingerprints,
//!   live-state SPDZ MAC check, `prev_commits` state-chain transition, and `N`-of-`N` strict
//!   Ed448 custodian attestations against the expected committee).
//!   It shows that the live state changed as every custodian signed. It cannot show that a custodian kept
//!   no copy of its old share: the erased episode is gone if one of the `N` did delete it, and all `N`
//!   copies together recover it (`Hfhss.ErasureHonestModel`:
//!   `one_honest_custodian_erasure_it_unrecoverable`, `all_corrupt_snapshots_recover_target`).
//! - Production `serve()` exposes NO share-dumping audit or fault-injection wire commands.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::time::Duration;

use zeroize::{Zeroize, Zeroizing};

use crate::dcbor::{self, Cbor};
use crate::entropy::OsEntropy;
use crate::field::{self, Ext3, Ext5, P61};
use crate::ggm::Seed;
use crate::ole::{self, sample_ext5_os, sample_fps_os, PeerOleMesh};
use crate::silent_pcg::{challenge, commit, commit_party, fp_bytes, mac_check_term};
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
pub use hfhss_wire::ed448_strict::{Ed448SigningKey, PUBLIC_KEY_LEN, SECRET_KEY_LEN, SIGNATURE_LEN};
pub use hfhss_wire::erasure::{
    erasure_attestation_digest, erasure_receipt_bytes, erasure_receipt_core_bytes, erasure_sign,
    erasure_transcript_tag, erasure_verify, ErasureReject, ErasureScope, ERASURE_ATTEST_DOMAIN,
    ERASURE_SIGN_CONTEXT, MAX_CUSTODIANS, MIN_CUSTODIANS,
};
use hfhss_wire::ed448_strict::verify_ed448_strict;

/// Ed448 public key of one custodian.
pub type CustodianPk = [u8; PUBLIC_KEY_LEN];

/// A realm that aborted and was destroyed. Every later command on that realm id fails with this.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RealmPoisoned {
    pub realm: u64,
}

impl std::fmt::Display for RealmPoisoned {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "realm {} was destroyed after an abort", self.realm)
    }
}

impl std::error::Error for RealmPoisoned {}

/// The [`RealmPoisoned`] carried by `err`, if that is what it is.
pub fn realm_poisoned(err: &io::Error) -> Option<RealmPoisoned> {
    err.get_ref()?.downcast_ref::<RealmPoisoned>().copied()
}

/// Reply a custodian sends for any command on a poisoned realm. No other reply starts with
/// `0xFF`, so the owner can recognise it whatever command it sent.
const POISONED_REPLY_TAG: &[u8] = b"\xFFhfhss/pm/realm-poisoned/v1";

fn poisoned_reply(realm: u64) -> Vec<u8> {
    let mut out = POISONED_REPLY_TAG.to_vec();
    out.extend_from_slice(&realm.to_le_bytes());
    out
}

fn parse_poisoned_reply(reply: &[u8]) -> Option<u64> {
    let realm = reply.strip_prefix(POISONED_REPLY_TAG)?;
    Some(u64::from_le_bytes(realm.try_into().ok()?))
}

pub mod cmd {
    pub const SETUP: u8 = 1;
    pub const INGEST_MASK: u8 = 2;
    pub const INGEST_COMMIT: u8 = 3;
    pub const QUERY_MASK: u8 = 4;
    pub const QUERY: u8 = 5;
    pub const REVOKE: u8 = 6;
    pub const SHUTDOWN: u8 = 9;
}

fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

use crate::field::decode_fps as fp_from;

/// `<a, b>` in `F_p61` (16 products per `u128` reduction).
fn canonical_ext(bytes: &[u8]) -> io::Result<Ext5> {
    Ok(field::decode_ext5(bytes)?)
}

fn sum_canonical_ext(parts: &[Vec<u8>]) -> io::Result<Ext5> {
    parts.iter().try_fold(Ext5::ZERO, |sum, part| Ok(sum + canonical_ext(part)?))
}

fn distinct_heads<const K: usize>(heads: &[[u8; K]]) -> bool {
    if heads.is_empty() {
        return false;
    }
    for i in 0..heads.len() {
        if heads[i] == [0; K] {
            return false;
        }
        for j in (i + 1)..heads.len() {
            if heads[i] == heads[j] {
                return false;
            }
        }
    }
    true
}

/// Bind the local parent and the committee's view of every new head and authenticated scalar.
fn head_context(parent: &[u8; 32], heads: &[[u8; 32]], totals: &[u64]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(b"plastic/state-context/v1").absorb(parent).absorb_u64(heads.len() as u64);
    for head in heads { h.absorb(head); }
    h.absorb_u64(totals.len() as u64);
    for &value in totals { h.absorb_u64(value); }
    h.digest32()
}

fn head_digest(op: u8, realm: u64, eid: u64, role: usize, context: &[u8; 32], response: &[u8]) -> [u8; 32] {
    commit(&W::default().bytes(b"plastic/state-head/v1").u8(op).u64(realm).u64(eid)
        .u8(role as u8).bytes(context).bytes(response).0)
}

fn verify_head(response: &[u8], pk: &CustodianPk, op: u8, realm: u64, eid: u64, role: usize, context: &[u8;32]) -> io::Result<()> {
    let n = response.len().checked_sub(SIGNATURE_LEN).ok_or_else(|| invalid("short signed head"))?;
    let sig: &[u8; SIGNATURE_LEN] = response[n..].try_into().unwrap();
    verify_ed448_strict(pk, &head_digest(op, realm, eid, role, context, &response[..n]), sig)
        .map_err(|_| invalid("invalid state head signature"))
}

pub fn query_reply_digest(realm: u64, b: u64, role: usize, state_head: &[u8; 32], u_open: &[u64]) -> [u8; 32] {
    commit(
        &W::default()
            .bytes(b"plastic/query-reply/v1")
            .u64(realm)
            .u64(b)
            .u8(role as u8)
            .bytes(state_head)
            .fps(u_open)
            .0,
    )
}

/// Multiply an `Ext5`-authenticated `Ext3` share `(v, m)` by a public `Ext3` weight `w`
/// in `F_p61[X] / (X^3 + X + 1)` (`X^3 = -X - 1`, `X^4 = -X^2 - X`).
fn ext3_mul_auth(w: Ext3, v: [u64; 3], m: [Ext5; 3]) -> (Ext3, [Ext5; 3]) {
    let [w0, w1, w2] = w.0;
    let val = w.mul(Ext3(v));
    let w0_m_w2 = field::sub(w0, w2);
    let neg_w1 = field::neg(w1);
    let neg_w2 = field::neg(w2);
    let neg_w12 = field::neg(field::add(w1, w2));
    let mac = [
        m[0].mul_base_u64(w0) + m[1].mul_base_u64(neg_w2) + m[2].mul_base_u64(neg_w1),
        m[0].mul_base_u64(w1) + m[1].mul_base_u64(w0_m_w2) + m[2].mul_base_u64(neg_w12),
        m[0].mul_base_u64(w2) + m[1].mul_base_u64(w1) + m[2].mul_base_u64(w0_m_w2),
    ];
    (val, mac)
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
    c.iter().zip(m).fold(Ext5::ZERO, |acc, (ci, mi)| acc + mi.mul_base_u64(*ci))
}

fn sum_shares(parts: &[Vec<u64>], expected_parties: usize, len: usize) -> io::Result<Vec<u64>> {
    if parts.len() != expected_parties || parts.iter().any(|p| p.len() != len) {
        return Err(invalid("share length"));
    }
    Ok((0..len).map(|k| parts.iter().fold(0, |a, p| field::add(a, p[k]))).collect())
}

/// Additive share of an authenticated `F_p61` vector: value shares and `B61Ext5` MAC shares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AVec {
    pub v: Vec<u64>,
    pub m: Vec<Ext5>,
}

impl Zeroize for AVec {
    fn zeroize(&mut self) {
        self.v.zeroize();
        for tag in &mut self.m { tag.zeroize_in_place(); }
        self.m.clear();
    }
}

impl Drop for AVec {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl AVec {
    fn zeros(n: usize) -> Self {
        Self { v: vec![0; n], m: vec![Ext5::ZERO; n] }
    }

    fn random_os(rng: &mut OsEntropy, n: usize) -> Self {
        Self {
            v: sample_fps_os(rng, n),
            m: (0..n).map(|_| sample_ext5_os(rng)).collect(),
        }
    }

    fn add_assign(&mut self, o: &AVec) {
        for k in 0..self.v.len() {
            self.v[k] = field::add(self.v[k], o.v[k]);
            self.m[k] += o.m[k];
        }
    }

    fn sub_assign(&mut self, o: &AVec) {
        for k in 0..self.v.len() {
            self.v[k] = field::sub(self.v[k], o.v[k]);
            self.m[k] -= o.m[k];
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
                out.m[k] += beta.m[i].mul_base_u64(w);
            }
        }
        for k in 0..DK {
            if id == 0 {
                out.v[k] = field::add(out.v[k], neg_off);
            }
            out.m[k] += alpha.mul_base_u64(neg_off);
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
    /// As OT-extension receiver, flips row 0 of every column in the mask in each extension
    /// message, so that row's choice bit differs between columns (a guess that the peer's
    /// `delta` is zero on the mask).
    InconsistentChoiceColumns(u128),
}

/// Post-shutdown local snapshot returned ONLY to in-process test harnesses on clean `SHUTDOWN`.
#[derive(Clone, Debug)]
pub struct PlasticRealmSnapshot {
    pub agg_u: Vec<u64>,
    pub agg_v: Vec<u64>,
    pub table: BTreeMap<u64, (Vec<u64>, Vec<u64>)>,
}

struct Realm {
    chain_heads: Vec<[u8; 32]>,
    head_salt: Seed,
    alpha: Ext5,
    ole: PeerOleMesh,
    next_batch: u64,
    agg_u: AVec,
    agg_v: AVec,
    table: BTreeMap<u64, Rank1Episode>,
    reserved_batches: HashMap<u64, u64>,
    pending_query_batch: Option<u64>,
    // The last successful state transition can be acknowledged again on a live link.
    // Keep only the public signed response, never an erased episode or its shares.
    last_revoke: Option<(u64, ErasureScope, Vec<u8>)>,
}

impl Zeroize for Realm {
    fn zeroize(&mut self) {
        self.head_salt.zeroize();
        self.alpha.zeroize_in_place();
        self.ole.zeroize();
        self.agg_u.zeroize();
        self.agg_v.zeroize();
        for episode in self.table.values_mut() {
            episode.u.zeroize();
            episode.v.zeroize();
        }
        self.table.clear();
        self.reserved_batches.clear();
        self.pending_query_batch = None;
        self.next_batch = 0;
    }
}

impl Drop for Realm {
    fn drop(&mut self) {
        self.zeroize();
    }
}

/// What a realm command decided once its protocol body ran to the end.
enum Step {
    /// The realm stays live; send this reply.
    Keep(Vec<u8>),
    /// A check failed in a way every custodian saw. Destroy the realm, then send this reply.
    Destroy(Vec<u8>),
}

/// Live realms and the ids of destroyed ones.
#[derive(Default)]
struct RealmTable {
    live: HashMap<u64, Realm>,
    poisoned: BTreeSet<u64>,
}

impl RealmTable {
    fn missing(&self, realm: u64) -> io::Error {
        if self.poisoned.contains(&realm) {
            io::Error::new(io::ErrorKind::InvalidData, RealmPoisoned { realm })
        } else {
            invalid("unknown realm")
        }
    }

    fn get(&self, realm: u64) -> io::Result<&Realm> {
        self.live.get(&realm).ok_or_else(|| self.missing(realm))
    }

    fn get_mut(&mut self, realm: u64) -> io::Result<&mut Realm> {
        if !self.live.contains_key(&realm) {
            return Err(self.missing(realm));
        }
        Ok(self.live.get_mut(&realm).expect("checked"))
    }

    /// Hand the realm to a protocol body. Its id is recorded as poisoned from this moment, so
    /// every way out of the body other than [`RealmTable::check_in`] (an error return, an early
    /// return, a panic) leaves it destroyed.
    fn check_out(&mut self, realm: u64) -> io::Result<Realm> {
        let rm = self.live.remove(&realm).ok_or_else(|| self.missing(realm))?;
        self.poisoned.insert(realm);
        Ok(rm)
    }

    fn check_in(&mut self, realm: u64, rm: Realm) {
        self.poisoned.remove(&realm);
        self.live.insert(realm, rm);
    }
}

impl Realm {
    fn take_batch(&mut self) -> u64 {
        let b = self.next_batch;
        self.next_batch += 1;
        b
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

    fn is_wiped(&self) -> bool {
        self.head_salt == [0u8; 32]
            && self.alpha == Ext5::ZERO
            && self.ole.is_zeroized()
            && self.agg_u.v.is_empty()
            && self.agg_v.v.is_empty()
            && self.table.is_empty()
    }

    fn snapshot(&self) -> PlasticRealmSnapshot {
        PlasticRealmSnapshot {
            agg_u: self.agg_u.v.clone(),
            agg_v: self.agg_v.v.clone(),
            table: self.table.iter().map(|(&e, ep)| (e, (ep.u.v.clone(), ep.v.v.clone()))).collect(),
        }
    }
}

/// Peer links of one custodian in an `N`-custodian mesh (`2 <= N <= 64`), each a (reader, writer) pair.
pub struct Mesh {
    pub id: usize,
    peers: BTreeMap<usize, (Link, Link)>,
}

impl Mesh {
    #[cfg(test)]
    pub(crate) fn from_peers(id: usize, peers: BTreeMap<usize, (Link, Link)>) -> Self {
        Self { id, peers }
    }

    pub fn n_parties(&self) -> usize {
        self.peers.len() + 1
    }

    pub(crate) fn peer_ids(&self) -> Vec<usize> {
        self.peers.keys().copied().collect()
    }

    fn exchange(&mut self, payload: &[u8]) -> io::Result<Vec<Vec<u8>>> {
        let n = self.n_parties();
        let mut out = vec![Vec::new(); n];
        out[self.id] = payload.to_vec();
        let got = std::thread::scope(|sc| -> io::Result<Vec<(usize, Vec<u8>)>> {
            let mut readers = Vec::with_capacity(self.peers.len());
            let mut writers = Vec::with_capacity(self.peers.len());
            for (&j, (r, w)) in self.peers.iter_mut() {
                writers.push(sc.spawn(move || w.send(payload)));
                readers.push((j, sc.spawn(move || r.recv())));
            }
            let mut first_err: Option<io::Error> = None;
            let mut got = Vec::with_capacity(readers.len());
            for (j, h) in readers {
                match h.join().map_err(|_| invalid("reader panicked"))? {
                    Ok(v) => got.push((j, v)),
                    Err(e) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                    }
                }
            }
            for h in writers {
                if let Err(e) = h.join().map_err(|_| invalid("writer panicked"))? {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
            if let Some(e) = first_err {
                return Err(e);
            }
            Ok(got)
        })?;
        for (j, v) in got {
            out[j] = v;
        }
        Ok(out)
    }

    /// Agree on the entire `N`-custodian head vector before any honest role advances its chain.
    fn state_heads(&mut self, rng: &mut OsEntropy, domain: &[u8], own: &[u8; 32]) -> io::Result<Vec<[u8; 32]>> {
        let messages = self.commit_reveal(rng, domain, own, false)?;
        let mut heads = Vec::with_capacity(messages.len());
        for message in messages {
            heads.push(message.try_into().map_err(|_| invalid("state head length"))?);
        }
        if !distinct_heads(&heads) {
            return Err(invalid("invalid state heads"));
        }
        let digest = commit(&heads.concat());
        if self.exchange(&digest)?.iter().any(|msg| msg.as_slice() != digest) {
            return Err(invalid("custodians received different state heads"));
        }
        Ok(heads)
    }

    /// Exchange distinct directed messages simultaneously with all `N - 1` peers, returning
    /// `(peer_id, received_payload)` sorted by ascending `peer_id`.
    pub(crate) fn exchange_directed_all(&mut self, payloads: &[(usize, &[u8])]) -> io::Result<Vec<(usize, Vec<u8>)>> {
        let mut by_peer: BTreeMap<usize, &[u8]> = payloads.iter().copied().collect();
        if by_peer.len() != self.peers.len() {
            return Err(invalid("directed exchange peer mismatch"));
        }
        std::thread::scope(|sc| -> io::Result<Vec<(usize, Vec<u8>)>> {
            let mut readers = Vec::with_capacity(self.peers.len());
            let mut writers = Vec::with_capacity(self.peers.len());
            for (&j, (r, w)) in self.peers.iter_mut() {
                let payload = by_peer.remove(&j).ok_or_else(|| invalid("missing peer payload"))?;
                writers.push(sc.spawn(move || w.send(payload)));
                readers.push((j, sc.spawn(move || r.recv())));
            }
            let mut first_err: Option<io::Error> = None;
            let mut got = Vec::with_capacity(readers.len());
            for (j, h) in readers {
                match h.join().map_err(|_| invalid("reader panicked"))? {
                    Ok(v) => got.push((j, v)),
                    Err(e) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                    }
                }
            }
            for h in writers {
                if let Err(e) = h.join().map_err(|_| invalid("writer panicked"))? {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
            if let Some(e) = first_err {
                return Err(e);
            }
            Ok(got)
        })
    }

    /// Salted, domain-separated commit-then-reveal broadcast preventing rushing-party forgery.
    pub(crate) fn commit_reveal(&mut self, rng: &mut OsEntropy, domain: &[u8], payload: &[u8], rush_tamper: bool) -> io::Result<Vec<Vec<u8>>> {
        let n = self.n_parties();
        let salt = rng.seed32();
        let com = commit_party(domain, self.id, &salt, payload);
        let coms = self.exchange(&com)?;
        if coms.len() != n || coms.iter().any(|c| c.len() != 32) {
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
        let mut out = Vec::with_capacity(n);
        for j in 0..n {
            if opens[j].len() < 32 {
                return Err(invalid("commit-reveal truncated"));
            }
            let sj: [u8; 32] = opens[j][..32].try_into().unwrap();
            let pj = &opens[j][32..];
            if coms[j].as_slice() != commit_party(domain, j, &sj, pj) {
                return Err(invalid("commit-reveal mismatch"));
            }
            out.push(pj.to_vec());
        }
        Ok(out)
    }

    /// Interactive `N`-party OS-entropy zero-sum refresh (`sum_{i=0}^{N-1} rho_i = 0` in `F_p61` and `Ext5`).
    /// Each custodian samples `N - 1` independent fresh OS-entropy masks (one per peer), keeps their
    /// negated sum, exchanges over private pairwise links, and zeroizes all temporaries on drop.
    fn zero_sum_avec(&mut self, rng: &mut OsEntropy, len: usize) -> io::Result<AVec> {
        let peer_ids = self.peer_ids();
        let mut rho = AVec::zeros(len);
        let mut encoded = Vec::with_capacity(peer_ids.len());
        for &pid in &peer_ids {
            let mask = AVec::random_os(rng, len);
            rho.sub_assign(&mask);
            encoded.push((pid, ole::encode_avec_bytes(&mask.v, &mask.m)));
        }
        let refs: Vec<(usize, &[u8])> = encoded.iter().map(|(pid, b)| (*pid, b.as_slice())).collect();
        let received = self.exchange_directed_all(&refs)?;
        drop(encoded);
        for (_, raw) in received {
            let raw = Zeroizing::new(raw);
            let share = ole::decode_avec_bytes(&raw, len)?;
            rho.add_assign(&share);
        }
        Ok(rho)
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

pub fn ingest_verdict(sigma: Ext5, zero: Ext3, freivalds: Ext3, n_x: u64) -> Option<IngestReject> {
    if sigma != Ext5::ZERO {
        Some(IngestReject::MacCheck)
    } else if zero != Ext3::ZERO {
        Some(IngestReject::NotBits)
    } else if freivalds != Ext3::ZERO {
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
    pub zero: Ext3,
    pub n_x: u64,
    pub n_u: u64,
    pub freivalds: Ext3,
    pub reject: Option<IngestReject>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpisodeUpdateReceipt {
    pub realm: u64,
    pub episode: u64,
    pub batch: u64,
    pub eps_commit: [u8; 32],
    pub parts: Vec<UpdatePart>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepSummary {
    pub n_x: u64,
    pub n_u: u64,
    pub loss2_before_num: u128,
    pub loss2_after_num: u128,
}

pub fn ingest_transcript(realm: u64, eid: u64, b: u64, eps_commit: &[u8; 32], seeds: &[Seed]) -> Vec<u8> {
    let mut tr = W::default().u64(realm).u64(eid).u64(b).0;
    tr.extend_from_slice(b"hfhss/plastic-memory/ingest/v2");
    tr.extend_from_slice(eps_commit);
    for s in seeds {
        tr.extend_from_slice(s);
    }
    tr
}

pub fn ingest_challenges(tr: &[u8]) -> (Vec<Ext3>, Vec<Ext3>, Vec<Ext3>) {
    let mut h = challenge(tr);
    let chi = (0..NBITS).map(|_| field::sample_ext3(&mut h)).collect();
    let rho = (0..DK).map(|_| field::sample_ext3(&mut h)).collect();
    let gamma = (0..DK).map(|_| field::sample_ext3(&mut h)).collect();
    (chi, rho, gamma)
}

fn text(s: &str) -> Cbor {
    Cbor::Text(s.as_bytes().to_vec())
}

fn map(entries: Vec<(&str, Cbor)>) -> Cbor {
    Cbor::sorted_map(entries.into_iter().map(|(k, v)| (text(k), v)).collect()).expect("distinct keys")
}

fn ext_cbor(e: Ext5) -> Cbor {
    Cbor::Array(e.0.iter().map(|c| Cbor::Uint(c.value())).collect())
}

fn ext3_cbor(e: Ext3) -> Cbor {
    Cbor::Array(e.0.iter().map(|&c| Cbor::Uint(c)).collect())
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
            Ext5::from_raw_u64s(e)
        }
        _ => None,
    }
}

fn get_ext3(m: &Cbor, key: &str) -> Option<Ext3> {
    match get(m, key)? {
        Cbor::Array(xs) if xs.len() == 3 => {
            let mut e = [0u64; 3];
            for (o, x) in e.iter_mut().zip(xs) {
                match x {
                    Cbor::Uint(v) if *v < P61 => *o = *v,
                    _ => return None,
                }
            }
            Some(Ext3(e))
        }
        _ => None,
    }
}

fn get_bytes<const N: usize>(m: &Cbor, key: &str) -> Option<[u8; N]> {
    match get(m, key)? {
        Cbor::Bytes(b) => b.as_slice().try_into().ok(),
        _ => None,
    }
}

pub const UPDATE_SCHEMA: &str = "hfhss/plastic-memory/episode-update/v3";
pub const ERASURE_SCHEMA: &str = "hfhss/plastic-memory/erasure/v4";

impl EpisodeUpdateReceipt {
    fn totals(&self) -> (Ext5, Ext3, Ext3, u64, u64) {
        let sigma = self.parts.iter().fold(Ext5::ZERO, |acc, p| acc + p.sigma);
        let s = |f: fn(&UpdatePart) -> u64| self.parts.iter().fold(0u64, |acc, p| field::add(acc, f(p)));
        let s_ext3 = |f: fn(&UpdatePart) -> Ext3| self.parts.iter().fold(Ext3::ZERO, |acc, p| acc.add(f(p)));
        (sigma, s_ext3(|x| x.zero), s_ext3(|x| x.freivalds), s(|x| x.n_x), s(|x| x.n_u))
    }

    pub fn verify(&self) -> Result<StepSummary, IngestReject> {
        if !(MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&self.parts.len()) {
            return Err(IngestReject::Inconsistent);
        }
        if self.parts.iter().any(|p| {
            [p.n_x, p.n_u].iter().any(|&v| v >= P61)
                || p.zero.0.iter().any(|&v| v >= P61)
                || p.freivalds.0.iter().any(|&v| v >= P61)
                || p.sigma.0.iter().any(|c| c.value() >= P61)
        }) {
            return Err(IngestReject::Inconsistent);
        }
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
                    ("bit_zero_check", ext3_cbor(p.zero)),
                    ("x_norm2", Cbor::Uint(p.n_x)),
                    ("residual_norm2", Cbor::Uint(p.n_u)),
                    ("freivalds", ext3_cbor(p.freivalds)),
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
            Cbor::Array(xs) if (MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&xs.len()) => xs,
            _ => return None,
        };
        let mut out = Vec::with_capacity(parts.len());
        for p in parts {
            out.push(UpdatePart {
                seed: get_b32(p, "seed")?,
                state_commit: get_b32(p, "state_commit")?,
                sigma: get_ext(p, "mac_check")?,
                zero: get_ext3(p, "bit_zero_check")?,
                n_x: get_fp(p, "x_norm2")?,
                n_u: get_fp(p, "residual_norm2")?,
                freivalds: get_ext3(p, "freivalds")?,
                reject: IngestReject::from_code(u8::try_from(get_u64(p, "verdict")?).ok()?)?,
            });
        }
        Some(Self {
            realm: get_u64(&c, "realm")?,
            episode: get_u64(&c, "episode")?,
            batch: get_u64(&c, "batch")?,
            eps_commit: get_b32(&c, "eps_commit")?,
            parts: out,
        })
    }
}

/// `phi_chi(v) = sum_k chi_k v_k in B61Ext5` (fresh `chi_k` from the challenge stream).
fn fingerprint(chi: &mut TurboShake256, v: &[u64]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for &x in v {
        acc += field::sample_ext5(chi).mul_base_u64(x);
    }
    acc
}

fn fingerprint_ext(chi: &mut TurboShake256, v: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for x in v {
        acc += field::sample_ext5(chi) * *x;
    }
    acc
}

/// Algebraic core bytes `realm || target || N || N x (commit || pi || tag)` (`17 + 224 N`).
fn encode_erasure_core(
    realm: u64,
    target: u64,
    commits: &[[u8; 32]],
    pi: &[[Ext5; 4]],
    transcript_tags: &[[u8; 32]],
) -> Vec<u8> {
    let n = commits.len();
    assert!(
        (MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&n) && pi.len() == n && transcript_tags.len() == n,
        "inconsistent N-custodian erasure core"
    );
    let mut out = Vec::with_capacity(erasure_receipt_core_bytes(n));
    out.extend_from_slice(&realm.to_le_bytes());
    out.extend_from_slice(&target.to_le_bytes());
    out.push(n as u8);
    for i in 0..n {
        out.extend_from_slice(&commits[i]);
        for k in 0..4 {
            out.extend_from_slice(&pi[i][k].to_bytes());
        }
        out.extend_from_slice(&transcript_tags[i]);
    }
    out
}

/// `N`-custodian attested erasure receipt (algebraic core + `prev_commits` state chain +
/// `N` custodian Ed448 public keys + `N` strict Ed448 signatures, `2 <= N <= 64`). Every
/// per-custodian vector has length `N`. Verification and binary wire codecs delegate to the
/// single authoritative `hfhss_wire::erasure::ErasureReceipt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasureReceipt {
    pub realm: u64,
    pub target: u64,
    pub prev_commits: Vec<[u8; 32]>,
    pub commits: Vec<[u8; 32]>,
    pub pi: Vec<[Ext5; 4]>,
    pub transcript_tags: Vec<[u8; 32]>,
    pub custodian_pks: Vec<CustodianPk>,
    pub signatures: Vec<[u8; SIGNATURE_LEN]>,
}

impl ErasureReceipt {
    fn to_wire(&self) -> hfhss_wire::erasure::ErasureReceipt {
        hfhss_wire::erasure::ErasureReceipt {
            realm: self.realm,
            target: self.target,
            prev_commits: self.prev_commits.clone(),
            commits: self.commits.clone(),
            pi: self.pi.clone(),
            transcript_tags: self.transcript_tags.clone(),
            custodian_pks: self.custodian_pks.clone(),
            signatures: self.signatures.clone(),
        }
    }

    fn from_wire(w: hfhss_wire::erasure::ErasureReceipt) -> Self {
        Self {
            realm: w.realm,
            target: w.target,
            prev_commits: w.prev_commits,
            commits: w.commits,
            pi: w.pi,
            transcript_tags: w.transcript_tags,
            custodian_pks: w.custodian_pks,
            signatures: w.signatures,
        }
    }

    /// Number of custodians `N`.
    pub fn custodians(&self) -> usize {
        self.commits.len()
    }

    fn sum(&self, k: usize) -> Ext5 {
        self.pi.iter().fold(Ext5::ZERO, |acc, row| acc + row[k])
    }

    pub fn verify_algebraic_core_only(&self) -> Result<(), ErasureReject> {
        self.to_wire().verify_algebraic_core_only()
    }

    pub fn verify(
        &self,
        scope: &ErasureScope,
        expected_custodians: &[CustodianPk],
        expected_prev_commits: &[[u8; 32]],
    ) -> Result<(), ErasureReject> {
        self.to_wire()
            .verify(scope, expected_custodians, expected_prev_commits)
    }

    pub fn verify_settlement(
        &self,
        scope: &ErasureScope,
        expected_custodians: &[CustodianPk],
        expected_prev_commits: &[[u8; 32]],
    ) -> Result<(), ErasureReject> {
        self.to_wire()
            .verify_settlement(scope, expected_custodians, expected_prev_commits)
    }

    pub fn opened_state_fingerprint(&self) -> Ext5 {
        self.sum(2)
    }

    /// Algebraic core bytes (`17 + 224 N`).
    pub fn to_core_bytes(&self) -> Vec<u8> {
        encode_erasure_core(self.realm, self.target, &self.commits, &self.pi, &self.transcript_tags)
    }

    pub fn core_digest(&self) -> [u8; 32] {
        hfhss_wire::erasure::erasure_core_commit(&self.to_core_bytes())
    }

    pub fn attestation_digest(&self, scope: &ErasureScope) -> [u8; 32] {
        erasure_attestation_digest(
            scope,
            self.realm,
            self.target,
            &self.prev_commits,
            &self.commits,
            &self.to_core_bytes(),
        )
    }

    /// Full attested wire bytes (`17 + 427 N`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.to_core_bytes();
        for c in &self.prev_commits {
            out.extend_from_slice(c);
        }
        for pk in &self.custodian_pks {
            out.extend_from_slice(pk);
        }
        for sig in &self.signatures {
            out.extend_from_slice(sig);
        }
        debug_assert_eq!(out.len(), erasure_receipt_bytes(self.custodians()));
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        Self::try_from_bytes(b).ok()
    }

    pub fn try_from_bytes(b: &[u8]) -> Result<Self, field::DecodeError> {
        hfhss_wire::erasure::ErasureReceipt::try_from_bytes_strict(b).map(Self::from_wire)
    }

    pub fn to_dcbor(&self) -> Vec<u8> {
        let parts = (0..self.custodians())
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
            Cbor::Array(xs) if (MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&xs.len()) => xs,
            _ => return None,
        };
        let mut r = Self {
            realm: get_u64(&c, "realm")?,
            target: get_u64(&c, "target")?,
            prev_commits: Vec::with_capacity(parts.len()),
            commits: Vec::with_capacity(parts.len()),
            pi: Vec::with_capacity(parts.len()),
            transcript_tags: Vec::with_capacity(parts.len()),
            custodian_pks: Vec::with_capacity(parts.len()),
            signatures: Vec::with_capacity(parts.len()),
        };
        for p in parts {
            r.prev_commits.push(get_b32(p, "prev_state_commit")?);
            r.commits.push(get_b32(p, "state_commit")?);
            let mut row = [Ext5::ZERO; 4];
            for (x, key) in row.iter_mut().zip(["pi_value", "pi_mac", "masked_state", "state_mac_check"]) {
                *x = get_ext(p, key)?;
            }
            r.pi.push(row);
            r.transcript_tags.push(get_b32(p, "transcript_tag")?);
            r.custodian_pks.push(get_bytes(p, "custodian_pk")?);
            r.signatures.push(get_bytes(p, "signature")?);
        }
        Some(r)
    }
}

fn x_pow(j: usize) -> Ext5 {
    let mut e = [field::Fp::ZERO; 5];
    e[j] = field::Fp::ONE;
    Ext5(e)
}

/// Private realm state owned by the operator, independently of its transport.
pub struct PlasticCustodianState {
    operator: CustodianPk,
    role: usize,
    realm: u64,
    context: [u8; 32],
    checkpoint: [u8; 32],
    realms: RealmTable,
}

impl PlasticCustodianState {
    /// Context must commit to the authenticated owner, deployment and ordered committee.
    pub fn new(operator: CustodianPk, role: usize, realm: u64, context: [u8; 32], checkpoint: [u8; 32]) -> Self {
        Self { operator, role, realm, context, checkpoint, realms: RealmTable::default() }
    }

    /// Local in-process snapshot of `realm` (never reachable via any wire command).
    pub fn realm_snapshot(&self, realm: u64) -> Option<PlasticRealmSnapshot> {
        self.realms.live.get(&realm).map(Realm::snapshot)
    }

    /// True once `realm` aborted and was destroyed.
    pub fn realm_is_poisoned(&self, realm: u64) -> bool {
        self.realms.poisoned.contains(&realm)
    }
}

/// One custodian process (or thread): mesh links, owner link, realms, and Ed448 attestation key.
pub struct PlasticCustodian {
    mesh: Mesh,
    owner: Link,
    scope: Option<(u64, [u8; 32], [u8; 32])>,
    realms: RealmTable,
    rng: OsEntropy,
    signing_key: Ed448SigningKey,
    fault: Fault,
}

impl PlasticCustodian {
    /// Ergonomic 3-custodian startup (`n_custodians = 3`).
    pub fn start(id: usize, dir: &Path) -> io::Result<Self> {
        Self::start_n(id, 3, dir)
    }

    /// Start custodian `id` of an `n_custodians`-custodian committee (`2 <= n_custodians <= 64`).
    pub fn start_n(id: usize, n_custodians: usize, dir: &Path) -> io::Result<Self> {
        Self::start_n_with_fault(id, n_custodians, dir, Fault::Honest)
    }

    /// Local-only adversarial 3-custodian constructor for tests (never reachable via wire commands).
    pub fn start_with_fault(id: usize, dir: &Path, fault: Fault) -> io::Result<Self> {
        Self::start_n_with_fault(id, 3, dir, fault)
    }

    /// Local-only adversarial `n_custodians`-custodian constructor for tests.
    pub fn start_n_with_fault(id: usize, n_custodians: usize, dir: &Path, fault: Fault) -> io::Result<Self> {
        let mut seed = Zeroizing::new([0u8; SECRET_KEY_LEN]);
        OsEntropy::open()?.fill(seed.as_mut());
        Self::start_n_with_key_and_fault(id, n_custodians, dir, Ed448SigningKey::from_seed(*seed), fault)
    }

    /// Start a 3-custodian node bound to an explicit Ed448 signing key.
    pub fn start_with_key_and_fault(id: usize, dir: &Path, signing_key: Ed448SigningKey, fault: Fault) -> io::Result<Self> {
        Self::start_n_with_key_and_fault(id, 3, dir, signing_key, fault)
    }

    /// Start custodian `id` of an `n_custodians` committee (`2 <= n_custodians <= 64`) bound to an
    /// explicit Ed448 signing key (e.g. a registered operator key).
    pub fn start_n_with_key_and_fault(
        id: usize,
        n_custodians: usize,
        dir: &Path,
        signing_key: Ed448SigningKey,
        fault: Fault,
    ) -> io::Result<Self> {
        if !(MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&n_custodians) || id >= n_custodians {
            return Err(invalid("invalid custodian committee size or id"));
        }
        let peer_l = UnixListener::bind(dir.join(format!("pm-peer{id}.sock")))?;
        let owner_l = UnixListener::bind(dir.join(format!("pm-owner{id}.sock")))?;
        let mut peers = BTreeMap::new();
        for j in 0..id {
            let s = connect_retry(&dir.join(format!("pm-peer{j}.sock")));
            let mut w = Link::new(s.try_clone()?);
            w.send(&[id as u8])?;
            peers.insert(j, (Link::new(s), w));
        }
        for _ in id + 1..n_custodians {
            let (s, _) = peer_l.accept()?;
            let mut r = Link::new(s.try_clone()?);
            let j = *r.recv()?.first().ok_or_else(|| invalid("peer hello"))? as usize;
            if j <= id || j >= n_custodians || peers.contains_key(&j) {
                return Err(invalid("peer id"));
            }
            peers.insert(j, (r, Link::new(s)));
        }
        drop(peer_l);
        let (o, _) = owner_l.accept()?;
        drop(owner_l);
        Ok(Self {
            mesh: Mesh { id, peers },
            scope: None,
            owner: Link::new(o),
            realms: RealmTable::default(),
            rng: OsEntropy::open()?,
            signing_key,
            fault,
        })
    }

    pub fn verifying_key_bytes(&self) -> CustodianPk {
        self.signing_key.verifying_key().0
    }

    /// Production custodian loop (no `AUDIT` share-dump or `FAULT` wire commands).
    pub fn serve(mut self) -> io::Result<()> {
        self.serve_inner()
    }

    /// Runs until `SHUTDOWN` and returns a local snapshot to the spawning test thread only.
    pub fn serve_with_snapshot(mut self) -> io::Result<HashMap<u64, PlasticRealmSnapshot>> {
        self.serve_inner()?;
        Ok(self.realms.live.iter().map(|(&id, rm)| (id, rm.snapshot())).collect())
    }

    /// Attach an authenticated transport to its existing operator-owned realm.
    /// A live realm survives the loss of a transport between commands; a realm whose command
    /// aborted is destroyed and stays poisoned in `state`. Repeated setup of an existing or
    /// poisoned realm fails.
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
            let outcome = match command {
                cmd::SETUP => self.setup(&mut r),
                cmd::INGEST_MASK => self.ingest_mask(&mut r),
                cmd::INGEST_COMMIT => self.ingest_commit(&mut r),
                cmd::QUERY_MASK => self.query_mask(&mut r),
                cmd::QUERY => self.query(&mut r),
                cmd::REVOKE => self.revoke(&mut r),
                cmd::SHUTDOWN => {
                    self.owner.send(&W::default().u8(1).0)?;
                    return Ok(());
                }
                _ => return Err(invalid("unknown command")),
            };
            let reply = match outcome {
                Ok(reply) => reply,
                // Raised by the realm lookup alone, before any peer message of this command, so
                // the mesh is still in step and the custodian can keep serving its other realms.
                Err(error) => match realm_poisoned(&error) {
                    Some(poisoned) => poisoned_reply(poisoned.realm),
                    None => return Err(error),
                },
            };
            self.owner.send(&reply)?;
        }
    }

    /// Run the interactive body of a realm command with the realm taken out of the table. The
    /// realm goes back only when the body returns [`Step::Keep`]; on [`Step::Destroy`], on any
    /// error and on unwinding it is dropped (which zeroizes it) and its id stays poisoned.
    fn with_realm(
        &mut self,
        realm: u64,
        body: impl FnOnce(&mut Self, &mut Realm) -> io::Result<Step>,
    ) -> io::Result<Vec<u8>> {
        let mut rm = self.realms.check_out(realm)?;
        match body(self, &mut rm) {
            Ok(Step::Keep(reply)) => {
                self.realms.check_in(realm, rm);
                Ok(reply)
            }
            Ok(Step::Destroy(reply)) => {
                Self::destroy(rm);
                Ok(reply)
            }
            Err(error) => {
                Self::destroy(rm);
                Err(error)
            }
        }
    }

    fn destroy(mut rm: Realm) {
        rm.zeroize();
        debug_assert!(rm.is_wiped());
    }

    fn setup(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64()?;
        if self.realms.live.contains_key(&realm) {
            return Err(invalid("realm exists"));
        }
        if self.realms.poisoned.contains(&realm) {
            return Err(self.realms.missing(realm));
        }
        let alpha = sample_ext5_os(&mut self.rng);
        let mut ole = PeerOleMesh::setup(&mut self.mesh, &mut self.rng, realm)?;
        if let Fault::InconsistentChoiceColumns(columns) = self.fault {
            ole.inject_inconsistent_choice_columns(columns);
        }
        let mut head_salt = self.rng.seed32();
        if let Some((_, context, checkpoint)) = self.scope {
            let mut preimage = Zeroizing::new(b"pm/operator-realm/v1".to_vec());
            preimage.extend_from_slice(&context);
            preimage.extend_from_slice(&checkpoint);
            preimage.extend_from_slice(&head_salt);
            head_salt = commit(&preimage);
        }
        let mut rm = Realm {
            chain_heads: vec![[0; 32]; self.mesh.n_parties()],
            head_salt,
            alpha,
            ole,
            next_batch: 0,
            agg_u: AVec::zeros(DK),
            agg_v: AVec::zeros(DK),
            table: BTreeMap::new(),
            reserved_batches: HashMap::new(),
            pending_query_batch: None,
            last_revoke: None,
        };
        let init_commit = rm.state_head();
        rm.chain_heads = self.mesh.state_heads(&mut self.rng, b"pm/setup-heads", &init_commit)?;
        let context = head_context(&[0; 32], &rm.chain_heads, &[]);
        self.realms.live.insert(realm, rm);
        let pk = self.verifying_key_bytes();
        let mut reply = W::default().u64(0u64).bytes(&pk).bytes(&init_commit).0;
        let msg = head_digest(cmd::SETUP, realm, 0, self.mesh.id, &context, &reply);
        reply.extend_from_slice(&self.signing_key.sign(&msg).0);
        Ok(reply)
    }

    fn ingest_mask(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64()?, r.u64()?);
        let rm = self.realms.get_mut(realm)?;
        if rm.table.contains_key(&eid) || rm.reserved_batches.contains_key(&eid) {
            return Err(invalid("episode exists"));
        }
        let b = rm.take_batch();
        rm.reserved_batches.insert(eid, b);
        Ok(W::default().u64(b).0)
    }

    fn slice_avec(vals: &[u64], macs: &[Ext5], start: usize, len: usize) -> AVec {
        AVec {
            v: vals[start..start + len].to_vec(),
            m: macs[start..start + len].to_vec(),
        }
    }

    fn ingest_commit(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64()?, r.u64()?);
        let u_i = Zeroizing::new(r.fps()?);
        let v_i = Zeroizing::new(r.fps()?);
        let b_i = Zeroizing::new(r.fps()?);
        if u_i.len() != DK || v_i.len() != DK || b_i.len() != NBITS {
            return Err(invalid("ingest payload"));
        }
        // Refusals that depend only on the owner's request are decided before the realm is
        // checked out, so they do not destroy it.
        if self.realms.get(realm)?.table.contains_key(&eid) {
            return Err(invalid("episode exists"));
        }
        self.with_realm(realm, |this, rm| this.ingest_commit_body(rm, realm, eid, &u_i, &v_i, &b_i))
    }

    fn ingest_commit_body(
        &mut self,
        rm: &mut Realm,
        realm: u64,
        eid: u64,
        u_i: &[u64],
        v_i: &[u64],
        b_i: &[u64],
    ) -> io::Result<Step> {
        let id = self.mesh.id;
        let seed = self.rng.seed32();

        // Commit to each custodian's private share (never revealing u_i, v_i, b_i).
        let share_salt = Zeroizing::new(self.rng.seed32());
        let mut share_bytes = Zeroizing::new(Vec::with_capacity((2 * DK + NBITS) * 8));
        for s in [u_i, v_i, b_i] {
            for &w in s {
                share_bytes.extend_from_slice(&w.to_le_bytes());
            }
        }
        let c_own = commit_party(b"pm/ingest-share/v3", id, &share_salt, &share_bytes);
        let c_all = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-c", &c_own, false)?;
        if c_all.iter().any(|c| c.len() != 32) {
            return Err(invalid("ingest share commitment length"));
        }
        let eps_commit = commit(&c_all.concat());

        let (b, alpha, u_claim, v_claim, beta) = {
            let b = rm.reserved_batches.remove(&eid).unwrap_or_else(|| rm.take_batch());
            let alpha = rm.alpha;
            let mut flat_in = Zeroizing::new(Vec::with_capacity(2 * DK + NBITS));
            flat_in.extend_from_slice(u_i);
            flat_in.extend_from_slice(v_i);
            flat_in.extend_from_slice(b_i);
            let flat_mac = rm.ole.authenticate_batch(&mut self.mesh, &mut self.rng, alpha, &flat_in)?;
            let u_claim = Self::slice_avec(&flat_in, &flat_mac, 0, DK);
            let v_claim = Self::slice_avec(&flat_in, &flat_mac, DK, DK);
            let beta = Self::slice_avec(&flat_in, &flat_mac, 2 * DK, NBITS);
            (b, alpha, u_claim, v_claim, beta)
        };

        let (x, t) = decode_planes(id, alpha, &beta);
        let u_der = t.sub(&x);
        let v_der = x.clone();

        let n_parties = self.mesh.n_parties();
        let got = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-seed", &seed, false)?;
        let mut seeds = Vec::with_capacity(n_parties);
        for item in &got {
            seeds.push(item.as_slice().try_into().map_err(|_| invalid("seed"))?);
        }
        let tr = ingest_transcript(realm, eid, b, &eps_commit, &seeds);
        let (chi, rho, gamma) = ingest_challenges(&tr);

        let (bx, bys, nxx, nxy, nux, nuy, prod_b, prod_nx, prod_nu) = {
            let total_rand = 7 * NBITS + 10 * DK;
            let rv = Zeroizing::new(sample_fps_os(&mut self.rng, total_rand));
            let rm_macs = rm.ole.authenticate_batch(&mut self.mesh, &mut self.rng, alpha, &rv)?;
            let mut off = 0;
            let mut take = |len: usize| -> AVec {
                let out = Self::slice_avec(&rv, &rm_macs, off, len);
                off += len;
                out
            };
            let bx = take(NBITS);
            let bx_comp = [take(NBITS), take(NBITS), take(NBITS)];
            let bys = [take(NBITS), take(NBITS), take(NBITS)];
            let nxx = take(DK);
            let nxx_comp = [take(DK), take(DK), take(DK)];
            let nxy = take(DK);
            let nux = take(DK);
            let nux_comp = [take(DK), take(DK), take(DK)];
            let nuy = take(DK);
            debug_assert_eq!(off, total_rand);

            let p_b = Self::auth_dot_triples(
                &mut self.mesh,
                &mut self.rng,
                &mut rm.ole,
                alpha,
                b,
                &bx,
                &bx_comp,
                &bys,
                b"pm/ingest-dot0",
            )?
            .ok_or_else(|| invalid("ingest triple sacrifice"))?;
            let p_nx = Self::auth_dot_triples(
                &mut self.mesh,
                &mut self.rng,
                &mut rm.ole,
                alpha,
                b,
                &nxx,
                &nxx_comp,
                std::slice::from_ref(&nxy),
                b"pm/ingest-dot1",
            )?
            .ok_or_else(|| invalid("ingest triple sacrifice"))?;
            let p_nu = Self::auth_dot_triples(
                &mut self.mesh,
                &mut self.rng,
                &mut rm.ole,
                alpha,
                b,
                &nux,
                &nux_comp,
                std::slice::from_ref(&nuy),
                b"pm/ingest-dot2",
            )?
            .ok_or_else(|| invalid("ingest triple sacrifice"))?;
            let pb3 = [
                (p_b.0[0], p_b.1[0]),
                (p_b.0[1], p_b.1[1]),
                (p_b.0[2], p_b.1[2]),
            ];
            (bx, bys, nxx, nxy, nux, nuy, pb3, (p_nx.0[0], p_nx.1[0]), (p_nu.0[0], p_nu.1[0]))
        };

        let chi_limbs: [Vec<u64>; 3] = std::array::from_fn(|l| (0..NBITS).map(|k| chi[k].0[l]).collect());
        let ws: [AVec; 3] = std::array::from_fn(|l| AVec {
            v: (0..NBITS).map(|k| field::mul(chi_limbs[l][k], beta.v[k])).collect(),
            m: (0..NBITS).map(|k| beta.m[k].mul_base_u64(chi_limbs[l][k])).collect(),
        });
        // Gradient factor Ext3 linear check: rho . (u_claim - u_der) + gamma . (v_claim - v_der) == 0 in Ext3.
        let du = u_claim.sub(&u_der);
        let dv = v_claim.sub(&v_der);
        let mut grad_chk_v = [0u64; 3];
        let mut grad_chk_m = [Ext5::ZERO; 3];
        for l in 0..3 {
            let rho_l: Vec<u64> = (0..DK).map(|k| rho[k].0[l]).collect();
            let gamma_l: Vec<u64> = (0..DK).map(|k| gamma[k].0[l]).collect();
            grad_chk_v[l] = field::add(dot(&rho_l, &du.v), dot(&gamma_l, &dv.v));
            grad_chk_m[l] = ext_lincomb(&rho_l, &du.m) + ext_lincomb(&gamma_l, &dv.m);
        }

        let ops: [(&AVec, &AVec); 8] = [
            (&beta, &bx),
            (&ws[0], &bys[0]),
            (&ws[1], &bys[1]),
            (&ws[2], &bys[2]),
            (&x, &nxx),
            (&x, &nxy),
            (&u_der, &nux),
            (&u_der, &nuy),
        ];
        let opens: Vec<AVec> = ops.iter().map(|(a, m)| a.sub(m)).collect();
        let flat: Vec<u64> = opens.iter().flat_map(|o| o.v.iter().copied()).collect();
        let all = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-open", &fp_bytes(&flat), false)?;
        let mut parts = Vec::with_capacity(n_parties);
        for p in &all {
            let v = fp_from(p)?;
            if v.len() != flat.len() {
                return Err(invalid("opening length"));
            }
            parts.push(v);
        }
        let opened_flat = sum_shares(&parts, n_parties, flat.len())?;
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
            sigma += mac_check_term(&mut chi_mac, alpha, val, &o.m);
        }
        let eval_dot = |(z, mac): (u64, Ext5), xm: &AVec, ym: &AVec, eps: &[u64], del: &[u64]| {
            (
                beaver_share(id, &xm.v, &ym.v, z, eps, del),
                mac + ext_lincomb(del, &xm.m) + ext_lincomb(eps, &ym.m) + alpha.mul_base_u64(dot(eps, del)),
            )
        };
        let mut zero_limbs = [0u64; 3];
        let mut zero_mac = [Ext5::ZERO; 3];
        for l in 0..3 {
            let lin_l = dot(&chi_limbs[l], &beta.v);
            let (sq_l, sq_mac_l) = eval_dot(prod_b[l], &bx, &bys[l], &opened[0], &opened[1 + l]);
            zero_limbs[l] = field::sub(lin_l, sq_l);
            zero_mac[l] = ext_lincomb(&chi_limbs[l], &beta.m) - sq_mac_l;
        }
        let zero = Ext3(zero_limbs);
        let (n_x, nx_mac) = eval_dot(prod_nx, &nxx, &nxy, &opened[4], &opened[5]);
        let (n_u, nu_mac) = eval_dot(prod_nu, &nux, &nuy, &opened[6], &opened[7]);
        let freivalds = Ext3(grad_chk_v);

        let values = [
            zero.0[0],
            zero.0[1],
            zero.0[2],
            n_x,
            n_u,
            freivalds.0[0],
            freivalds.0[1],
            freivalds.0[2],
        ];
        let tags = [
            zero_mac[0],
            zero_mac[1],
            zero_mac[2],
            nx_mac,
            nu_mac,
            grad_chk_m[0],
            grad_chk_m[1],
            grad_chk_m[2],
        ];
        let all = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-scalars", &fp_bytes(&values), false)?;
        let mut totals = [0u64; 8];
        for bytes in all {
            let row = fp_from(&bytes)?;
            if row.len() != 8 { return Err(invalid("ingest scalar count")); }
            mtr.extend_from_slice(&commit(&bytes));
            for (total, x) in totals.iter_mut().zip(row) { *total = field::add(*total, x); }
        }
        let mut challenge = challenge(&mtr);
        for (value, mac) in totals.into_iter().zip(tags) {
            sigma += field::sample_ext5(&mut challenge) * (mac - alpha.mul_base_u64(value));
        }
        let all = self.mesh.commit_reveal(&mut self.rng, b"pm/ingest-verdict", &sigma.to_bytes(), false)?;
        let mut s_t = Ext5::ZERO;
        for bytes in &all { s_t += canonical_ext(bytes)?; }
        let total_zero = Ext3([totals[0], totals[1], totals[2]]);
        let total_nx = totals[3];
        let total_nu = totals[4];
        let total_fr = Ext3([totals[5], totals[6], totals[7]]);
        let mut reject = ingest_verdict(s_t, total_zero, total_fr, total_nx);
        if reject.is_none() && total_nu > DK as u64 * 255 * 255 { reject = Some(IngestReject::Inconsistent); }
        let prev_head = rm.chain_heads[id];
        if rm.state_head() != prev_head { return Err(invalid("live ingest head changed")); }
        let mut state_commit = prev_head;
        if reject.is_none() {
            rm.agg_u.add_assign(&u_claim);
            rm.agg_v.add_assign(&v_claim);
            rm.table.insert(eid, Rank1Episode { u: u_claim, v: v_claim });
            state_commit = rm.state_head();
            let heads = self.mesh.state_heads(&mut self.rng, b"pm/ingest-heads", &state_commit)?;
            if (0..n_parties).any(|i| heads[i] == rm.chain_heads[i]) {
                return Err(invalid("unchanged ingest head"));
            }
            rm.chain_heads = heads;
            rm.last_revoke = None;
        }
        let mut reply = W::default()
            .u8(IngestReject::code(reject))
            .u64(b)
            .bytes(&eps_commit)
            .bytes(&seed)
            .bytes(&state_commit)
            .bytes(&sigma.to_bytes())
            .u64(zero.0[0])
            .u64(zero.0[1])
            .u64(zero.0[2])
            .u64(n_x)
            .u64(n_u)
            .u64(freivalds.0[0])
            .u64(freivalds.0[1])
            .u64(freivalds.0[2])
            .0;
        let context = head_context(&prev_head, &rm.chain_heads, &totals);
        let msg = head_digest(cmd::INGEST_COMMIT, realm, eid, id, &context, &reply);
        reply.extend_from_slice(&self.signing_key.sign(&msg).0);
        // A failed MAC check means a custodian deviated. The other verdicts say the owner's
        // episode is not a valid update; they leave the realm as it was.
        Ok(if reject == Some(IngestReject::MacCheck) { Step::Destroy(reply) } else { Step::Keep(reply) })
    }

    fn query_mask(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64()?;
        let rm = self.realms.get_mut(realm)?;
        let b = rm.take_batch();
        rm.pending_query_batch = Some(b);
        Ok(W::default().u64(b).0)
    }

    /// Authenticated `N`-of-`N` dot-product triples `[z_j] = [<x, y_j>]` with `B61Ext5` MACs and `Ext3` (`< 2^{-182}`) sacrifice.
    #[allow(clippy::too_many_arguments)]
    fn auth_dot_triples(
        mesh: &mut Mesh,
        rng: &mut OsEntropy,
        ole: &mut PeerOleMesh,
        alpha: Ext5,
        b: u64,
        x: &AVec,
        x_comp: &[AVec; 3],
        ys: &[AVec],
        domain: &[u8],
    ) -> io::Result<Option<(Vec<u64>, Vec<Ext5>)>> {
        let n = ys.len();
        let ys_refs: Vec<&[u64]> = ys.iter().map(|y| y.v.as_slice()).collect();
        let (z_main, z_c0) = ole.dot2_shares(mesh, rng, &x.v, &x_comp[0].v, &ys_refs)?;
        let (z_c1, z_c2) = ole.dot2_shares(mesh, rng, &x_comp[1].v, &x_comp[2].v, &ys_refs)?;
        let mut z_val = Vec::with_capacity(4 * n);
        z_val.extend_from_slice(&z_main);
        z_val.extend_from_slice(&z_c0);
        z_val.extend_from_slice(&z_c1);
        z_val.extend_from_slice(&z_c2);
        let mut z_mac = ole.authenticate_batch(mesh, rng, alpha, &z_val)?;

        let chal_seed = rng.seed32();
        let chal_all = mesh.commit_reveal(rng, b"pm/dot-chal", &chal_seed, false)?;
        let mut tr = W::default().u64(b).0;
        tr.extend_from_slice(domain);
        for cs in &chal_all {
            if cs.len() != 32 {
                return Ok(None);
            }
            tr.extend_from_slice(cs);
        }
        let r_chal = field::sample_nonzero_ext3(&mut challenge(&tr));
        let d_len = x.v.len();
        let total_d = 3 * d_len;
        let mut d_sh = Vec::with_capacity(total_d);
        let mut d_mac = Vec::with_capacity(total_d);
        for l in 0..3 {
            let rl = r_chal.0[l];
            for k in 0..d_len {
                d_sh.push(field::sub(field::mul(rl, x.v[k]), x_comp[l].v[k]));
                d_mac.push(x.m[k].mul_base_u64(rl) - x_comp[l].m[k]);
            }
        }
        let d_all_b = mesh.commit_reveal(rng, b"pm/dot-d", &fp_bytes(&d_sh), false)?;
        let mut d_open = vec![0u64; total_d];
        for db in &d_all_b {
            let v = fp_from(db)?;
            if v.len() != total_d {
                return Ok(None);
            }
            for k in 0..total_d {
                d_open[k] = field::add(d_open[k], v[k]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&d_open)));
        let mut chi_mac = challenge(&tr);
        let mut sigma = mac_check_term(&mut chi_mac, alpha, &d_open, &d_mac);
        let mut chi_res = challenge(&tr);
        chi_res.absorb_u64(0x5AC3);
        let mut c_val = Ext3::ZERO;
        let mut c_mac = [Ext5::ZERO; 3];
        for j in 0..n {
            let w = field::sample_ext3(&mut chi_res);
            let mut rv = [0u64; 3];
            let mut rm = [Ext5::ZERO; 3];
            for l in 0..3 {
                let d_l = &d_open[l * d_len..(l + 1) * d_len];
                let dy_v = dot(d_l, &ys[j].v);
                let dy_m = ext_lincomb(d_l, &ys[j].m);
                let z_cl_idx = (1 + l) * n + j;
                rv[l] = field::sub(field::sub(field::mul(r_chal.0[l], z_val[j]), z_val[z_cl_idx]), dy_v);
                rm[l] = z_mac[j].mul_base_u64(r_chal.0[l]) - z_mac[z_cl_idx] - dy_m;
            }
            let (wv, wm) = ext3_mul_auth(w, rv, rm);
            c_val = c_val.add(wv);
            for l in 0..3 {
                c_mac[l] += wm[l];
            }
        }
        let c_all_b = mesh.commit_reveal(rng, b"pm/dot-c", &c_val.to_bytes(), false)?;
        let mut c_open = Ext3::ZERO;
        for cb in &c_all_b {
            let part = match field::decode_ext3(cb) {
                Ok(v) => v,
                Err(_) => return Ok(None),
            };
            c_open = c_open.add(part);
        }
        if c_open != Ext3::ZERO {
            return Ok(None);
        }
        tr.extend_from_slice(&c_open.to_bytes());
        let mut chi_c = challenge(&tr);
        chi_c.absorb_u64(0x5AC5);
        for l in 0..3 {
            sigma += field::sample_ext5(&mut chi_c) * (c_mac[l] - alpha.mul_base_u64(c_open.0[l]));
        }
        let sig_all = mesh.commit_reveal(rng, b"pm/dot-sig", &sigma.to_bytes(), false)?;
        if sig_all.iter().try_fold(Ext5::ZERO, |acc, v| canonical_ext(v).map(|s| acc + s))? != Ext5::ZERO {
            return Ok(None);
        }
        z_val.truncate(n);
        z_mac.truncate(n);
        Ok(Some((z_val, z_mac)))
    }

    /// Authenticated `N`-of-`N` elementwise Beaver triples `[c_k] = [a_k * b_k]` with `B61Ext5` MACs and `Ext3` (`< 2^{-182}`) sacrifice.
    fn auth_elem_triples(
        &mut self,
        ole: &mut PeerOleMesh,
        alpha: Ext5,
        b: u64,
        len: usize,
    ) -> io::Result<Option<(AVec, AVec, Vec<u64>, Vec<Ext5>)>> {
        let rv = Zeroizing::new(sample_fps_os(&mut self.rng, 5 * len));
        let rm_macs = ole.authenticate_batch(&mut self.mesh, &mut self.rng, alpha, &rv)?;
        let a1 = Self::slice_avec(&rv, &rm_macs, 0, len);
        let a_comp = [
            Self::slice_avec(&rv, &rm_macs, len, len),
            Self::slice_avec(&rv, &rm_macs, 2 * len, len),
            Self::slice_avec(&rv, &rm_macs, 3 * len, len),
        ];
        let bv = Self::slice_avec(&rv, &rm_macs, 4 * len, len);

        let (c_main, c_0) = ole.elem2_shares(&mut self.mesh, &mut self.rng, &a1.v, &a_comp[0].v, &bv.v)?;
        let (c_1, c_2) = ole.elem2_shares(&mut self.mesh, &mut self.rng, &a_comp[1].v, &a_comp[2].v, &bv.v)?;
        let mut c_val = Vec::with_capacity(4 * len);
        c_val.extend_from_slice(&c_main);
        c_val.extend_from_slice(&c_0);
        c_val.extend_from_slice(&c_1);
        c_val.extend_from_slice(&c_2);
        let mut c_mac = ole.authenticate_batch(&mut self.mesh, &mut self.rng, alpha, &c_val)?;

        let chal_seed = self.rng.seed32();
        let chal_all = self.mesh.commit_reveal(&mut self.rng, b"pm/mul-chal", &chal_seed, false)?;
        let mut tr = W::default().u64(b).0;
        for cs in &chal_all {
            if cs.len() != 32 {
                return Ok(None);
            }
            tr.extend_from_slice(cs);
        }
        let r_chal = field::sample_nonzero_ext3(&mut challenge(&tr));
        let total_d = 3 * len;
        let mut d_sh = Vec::with_capacity(total_d);
        let mut d_mac = Vec::with_capacity(total_d);
        for l in 0..3 {
            let rl = r_chal.0[l];
            for k in 0..len {
                d_sh.push(field::sub(field::mul(rl, a1.v[k]), a_comp[l].v[k]));
                d_mac.push(a1.m[k].mul_base_u64(rl) - a_comp[l].m[k]);
            }
        }
        let d_all_b = self.mesh.commit_reveal(&mut self.rng, b"pm/mul-d", &fp_bytes(&d_sh), false)?;
        let mut d_open = vec![0u64; total_d];
        for db in &d_all_b {
            let v = fp_from(db)?;
            if v.len() != total_d {
                return Ok(None);
            }
            for k in 0..total_d {
                d_open[k] = field::add(d_open[k], v[k]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&d_open)));
        let mut chi_mac = challenge(&tr);
        let mut sigma = mac_check_term(&mut chi_mac, alpha, &d_open, &d_mac);
        let mut chi_res = challenge(&tr);
        chi_res.absorb_u64(0xE1E3);
        let mut chk_v = Ext3::ZERO;
        let mut chk_m = [Ext5::ZERO; 3];
        for k in 0..len {
            let w = field::sample_ext3(&mut chi_res);
            let mut rv_k = [0u64; 3];
            let mut rm_k = [Ext5::ZERO; 3];
            for l in 0..3 {
                let dl_k = d_open[l * len + k];
                let cl_idx = (1 + l) * len + k;
                rv_k[l] = field::sub(field::sub(field::mul(r_chal.0[l], c_val[k]), c_val[cl_idx]), field::mul(dl_k, bv.v[k]));
                rm_k[l] = c_mac[k].mul_base_u64(r_chal.0[l]) - c_mac[cl_idx] - bv.m[k].mul_base_u64(dl_k);
            }
            let (wv, wm) = ext3_mul_auth(w, rv_k, rm_k);
            chk_v = chk_v.add(wv);
            for l in 0..3 {
                chk_m[l] += wm[l];
            }
        }
        let c_all_b = self.mesh.commit_reveal(&mut self.rng, b"pm/mul-c", &chk_v.to_bytes(), false)?;
        let mut c_open = Ext3::ZERO;
        for cb in &c_all_b {
            let part = match field::decode_ext3(cb) {
                Ok(v) => v,
                Err(_) => return Ok(None),
            };
            c_open = c_open.add(part);
        }
        if c_open != Ext3::ZERO {
            return Ok(None);
        }
        tr.extend_from_slice(&c_open.to_bytes());
        let mut chi_c = challenge(&tr);
        chi_c.absorb_u64(0xE1E5);
        for l in 0..3 {
            sigma += field::sample_ext5(&mut chi_c) * (chk_m[l] - alpha.mul_base_u64(c_open.0[l]));
        }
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
        let q_i = Zeroizing::new(r.fps()?);
        let r_i = Zeroizing::new(r.fps()?);
        let n_cands = r.u64()? as usize;
        if !(1..=64).contains(&n_cands) { return Err(invalid("candidate count")); }
        let cands: Vec<Vec<u64>> = (0..n_cands).map(|_| r.fps()).collect::<io::Result<_>>()?;
        if q_i.len() != DK || r_i.len() != n_cands || cands.iter().any(|c| c.len() != DK) {
            return Err(invalid("query payload"));
        }
        self.with_realm(realm, |this, rm| this.query_body(rm, realm, &q_i, &r_i, &cands))
    }

    fn query_body(
        &mut self,
        rm: &mut Realm,
        realm: u64,
        q_i: &[u64],
        r_i: &[u64],
        cands: &[Vec<u64>],
    ) -> io::Result<Step> {
        let n_cands = cands.len();
        let id = self.mesh.id;
        let rejected = || Step::Destroy(W::default().u8(0).0);
        let b = rm.pending_query_batch.take().unwrap_or_else(|| rm.take_batch());
        let alpha = rm.alpha;
        let state_head = rm.state_head();
        if rm.chain_heads[id] != state_head {
            return Err(invalid("live query head changed"));
        }

        let mut qr_in = Zeroizing::new(Vec::with_capacity(DK + n_cands));
        qr_in.extend_from_slice(q_i);
        qr_in.extend_from_slice(r_i);
        let qr_mac = rm.ole.authenticate_batch(&mut self.mesh, &mut self.rng, alpha, &qr_in)?;
        let xq = Self::slice_avec(&qr_in, &qr_mac, 0, DK);
        let out_mask = Self::slice_avec(&qr_in, &qr_mac, DK, n_cands);

        let eids: Vec<u64> = rm.table.keys().copied().collect();
        let num_e = eids.len();

        if num_e == 0 {
            // Score is 0 for all candidates; open [0 + out_mask] with SPDZ MAC check.
            let u_all_b = self.mesh.commit_reveal(&mut self.rng, b"pm/q-u0", &fp_bytes(&out_mask.v), false)?;
            let mut u_open = vec![0u64; n_cands];
            for ub in &u_all_b {
                let v = fp_from(ub)?;
                if v.len() != n_cands { return Err(invalid("query output mask length")); }
                for j in 0..n_cands {
                    u_open[j] = field::add(u_open[j], v[j]);
                }
            }
            let mut tr = W::default().u64(realm).u64(b).0;
            tr.extend_from_slice(b"hfhss/plastic-memory/query-empty/v3");
            tr.extend_from_slice(&commit(&fp_bytes(&u_open)));
            let mut chi_u = challenge(&tr);
            let sigma = mac_check_term(&mut chi_u, alpha, &u_open, &out_mask.m);
            let rev = self.mesh.commit_reveal(&mut self.rng, b"pm/q-sig0", &sigma.to_bytes(), self.fault == Fault::RushingForgery)?;
            if sum_canonical_ext(&rev)? != Ext5::ZERO {
                return Ok(rejected());
            }
            if self.fault == Fault::TamperQueryScore && !u_open.is_empty() {
                u_open[0] = field::add(u_open[0], 1);
            }
            let digest = query_reply_digest(realm, b, id, &state_head, &u_open);
            let sig = self.signing_key.sign(&digest).0;
            return Ok(Step::Keep(
                W::default()
                    .u8(1)
                    .u64(b)
                    .bytes(&state_head)
                    .fps(&u_open)
                    .bytes(&sig)
                    .0,
            ));
        }

        // Step 1: Authenticated dot products [b_e] = <[V_e], [xq]> via N-of-N Beaver masks (tx, tx_comp, tys).
        let dot_rand = Zeroizing::new(sample_fps_os(&mut self.rng, (4 + num_e) * DK));
        let dot_macs = rm.ole.authenticate_batch(&mut self.mesh, &mut self.rng, alpha, &dot_rand)?;
        let tx = Self::slice_avec(&dot_rand, &dot_macs, 0, DK);
        let tx_comp = [
            Self::slice_avec(&dot_rand, &dot_macs, DK, DK),
            Self::slice_avec(&dot_rand, &dot_macs, 2 * DK, DK),
            Self::slice_avec(&dot_rand, &dot_macs, 3 * DK, DK),
        ];
        let mut tys = Vec::with_capacity(num_e);
        let mut open_sh = Vec::with_capacity((1 + num_e) * DK);
        let mut open_macs = Vec::with_capacity(1 + num_e);
        open_sh.extend((0..DK).map(|k| field::sub(xq.v[k], tx.v[k])));
        open_macs.push((0..DK).map(|k| xq.m[k] - tx.m[k]).collect::<Vec<_>>());

        // Also compute local [a_{e,j}] = <c_j, [U_e]>.
        let mut a_val = Vec::with_capacity(num_e * n_cands);
        let mut a_mac = Vec::with_capacity(num_e * n_cands);
        for (ei, &eid) in eids.iter().enumerate() {
            let ep = &rm.table[&eid];
            let ty = Self::slice_avec(&dot_rand, &dot_macs, (4 + ei) * DK, DK);
            open_sh.extend((0..DK).map(|k| field::sub(ep.v.v[k], ty.v[k])));
            open_macs.push((0..DK).map(|k| ep.v.m[k] - ty.m[k]).collect::<Vec<_>>());
            tys.push(ty);
            for c in cands {
                a_val.push(dot(c, &ep.u.v));
                a_mac.push(ext_lincomb(c, &ep.u.m));
            }
        }

        let z_res =
            Self::auth_dot_triples(&mut self.mesh, &mut self.rng, &mut rm.ole, alpha, b, &tx, &tx_comp, &tys, b"pm/q-dot")?;
        let Some((z_val, z_mac)) = z_res else {
            return Ok(rejected());
        };
        let Some((ta, tb, tc_val, tc_mac)) = self.auth_elem_triples(&mut rm.ole, alpha, b, num_e * n_cands)? else {
            return Ok(rejected());
        };

        // Open eps = xq - tx and delta_e = V_e - ty_e, and MAC-check all of them.
        let del_all = self.mesh.commit_reveal(&mut self.rng, b"pm/q-del", &fp_bytes(&open_sh), false)?;
        let mut open_vec = vec![0u64; (1 + num_e) * DK];
        for db in &del_all {
            let v = fp_from(db)?;
            if v.len() != open_vec.len() {
                return Ok(rejected());
            }
            for k in 0..open_vec.len() {
                open_vec[k] = field::add(open_vec[k], v[k]);
            }
        }
        let eps = &open_vec[0..DK];
        let delta = &open_vec[DK..];
        let mut tr = W::default().u64(realm).u64(b).0;
        tr.extend_from_slice(b"hfhss/plastic-memory/query/v3");
        tr.extend_from_slice(&commit(&fp_bytes(&open_vec)));
        let mut chi = challenge(&tr);
        let mut sigma = mac_check_term(&mut chi, alpha, eps, &open_macs[0]);
        for ei in 0..num_e {
            sigma += mac_check_term(&mut chi, alpha, &delta[ei * DK..(ei + 1) * DK], &open_macs[1 + ei]);
        }

        // Assemble authenticated [b_e] = <[V_e], [xq]>.
        let mut b_val = Vec::with_capacity(num_e);
        let mut b_mac = Vec::with_capacity(num_e);
        for ei in 0..num_e {
            let de = &delta[ei * DK..(ei + 1) * DK];
            let ed = dot(eps, de);
            let bv = beaver_share(id, &tx.v, &tys[ei].v, z_val[ei], eps, de);
            let bm = z_mac[ei]
                + ext_lincomb(de, &tx.m)
                + ext_lincomb(eps, &tys[ei].m)
                + alpha.mul_base_u64(ed);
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
                op_ab.push(field::sub(a_val[idx], ta.v[idx]));
                op_ab_m.push(a_mac[idx] - ta.m[idx]);
            }
        }
        for ei in 0..num_e {
            for j in 0..n_cands {
                let idx = ei * n_cands + j;
                op_ab.push(field::sub(b_val[ei], tb.v[idx]));
                op_ab_m.push(b_mac[ei] - tb.m[idx]);
            }
        }
        let ab_all = self.mesh.commit_reveal(&mut self.rng, b"pm/q-ab", &fp_bytes(&op_ab), false)?;
        let mut ab_open = vec![0u64; 2 * prod_len];
        for ab in &ab_all {
            let v = fp_from(ab)?;
            if v.len() != 2 * prod_len {
                return Ok(rejected());
            }
            for k in 0..ab_open.len() {
                ab_open[k] = field::add(ab_open[k], v[k]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&ab_open)));
        let mut chi_ab = challenge(&tr);
        chi_ab.absorb_u64(0xAB);
        sigma += mac_check_term(&mut chi_ab, alpha, &ab_open, &op_ab_m);

        let mut sc_val = vec![0u64; n_cands];
        let mut sc_mac = vec![Ext5::ZERO; n_cands];
        for ei in 0..num_e {
            for j in 0..n_cands {
                let idx = ei * n_cands + j;
                let ea = ab_open[idx];
                let eb = ab_open[prod_len + idx];
                let eab = field::mul(ea, eb);
                let mut pv = field::add(field::add(tc_val[idx], field::mul(ea, tb.v[idx])), field::mul(eb, ta.v[idx]));
                if id == 0 {
                    pv = field::add(pv, eab);
                }
                let pm = tc_mac[idx]
                    + tb.m[idx].mul_base_u64(ea)
                    + ta.m[idx].mul_base_u64(eb)
                    + alpha.mul_base_u64(eab);
                sc_val[j] = field::add(sc_val[j], pv);
                sc_mac[j] += pm;
            }
        }

        // Step 3: Masked opening [u_j] = [score_j] + [out_mask_j] and custodian SPDZ MAC check.
        let u_sh: Vec<u64> = (0..n_cands).map(|j| field::add(sc_val[j], out_mask.v[j])).collect();
        let u_mac: Vec<Ext5> = (0..n_cands).map(|j| sc_mac[j] + out_mask.m[j]).collect();
        let u_all = self.mesh.commit_reveal(&mut self.rng, b"pm/q-u", &fp_bytes(&u_sh), false)?;
        let mut u_open = vec![0u64; n_cands];
        for ub in &u_all {
            let v = fp_from(ub)?;
            if v.len() != n_cands {
                return Ok(rejected());
            }
            for j in 0..n_cands {
                u_open[j] = field::add(u_open[j], v[j]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&u_open)));
        let mut chi_u = challenge(&tr);
        chi_u.absorb_u64(0x0001_0002);
        sigma += mac_check_term(&mut chi_u, alpha, &u_open, &u_mac);
        let rev = self.mesh.commit_reveal(&mut self.rng, b"pm/q-sig", &sigma.to_bytes(), self.fault == Fault::RushingForgery)?;
        if sum_canonical_ext(&rev)? != Ext5::ZERO {
            return Ok(rejected());
        }
        if self.fault == Fault::TamperQueryScore && !u_open.is_empty() {
            u_open[0] = field::add(u_open[0], 1);
        }
        let digest = query_reply_digest(realm, b, id, &state_head, &u_open);
        let sig = self.signing_key.sign(&digest).0;
        Ok(Step::Keep(
            W::default()
                .u8(1)
                .u64(b)
                .bytes(&state_head)
                .fps(&u_open)
                .bytes(&sig)
                .0,
        ))
    }

    fn revoke(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, target) = (r.u64()?, r.u64()?);
        let program: [u8; 32] = r.bytes()?.try_into().map_err(|_| invalid("erasure scope program"))?;
        let scope = ErasureScope { program, job_id: r.u64()? };
        self.with_realm(realm, |this, rm| this.revoke_body(rm, realm, target, &scope))
    }

    fn revoke_body(&mut self, rm: &mut Realm, realm: u64, target: u64, scope: &ErasureScope) -> io::Result<Step> {
        if let Some((last_target, last_scope, response)) = &rm.last_revoke {
            if *last_target == target && last_scope == scope {
                return Ok(Step::Keep(response.clone()));
            }
        }
        if !rm.table.contains_key(&target) {
            return Ok(Step::Keep(vec![0]));
        }
        let n_parties = self.mesh.n_parties();
        let prev_commits = rm.chain_heads.clone();
        let prev_c_i = rm.state_head();
        if prev_commits[self.mesh.id] != prev_c_i { return Err(invalid("live revoke head changed")); }

        let tgt = rm.table.remove(&target).expect("checked");
        let agg_u_old = rm.agg_u.clone();
        let agg_v_old = rm.agg_v.clone();
        let table_old = rm.table.clone();

        {
            let total_refresh = 2 * DK * (1 + rm.table.len());
            let rho_all = self.mesh.zero_sum_avec(&mut self.rng, total_refresh)?;
            let rho_au = Self::slice_avec(&rho_all.v, &rho_all.m, 0, DK);
            let rho_av = Self::slice_avec(&rho_all.v, &rho_all.m, DK, DK);
            if self.fault != Fault::LazyRevocation {
                rm.agg_u.sub_assign(&tgt.u);
                rm.agg_v.sub_assign(&tgt.v);
            }
            rm.agg_u.add_assign(&rho_au);
            rm.agg_v.add_assign(&rho_av);
            let mut rho_tab = Vec::with_capacity(rm.table.len());
            for (idx, ep) in rm.table.values_mut().enumerate() {
                let base = 2 * DK * (1 + idx);
                let ru = Self::slice_avec(&rho_all.v, &rho_all.m, base, DK);
                let rv = Self::slice_avec(&rho_all.v, &rho_all.m, base + DK, DK);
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
                    m.push((rm.agg_u.m[k] - agg_u_old.m[k]) + tgt.u.m[k]);
                }
                for k in 0..DK {
                    v.push(field::add(field::sub(rm.agg_v.v[k], agg_v_old.v[k]), tgt.v.v[k]));
                    m.push((rm.agg_v.m[k] - agg_v_old.m[k]) + tgt.v.m[k]);
                }
                for (e, cur) in &rm.table {
                    let old = &table_old[e];
                    v.extend((0..DK).map(|k| field::sub(cur.u.v[k], old.u.v[k])));
                    m.extend((0..DK).map(|k| cur.u.m[k] - old.u.m[k]));
                    v.extend((0..DK).map(|k| field::sub(cur.v.v[k], old.v.v[k])));
                    m.extend((0..DK).map(|k| cur.v.m[k] - old.v.m[k]));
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

            // Live-state SPDZ MAC check over (agg_u, agg_v, table) under fresh N-of-N B61Ext5 mask [r].
            let _b = rm.take_batch();
            let alpha = rm.alpha;
            let mask_v = Zeroizing::new(sample_fps_os(&mut self.rng, 5));
            let mask_m = rm.ole.authenticate_batch(&mut self.mesh, &mut self.rng, alpha, &mask_v)?;
            let mut ch = challenge(&ptr);
            ch.absorb_u64(0x5747);
            let mut y = Ext5::from_raw_u64s([mask_v[0], mask_v[1], mask_v[2], mask_v[3], mask_v[4]])
                .expect("canonical sample_fps_os");
            let mut mac = (0..5).fold(Ext5::ZERO, |a, j| a + x_pow(j) * mask_m[j]);
            for vec in [&rm.agg_u, &rm.agg_v].into_iter().chain(rm.table.values().flat_map(|ep| [&ep.u, &ep.v])) {
                for k in 0..vec.v.len() {
                    let c = field::sample_ext5(&mut ch);
                    y += c.mul_base_u64(vec.v[k]);
                    mac += c * vec.m[k];
                }
            }
            let mut trip = Vec::with_capacity(120);
            trip.extend_from_slice(&pi_val.to_bytes());
            trip.extend_from_slice(&pi_mac.to_bytes());
            trip.extend_from_slice(&y.to_bytes());
            let trip_all = self.mesh.commit_reveal(&mut self.rng, b"pm/revoke-trip", &trip, self.fault == Fault::RushingForgery)?;
            let mut pi = vec![[Ext5::ZERO; 4]; n_parties];
            let mut y_all = Ext5::ZERO;
            for j in 0..n_parties {
                if trip_all[j].len() != 120 {
                    return Err(invalid("revoke trip len"));
                }
                pi[j][0] = canonical_ext(&trip_all[j][0..40])?;
                pi[j][1] = canonical_ext(&trip_all[j][40..80])?;
                pi[j][2] = canonical_ext(&trip_all[j][80..120])?;
                y_all += pi[j][2];
            }
            let sigma = mac - alpha * y_all;
            let rev = self.mesh.commit_reveal(&mut self.rng, b"pm/revoke-sig", &sigma.to_bytes(), self.fault == Fault::RushingForgery)?;
            for j in 0..n_parties {
                if rev[j].len() != 40 {
                    return Err(invalid("revoke sig len"));
                }
                pi[j][3] = canonical_ext(&rev[j])?;
            }
            let sum_pi = |k: usize| pi.iter().fold(Ext5::ZERO, |acc, row| acc + row[k]);
            let ok = distinct_heads(&prev_commits) && distinct_heads(&commits)
                && (0..n_parties).all(|i| prev_commits[i] != commits[i]) && y_all != Ext5::ZERO
                && sum_pi(3) == Ext5::ZERO
                && sum_pi(0) == Ext5::ZERO
                && sum_pi(1) == Ext5::ZERO;
            let all_tags: Vec<[u8; 32]> =
                (0..n_parties).map(|j| erasure_transcript_tag(j, realm, target, &prev_commits, &commits, &pi)).collect();
            let tag_i = all_tags[self.mesh.id];
            let core_bytes = encode_erasure_core(realm, target, &commits, &pi, &all_tags);
            let attest_digest = erasure_attestation_digest(scope, realm, target, &prev_commits, &commits, &core_bytes);
            let pk_i = self.verifying_key_bytes();
            // Honest custodians refuse to sign a failed revocation check.
            let sig_i: [u8; SIGNATURE_LEN] = if ok {
                erasure_sign(&self.signing_key, &attest_digest)
            } else {
                [0u8; SIGNATURE_LEN]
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
            // A rejected revocation means a custodian deviated: the realm, target included, is
            // destroyed rather than rolled back.
            if !ok {
                return Ok(Step::Destroy(response));
            }
            rm.chain_heads = commits;
            rm.last_revoke = Some((target, *scope, response.clone()));
            Ok(Step::Keep(response))
        }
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
    pub custodian_ok: Vec<bool>,
}

pub struct PlasticOwner {
    pub links: Vec<Link>,
    custodian_pks: Vec<CustodianPk>,
    realm_commits: HashMap<u64, Vec<[u8; 32]>>,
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

fn split_n_os(rng: &mut OsEntropy, n_parties: usize, target: &[u64]) -> io::Result<Vec<Zeroizing<Vec<u64>>>> {
    if !(MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&n_parties) {
        return Err(invalid("invalid custodian committee size"));
    }
    if target.iter().any(|&v| v >= P61) {
        return Err(invalid("unreduced owner field element"));
    }
    let n = target.len();
    let mut shares = Vec::with_capacity(n_parties);
    let mut rem = target.to_vec();
    for _ in 0..(n_parties - 1) {
        let s = Zeroizing::new(sample_fps_os(rng, n));
        for k in 0..n {
            rem[k] = field::sub(rem[k], s[k]);
        }
        shares.push(s);
    }
    shares.push(Zeroizing::new(rem));
    Ok(shares)
}

impl PlasticOwner {
    /// Ergonomic 3-custodian connection (`n_custodians = 3`).
    pub fn connect(dir: &Path) -> io::Result<Self> {
        Self::connect_n(3, dir)
    }

    /// Connect to an `n_custodians`-custodian committee (`2 <= n_custodians <= 64`).
    pub fn connect_n(n_custodians: usize, dir: &Path) -> io::Result<Self> {
        if !(MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&n_custodians) {
            return Err(invalid("invalid custodian committee size"));
        }
        Ok(Self {
            links: (0..n_custodians)
                .map(|i| Link::new(connect_retry(&dir.join(format!("pm-owner{i}.sock")))))
                .collect(),
            custodian_pks: vec![[0u8; PUBLIC_KEY_LEN]; n_custodians],
            realm_commits: HashMap::new(),
        })
    }

    /// Authenticate the first genesis response against an externally provisioned `N`-custodian committee.
    pub fn connect_pinned(dir: &Path, keys: impl AsRef<[CustodianPk]>) -> io::Result<Self> {
        let keys = keys.as_ref();
        if !(MIN_CUSTODIANS..=MAX_CUSTODIANS).contains(&keys.len()) || !distinct_heads(keys) {
            return Err(invalid("invalid committee"));
        }
        let mut owner = Self::connect_n(keys.len(), dir)?;
        owner.custodian_pks = keys.to_vec();
        Ok(owner)
    }

    /// Number of custodians `N` connected to this owner session.
    pub fn n_custodians(&self) -> usize {
        self.links.len()
    }

    /// Anchor known prior state commitments on a reconnected session backed by persistent operator state.
    pub fn track_realm(&mut self, realm: u64, commits: impl AsRef<[[u8; 32]]>) -> io::Result<()> {
        let commits = commits.as_ref();
        if commits.len() != self.n_custodians() || !distinct_heads(commits) {
            return Err(invalid("invalid realm state commits"));
        }
        self.realm_commits.insert(realm, commits.to_vec());
        Ok(())
    }

    /// Ed448 verifying keys reported by the `N` custodians on setup.
    pub fn custodian_pks(&self) -> Vec<CustodianPk> {
        self.custodian_pks.clone()
    }

    /// Latest tracked state commitments for `realm` (chained across setup, ingests, and revocations).
    pub fn realm_state_commits(&self, realm: u64) -> Option<Vec<[u8; 32]>> {
        self.realm_commits.get(&realm).cloned()
    }

    fn call_all(&mut self, msgs: Vec<Vec<u8>>) -> io::Result<Vec<Vec<u8>>> {
        if msgs.len() != self.links.len() {
            return Err(invalid("owner message count mismatch"));
        }
        for (l, m) in self.links.iter_mut().zip(msgs.iter()) {
            l.send(m)?;
        }
        let mut out = Vec::with_capacity(self.links.len());
        for l in self.links.iter_mut() {
            out.push(l.recv()?);
        }
        if let Some(realm) = out.iter().find_map(|reply| parse_poisoned_reply(reply)) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, RealmPoisoned { realm }));
        }
        Ok(out)
    }

    fn broadcast(&mut self, msg: Vec<u8>) -> io::Result<Vec<Vec<u8>>> {
        let n = self.n_custodians();
        self.call_all(vec![msg; n])
    }

    pub fn setup(&mut self, realm: u64) -> io::Result<u64> {
        let n_parties = self.n_custodians();
        let r = self.broadcast(W::default().u8(cmd::SETUP).u64(realm).0)?;
        let mut seed_bytes = 0u64;
        let mut keys = self.custodian_pks.clone();
        let mut init_commits = vec![[0u8; 32]; n_parties];
        for (i, rep) in r.iter().enumerate() {
            // u64 seed_bytes || len-prefixed pk (57) || len-prefixed init commit (32) || Ed448 sig (114).
            if rep.len() != 8 + 8 + PUBLIC_KEY_LEN + 8 + 32 + SIGNATURE_LEN
                || rep[8..16] != (PUBLIC_KEY_LEN as u64).to_le_bytes()
                || rep[16 + PUBLIC_KEY_LEN..24 + PUBLIC_KEY_LEN] != 32u64.to_le_bytes()
            {
                return Err(invalid("signed setup framing"));
            }
            let mut rr = R::new(rep);
            let sb = rr.u64()?;
            if i == 0 {
                seed_bytes = sb;
            }
            let pk: CustodianPk = rr.bytes()?.try_into().map_err(|_| invalid("custodian_pk"))?;
            let ic: [u8; 32] = rr.bytes()?.try_into().map_err(|_| invalid("init_commit"))?;
            if keys[i] == [0u8; PUBLIC_KEY_LEN] {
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
        let n_parties = self.n_custodians();
        let prev = self.realm_commits.get(&realm).ok_or_else(|| invalid("unknown realm head"))?.clone();
        let (u_sh, v_sh, b_sh) = {
            let mut rng = OsEntropy::open()?;
            (
                split_n_os(&mut rng, n_parties, &payload.u)?,
                split_n_os(&mut rng, n_parties, &payload.v)?,
                split_n_os(&mut rng, n_parties, &payload.beta)?,
            )
        };
        let msgs: Vec<Vec<u8>> = (0..n_parties)
            .map(|i| {
                W::default()
                    .u8(cmd::INGEST_COMMIT)
                    .u64(realm)
                    .u64(eid)
                    .fps(&u_sh[i])
                    .fps(&v_sh[i])
                    .fps(&b_sh[i])
                    .0
            })
            .collect();
        let r = self.call_all(msgs)?;
        let mut parts = Vec::with_capacity(n_parties);
        let (mut batch, mut eps_commit) = (0u64, [0u8; 32]);
        for (i, rep) in r.iter().enumerate() {
            if rep.len() != 241 + SIGNATURE_LEN || [(9,32), (49,32), (89,32), (129,40)].iter()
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
                zero: Ext3([rr.u64()?, rr.u64()?, rr.u64()?]),
                n_x: rr.u64()?,
                n_u: rr.u64()?,
                freivalds: Ext3([rr.u64()?, rr.u64()?, rr.u64()?]),
                reject,
            });
        }
        let receipt = EpisodeUpdateReceipt { realm, episode: eid, batch, eps_commit, parts };
        if receipt.parts.iter().any(|p| {
            [p.n_x, p.n_u].iter().any(|&v| v >= P61)
                || p.zero.0.iter().any(|&v| v >= P61)
                || p.freivalds.0.iter().any(|&v| v >= P61)
        }) {
            return Err(invalid("noncanonical ingest scalar"));
        }
        let (_, zero, fr, nx, nu) = receipt.totals();
        let heads: Vec<[u8; 32]> = receipt.parts.iter().map(|part| part.state_commit).collect();
        let scalar_totals = [zero.0[0], zero.0[1], zero.0[2], nx, nu, fr.0[0], fr.0[1], fr.0[2]];
        for (i, reply) in r.iter().enumerate() {
            let context = head_context(&prev[i], &heads, &scalar_totals);
            verify_head(reply, &self.custodian_pks[i], cmd::INGEST_COMMIT, realm, eid, i, &context)?;
        }
        let verdict = receipt.verify();
        if verdict.is_ok() {
            if !distinct_heads(&heads) || (0..n_parties).any(|i| heads[i] == prev[i]) {
                return Err(invalid("invalid ingest transition"));
            }
            self.realm_commits.insert(realm, heads);
        }
        let dcbor_bytes = receipt.to_dcbor().len();
        Ok(IngestOutcome { receipt, verdict, dcbor_bytes })
    }

    /// Returns authenticated scores `STEP_DEN * c_j^T (I + dW) q`, or `None` on MAC/consistency rejection.
    /// A rejection reported by the custodians themselves has destroyed the realm; the next call on
    /// it fails with [`RealmPoisoned`].
    pub fn query(&mut self, realm: u64, q: &[i64], cands: &[Vec<i64>]) -> io::Result<Option<Vec<Score>>> {
        assert_eq!(q.len(), DK);
        let n = cands.len();
        if !(1..=64).contains(&n) {
            return Err(invalid("candidate count"));
        }
        let n_parties = self.n_custodians();
        let qf: Zeroizing<Vec<u64>> = Zeroizing::new(q.iter().map(|&v| field::from_i64(v)).collect());
        let (q_sh, r_sh) = {
            let mut rng = OsEntropy::open()?;
            let q_sh = split_n_os(&mut rng, n_parties, &qf)?;
            let r_sh: Vec<Zeroizing<Vec<u64>>> = (0..n_parties).map(|_| Zeroizing::new(sample_fps_os(&mut rng, n))).collect();
            (q_sh, r_sh)
        };
        let r_out: Zeroizing<Vec<u64>> = Zeroizing::new(
            (0..n)
                .map(|j| r_sh.iter().fold(0u64, |acc, s| field::add(acc, s[j])))
                .collect(),
        );

        let mut cand_tail = W::default().u64(n as u64);
        for c in cands {
            assert_eq!(c.len(), DK);
            let cf: Vec<u64> = c.iter().map(|&v| field::from_i64(v)).collect();
            cand_tail = cand_tail.fps(&cf);
        }
        let msgs: Vec<Vec<u8>> = (0..n_parties)
            .map(|i| {
                let mut w = W::default().u8(cmd::QUERY).u64(realm).fps(&q_sh[i]).fps(&r_sh[i]);
                w.0.extend_from_slice(&cand_tail.0);
                w.0
            })
            .collect();
        let r = self.call_all(msgs)?;
        if r.iter().any(|rep| rep.as_slice() == [0u8]) {
            return Ok(None);
        }
        let prior = self.realm_commits.get(&realm).ok_or_else(|| invalid("unknown realm head"))?;
        let expected_len = 65 + 8 * n + SIGNATURE_LEN;
        let mut batches = Vec::with_capacity(n_parties);
        let mut us = Vec::with_capacity(n_parties);
        for (i, rep) in r.iter().enumerate() {
            if rep.len() != expected_len {
                return Err(invalid("signed query framing"));
            }
            let mut rr = R::new(rep);
            if rr.u8()? != 1 {
                return Err(invalid("query status"));
            }
            let b_i = rr.u64()?;
            let head_i: [u8; 32] = rr.bytes()?.try_into().map_err(|_| invalid("query state_head"))?;
            let u_i = rr.fps()?;
            let sig_i: [u8; SIGNATURE_LEN] = rr.bytes()?.try_into().map_err(|_| invalid("query signature"))?;
            if u_i.len() != n {
                return Err(invalid("query score length"));
            }
            let digest = query_reply_digest(realm, b_i, i, &head_i, &u_i);
            verify_ed448_strict(&self.custodian_pks[i], &digest, &sig_i)
                .map_err(|_| invalid("invalid query reply signature"))?;
            if head_i != prior[i] {
                return Err(invalid("query state head mismatch"));
            }
            batches.push(b_i);
            us.push(u_i);
        }
        if batches.iter().skip(1).any(|&b_i| b_i != batches[0]) || us.iter().skip(1).any(|u| u != &us[0]) {
            return Ok(None);
        }
        let mut out = Vec::with_capacity(n);
        for (j, c) in cands.iter().enumerate() {
            let mem = field::to_centered(field::sub(us[0][j], r_out[j]));
            let base = STEP_DEN as i64 * c.iter().zip(q).map(|(a, b)| a * b).sum::<i64>();
            out.push(Score { base, memory: mem });
        }
        Ok(Some(out))
    }

    /// Erase episode `target` and collect the `N`-custodian receipt, attested for the settlement `scope`.
    /// All-`false` `custodian_ok` means the custodians rejected the revocation and destroyed the realm.
    pub fn revoke_episode(&mut self, realm: u64, target: u64, scope: &ErasureScope) -> io::Result<RevokeOutcome> {
        let n_parties = self.n_custodians();
        let prior = self.realm_state_commits(realm).ok_or_else(|| invalid("unknown realm chain head"))?;
        let request = W::default().u8(cmd::REVOKE).u64(realm).u64(target).bytes(&scope.program).u64(scope.job_id).0;
        let r = self.broadcast(request)?;
        let mut custodian_ok = vec![false; n_parties];
        let mut prev_commits = vec![[0u8; 32]; n_parties];
        let mut commits = vec![[0u8; 32]; n_parties];
        let mut pi = vec![[Ext5::ZERO; 4]; n_parties];
        let mut transcript_tags = vec![[0u8; 32]; n_parties];
        let mut custodian_pks = vec![[0u8; PUBLIC_KEY_LEN]; n_parties];
        let mut signatures = vec![[0u8; SIGNATURE_LEN]; n_parties];
        for (i, rep) in r.iter().enumerate() {
            let (&status, mut fields) = rep.split_first().ok_or_else(|| invalid("missing revoke status"))?;
            if status == 0 && fields.is_empty() { return Err(invalid("unknown episode")); }
            if status > 1 { return Err(invalid("invalid revoke status")); }
            custodian_ok[i] = status == 1;
            prev_commits[i] = revoke_field(&mut fields)?;
            commits[i] = revoke_field(&mut fields)?;
            for element in &mut pi[i] {
                let raw: [u8; 40] = revoke_field(&mut fields)?;
                *element = field::decode_ext5(&raw)?;
            }
            transcript_tags[i] = revoke_field(&mut fields)?;
            custodian_pks[i] = revoke_field(&mut fields)?;
            signatures[i] = revoke_field(&mut fields)?;
            if !fields.is_empty() { return Err(invalid("trailing revocation data")); }
        }
        let receipt = ErasureReceipt {
            realm,
            target,
            prev_commits,
            commits: commits.clone(),
            pi,
            transcript_tags,
            custodian_pks,
            signatures,
        };
        if custodian_ok.iter().all(|&b| b) {
            receipt.verify(scope, &self.custodian_pks, &prior).map_err(|why| invalid(&format!("invalid revocation: {why:?}")))?;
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
        let key = Ed448SigningKey::from_seed([8; SECRET_KEY_LEN]);
        let pk = key.verifying_key().0;
        for op in [cmd::SETUP, cmd::INGEST_COMMIT] {
            let prev = [3; 32];
            let mut reply = vec![5; 48];
            let sig = key.sign(&head_digest(op, 7, 11, 2, &prev, &reply));
            reply.extend(sig.0);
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

    #[test]
    fn signatures_bind_query_replies_to_realm_batch_role_state_head_and_scores() {
        let key = Ed448SigningKey::from_seed([9; SECRET_KEY_LEN]);
        let pk = key.verifying_key().0;
        let head = [0x42u8; 32];
        let scores = [11u64, 22, 33, 44];
        let digest = query_reply_digest(7, 13, 2, &head, &scores);
        let sig = key.sign(&digest).0;
        assert!(verify_ed448_strict(&pk, &digest, &sig).is_ok());

        for bad_digest in [
            query_reply_digest(8, 13, 2, &head, &scores),
            query_reply_digest(7, 14, 2, &head, &scores),
            query_reply_digest(7, 13, 1, &head, &scores),
            query_reply_digest(7, 13, 2, &[0x43u8; 32], &scores),
            query_reply_digest(7, 13, 2, &head, &[11u64, 22, 33, 45]),
        ] {
            assert!(verify_ed448_strict(&pk, &bad_digest, &sig).is_err());
        }
    }
}

#[cfg(test)]
mod realm_lifecycle_tests {
    use super::*;

    /// Run three in-process custodians on `states` until the owner closure returns.
    fn session(states: &mut [PlasticCustodianState; 3], seeds: &[[u8; SECRET_KEY_LEN]; 3], drive: impl FnOnce(&mut PlasticOwner)) {
        let mut tag = [0u8; 8];
        OsEntropy::open().unwrap().fill(&mut tag);
        let hex: String = tag.iter().map(|b| format!("{b:02x}")).collect();
        let dir = std::env::temp_dir().join(format!("pmt-life-{}-{hex}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let pks: [CustodianPk; 3] = std::array::from_fn(|i| Ed448SigningKey::from_seed(seeds[i]).verifying_key().0);
        std::thread::scope(|sc| {
            let handles: Vec<_> = states
                .iter_mut()
                .enumerate()
                .map(|(i, st)| {
                    let (d, sk) = (dir.clone(), Ed448SigningKey::from_seed(seeds[i]));
                    sc.spawn(move || {
                        PlasticCustodian::start_with_key_and_fault(i, &d, sk, Fault::Honest)?.serve_with_state(st, [7; 32])
                    })
                })
                .collect();
            let mut owner = PlasticOwner::connect_pinned(&dir, pks).unwrap();
            drive(&mut owner);
            owner.shutdown().unwrap();
            for h in handles {
                h.join().unwrap().unwrap();
            }
        });
        for i in 0..3 {
            let _ = std::fs::remove_file(dir.join(format!("pm-peer{i}.sock")));
            let _ = std::fs::remove_file(dir.join(format!("pm-owner{i}.sock")));
        }
        let _ = std::fs::remove_dir(&dir);
    }

    #[test]
    fn destroyed_realm_is_wiped_and_only_check_in_revives_a_checked_out_realm() {
        let mut rng = OsEntropy::open().unwrap();
        let seeds: [[u8; SECRET_KEY_LEN]; 3] = std::array::from_fn(|_| {
            let mut seed = [0u8; SECRET_KEY_LEN];
            rng.fill(&mut seed);
            seed
        });
        let pks: [CustodianPk; 3] = std::array::from_fn(|i| Ed448SigningKey::from_seed(seeds[i]).verifying_key().0);
        let mut states: [PlasticCustodianState; 3] =
            std::array::from_fn(|i| PlasticCustodianState::new(pks[i], i, 7, [7; 32], [9; 32]));
        session(&mut states, &seeds, |owner| {
            owner.setup(7).unwrap();
            let x: Vec<i64> = (0..DK).map(|i| (i % 41) as i64 - 20).collect();
            let t: Vec<i64> = (0..DK).map(|i| ((i * 11 + 5) % 41) as i64 - 20).collect();
            owner.ingest(7, 1, &IngestPayload::honest(&x, &t)).unwrap().verdict.unwrap();
        });

        let table = &mut states[0].realms;
        // Checked out: already poisoned, so a body that never returns leaves it destroyed.
        let rm = table.check_out(7).unwrap();
        assert!(table.poisoned.contains(&7) && !table.live.contains_key(&7));
        assert_eq!(realm_poisoned(&table.get(7).err().unwrap()), Some(RealmPoisoned { realm: 7 }));
        assert!(table.check_out(7).is_err());
        table.check_in(7, rm);
        assert!(table.get(7).is_ok() && !table.poisoned.contains(&7));

        // The wipe every destroyed realm goes through reaches the MAC key share, both shares of
        // the state, and all four OT-extension endpoints (`delta` and every base-OT seed).
        let mut rm = table.check_out(7).unwrap();
        assert!(!rm.is_wiped() && !rm.ole.is_zeroized() && rm.alpha != Ext5::ZERO);
        rm.zeroize();
        assert!(rm.is_wiped() && rm.ole.is_zeroized());
        assert_eq!((rm.alpha, rm.head_salt), (Ext5::ZERO, [0u8; 32]));
        PlasticCustodian::destroy(rm);
        assert!(states[0].realm_is_poisoned(7) && states[0].realm_snapshot(7).is_none());
        assert_eq!(realm_poisoned(&states[0].realms.get_mut(7).err().unwrap()), Some(RealmPoisoned { realm: 7 }));
        assert_eq!(states[0].realms.get(8).err().unwrap().to_string(), "unknown realm");
    }

    #[test]
    fn poisoned_reply_frame_is_distinct_from_every_command_reply() {
        let frame = poisoned_reply(0x0102_0304_0506_0708);
        assert_eq!(parse_poisoned_reply(&frame), Some(0x0102_0304_0506_0708));
        assert_eq!(frame[0], 0xFF);
        // Status bytes and reject codes of real replies are all below 0xFF.
        for reply in [&[0u8][..], &[1], &[0; 8], &[5; 241 + SIGNATURE_LEN], &frame[..frame.len() - 1], &[frame.as_slice(), &[0]].concat()] {
            assert_eq!(parse_poisoned_reply(reply), None);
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
