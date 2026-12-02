// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Revocable 3-custodian template custody over a peer-to-peer `UnixStream` mesh.
//!
//! - **Enroll** `t in Z^d`: the custodians expand an authenticated direct-stream mask `[r]` (batch `b`),
//!   send the owner its additive shares, the owner publishes `eps = t - r`, and each custodian stores
//!   `[t] = [r] + eps` with MAC share `m_r + alpha_i eps`. Batch `b` is punctured immediately afterwards.
//! - **Query** `q`: authenticated Beaver dot products `<q, t_e>` with `B61Ext5` SPDZ MACs and sacrifice,
//!   opened to the owner via a custodian-MAC-checked masked opening `u = s + r` plus replicated pair shares
//!   `(r_{S_i}, r_{S_{i-1}})` so the owner verifies all 3 custodians without ever learning `alpha`.
//! - **Revoke** episode `e*`: delete `[t_{e*}]`, update `[M] -= [t_{e*}]`, refresh every remaining share
//!   with fresh pairwise zero-shares (`/dev/urandom`, wiped after use), and produce a [`RevocationProof`]
//!   using commit-then-reveal exchanges, a live-state SPDZ MAC check, and per-custodian transcript binding tags.
//!
//! Production `serve()` exposes NO share-dumping audit or fault-injection wire commands.

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use zeroize::Zeroize;
use crate::entropy::OsEntropy;
use crate::field::{self, Ext5, P61};
use crate::ggm::Seed;
use crate::silent_pcg::{
    self, challenge, commit, commit_party, fp_bytes, mac_check_term, AuthShare, CustodianPcg, PublicParams,
};
use crate::turboshake::{ds, TurboShake256};
use crate::wire::{Link, R, W};

pub mod cmd {
    pub const SETUP: u8 = 1;
    pub const ENROLL_MASK: u8 = 2;
    pub const ENROLL_COMMIT: u8 = 3;
    pub const QUERY_MASK: u8 = 4;
    pub const QUERY: u8 = 5;
    pub const REVOKE: u8 = 6;
    pub const PCG_SELFTEST: u8 = 8;
    pub const SHUTDOWN: u8 = 9;
}

const LBL_ENROLL: u64 = 0;
const LBL_QUERY_X: u64 = 0;
const LBL_QUERY_X2: u64 = 1;
const LBL_QUERY_Y: u64 = 1 << 20;
const LBL_QUERY_M: u64 = 2 << 20;
const LBL_QUERY_OUT: u64 = 3 << 20;
const LBL_STATE_MASK: u64 = 4 << 20;

/// Serialized size of [`RevocationProof`]: realm + target + 3 x (state_commit + 4 B61Ext5 + transcript_tag).
pub const REVOCATION_PROOF_BYTES: usize = 16 + 3 * (32 + 4 * 40 + 32);

fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

fn pcg_err(e: silent_pcg::PcgError) -> io::Error {
    invalid(&format!("{e:?}"))
}

fn fp_from(b: &[u8]) -> io::Result<Vec<u64>> {
    if b.len() % 8 != 0 {
        return Err(invalid("fp slice length"));
    }
    let out: Vec<u64> = b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    if out.iter().any(|&v| v >= P61) {
        return Err(invalid("non-canonical fp"));
    }
    Ok(out)
}

fn x_pow(j: usize) -> Ext5 {
    let mut e = [0u64; 5];
    e[j] = 1;
    Ext5(e)
}

fn dot_fp(a: &[u64], b: &[u64]) -> u64 {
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

/// `phi_chi(v) = sum_k chi_k v_k in B61Ext5` (fresh `chi_k` from the challenge stream).
pub fn fingerprint(chi: &mut TurboShake256, v: &[u64]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for &x in v {
        acc = acc.add(Ext5::sample(chi).scale(x));
    }
    acc
}

pub fn fingerprint_ext(chi: &mut TurboShake256, v: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for x in v {
        acc = acc.add(Ext5::sample(chi).mul(*x));
    }
    acc
}

/// Local-only Byzantine fault mode for spawning an adversarial custodian in tests (NEVER a wire command).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CustodianFault {
    Honest,
    /// Skips subtracting the revoked episode from `agg`, while reporting honest-looking delta fingerprints.
    LazyRevocation,
    /// Replays pre-revocation shares after revocation.
    StaleReplay,
    /// Rushing adversary: commits to one value, then after seeing peers' reveals attempts to swap its reveal.
    RushingForgery,
    /// Perturbs one query score share when sending the masked output to the owner.
    TamperQueryScore,
}

/// Post-shutdown snapshot returned to local in-process test harnesses only (never exposed over sockets).
#[derive(Clone, Debug)]
pub struct RealmSnapshot {
    pub agg: Vec<u64>,
    pub episodes: BTreeMap<u64, Vec<u64>>,
}

struct Episode {
    t: Vec<u64>,
    mac: Vec<Ext5>,
}

struct Realm {
    pcg: CustodianPcg,
    pp: Arc<PublicParams>,
    d: usize,
    next_batch: u64,
    episodes: BTreeMap<u64, Episode>,
    agg: Vec<u64>,
    agg_mac: Vec<Ext5>,
    pending_enroll: HashMap<u64, AuthShare>,
    pending_query: Option<(u64, AuthShare)>,
}

impl Realm {
    fn take_batch(&mut self) -> u64 {
        let b = self.next_batch;
        self.next_batch += 1;
        b
    }

    fn state_bytes(&self) -> Vec<u8> {
        let mut st = W::default().u64(self.episodes.len() as u64).fps(&self.agg).0;
        for (e, ep) in &self.episodes {
            st.extend(W::default().u64(*e).fps(&ep.t).0);
        }
        st
    }

    fn snapshot(&self) -> RealmSnapshot {
        RealmSnapshot {
            agg: self.agg.clone(),
            episodes: self.episodes.iter().map(|(&e, ep)| (e, ep.t.clone())).collect(),
        }
    }
}

/// One custodian process: two peer links (to `id +- 1`) and one owner link.
pub struct Custodian {
    pub id: usize,
    peers: BTreeMap<usize, (Link, Link)>, // (reader, writer)
    owner: Link,
    realms: HashMap<u64, Realm>,
    rng: OsEntropy,
    fault: CustodianFault,
}

impl Custodian {
    /// Binds `peer{id}.sock` / `owner{id}.sock` in `dir`, connects to lower-index peers and
    /// accepts higher-index ones, then accepts the owner.
    pub fn start(id: usize, dir: &Path) -> io::Result<Self> {
        Self::start_with_fault(id, dir, CustodianFault::Honest)
    }

    /// Spawns a custodian with a local fault behavior for adversarial tests (not reachable over any wire command).
    pub fn start_with_fault(id: usize, dir: &Path, fault: CustodianFault) -> io::Result<Self> {
        let peer_l = UnixListener::bind(dir.join(format!("peer{id}.sock")))?;
        let owner_l = UnixListener::bind(dir.join(format!("owner{id}.sock")))?;
        std::fs::write(dir.join(format!("ready{id}")), b"1")?;
        let mut peers = BTreeMap::new();
        for j in 0..id {
            let path = dir.join(format!("peer{j}.sock"));
            let s = loop {
                match UnixStream::connect(&path) {
                    Ok(s) => break s,
                    Err(_) => std::thread::sleep(Duration::from_millis(5)),
                }
            };
            let mut w = Link::new(s.try_clone()?);
            w.send(&[id as u8])?;
            peers.insert(j, (Link::new(s), w));
        }
        for _ in id + 1..3 {
            let (s, _) = peer_l.accept()?;
            let mut r = Link::new(s.try_clone()?);
            let j = r.recv()?[0] as usize;
            peers.insert(j, (r, Link::new(s)));
        }
        let (o, _) = owner_l.accept()?;
        Ok(Self { id, peers, owner: Link::new(o), realms: HashMap::new(), rng: OsEntropy::open()?, fault })
    }

    fn next(&self) -> usize {
        (self.id + 1) % 3
    }
    fn prev(&self) -> usize {
        (self.id + 2) % 3
    }

    fn exchange_all(&mut self, payload: &[u8]) -> io::Result<[Vec<u8>; 3]> {
        let mut out: [Vec<u8>; 3] = Default::default();
        out[self.id] = payload.to_vec();
        let got = std::thread::scope(|sc| -> io::Result<Vec<(usize, Vec<u8>)>> {
            let mut readers = Vec::new();
            let mut handles = Vec::new();
            for (j, (r, w)) in self.peers.iter_mut() {
                handles.push(sc.spawn(move || w.send(payload)));
                readers.push((*j, r));
            }
            let mut v = Vec::new();
            for (j, r) in readers {
                v.push((j, r.recv()?));
            }
            for h in handles {
                h.join().map_err(|_| invalid("writer panicked"))??;
            }
            Ok(v)
        })?;
        for (j, v) in got {
            out[j] = v;
        }
        Ok(out)
    }

    /// Directed simultaneous exchange: send `to_next` to `next`, `to_prev` to `prev`, receive from both.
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
    fn commit_reveal(&mut self, domain: &[u8], payload: &[u8], rush_tamper: bool) -> io::Result<[Vec<u8>; 3]> {
        let salt = self.rng.seed32();
        let com = commit_party(domain, self.id, &salt, payload);
        let coms = self.exchange_all(&com)?;
        if coms.iter().any(|c| c.len() != 32) {
            return Err(invalid("commitment length"));
        }
        let digest = commit(&coms.concat());
        if self.exchange_all(&digest)?.iter().any(|echo| echo.as_slice() != digest) {
            return Err(invalid("inconsistent commitment vector"));
        }
        let mut reveal_payload = payload.to_vec();
        if rush_tamper && !reveal_payload.is_empty() {
            reveal_payload[0] ^= 1;
        }
        let mut open_msg = Vec::with_capacity(32 + reveal_payload.len());
        open_msg.extend_from_slice(&salt);
        open_msg.extend_from_slice(&reveal_payload);
        let opens = self.exchange_all(&open_msg)?;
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

    /// Sends `own` to the successor and receives the predecessor's: pairwise seed for `S_id`.
    fn pair_seed_round(&mut self, own: &Seed) -> io::Result<Seed> {
        let (n, p) = (self.next(), self.prev());
        let mut to_next = self.peers.remove(&n).expect("successor link");
        let got = std::thread::scope(|sc| -> io::Result<Vec<u8>> {
            let h = sc.spawn(|| to_next.1.send(own));
            let got = self.peers.get_mut(&p).expect("predecessor link").0.recv();
            h.join().map_err(|_| invalid("writer panicked"))??;
            got
        });
        self.peers.insert(n, to_next);
        got?.as_slice().try_into().map_err(|_| invalid("seed length"))
    }

    /// Runs the custodian loop until `SHUTDOWN` (no share-dumping audit or fault wire commands).
    pub fn serve(mut self) -> io::Result<()> {
        let _ = self.serve_inner()?;
        Ok(())
    }

    /// Runs the custodian loop until `SHUTDOWN` and returns a local state snapshot to the spawning test harness.
    pub fn serve_with_snapshot(mut self) -> io::Result<HashMap<u64, RealmSnapshot>> {
        self.serve_inner()
    }

    fn serve_inner(&mut self) -> io::Result<HashMap<u64, RealmSnapshot>> {
        loop {
            let msg = self.owner.recv()?;
            let mut r = R::new(&msg);
            let tag = r.u8()?;
            let reply = match tag {
                cmd::SETUP => self.setup(&mut r)?,
                cmd::ENROLL_MASK => self.enroll_mask(&mut r)?,
                cmd::ENROLL_COMMIT => self.enroll_commit(&mut r)?,
                cmd::QUERY_MASK => self.query_mask(&mut r)?,
                cmd::QUERY => self.query(&mut r)?,
                cmd::REVOKE => self.revoke(&mut r)?,
                cmd::PCG_SELFTEST => self.pcg_selftest(&mut r)?,
                cmd::SHUTDOWN => {
                    self.owner.send(&W::default().u8(1).0)?;
                    return Ok(self.realms.iter().map(|(&id, rm)| (id, rm.snapshot())).collect());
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
        let d = r.u64()? as usize;
        if d == 0 || d > crate::wire::MAX_FRAME / 40 {
            return Err(invalid("zero dim"));
        }
        let own = self.rng.seed32();
        let prev = self.pair_seed_round(&own)?;
        let contribution = self.rng.seed32();
        let mut domain = b"pm/setup-public/v2".to_vec();
        domain.extend_from_slice(&realm.to_le_bytes());
        let contributions = self.commit_reveal( &domain, &contribution, false)?;
        let mut public: Seed = [0; 32];
        for bytes in contributions {
            let seed: Seed = bytes.try_into().map_err(|_| invalid("setup contribution length"))?;
            for (a, b) in public.iter_mut().zip(seed) { *a ^= b; }
        }
        let pcg = CustodianPcg::new(self.id, &own, &prev);
        let seed_bytes = 2 * 32;
        self.realms.insert(realm, Realm {
            pcg,
            pp: Arc::new(PublicParams::new(public)),
            d,
            next_batch: 0,
            episodes: BTreeMap::new(),
            agg: vec![0; d],
            agg_mac: vec![Ext5::ZERO; d],
            pending_enroll: HashMap::new(),
            pending_query: None,
        });
        Ok(W::default().u64(seed_bytes).0)
    }

    fn enroll_mask(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64()?, r.u64()?);
        let rm = self.realm(realm)?;
        if rm.episodes.contains_key(&eid) {
            return Err(invalid("episode exists"));
        }
        let b = rm.take_batch();
        let mask = rm.pcg.auth_vector(&rm.pp, b, LBL_ENROLL, rm.d).map_err(pcg_err)?;
        rm.pcg.puncture(b);
        let reply = W::default().fps(&mask.val).0;
        rm.pending_enroll.insert(eid, mask);
        Ok(reply)
    }

    fn enroll_commit(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64()?, r.u64()?);
        let eps = r.fps()?;
        let id = self.id;
        let rm = self.realm(realm)?;
        if eps.len() != rm.d || eps.iter().any(|&v| v >= P61) {
            return Err(invalid("bad enroll eps"));
        }
        let mask = rm.pending_enroll.remove(&eid).ok_or_else(|| invalid("no pending mask"))?;
        let a = rm.pcg.alpha_share();
        let t: Vec<u64> = (0..rm.d).map(|k| if id == 0 { field::add(mask.val[k], eps[k]) } else { mask.val[k] }).collect();
        let mac: Vec<Ext5> = (0..rm.d).map(|k| mask.mac[k].add(a.scale(eps[k]))).collect();
        for k in 0..rm.d {
            rm.agg[k] = field::add(rm.agg[k], t[k]);
            rm.agg_mac[k] = rm.agg_mac[k].add(mac[k]);
        }
        rm.episodes.insert(eid, Episode { t, mac });
        Ok(W::default().u8(1).0)
    }

    fn query_mask(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64()?;
        let rm = self.realm(realm)?;
        let b = rm.take_batch();
        let x = rm.pcg.auth_vector(&rm.pp, b, LBL_QUERY_X, rm.d).map_err(pcg_err)?;
        let reply = W::default().fps(&x.val).0;
        rm.pending_query = Some((b, x));
        Ok(reply)
    }

    /// Actively-secure authenticated dot-product triple batch `z_j = <x, y_j>` with `B61Ext5` MACs and sacrifice.
    fn auth_dot_triples(
        &mut self,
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
        let total = 2 * n; // first n for z = <x, y_j>, next n for z' = <x', y_j>
        let id = self.id;
        let alpha = pcg.alpha_share();

        // Masks [m_p] for each custodian p's private cross-dot contribution c_p.
        let ms: [AuthShare; 3] = [
            pcg.auth_vector(pp, b, m_label_base, total).map_err(pcg_err)?,
            pcg.auth_vector(pp, b, m_label_base + 1, total).map_err(pcg_err)?,
            pcg.auth_vector(pp, b, m_label_base + 2, total).map_err(pcg_err)?,
        ];
        // Custodian `p` knows S_p (`own`) and S_{p-1} (`prev`); it needs `m_p`'s S_{p+1} component,
        // which BOTH `p+1` (its `own`) and `p+2` (its `prev`) hold.
        let to_next = fp_bytes(&ms[self.next()].rep.prev); // next needs its S_{next+1} = S_{id+2} = my prev
        let to_prev = fp_bytes(&ms[self.prev()].rep.own); // prev needs its S_{prev+1} = S_id = my own
        let (from_next_b, from_prev_b) = self.exchange_directed(&to_next, &to_prev)?;
        let from_next = fp_from(&from_next_b)?;
        let from_prev = fp_from(&from_prev_b)?;
        if from_next.len() != total || from_next != from_prev {
            return Ok(None);
        }
        let m_me_full: Vec<u64> = (0..total)
            .map(|k| field::add(field::add(ms[id].rep.own[k], ms[id].rep.prev[k]), from_next[k]))
            .collect();

        // Local pair-known parts and unique cross parts for (x, y_j) and (x2, y_j).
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
        let e_me: Vec<u64> = (0..total).map(|k| field::sub(cross_me[k], m_me_full[k])).collect();
        let e_all_b = self.commit_reveal(domain, &fp_bytes(&e_me), false)?;
        let mut e_all = Vec::with_capacity(3);
        for eb in &e_all_b {
            let v = fp_from(eb)?;
            if v.len() != total {
                return Ok(None);
            }
            e_all.push(v);
        }

        // Assemble authenticated [z_j] and [z'_j].
        let mut z_val = vec![0u64; total];
        let mut z_mac = vec![Ext5::ZERO; total];
        let prev_id = self.prev();
        for k in 0..total {
            // Pair-known parts: pair S_id (own_pair) and pair S_{id-1} (prev_pair).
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

        // Sacrifice check: r * x - x2 opened & MAC-checked, then batched check r*z_j - z'_j - <d, y_j> == 0.
        let mut tr = W::default().u64(b).0;
        tr.extend_from_slice(domain);
        for eb in &e_all_b {
            tr.extend_from_slice(&commit(eb));
        }
        let r_chal = field::sample_nonzero(&mut challenge(&tr));
        let d_len = x.val.len();
        let d_sh: Vec<u64> = (0..d_len).map(|k| field::sub(field::mul(r_chal, x.val[k]), x2.val[k])).collect();
        let d_mac: Vec<Ext5> = (0..d_len).map(|k| x.mac[k].scale(r_chal).sub(x2.mac[k])).collect();
        let d_all_b = self.commit_reveal(b"dot/sac-d", &fp_bytes(&d_sh), false)?;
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

        // Batched zero check on res_j = r * z_j - z'_j - <d_open, y_j>.
        let mut chi_res = challenge(&tr);
        chi_res.absorb_u64(0x5AC);
        let mut c_val = 0u64;
        let mut c_mac = Ext5::ZERO;
        for j in 0..n {
            let w = field::sample(&mut chi_res);
            let dy_v = dot_fp(&d_open, &ys[j].val);
            let dy_m = ext_lincomb(&d_open, &ys[j].mac);
            let rv = field::sub(field::sub(field::mul(r_chal, z_val[j]), z_val[n + j]), dy_v);
            let rm = z_mac[j].scale(r_chal).sub(z_mac[n + j]).sub(dy_m);
            c_val = field::add(c_val, field::mul(w, rv));
            c_mac = c_mac.add(rm.scale(w));
        }
        let c_all_b = self.commit_reveal(b"dot/sac-c", &c_val.to_le_bytes(), false)?;
        let mut c_open = 0u64;
        for cb in &c_all_b {
            if cb.len() != 8 {
                return Ok(None);
            }
            c_open = field::add(c_open, u64::from_le_bytes(cb[..8].try_into().unwrap()));
        }
        if c_open != 0 {
            return Ok(None);
        }
        sigma = sigma.add(c_mac.sub(alpha.scale(c_open)));
        let sig_all = self.commit_reveal(b"dot/sac-sig", &sigma.to_bytes(), false)?;
        let sig_tot = sig_all.iter().fold(Ext5::ZERO, |acc, v| acc.add(Ext5::from_bytes(v)));
        if sig_tot != Ext5::ZERO {
            return Ok(None);
        }
        z_val.truncate(n);
        z_mac.truncate(n);
        Ok(Some((z_val, z_mac)))
    }

    fn query(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64()?;
        let eps = r.fps()?;
        let id = self.id;
        let (b, x, x2, ys, out_mask, eids, alpha, del_sh, del_macs, d) = {
            let rm = self.realm(realm)?;
            if eps.len() != rm.d || eps.iter().any(|&v| v >= P61) {
                return Err(invalid("bad query eps"));
            }
            let (b, x) = rm.pending_query.take().ok_or_else(|| invalid("no query mask"))?;
            let x2 = rm.pcg.auth_vector(&rm.pp, b, LBL_QUERY_X2, rm.d).map_err(pcg_err)?;
            let eids: Vec<u64> = rm.episodes.keys().copied().collect();
            let mut ys = Vec::with_capacity(eids.len());
            let mut del_sh = Vec::with_capacity(eids.len() * rm.d);
            let mut del_macs = Vec::with_capacity(eids.len());
            for &e in &eids {
                let y = rm.pcg.auth_vector(&rm.pp, b, LBL_QUERY_Y + e, rm.d).map_err(pcg_err)?;
                let ep = &rm.episodes[&e];
                del_sh.extend((0..rm.d).map(|k| field::sub(ep.t[k], y.val[k])));
                del_macs.push((0..rm.d).map(|k| ep.mac[k].sub(y.mac[k])).collect::<Vec<_>>());
                ys.push(y);
            }
            let out_mask = rm.pcg.auth_vector(&rm.pp, b, LBL_QUERY_OUT, eids.len()).map_err(pcg_err)?;
            let alpha = rm.pcg.alpha_share();
            let d = rm.d;
            (b, x, x2, ys, out_mask, eids, alpha, del_sh, del_macs, d)
        };
        let n = eids.len();
        if n == 0 {
            let rm = self.realm(realm)?;
            rm.pcg.puncture(b);
            return Ok(W::default().u8(1).u64(0).0);
        }
        // Authenticated dot triples [z_i] = [<x, y_i>] with sacrifice.
        let (pcg_ref, pp_ref) = {
            let rm = self.realm(realm)?;
            // temporarily take realm to avoid double borrow on self
            let _ = rm;
            (0usize, 0usize)
        };
        let _ = (pcg_ref, pp_ref);
        let mut rm = self.realms.remove(&realm).ok_or_else(|| invalid("unknown realm"))?;
        let z_res = self.auth_dot_triples(&rm.pcg, &rm.pp, b, &x, &x2, &ys, LBL_QUERY_M, b"rc/query-dot")?;
        rm.pcg.puncture(b);
        self.realms.insert(realm, rm);
        let Some((z_val, z_mac)) = z_res else {
            return Ok(W::default().u8(0).0);
        };

        // Open delta_e = t_e - y_e via commit_reveal and MAC-check.
        let got_del = self.commit_reveal(b"rc/query-del", &fp_bytes(&del_sh), false)?;
        let mut delta = vec![0u64; n * d];
        for v in &got_del {
            let other = fp_from(v)?;
            if other.len() != n * d {
                return Ok(W::default().u8(0).0);
            }
            for k in 0..n * d {
                delta[k] = field::add(delta[k], other[k]);
            }
        }
        let mut tr = W::default().u64(realm).u64(b).0;
        tr.extend_from_slice(&commit(&fp_bytes(&eps)));
        tr.extend_from_slice(&commit(&fp_bytes(&delta)));
        let mut chi = challenge(&tr);
        let mut sigma = Ext5::ZERO;
        for i in 0..n {
            sigma = sigma.add(mac_check_term(&mut chi, alpha, &delta[i * d..(i + 1) * d], &del_macs[i]));
        }

        // Compute authenticated scores [s_i] and masked scores [u_i] = [s_i] + [out_mask_i].
        let mut u_sh = Vec::with_capacity(n);
        let mut u_mac = Vec::with_capacity(n);
        for i in 0..n {
            let de = &delta[i * d..(i + 1) * d];
            let ed = dot_fp(&eps, de);
            let mut sv = field::add(field::add(z_val[i], dot_fp(&x.val, de)), dot_fp(&eps, &ys[i].val));
            if id == 0 {
                sv = field::add(sv, ed);
            }
            let sm = z_mac[i]
                .add(ext_lincomb(de, &x.mac))
                .add(ext_lincomb(&eps, &ys[i].mac))
                .add(alpha.scale(ed));
            u_sh.push(field::add(sv, out_mask.val[i]));
            u_mac.push(sm.add(out_mask.mac[i]));
        }
        let u_all_b = self.commit_reveal(b"rc/query-u", &fp_bytes(&u_sh), false)?;
        let mut u_open = vec![0u64; n];
        for ub in &u_all_b {
            let v = fp_from(ub)?;
            if v.len() != n {
                return Ok(W::default().u8(0).0);
            }
            for i in 0..n {
                u_open[i] = field::add(u_open[i], v[i]);
            }
        }
        tr.extend_from_slice(&commit(&fp_bytes(&u_open)));
        let mut chi_u = challenge(&tr);
        chi_u.absorb_u64(0x0001_0001);
        sigma = sigma.add(mac_check_term(&mut chi_u, alpha, &u_open, &u_mac));
        let sig_all = self.commit_reveal(b"rc/query-sig", &sigma.to_bytes(), self.fault == CustodianFault::RushingForgery)?;
        let total = sig_all.iter().fold(Ext5::ZERO, |acc, v| acc.add(Ext5::from_bytes(v)));
        if total != Ext5::ZERO {
            return Ok(W::default().u8(0).0);
        }

        // Send owner (eids, u_open, r_own, r_prev) so owner cross-checks replicated masks & u_open.
        let mut u_send = u_open;
        if self.fault == CustodianFault::TamperQueryScore && !u_send.is_empty() {
            u_send[0] = field::add(u_send[0], 1);
        }
        let mut w = W::default().u8(1).u64(n as u64);
        for &e in &eids {
            w = w.u64(e);
        }
        w = w.fps(&u_send).fps(&out_mask.rep.own).fps(&out_mask.rep.prev);
        Ok(w.0)
    }

    fn revoke(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, target) = (r.u64()?, r.u64()?);
        let mut own = self.rng.seed32();
        let mut prev = self.pair_seed_round(&own)?;
        let refresh = |seed: &Seed, label: u64, k: usize| -> (Vec<u64>, Vec<Ext5>) {
            let mut h = TurboShake256::new(ds::REFRESH);
            h.absorb(seed).absorb(b"hfhss/revocable-custody/refresh/v2").absorb_u64(label);
            let v = (0..k).map(|_| field::sample(&mut h)).collect();
            let m = (0..k).map(|_| Ext5::sample(&mut h)).collect();
            (v, m)
        };
        let zero = |label: u64, k: usize| -> (Vec<u64>, Vec<Ext5>) {
            let (a, am) = refresh(&own, label, k);
            let (b, bm) = refresh(&prev, label, k);
            (
                a.iter().zip(&b).map(|(x, y)| field::sub(*x, *y)).collect(),
                am.iter().zip(&bm).map(|(x, y)| x.sub(*y)).collect(),
            )
        };
        let mut rm = self.realms.remove(&realm).ok_or_else(|| invalid("unknown realm"))?;
        let d = rm.d;
        let tgt = rm.episodes.remove(&target).ok_or_else(|| invalid("unknown episode"))?;
        let agg_old = rm.agg.clone();
        let agg_mac_old = rm.agg_mac.clone();
        let ep_old: BTreeMap<u64, (Vec<u64>, Vec<Ext5>)> =
            rm.episodes.iter().map(|(&e, ep)| (e, (ep.t.clone(), ep.mac.clone()))).collect();

        let (rho_agg, rho_agg_m) = zero(u64::MAX, d);
        if self.fault != CustodianFault::LazyRevocation {
            for k in 0..d {
                rm.agg[k] = field::sub(rm.agg[k], tgt.t[k]);
                rm.agg_mac[k] = rm.agg_mac[k].sub(tgt.mac[k]);
            }
        }
        for k in 0..d {
            rm.agg[k] = field::add(rm.agg[k], rho_agg[k]);
            rm.agg_mac[k] = rm.agg_mac[k].add(rho_agg_m[k]);
        }
        let mut rho_tab = Vec::new();
        let mut rho_tab_m = Vec::new();
        for (e, ep) in rm.episodes.iter_mut() {
            let (rho, rho_m) = zero(*e, d);
            for k in 0..d {
                ep.t[k] = field::add(ep.t[k], rho[k]);
                ep.mac[k] = ep.mac[k].add(rho_m[k]);
            }
            rho_tab.extend(rho);
            rho_tab_m.extend(rho_m);
        }
        own.zeroize();
        prev.zeroize();
        if self.fault == CustodianFault::StaleReplay {
            rm.agg = agg_old.clone();
            rm.agg_mac = agg_mac_old.clone();
            for (e, ep) in rm.episodes.iter_mut() {
                let (ot, om) = &ep_old[e];
                ep.t = ot.clone();
                ep.mac = om.clone();
            }
        }

        let (val_delta, mac_delta): (Vec<u64>, Vec<Ext5>) = if self.fault == CustodianFault::Honest {
            let mut v = Vec::with_capacity(d * (1 + rm.episodes.len()));
            let mut m = Vec::with_capacity(v.capacity());
            for k in 0..d {
                v.push(field::add(field::sub(rm.agg[k], agg_old[k]), tgt.t[k]));
                m.push(rm.agg_mac[k].sub(agg_mac_old[k]).add(tgt.mac[k]));
            }
            for (e, ep) in &rm.episodes {
                let (ot, om) = &ep_old[e];
                v.extend((0..d).map(|k| field::sub(ep.t[k], ot[k])));
                m.extend((0..d).map(|k| ep.mac[k].sub(om[k])));
            }
            (v, m)
        } else {
            let mut v = rho_agg;
            let mut m = rho_agg_m;
            v.extend(rho_tab);
            m.extend(rho_tab_m);
            (v, m)
        };
        drop(tgt);

        // Commit-reveal state commitments so no rushing custodian can grind chi.
        let c_i = commit(&rm.state_bytes());
        let c_all = self.commit_reveal(b"rc/revoke-c", &c_i, false)?;
        let mut commits = [[0u8; 32]; 3];
        for j in 0..3 {
            commits[j] = c_all[j].as_slice().try_into().map_err(|_| invalid("commit"))?;
        }
        let mut ptr = proof_transcript(realm, target, &commits);
        ptr.extend_from_slice(b"hfhss/revocable-custody/erasure/v2");
        let mut chi = challenge(&ptr);
        let pi_val = fingerprint(&mut chi, &val_delta);
        let pi_mac = fingerprint_ext(&mut chi, &mac_delta);

        // Live-state SPDZ MAC check under fresh B61Ext5 mask [r].
        let b = rm.take_batch();
        let mask = rm.pcg.auth_vector(&rm.pp, b, LBL_STATE_MASK, 5).map_err(pcg_err)?;
        rm.pcg.puncture(b);
        let alpha = rm.pcg.alpha_share();
        let mut ch = challenge(&ptr);
        ch.absorb_u64(0x5747);
        let mut y = Ext5(mask.val.clone().try_into().unwrap());
        let mut mac = (0..5).fold(Ext5::ZERO, |a, j| a.add(x_pow(j).mul(mask.mac[j])));
        for k in 0..d {
            let c = Ext5::sample(&mut ch);
            y = y.add(c.scale(rm.agg[k]));
            mac = mac.add(c.mul(rm.agg_mac[k]));
        }
        for ep in rm.episodes.values() {
            for k in 0..d {
                let c = Ext5::sample(&mut ch);
                y = y.add(c.scale(ep.t[k]));
                mac = mac.add(c.mul(ep.mac[k]));
            }
        }

        // Commit-reveal (pi_val, pi_mac, y) BEFORE computing sigma.
        let mut trip = Vec::with_capacity(120);
        trip.extend_from_slice(&pi_val.to_bytes());
        trip.extend_from_slice(&pi_mac.to_bytes());
        trip.extend_from_slice(&y.to_bytes());
        let trip_all = self.commit_reveal(b"rc/revoke-trip", &trip, self.fault == CustodianFault::RushingForgery)?;
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut y_all = Ext5::ZERO;
        for j in 0..3 {
            if trip_all[j].len() != 120 {
                return Err(invalid("revoke trip len"));
            }
            pi[j][0] = Ext5::from_bytes(&trip_all[j][0..40]);
            pi[j][1] = Ext5::from_bytes(&trip_all[j][40..80]);
            pi[j][2] = Ext5::from_bytes(&trip_all[j][80..120]);
            y_all = y_all.add(pi[j][2]);
        }
        let sigma = mac.sub(alpha.mul(y_all));
        let sig_all = self.commit_reveal(b"rc/revoke-sig", &sigma.to_bytes(), self.fault == CustodianFault::RushingForgery)?;
        for j in 0..3 {
            if sig_all[j].len() != 40 {
                return Err(invalid("revoke sig len"));
            }
            pi[j][3] = Ext5::from_bytes(&sig_all[j]);
        }
        let tag_i = revocation_transcript_tag(self.id, realm, target, &commits, &pi);
        self.realms.insert(realm, rm);

        let mut w = W::default().bytes(&c_i);
        for k in 0..4 {
            w = w.bytes(&pi[self.id][k].to_bytes());
        }
        w = w.bytes(&tag_i);
        Ok(w.0)
    }

    /// Distributed `2^14`-triple expansion + sacrifice + MAC check over the mesh.
    fn pcg_selftest(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64()?;
        let id = self.id;
        let t0 = Instant::now();
        let (t, t2, alpha, seed_bytes) = {
            let rm = self.realm(realm)?;
            let (b1, b2) = (rm.take_batch(), rm.take_batch());
            let t = rm.pcg.triples(&rm.pp, b1).map_err(pcg_err)?;
            let t2 = rm.pcg.triples(&rm.pp, b2).map_err(pcg_err)?;
            rm.pcg.puncture(b1);
            rm.pcg.puncture(b2);
            (t, t2, rm.pcg.alpha_share(), rm.pcg.seed_bytes())
        };
        let expand_ms = t0.elapsed().as_secs_f64() * 1e3;
        let t1 = Instant::now();
        let c = t.sacrifice_commit(&t2);
        let got = self.commit_reveal(b"rc/pcg-c", &c, false)?;
        let mut commits = [[0u8; 32]; 3];
        for j in 0..3 {
            commits[j] = got[j].as_slice().try_into().map_err(|_| invalid("commit"))?;
        }
        let (rr, tr) = silent_pcg::sacrifice_scalar(&commits);
        let (es, ds_) = t.sacrifice_open(&t2, rr);
        let mut payload = fp_bytes(&es);
        payload.extend(fp_bytes(&ds_));
        let got = self.commit_reveal(b"rc/pcg-open", &payload, false)?;
        let n = es.len();
        let (mut eps, mut del) = (vec![0u64; n], vec![0u64; n]);
        for v in &got {
            let o = fp_from(v)?;
            for k in 0..n {
                eps[k] = field::add(eps[k], o[k]);
                del[k] = field::add(del[k], o[n + k]);
            }
        }
        let tr2 = silent_pcg::sacrifice_transcript(tr, &eps, &del);
        let (sigma, cval) = t.sacrifice_verify(&t2, id, alpha, rr, &eps, &del, &tr2);
        let mut msg = sigma.to_bytes().to_vec();
        msg.extend_from_slice(&cval.to_le_bytes());
        let got = self.commit_reveal(b"rc/pcg-ver", &msg, false)?;
        let (mut s, mut cv) = (Ext5::ZERO, 0u64);
        for v in &got {
            s = s.add(Ext5::from_bytes(&v[..40]));
            cv = field::add(cv, u64::from_le_bytes(v[40..48].try_into().unwrap()));
        }
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;
        let ok = s == Ext5::ZERO && cv == 0;
        Ok(W::default().u8(ok as u8).u64(expand_ms.to_bits()).u64(verify_ms.to_bits()).u64(seed_bytes as u64).0)
    }
}

pub fn proof_transcript(realm: u64, target: u64, commits: &[[u8; 32]; 3]) -> Vec<u8> {
    let mut v = W::default().u64(realm).u64(target).0;
    for c in commits {
        v.extend_from_slice(c);
    }
    v
}

/// Transcript binding tag for custodian `id` over every field of [`RevocationProof`].
pub fn revocation_transcript_tag(id: usize, realm: u64, target: u64, commits: &[[u8; 32]; 3], pi: &[[Ext5; 4]; 3]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(b"hfhss/revocable-custody/receipt-tag/v2")
        .absorb_u64(id as u64)
        .absorb_u64(realm)
        .absorb_u64(target);
    for c in commits {
        h.absorb(c);
    }
    for row in pi {
        for x in row {
            h.absorb(&x.to_bytes());
        }
    }
    h.digest32()
}

/// Revocation proof: per custodian a state commitment, four `B61Ext5` elements
/// `[pi_val, pi_mac, y, sigma]`, and a transcript binding tag covering every field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevocationProof {
    pub realm: u64,
    pub target: u64,
    pub commits: [[u8; 32]; 3],
    pub pi: [[Ext5; 4]; 3],
    pub transcript_tags: [[u8; 32]; 3],
}

impl RevocationProof {
    pub fn parse(realm: u64, target: u64, replies: &[Vec<u8>; 3]) -> io::Result<Self> {
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut transcript_tags = [[0u8; 32]; 3];
        for (i, rep) in replies.iter().enumerate() {
            let mut r = R::new(rep);
            commits[i] = r.bytes()?.try_into().map_err(|_| invalid("commit len"))?;
            for k in 0..4 {
                let raw = r.bytes()?;
                if raw.len() != 40 || raw.chunks_exact(8).any(|c| u64::from_le_bytes(c.try_into().unwrap()) >= P61) {
                    return Err(invalid("bad ext5"));
                }
                pi[i][k] = Ext5::from_bytes(raw);
            }
            transcript_tags[i] = r.bytes()?.try_into().map_err(|_| invalid("tag len"))?;
        }
        Ok(Self { realm, target, commits, pi, transcript_tags })
    }

    pub fn wire_bytes(&self) -> usize {
        REVOCATION_PROOF_BYTES
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(REVOCATION_PROOF_BYTES);
        out.extend_from_slice(&self.realm.to_le_bytes());
        out.extend_from_slice(&self.target.to_le_bytes());
        for i in 0..3 {
            out.extend_from_slice(&self.commits[i]);
            for k in 0..4 {
                out.extend_from_slice(&self.pi[i][k].to_bytes());
            }
            out.extend_from_slice(&self.transcript_tags[i]);
        }
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != REVOCATION_PROOF_BYTES {
            return None;
        }
        let realm = u64::from_le_bytes(b[0..8].try_into().ok()?);
        let target = u64::from_le_bytes(b[8..16].try_into().ok()?);
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut transcript_tags = [[0u8; 32]; 3];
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
            transcript_tags[i] = b[off..off + 32].try_into().ok()?;
            off += 32;
        }
        Some(Self { realm, target, commits, pi, transcript_tags })
    }

    /// Strict verification over EVERY byte: non-zero distinct state commits, non-degenerate masked state,
    /// transcript binding tags, value/MAC delta relations, and live-state SPDZ MAC check.
    #[cfg(feature = "unsigned-diagnostics")]
    pub fn check_unsigned_algebra(&self) -> bool {
        if self.commits.iter().any(|c| *c == [0u8; 32]) {
            return false;
        }
        if self.commits[0] == self.commits[1] || self.commits[1] == self.commits[2] || self.commits[0] == self.commits[2] {
            return false;
        }
        let sum = |k: usize| self.pi[0][k].add(self.pi[1][k]).add(self.pi[2][k]);
        // Non-degenerate masked state fingerprint Y = phi_chi'(state) + r and non-zero individual shares.
        if sum(2) == Ext5::ZERO || self.pi.iter().all(|row| row[2] == Ext5::ZERO) {
            return false;
        }
        for i in 0..3 {
            if self.transcript_tags[i] != revocation_transcript_tag(i, self.realm, self.target, &self.commits, &self.pi) {
                return false;
            }
        }
        sum(0) == Ext5::ZERO && sum(1) == Ext5::ZERO && sum(3) == Ext5::ZERO
    }
}

/// Owner-side client holding links to the three custodians.
pub struct Owner {
    pub links: Vec<Link>,
}

impl Owner {
    pub fn connect(dir: &Path) -> io::Result<Self> {
        let mut links = Vec::new();
        for i in 0..3 {
            let path = dir.join(format!("owner{i}.sock"));
            let s = loop {
                match UnixStream::connect(&path) {
                    Ok(s) => break s,
                    Err(_) => std::thread::sleep(Duration::from_millis(5)),
                }
            };
            links.push(Link::new(s));
        }
        Ok(Self { links })
    }

    pub fn call_all(&mut self, msgs: [Vec<u8>; 3]) -> io::Result<[Vec<u8>; 3]> {
        for (l, m) in self.links.iter_mut().zip(msgs.iter()) {
            l.send(m)?;
        }
        let mut out: [Vec<u8>; 3] = Default::default();
        for (i, l) in self.links.iter_mut().enumerate() {
            out[i] = l.recv()?;
        }
        Ok(out)
    }

    pub fn broadcast(&mut self, msg: Vec<u8>) -> io::Result<[Vec<u8>; 3]> {
        self.call_all([msg.clone(), msg.clone(), msg])
    }

    fn reconstruct(replies: &[Vec<u8>; 3]) -> io::Result<Vec<u64>> {
        let parts: Vec<Vec<u64>> = replies.iter().map(|r| R::new(r).fps()).collect::<io::Result<_>>()?;
        if parts.iter().any(|p| p.len() != parts[0].len()) { return Err(invalid("reply length")); }
        Ok((0..parts[0].len()).map(|k| field::add(field::add(parts[0][k], parts[1][k]), parts[2][k])).collect())
    }

    pub fn setup(&mut self, realm: u64, d: usize) -> io::Result<u64> {
        let r = self.broadcast(W::default().u8(cmd::SETUP).u64(realm).u64(d as u64).0)?;
        R::new(&r[0]).u64()
    }

    pub fn enroll(&mut self, realm: u64, eid: u64, t: &[i64]) -> io::Result<()> {
        let r = self.broadcast(W::default().u8(cmd::ENROLL_MASK).u64(realm).u64(eid).0)?;
        let mask = Self::reconstruct(&r)?;
        let eps: Vec<u64> = t.iter().zip(&mask).map(|(v, m)| field::sub(field::from_i64(*v), *m)).collect();
        self.broadcast(W::default().u8(cmd::ENROLL_COMMIT).u64(realm).u64(eid).fps(&eps).0)?;
        Ok(())
    }

    /// Returns authenticated `(episode, <q, t_e>)` for every stored episode, or `None` on MAC/replicated-mask reject.
    pub fn query(&mut self, realm: u64, q: &[i64]) -> io::Result<Option<Vec<(u64, i64)>>> {
        let r = self.broadcast(W::default().u8(cmd::QUERY_MASK).u64(realm).0)?;
        let x = Self::reconstruct(&r)?;
        let eps: Vec<u64> = q.iter().zip(&x).map(|(v, m)| field::sub(field::from_i64(*v), *m)).collect();
        let r = self.broadcast(W::default().u8(cmd::QUERY).u64(realm).fps(&eps).0)?;
        let mut rs: Vec<R> = r.iter().map(|b| R::new(b)).collect();
        for reader in &mut rs { if reader.u8()? == 0 { return Ok(None); } }
        let n = rs[0].u64()? as usize;
        if rs[1].u64()? as usize != n || rs[2].u64()? as usize != n {
            return Ok(None);
        }
        if n > crate::wire::MAX_FRAME / 8 { return Err(invalid("response count")); }
        if n == 0 {
            return Ok(Some(Vec::new()));
        }
        let eids: Vec<Vec<u64>> = rs.iter_mut().map(|x| (0..n).map(|_| x.u64()).collect::<io::Result<Vec<_>>>()).collect::<io::Result<_>>()?;
        if eids[0] != eids[1] || eids[1] != eids[2] {
            return Ok(None);
        }
        let us: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        let r_own: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        let r_prev: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect::<io::Result<_>>()?;
        // Verify agreement on masked scores u and pairwise replicated mask consistency (catches any 1 corrupt custodian).
        if us[0].len() != n || us[0] != us[1] || us[1] != us[2] {
            return Ok(None);
        }
        if r_own[0] != r_prev[1] || r_own[1] != r_prev[2] || r_own[2] != r_prev[0] {
            return Ok(None);
        }
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let mask_i = field::add(field::add(r_own[0][i], r_own[1][i]), r_own[2][i]);
            let s = field::sub(us[0][i], mask_i);
            out.push((eids[0][i], field::to_centered(s)));
        }
        Ok(Some(out))
    }

    pub fn revoke(&mut self, realm: u64, eid: u64) -> io::Result<RevocationProof> {
        let r = self.broadcast(W::default().u8(cmd::REVOKE).u64(realm).u64(eid).0)?;
        RevocationProof::parse(realm, eid, &r)
    }

    /// Returns `(ok, max expand ms, max verify ms, seed bytes per custodian)`.
    pub fn pcg_selftest(&mut self, realm: u64) -> io::Result<(bool, f64, f64, u64)> {
        let r = self.broadcast(W::default().u8(cmd::PCG_SELFTEST).u64(realm).0)?;
        let mut ok = true;
        let (mut e, mut v, mut sb) = (0f64, 0f64, 0u64);
        for x in &r {
            let mut rr = R::new(x);
            ok &= rr.u8()? == 1;
            e = e.max(f64::from_bits(rr.u64()?));
            v = v.max(f64::from_bits(rr.u64()?));
            sb = sb.max(rr.u64()?);
        }
        Ok((ok, e, v, sb))
    }

    pub fn shutdown(&mut self) -> io::Result<()> {
        self.broadcast(W::default().u8(cmd::SHUTDOWN).0)?;
        Ok(())
    }

    pub fn bytes_moved(&self) -> u64 {
        self.links.iter().map(|l| l.sent + l.recv).sum()
    }
}
