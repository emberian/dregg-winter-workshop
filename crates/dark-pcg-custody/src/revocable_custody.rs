// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Revocable 3-custodian template custody over a peer-to-peer `UnixStream` mesh.
//!
//! - **Enroll** `t in Z^d` (biometric / episodic memory template): the custodians expand an
//!   authenticated PCG mask `[r]` (batch `b`), send the owner its additive shares, the owner
//!   publishes `eps = t - r`, and each custodian stores `[t] = [r] + eps` with MAC share
//!   `m_r + alpha_i eps`. Batch `b` is punctured from every GGM key immediately afterwards,
//!   so `r` (hence `t`, given the public `eps`) is underivable from any later key state.
//! - **Query** `q`: one masked opening `eps_q = q - x`, then Beaver dot products
//!   `<q, t_e> = z_e + <x, delta_e> + <eps_q, y_e> + <eps_q, delta_e>` with
//!   `delta_e = t_e - y_e` opened custodian-to-custodian and `B61Ext5`-MAC-checked in one batch.
//!   The owner receives score shares only.
//! - **Revoke** episode `e*`: delete `[t_{e*}]`, update the aggregate `[M] -= [t_{e*}]`, and
//!   re-randomise every remaining share with a fresh zero-sharing whose pairwise seeds come
//!   from `/dev/urandom` and are wiped after use. A `B61Ext5` fingerprint proof
//!   (commitments + `phi_chi(.)` of each custodian's state delta) shows
//!   `M_new = M_old - t_{e*}` and `t_e^new = t_e^old` for all `e != e*`, i.e. the revoked
//!   state reconstructs bit-for-bit to the state enrolled without the target.

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::entropy::OsEntropy;
use crate::field::{self, Ext5};
use crate::ggm::Seed;
use crate::silent_pcg::{self, challenge, commit, fp_bytes, mac_check_term, CustodianPcg, PublicParams, RING_N};
use crate::turboshake::{ds, TurboShake256};
use crate::wire::{Link, R, W};

pub mod cmd {
    pub const SETUP: u8 = 1;
    pub const ENROLL_MASK: u8 = 2;
    pub const ENROLL_COMMIT: u8 = 3;
    pub const QUERY_MASK: u8 = 4;
    pub const QUERY: u8 = 5;
    pub const REVOKE: u8 = 6;
    pub const AUDIT: u8 = 7;
    pub const PCG_SELFTEST: u8 = 8;
    pub const SHUTDOWN: u8 = 9;
}

const LBL_ENROLL: u64 = 0;
const LBL_QUERY_X: u64 = 0;
const LBL_QUERY_Y: u64 = 1 << 20;
const LBL_QUERY_Z: u64 = 2 << 20;

fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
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
    pending_enroll: HashMap<u64, silent_pcg::AuthShare>,
    pending_query: Option<(u64, silent_pcg::AuthShare)>,
}

impl Realm {
    fn take_batch(&mut self) -> u64 {
        let b = self.next_batch;
        self.next_batch += 1;
        b
    }
}

/// One custodian process: two peer links (to `id +- 1`) and one owner link.
pub struct Custodian {
    pub id: usize,
    peers: BTreeMap<usize, (Link, Link)>, // (reader, writer)
    owner: Link,
    realms: HashMap<u64, Realm>,
    rng: OsEntropy,
}

impl Custodian {
    /// Binds `peer{id}.sock` / `owner{id}.sock` in `dir`, connects to lower-index peers and
    /// accepts higher-index ones, then accepts the owner.
    pub fn start(id: usize, dir: &Path) -> io::Result<Self> {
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
        Ok(Self { id, peers, owner: Link::new(o), realms: HashMap::new(), rng: OsEntropy::open()? })
    }

    fn next(&self) -> usize {
        (self.id + 1) % 3
    }
    fn prev(&self) -> usize {
        (self.id + 2) % 3
    }

    fn send_peer(&mut self, j: usize, payload: &[u8]) -> io::Result<()> {
        self.peers.get_mut(&j).unwrap().1.send(payload)
    }
    fn recv_peer(&mut self, j: usize) -> io::Result<Vec<u8>> {
        self.peers.get_mut(&j).unwrap().0.recv()
    }

    /// Simultaneous broadcast to both peers (writer threads) and receipt from both, by peer id.
    fn exchange(&mut self, payload: &[u8]) -> io::Result<BTreeMap<usize, Vec<u8>>> {
        let mut out = BTreeMap::new();
        let ids: Vec<usize> = self.peers.keys().copied().collect();
        std::thread::scope(|sc| -> io::Result<()> {
            let mut readers = Vec::new();
            let mut handles = Vec::new();
            for (j, (r, w)) in self.peers.iter_mut() {
                handles.push(sc.spawn(move || w.send(payload)));
                readers.push((*j, r));
            }
            for (j, r) in readers {
                out.insert(j, r.recv()?);
            }
            for h in handles {
                h.join().map_err(|_| invalid("writer panicked"))??;
            }
            Ok(())
        })?;
        debug_assert_eq!(out.len(), ids.len());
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

    pub fn serve(mut self) -> io::Result<()> {
        loop {
            let msg = self.owner.recv()?;
            let mut r = R::new(&msg);
            let tag = r.u8();
            let reply = match tag {
                cmd::SETUP => self.setup(&mut r)?,
                cmd::ENROLL_MASK => self.enroll_mask(&mut r)?,
                cmd::ENROLL_COMMIT => self.enroll_commit(&mut r)?,
                cmd::QUERY_MASK => self.query_mask(&mut r)?,
                cmd::QUERY => self.query(&mut r)?,
                cmd::REVOKE => self.revoke(&mut r)?,
                cmd::AUDIT => self.audit(&mut r)?,
                cmd::PCG_SELFTEST => self.pcg_selftest(&mut r)?,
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
        let d = r.u64() as usize;
        assert!(d <= RING_N);
        let own = self.rng.seed32();
        let prev = self.pair_seed_round(&own)?;
        // public Ring-LPN seed: custodian 0 samples it for everyone
        let public = if self.id == 0 {
            let s = self.rng.seed32();
            self.send_peer(1, &s)?;
            self.send_peer(2, &s)?;
            s
        } else {
            self.recv_peer(0)?.as_slice().try_into().map_err(|_| invalid("public seed"))?
        };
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
        let (realm, eid) = (r.u64(), r.u64());
        let rm = self.realm(realm)?;
        if rm.episodes.contains_key(&eid) {
            return Err(invalid("episode exists"));
        }
        let b = rm.take_batch();
        let mask = rm.pcg.auth_vector(&rm.pp, b, LBL_ENROLL, rm.d).map_err(|e| invalid(&format!("{e:?}")))?;
        rm.pcg.puncture(b);
        let reply = W::default().fps(&mask.val).0;
        rm.pending_enroll.insert(eid, mask);
        Ok(reply)
    }

    fn enroll_commit(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, eid) = (r.u64(), r.u64());
        let eps = r.fps();
        let id = self.id;
        let rm = self.realm(realm)?;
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
        let realm = r.u64();
        let rm = self.realm(realm)?;
        let b = rm.take_batch();
        let x = rm.pcg.auth_vector(&rm.pp, b, LBL_QUERY_X, rm.d).map_err(|e| invalid(&format!("{e:?}")))?;
        let reply = W::default().fps(&x.val).0;
        rm.pending_query = Some((b, x));
        Ok(reply)
    }

    fn query(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64();
        let eps = r.fps();
        let id = self.id;
        let (b, x, ys, zs, eids, alpha) = {
            let rm = self.realm(realm)?;
            let (b, x) = rm.pending_query.take().ok_or_else(|| invalid("no query mask"))?;
            let eids: Vec<u64> = rm.episodes.keys().copied().collect();
            let mut ys = Vec::new();
            let mut zs = Vec::new();
            for &e in &eids {
                let y = rm.pcg.auth_vector(&rm.pp, b, LBL_QUERY_Y + e, rm.d).map_err(|e| invalid(&format!("{e:?}")))?;
                let z = rm.pcg.dot_share(&x.rep, &y.rep, b, LBL_QUERY_Z + e).map_err(|e| invalid(&format!("{e:?}")))?;
                ys.push(y);
                zs.push(z);
            }
            rm.pcg.puncture(b);
            (b, x, ys, zs, eids, rm.pcg.alpha_share())
        };
        let d = eps.len();
        // open delta_e = t_e - y_e
        let mut del_sh = Vec::with_capacity(eids.len() * d);
        {
            let rm = self.realm(realm)?;
            for (i, e) in eids.iter().enumerate() {
                let t = &rm.episodes[e].t;
                del_sh.extend((0..d).map(|k| field::sub(t[k], ys[i].val[k])));
            }
        }
        let got = self.exchange(&fp_bytes(&del_sh))?;
        let mut delta = del_sh.clone();
        for v in got.values() {
            let other: Vec<u64> = v.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
            for (a, o) in delta.iter_mut().zip(other) {
                *a = field::add(*a, o);
            }
        }
        // batched MAC check on all opened deltas
        let mut tr = W::default().u64(realm).u64(b).0;
        tr.extend_from_slice(&commit(&fp_bytes(&eps)));
        tr.extend_from_slice(&commit(&fp_bytes(&delta)));
        let sigma = {
            let rm = self.realm(realm)?;
            let mut chi = challenge(&tr);
            let mut s = Ext5::ZERO;
            for (i, e) in eids.iter().enumerate() {
                let mt = &rm.episodes[e].mac;
                let m_del: Vec<Ext5> = (0..d).map(|k| mt[k].sub(ys[i].mac[k])).collect();
                s = s.add(mac_check_term(&mut chi, alpha, &delta[i * d..(i + 1) * d], &m_del));
            }
            s
        };
        let got = self.exchange(&sigma.to_bytes())?;
        let total = got.values().fold(sigma, |acc, v| acc.add(Ext5::from_bytes(v)));
        if total != Ext5::ZERO {
            return Ok(W::default().u8(0).0);
        }
        let mut w = W::default().u8(1).u64(eids.len() as u64);
        for (i, e) in eids.iter().enumerate() {
            let de = &delta[i * d..(i + 1) * d];
            let mut acc: u128 = 0;
            let mut s = zs[i];
            for k in 0..d {
                acc += (x.val[k] as u128) * (de[k] as u128);
                acc += (eps[k] as u128) * (ys[i].val[k] as u128);
                if id == 0 {
                    acc += (eps[k] as u128) * (de[k] as u128);
                }
                if k % 16 == 15 {
                    s = field::add(s, field::reduce(acc));
                    acc = 0;
                }
            }
            s = field::add(s, field::reduce(acc));
            w = w.u64(*e).u64(s);
        }
        Ok(w.0)
    }

    fn revoke(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let (realm, target) = (r.u64(), r.u64());
        // fresh pairwise refresh seeds for this revocation only
        let mut own = self.rng.seed32();
        let mut prev = self.pair_seed_round(&own)?;
        let refresh = |seed: &Seed, label: u64, k: usize| -> (Vec<u64>, Vec<Ext5>) {
            let mut h = TurboShake256::new(ds::REFRESH);
            h.absorb(seed).absorb_u64(label);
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
        let id = self.id;
        let mut rm = self.realms.remove(&realm).ok_or_else(|| invalid("unknown realm"))?;
        let d = rm.d;
        let tgt = rm.episodes.remove(&target).ok_or_else(|| invalid("unknown episode"))?;
        let agg_old = rm.agg.clone();
        let agg_mac_old = rm.agg_mac.clone();
        let (rho, rho_m) = zero(u64::MAX, d);
        for k in 0..d {
            rm.agg[k] = field::add(field::sub(rm.agg[k], tgt.t[k]), rho[k]);
            rm.agg_mac[k] = rm.agg_mac[k].sub(tgt.mac[k]).add(rho_m[k]);
        }
        let mut tab_delta = Vec::new();
        let mut tab_mac_delta = Vec::new();
        for (e, ep) in rm.episodes.iter_mut() {
            let (rho, rho_m) = zero(*e, d);
            for k in 0..d {
                ep.t[k] = field::add(ep.t[k], rho[k]);
                ep.mac[k] = ep.mac[k].add(rho_m[k]);
            }
            tab_delta.extend(rho);
            tab_mac_delta.extend(rho_m);
        }
        own.fill(0);
        prev.fill(0);
        // commitment to the new state, then challenge from all three commitments
        let mut st = fp_bytes(&rm.agg);
        for ep in rm.episodes.values() {
            st.extend(fp_bytes(&ep.t));
        }
        let c_i = commit(&st);
        let got = self.exchange(&c_i)?;
        let mut commits = [[0u8; 32]; 3];
        commits[id] = c_i;
        for (j, v) in got {
            commits[j] = v.as_slice().try_into().map_err(|_| invalid("commit"))?;
        }
        let chi_seed = proof_transcript(realm, target, &commits);
        let mut chi = challenge(&chi_seed);
        let agg_delta: Vec<u64> = (0..d).map(|k| field::add(field::sub(rm.agg[k], agg_old[k]), tgt.t[k])).collect();
        let agg_mac_delta: Vec<Ext5> = (0..d).map(|k| rm.agg_mac[k].sub(agg_mac_old[k]).add(tgt.mac[k])).collect();
        let pi = [
            fingerprint(&mut chi, &agg_delta),
            fingerprint(&mut chi, &tab_delta),
            fingerprint_ext(&mut chi, &agg_mac_delta),
            fingerprint_ext(&mut chi, &tab_mac_delta),
        ];
        drop(tgt);
        self.realms.insert(realm, rm);
        let mut w = W::default().bytes(&c_i);
        for p in pi {
            w = w.bytes(&p.to_bytes());
        }
        Ok(w.0)
    }

    /// Owner-side audit: the data owner collects shares to check reconstructions.
    fn audit(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64();
        let rm = self.realm(realm)?;
        let mut w = W::default().fps(&rm.agg).u64(rm.episodes.len() as u64);
        for (e, ep) in &rm.episodes {
            w = w.u64(*e).fps(&ep.t);
        }
        Ok(w.0)
    }

    /// Distributed `2^14`-triple expansion + sacrifice + MAC check over the mesh.
    fn pcg_selftest(&mut self, r: &mut R) -> io::Result<Vec<u8>> {
        let realm = r.u64();
        let id = self.id;
        let t0 = Instant::now();
        let (t, t2, alpha, seed_bytes) = {
            let rm = self.realm(realm)?;
            let (b1, b2) = (rm.take_batch(), rm.take_batch());
            let t = rm.pcg.triples(&rm.pp, b1).map_err(|e| invalid(&format!("{e:?}")))?;
            let t2 = rm.pcg.triples(&rm.pp, b2).map_err(|e| invalid(&format!("{e:?}")))?;
            rm.pcg.puncture(b1);
            rm.pcg.puncture(b2);
            (t, t2, rm.pcg.alpha_share(), rm.pcg.seed_bytes())
        };
        let expand_ms = t0.elapsed().as_secs_f64() * 1e3;
        let t1 = Instant::now();
        let c = t.sacrifice_commit(&t2);
        let got = self.exchange(&c)?;
        let mut commits = [[0u8; 32]; 3];
        commits[id] = c;
        for (j, v) in got {
            commits[j] = v.as_slice().try_into().map_err(|_| invalid("commit"))?;
        }
        let (rr, tr) = silent_pcg::sacrifice_scalar(&commits);
        let (es, ds_) = t.sacrifice_open(&t2, rr);
        let mut payload = fp_bytes(&es);
        payload.extend(fp_bytes(&ds_));
        let got = self.exchange(&payload)?;
        let n = es.len();
        let (mut eps, mut del) = (es, ds_);
        for v in got.values() {
            let o: Vec<u64> = v.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
            for k in 0..n {
                eps[k] = field::add(eps[k], o[k]);
                del[k] = field::add(del[k], o[n + k]);
            }
        }
        let tr2 = silent_pcg::sacrifice_transcript(tr, &eps, &del);
        let (sigma, cval) = t.sacrifice_verify(&t2, id, alpha, rr, &eps, &del, &tr2);
        let mut msg = sigma.to_bytes().to_vec();
        msg.extend_from_slice(&cval.to_le_bytes());
        let got = self.exchange(&msg)?;
        let (mut s, mut cv) = (sigma, cval);
        for v in got.values() {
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

/// Revocation proof as received by the owner: per custodian a state commitment and four
/// `B61Ext5` fingerprints (aggregate, table, aggregate MAC, table MAC).
pub struct RevocationProof {
    pub commits: [[u8; 32]; 3],
    pub pi: [[Ext5; 4]; 3],
}

impl RevocationProof {
    pub fn parse(replies: &[Vec<u8>; 3]) -> Self {
        let mut commits = [[0u8; 32]; 3];
        let mut pi = [[Ext5::ZERO; 4]; 3];
        for (i, rep) in replies.iter().enumerate() {
            let mut r = R::new(rep);
            commits[i] = r.bytes().try_into().unwrap();
            for k in 0..4 {
                pi[i][k] = Ext5::from_bytes(r.bytes());
            }
        }
        Self { commits, pi }
    }

    pub fn wire_bytes(&self) -> usize {
        3 * (32 + 4 * 40) + 16
    }

    /// Accepts iff every fingerprint sums to zero over the three custodians.
    pub fn verify(&self) -> bool {
        (0..4).all(|k| self.pi[0][k].add(self.pi[1][k]).add(self.pi[2][k]) == Ext5::ZERO)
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

    fn reconstruct(replies: &[Vec<u8>; 3]) -> Vec<u64> {
        let parts: Vec<Vec<u64>> = replies.iter().map(|r| R::new(r).fps()).collect();
        (0..parts[0].len()).map(|k| field::add(field::add(parts[0][k], parts[1][k]), parts[2][k])).collect()
    }

    pub fn setup(&mut self, realm: u64, d: usize) -> io::Result<u64> {
        let r = self.broadcast(W::default().u8(cmd::SETUP).u64(realm).u64(d as u64).0)?;
        Ok(R::new(&r[0]).u64())
    }

    pub fn enroll(&mut self, realm: u64, eid: u64, t: &[i64]) -> io::Result<()> {
        let r = self.broadcast(W::default().u8(cmd::ENROLL_MASK).u64(realm).u64(eid).0)?;
        let mask = Self::reconstruct(&r);
        let eps: Vec<u64> = t.iter().zip(&mask).map(|(v, m)| field::sub(field::from_i64(*v), *m)).collect();
        self.broadcast(W::default().u8(cmd::ENROLL_COMMIT).u64(realm).u64(eid).fps(&eps).0)?;
        Ok(())
    }

    /// Returns `(episode, <q, t_e>)` for every stored episode, or `None` on MAC-check abort.
    pub fn query(&mut self, realm: u64, q: &[i64]) -> io::Result<Option<Vec<(u64, i64)>>> {
        let r = self.broadcast(W::default().u8(cmd::QUERY_MASK).u64(realm).0)?;
        let x = Self::reconstruct(&r);
        let eps: Vec<u64> = q.iter().zip(&x).map(|(v, m)| field::sub(field::from_i64(*v), *m)).collect();
        let r = self.broadcast(W::default().u8(cmd::QUERY).u64(realm).fps(&eps).0)?;
        let mut rs: Vec<R> = r.iter().map(|b| R::new(b)).collect();
        if rs.iter_mut().any(|x| x.u8() == 0) {
            return Ok(None);
        }
        let n = rs[0].u64();
        for x in rs.iter_mut().skip(1) {
            x.u64();
        }
        let mut out = Vec::new();
        for _ in 0..n {
            let mut e = 0;
            let mut s = 0u64;
            for x in rs.iter_mut() {
                e = x.u64();
                s = field::add(s, x.u64());
            }
            out.push((e, field::to_centered(s)));
        }
        Ok(Some(out))
    }

    pub fn revoke(&mut self, realm: u64, eid: u64) -> io::Result<RevocationProof> {
        let r = self.broadcast(W::default().u8(cmd::REVOKE).u64(realm).u64(eid).0)?;
        Ok(RevocationProof::parse(&r))
    }

    /// Reconstructs `(aggregate, {episode: template})` from the custodians' shares.
    pub fn audit(&mut self, realm: u64) -> io::Result<(Vec<i64>, BTreeMap<u64, Vec<i64>>, [Vec<u64>; 3])> {
        let r = self.broadcast(W::default().u8(cmd::AUDIT).u64(realm).0)?;
        let mut rs: Vec<R> = r.iter().map(|b| R::new(b)).collect();
        let aggs: Vec<Vec<u64>> = rs.iter_mut().map(|x| x.fps()).collect();
        let agg = (0..aggs[0].len()).map(|k| field::to_centered(field::add(field::add(aggs[0][k], aggs[1][k]), aggs[2][k]))).collect();
        let n = rs[0].u64();
        for x in rs.iter_mut().skip(1) {
            x.u64();
        }
        let mut tab = BTreeMap::new();
        for _ in 0..n {
            let mut e = 0;
            let mut parts = Vec::new();
            for x in rs.iter_mut() {
                e = x.u64();
                parts.push(x.fps());
            }
            let v = (0..parts[0].len()).map(|k| field::to_centered(field::add(field::add(parts[0][k], parts[1][k]), parts[2][k]))).collect();
            tab.insert(e, v);
        }
        Ok((agg, tab, [aggs[0].clone(), aggs[1].clone(), aggs[2].clone()]))
    }

    /// Returns `(ok, max expand ms, max verify ms, seed bytes per custodian)`.
    pub fn pcg_selftest(&mut self, realm: u64) -> io::Result<(bool, f64, f64, u64)> {
        let r = self.broadcast(W::default().u8(cmd::PCG_SELFTEST).u64(realm).0)?;
        let mut ok = true;
        let (mut e, mut v, mut sb) = (0f64, 0f64, 0u64);
        for x in &r {
            let mut rr = R::new(x);
            ok &= rr.u8() == 1;
            e = e.max(f64::from_bits(rr.u64()));
            v = v.max(f64::from_bits(rr.u64()));
            sb = sb.max(rr.u64());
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
