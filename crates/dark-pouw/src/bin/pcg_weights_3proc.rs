// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Secret-weight product `Y = X W^T` on three custodian OS processes with the weight 3-of-3 additively shared and
//! the Beaver correlation from the matrix-triple PCG (`dark_nonlin::matpcg`, weight layout), secure with abort
//! against two actively corrupt custodians. The client (this process) is the input owner, the model owner, the
//! output receiver and the trusted dealer (PCG Gen and MAC preprocessing).
//!
//! Protocol, block size `b = 2^m`; `X` padded to `T x k'`, `W^T` to `k' x n'` with `k' = 2^{e_i} b`,
//! `n' = 2^{e_j} b`; slot `(i, j)` is the `b x b` block of `W^T` at inner slice `i`, column block `j`. Values are
//! authenticated with `Fp61` SPDZ MACs: custodian `p` holds `Delta_p` and, for a value `v`, a share `v_p` and a MAC
//! share `m_p` with `sum m_p = Delta sum v_p`, `Delta = sum Delta_p`.
//! - **Setup, once per weight.** Custodian `p` receives `Delta_p`, `W_p` and its MAC shares, and its right samples;
//!   it computes `B_p = Psi(x_R^p)` and sends `E_p = W_p - B_p` to both peers; `E = W - B`.
//! - **Offline, per batch.** The dealer's PCG key, MAC shares of `A` (the dealer forms `A = sum A_p` from the left
//!   samples), and one authenticated vector triple `(alpha, beta, alpha . beta)` of length `k'`. Custodian `p`
//!   expands `A_{p,i}`, `C_{p,i,j}` (its `T` rows) and forms `M_p[:, j] = sum_i (A_{p,i} E_{i,j} + C_{p,i,j})`.
//! - **Online.** Input `X_p` with MAC shares. A commit-then-reveal coin is committed. `D_p = X_p - A_p` goes to both
//!   peers (MAC shares `Xm_p - Am_p` kept). `Y_p = D W_p + M_p` goes to the client, which then draws `s`, `r`.
//!   Custodians form authenticated `u = s^T X` and `v = W r` locally, open `u - alpha` and `v - beta`, reveal the
//!   coin, and run one committed MAC check over every opening (`D` and the two triple openings); then each sends its
//!   share of `z = u . v` and its MAC share. The client accepts iff the MAC of `z` holds and `s^T Y r = z`.
//!
//! Security (two of three custodians corrupt, active, abort allowed; trusted dealer): `E`, `D` and the triple
//! openings are uniform given a corrupt pair's view (each has a pseudorandom or uniform honest share). A shifted
//! `D` is caught by the MAC check whatever `W` is; without that check the abort would depend on `delta_D W` (the
//! `d_share` rows of the suite show it). A shifted `E_p` changes `Y` by `A delta_E` with `A`'s honest share
//! pseudorandom, and a wrong `Y_p` or a wrong weight copy changes `Y`; the Freivalds test catches both except with
//! probability `2 / p61` over `s, r` (drawn after `Y` is fixed). The triple openings are MAC-checked for the same
//! reason as `D`: a shifted share of `u - alpha` moves `z` by `delta (W r)_c`, so unchecked, the abort would say
//! whether input column `c` of `W` is zero (`eps_share`). `Fp61` MACs give `~2^-60` soundness per check.
//!
//! Transport (bench): Unix sockets in a fresh temp directory; the client hands each custodian process a random
//! token over its stdin and admits a link only with that id's token, once. Commitments (coin, MAC-check values)
//! are bound to the committing custodian and a per-run session id.
//!
//! Usage: `pcg_weights_3proc [--configs "T,K,N;..."] [--m 6] [--c 2] [--t 64] [--suite] [--json PATH]`.

#![allow(dead_code, unused_imports)]

#[path = "bonsai27b_full_layer0_3proc/net.rs"]
mod net;

use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_neg, fp61_sub, P61};
use dark_nonlin::matpcg::{expand_weights, gen3_with_right, left_rows, right_value, rows_mm_acc, sample_right, sparse_from_bytes, sparse_to_bytes, ExpandTimes, Params, PartyKey, Public};
use dark_nonlin::turboshake::turboshake128;
use net::*;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

const TAMPER_DELTA: u64 = 1 << 8;

fn urandom32() -> [u8; 32] {
    use std::io::Read;
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    b
}

fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

fn fp_from_i64(v: i64) -> u64 {
    if v >= 0 { v as u64 % P61 } else { fp61_neg((-v) as u64 % P61) }
}

fn fp_signed(v: u64) -> i64 {
    if v > P61 / 2 { -((P61 - v) as i64) } else { v as i64 }
}

fn dot(a: &[u64], b: &[u64]) -> u64 {
    a.iter().zip(b).fold(0, |acc, (x, y)| fp61_add(acc, fp61_mul(*x, *y)))
}

fn hash32(parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = Vec::new();
    for p in parts {
        buf.extend_from_slice(&(p.len() as u64).to_le_bytes());
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake128(&buf, 0x2b, &mut out);
    out
}

/// A commitment bound to the committing custodian and the run: a copy of another custodian's commitment does not
/// verify as the copier's, so a rushing custodian cannot echo the honest coin seed (which would make the coin the
/// other corrupt custodian's seed) or the honest MAC-check value.
fn commit(tag: &[u8], session: &[u8; 16], from: usize, body: &[&[u8]]) -> [u8; 32] {
    let from = [from as u8];
    let mut parts: Vec<&[u8]> = vec![tag, session, &from];
    parts.extend_from_slice(body);
    hash32(&parts)
}

/// The client admits a custodian link only with the token it handed that custodian's process, and only once per id.
fn admit(tokens: &[[u8; 32]; 3], taken: &[bool; 3], hello: &[u8], token: &[u8]) -> Result<usize, String> {
    let id = *hello.first().ok_or("empty hello")? as usize;
    if hello.len() != 1 || id > 2 {
        return Err("malformed hello".into());
    }
    if taken[id] {
        return Err(format!("custodian id {id} connected twice"));
    }
    if token != tokens[id] {
        return Err(format!("custodian id {id} presented the wrong token"));
    }
    Ok(id)
}

/// One product's shapes and PCG parameters.
#[derive(Clone, Debug)]
struct Cfg {
    t: usize,
    k: usize,
    n: usize,
    m: usize,
    c: usize,
    w: usize,
}

impl Cfg {
    fn parse(s: &str, m: usize, c: usize, w: usize) -> Result<Self, String> {
        let v: Vec<usize> = s.split(',').map(|x| x.trim().parse::<usize>().map_err(|_| format!("bad dims {s:?}"))).collect::<Result<_, _>>()?;
        if v.len() != 3 || v.contains(&0) {
            return Err(format!("dims want T,K,N, got {s:?}"));
        }
        let cfg = Self { t: v[0], k: v[1], n: v[2], m, c, w };
        if cfg.t > cfg.b() {
            return Err(format!("T = {} exceeds the block size {} (one batch slot per run)", cfg.t, cfg.b()));
        }
        cfg.params().validate()?;
        Ok(cfg)
    }
    fn spec(&self) -> String {
        format!("{},{},{}", self.t, self.k, self.n)
    }
    fn b(&self) -> usize {
        1 << self.m
    }
    fn ei(&self) -> usize {
        self.k.div_ceil(self.b()).next_power_of_two().trailing_zeros() as usize
    }
    fn ej(&self) -> usize {
        self.n.div_ceil(self.b()).next_power_of_two().trailing_zeros() as usize
    }
    fn kp(&self) -> usize {
        self.b() << self.ei()
    }
    fn np(&self) -> usize {
        self.b() << self.ej()
    }
    fn params(&self) -> Params {
        Params::weights(self.m, self.ej(), self.ei(), 0, self.c, self.w)
    }
}

/// `W` (`n x k`, row-major) to the slot layout of `W^T`, zero-padded: slot `(i << e_j) | j`, entry `[u][v]` is
/// `W[j b + v][i b + u]`.
fn weight_slots(cfg: &Cfg, w: &[i64]) -> Vec<u64> {
    let (b, ej) = (cfg.b(), cfg.ej());
    let mut out = vec![0u64; cfg.kp() * cfg.np()];
    for i in 0..1 << cfg.ei() {
        for j in 0..1 << ej {
            let base = ((i << ej) | j) * b * b;
            for u in 0..b {
                for v in 0..b {
                    let (row, col) = (j * b + v, i * b + u);
                    if row < cfg.n && col < cfg.k {
                        out[base + u * b + v] = fp_from_i64(w[row * cfg.k + col]);
                    }
                }
            }
        }
    }
    out
}

/// `W r` for the slot layout of `W^T` (`k'` entries): `(W r)[i b + u] = sum_{j, v} slot(i, j)[u][v] r[j b + v]`.
fn weight_times(cfg: &Cfg, ws: &[u64], r: &[u64]) -> Vec<u64> {
    let (b, ej) = (cfg.b(), cfg.ej());
    let mut out = vec![0u64; cfg.kp()];
    for i in 0..1 << cfg.ei() {
        for j in 0..1 << ej {
            let base = ((i << ej) | j) * b * b;
            for u in 0..b {
                let row = &ws[base + u * b..base + (u + 1) * b];
                out[i * b + u] = fp61_add(out[i * b + u], dot(row, &r[j * b..(j + 1) * b]));
            }
        }
    }
    out
}

/// `s^T X` for `X` in inner-slice blocks of `T x b` (`k'` entries).
fn s_times(cfg: &Cfg, x: &[u64], s: &[u64]) -> Vec<u64> {
    let (b, t) = (cfg.b(), cfg.t);
    let mut out = vec![0u64; cfg.kp()];
    for i in 0..1 << cfg.ei() {
        for r in 0..t {
            for u in 0..b {
                out[i * b + u] = fp61_add(out[i * b + u], fp61_mul(s[r], x[i * t * b + r * b + u]));
            }
        }
    }
    out
}

fn add_into(acc: &mut [u64], v: &[u64]) {
    acc.iter_mut().zip(v).for_each(|(a, x)| *a = fp61_add(*a, *x));
}

// ------------------------------------------------------------------------------------------------------
// Custodian
// ------------------------------------------------------------------------------------------------------

/// Openings recorded for the batched MAC check: opened value and this custodian's MAC share.
#[derive(Default)]
struct Opened {
    d: Vec<u64>,
    m: Vec<u64>,
}

fn open3(net: &mut Mesh, peers: &[usize], mine: &[u64]) -> Result<Vec<u64>, String> {
    let got = net.exchange(peers.iter().map(|&q| (q, enc_u64(mine))).collect(), peers, Traffic::Online);
    let mut s = mine.to_vec();
    for g in &got {
        let v = dec_u64(g);
        if v.len() != s.len() || v.iter().any(|&x| x >= P61) {
            return Err("malformed opening share from a peer".into());
        }
        add_into(&mut s, &v);
    }
    Ok(s)
}

fn custodian_main(args: &[String]) -> Result<(), String> {
    let id: usize = arg(args, "--custodian").unwrap().parse().map_err(|_| "bad --custodian")?;
    let dir = PathBuf::from(arg(args, "--dir").ok_or("--dir missing")?);
    let num = |k: &str| arg(args, k).ok_or(format!("{k} missing")).and_then(|s| s.parse::<usize>().map_err(|e| e.to_string()));
    let cfg = Cfg::parse(&arg(args, "--dims").ok_or("--dims missing")?, num("--m")?, num("--c")?, num("--t")?)?;
    let tamper = arg(args, "--tamper");
    let weaken: Vec<String> = arg(args, "--weaken").map(|w| w.split(',').map(String::from).collect()).unwrap_or_default();
    let mac_check = !weaken.iter().any(|w| w == "mac");
    let fire = |c: &str| tamper.as_deref() == Some(c);
    let p = cfg.params();
    let (b, ej, ni, nj) = (cfg.b(), cfg.ej(), 1usize << cfg.ei(), 1usize << cfg.ej());
    let (bb, t, kp) = (b * b, cfg.t, cfg.kp());
    let tb = t * b;
    let mut token = [0u8; 32];
    std::io::Read::read_exact(&mut std::io::stdin(), &mut token).map_err(|e| format!("token on stdin: {e}"))?;
    let mut net = Mesh::start(id, &dir, false).map_err(|e| format!("mesh: {e}"))?;
    net.client.send(&token).map_err(|e| e.to_string())?;
    let recv = |net: &mut Mesh| net.client.recv().map_err(|e| e.to_string());
    let recv_fp = |net: &mut Mesh, len: usize, what: &str| -> Result<Vec<u64>, String> {
        let v = dec_u64(&net.client.recv().map_err(|e| e.to_string())?);
        if v.len() != len || v.iter().any(|&x| x >= P61) {
            return Err(format!("{what}: {} elements, expected {len}", v.len()));
        }
        Ok(v)
    };
    let peers: Vec<usize> = (0..3).filter(|&q| q != id).collect();

    // Setup.
    net.set_stage("pcg_setup");
    let t_setup = Instant::now();
    let session: [u8; 16] = recv(&mut net)?.try_into().map_err(|_| "session id must be 16 bytes")?;
    let seed: [u8; 16] = recv(&mut net)?.try_into().map_err(|_| "public seed must be 16 bytes")?;
    let pb = Public::new(p, seed);
    let (e_right, _) = sparse_from_bytes(&p, &recv(&mut net)?).ok_or("malformed right samples")?;
    let delta_p = recv_fp(&mut net, 1, "MAC key share")?[0];
    let mut w_p = recv_fp(&mut net, p.len(), "weight share")?;
    let wm_p = recv_fp(&mut net, p.len(), "weight MAC share")?;
    let b_p = right_value(&pb, &e_right);
    let mut e_p: Vec<u64> = w_p.iter().zip(&b_p).map(|(w, b)| fp61_sub(*w, *b)).collect();
    if fire("e_share") {
        e_p[0] = fp61_add(e_p[0], TAMPER_DELTA);
    }
    let e = {
        let got = net.exchange(peers.iter().map(|&q| (q, enc_u64(&e_p))).collect(), &peers, Traffic::Offline);
        let mut e = e_p;
        for g in &got {
            let v = dec_u64(g);
            if v.len() != e.len() || v.iter().any(|&x| x >= P61) {
                return Err("malformed E share from a peer".into());
            }
            add_into(&mut e, &v);
        }
        e
    };
    let setup_ms = t_setup.elapsed().as_secs_f64() * 1e3;
    net.client.send(b"READY").map_err(|e| e.to_string())?;

    // Offline: key, MAC shares of A, the vector triple; expansion and M_p.
    net.set_stage("pcg_offline");
    let t_off = Instant::now();
    let key_bytes = recv(&mut net)?;
    let key = PartyKey::from_bytes(&pb, e_right, &key_bytes).ok_or("malformed PCG key")?;
    if key.id != id {
        return Err("PCG key addressed to another custodian".into());
    }
    let am_p = recv_fp(&mut net, ni * tb, "A MAC share")?;
    let tri = recv_fp(&mut net, 4 * kp + 2, "vector triple")?;
    let (alpha, beta, gamma) = (&tri[..kp], &tri[kp..2 * kp], tri[2 * kp]);
    let (alpha_m, beta_m, gamma_m) = (&tri[2 * kp + 1..3 * kp + 1], &tri[3 * kp + 1..4 * kp + 1], tri[4 * kp + 1]);
    let mut tm = ExpandTimes::default();
    let t0 = Instant::now();
    let wt = expand_weights(&pb, &key, &b_p, t, &mut tm);
    let expand_ms = t0.elapsed().as_secs_f64() * 1e3;
    drop(b_p);
    let t0 = Instant::now();
    let mut m_p = vec![0u64; nj * tb];
    for j in 0..nj {
        let mj = &mut m_p[j * tb..(j + 1) * tb];
        for i in 0..ni {
            let l = (i << ej) | j;
            add_into(mj, &wt.c[l * tb..(l + 1) * tb]);
            rows_mm_acc(t, b, 1, |_| &wt.a[i * tb..(i + 1) * tb], |_| &e[l * bb..(l + 1) * bb], mj);
        }
    }
    let m_ms = t0.elapsed().as_secs_f64() * 1e3;
    let offline_ms = t_off.elapsed().as_secs_f64() * 1e3;
    drop(e);
    net.client.send(b"OFFLINE").map_err(|e| e.to_string())?;

    // Online.
    net.set_stage("pcg_input");
    let x_p = recv_fp(&mut net, ni * tb, "input share")?;
    let xm_p = recv_fp(&mut net, ni * tb, "input MAC share")?;
    let t_on = Instant::now();
    net.set_stage("pcg_coin_commit");
    let coin_seed = urandom32();
    let my_coin = commit(b"pcg/coin", &session, id, &[&coin_seed]);
    let coin_hashes = net.exchange(peers.iter().map(|&q| (q, my_coin.to_vec())).collect(), &peers, Traffic::Online);
    let mut opened = Opened::default();
    net.set_stage("pcg_open_d");
    let mut d_p: Vec<u64> = x_p.iter().zip(&wt.a).map(|(x, a)| fp61_sub(*x, *a)).collect();
    if fire("d_share") {
        d_p[0] = fp61_add(d_p[0], TAMPER_DELTA);
    }
    let d = open3(&mut net, &peers, &d_p)?;
    opened.d.extend_from_slice(&d);
    opened.m.extend(xm_p.iter().zip(&am_p).map(|(x, a)| fp61_sub(*x, *a)));
    net.set_stage("pcg_product");
    let t0 = Instant::now();
    // w_copy: a wrong weight copy in the product; this custodian's share of W r below uses the dealt copy.
    let w_dealt = w_p[0];
    if fire("w_copy") {
        w_p[0] = fp61_add(w_p[0], TAMPER_DELTA);
    }
    let mut y = m_p;
    for j in 0..nj {
        let yj = &mut y[j * tb..(j + 1) * tb];
        for i in 0..ni {
            let l = (i << ej) | j;
            rows_mm_acc(t, b, 1, |_| &d[i * tb..(i + 1) * tb], |_| &w_p[l * bb..(l + 1) * bb], yj);
        }
    }
    let product_ms = t0.elapsed().as_secs_f64() * 1e3;
    if fire("w_copy") {
        w_p[0] = w_dealt;
    }
    if fire("y_share") {
        y[0] = fp61_add(y[0], TAMPER_DELTA);
    }
    net.set_stage("pcg_output");
    net.client.send(&enc_u64(&y)).map_err(|e| e.to_string())?;

    // Freivalds: s, r from the client after Y; authenticated u = s^T X, v = W r; open u - alpha, v - beta.
    net.set_stage("pcg_freivalds");
    let t0 = Instant::now();
    let sr = recv_fp(&mut net, t + cfg.np(), "Freivalds vectors")?;
    let (s, r) = (&sr[..t], &sr[t..]);
    let (u, um) = (s_times(&cfg, &x_p, s), s_times(&cfg, &xm_p, s));
    let (v, vm) = (weight_times(&cfg, &w_p, r), weight_times(&cfg, &wm_p, r));
    let mut eps_p: Vec<u64> = u.iter().zip(alpha).map(|(a, b)| fp61_sub(*a, *b)).collect();
    if fire("eps_share") {
        eps_p[0] = fp61_add(eps_p[0], TAMPER_DELTA);
    }
    let rho_p: Vec<u64> = v.iter().zip(beta).map(|(a, b)| fp61_sub(*a, *b)).collect();
    let mut both = eps_p.clone();
    both.extend_from_slice(&rho_p);
    let er = open3(&mut net, &peers, &both)?;
    let (eps, rho) = (&er[..kp], &er[kp..]);
    opened.d.extend_from_slice(&er);
    opened.m.extend(um.iter().zip(alpha_m).map(|(a, b)| fp61_sub(*a, *b)));
    opened.m.extend(vm.iter().zip(beta_m).map(|(a, b)| fp61_sub(*a, *b)));
    // z = (eps + alpha).(rho + beta) = eps.rho + eps.beta + alpha.rho + alpha.beta.
    let er_dot = dot(eps, rho);
    let mut z = fp61_add(fp61_add(dot(eps, beta), dot(alpha, rho)), gamma);
    if id == 0 {
        z = fp61_add(z, er_dot);
    }
    let zm = fp61_add(fp61_add(fp61_add(dot(eps, beta_m), dot(alpha_m, rho)), gamma_m), fp61_mul(delta_p, er_dot));
    let freivalds_ms = t0.elapsed().as_secs_f64() * 1e3;

    // Coin reveal, then the committed batched MAC check over every opening.
    net.set_stage("pcg_mac_check");
    let t0 = Instant::now();
    let seeds = net.exchange(peers.iter().map(|&q| (q, coin_seed.to_vec())).collect(), &peers, Traffic::Online);
    let mut coin = coin_seed;
    for ((s, h), &q) in seeds.iter().zip(&coin_hashes).zip(&peers) {
        if s.len() != 32 || commit(b"pcg/coin", &session, q, &[s]).as_slice() != h.as_slice() {
            return Err("coin opening does not match its commitment".into());
        }
        coin.iter_mut().zip(s).for_each(|(a, x)| *a ^= x);
    }
    if mac_check {
        let chi = Stream::new(&coin, "pcg/mac-chi", 0).fps(opened.d.len());
        let mut sigma = 0u64;
        for ((c, dv), mv) in chi.iter().zip(&opened.d).zip(&opened.m) {
            sigma = fp61_add(sigma, fp61_mul(*c, fp61_sub(*mv, fp61_mul(delta_p, *dv))));
        }
        let salt = urandom32();
        let sig = sigma.to_le_bytes();
        let my_sigma = commit(b"pcg/sigma", &session, id, &[&salt, &sig]);
        let commits = net.exchange(peers.iter().map(|&q| (q, my_sigma.to_vec())).collect(), &peers, Traffic::Online);
        let mut msg = salt.to_vec();
        msg.extend_from_slice(&sig);
        let opens = net.exchange(peers.iter().map(|&q| (q, msg.clone())).collect(), &peers, Traffic::Online);
        let mut total = sigma;
        for ((o, c), &q) in opens.iter().zip(&commits).zip(&peers) {
            if o.len() != 40 || commit(b"pcg/sigma", &session, q, &[&o[..32], &o[32..]]).as_slice() != c.as_slice() {
                return Err("MAC-check value does not match its commitment".into());
            }
            total = fp61_add(total, u64::from_le_bytes(o[32..].try_into().unwrap()) % P61);
        }
        if total != 0 {
            return Err("MAC check failed: an opening was altered".into());
        }
    }
    let mac_ms = t0.elapsed().as_secs_f64() * 1e3;
    net.set_stage("pcg_z");
    net.client.send(&enc_u64(&[z, zm])).map_err(|e| e.to_string())?;
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    net.set_stage("done");
    let sum = |f: &dyn Fn(&StageStat) -> u64| -> u64 { net.stats.iter().filter(|(k, _)| k.starts_with("pcg_")).map(|(_, s)| f(s)).sum() };
    let (on, off, rounds) = (sum(&|s| s.online_sent), sum(&|s| s.offline_sent), sum(&|s| s.rounds));
    let d_sent = net.stats.get("pcg_open_d").map(|s| s.online_sent).unwrap_or(0);
    let json = format!(
        "{{\"id\":{id},\"setup_ms\":{setup_ms:.1},\"offline_ms\":{offline_ms:.1},\"expand_ms\":{expand_ms:.1},\"m_ms\":{m_ms:.1},\"online_ms\":{online_ms:.1},\"product_ms\":{product_ms:.1},\"freivalds_ms\":{freivalds_ms:.1},\"mac_check_ms\":{mac_ms:.1},\
\"expand_split_s\":{{\"sparse_dense\":{:.3},\"spfss\":{:.3},\"psi\":{:.3},\"matmul\":{:.3}}},\"key_bytes_received\":{},\"weight_share_bytes_held\":{},\"d_open_sent\":{d_sent},\"online_sent_total\":{on},\"offline_sent_total\":{off},\"rounds_total\":{rounds},\"mac_check\":{mac_check},\"tamper\":{:?}}}",
        tm.sparse_dense, tm.spfss, tm.psi, tm.matmul, key_bytes.len(), 16 * w_p.len(), tamper.clone().unwrap_or_default()
    );
    net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

// ------------------------------------------------------------------------------------------------------
// Client (input owner, model owner, output receiver, dealer)
// ------------------------------------------------------------------------------------------------------

struct Run {
    mismatches: usize,
    freivalds_ok: bool,
    z_mac_ok: bool,
    gen_ms: f64,
    online_ms: f64,
    custodians: Vec<String>,
}

/// Additive shares of `v` and of `Delta v`.
fn auth_share(v: &[u64], delta: u64, s: &mut Stream) -> ([Vec<u64>; 3], [Vec<u64>; 3]) {
    let mut vs: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(v.len()));
    let mut ms: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(v.len()));
    for &x in v {
        let (a, c, ma, mc) = (s.fp(), s.fp(), s.fp(), s.fp());
        vs[0].push(a);
        vs[1].push(c);
        vs[2].push(fp61_sub(fp61_sub(x, a), c));
        ms[0].push(ma);
        ms[1].push(mc);
        ms[2].push(fp61_sub(fp61_sub(fp61_mul(delta, x), ma), mc));
    }
    (vs, ms)
}

/// One run. `tamper = (class, custodian)`; `weaken` disables `mac` (custodians' check) and/or `freivalds` (the
/// client's test); `zero_col` zeroes input column `c` of `W` (all `n` outputs ignore `X[:, c]`).
fn run(cfg: &Cfg, tamper: Option<(&str, usize)>, weaken: &[&str], zero_col: Option<usize>) -> Result<Run, String> {
    let p = cfg.params();
    let (b, ni, nj, t, kp, np) = (cfg.b(), 1usize << cfg.ei(), 1usize << cfg.ej(), cfg.t, cfg.kp(), cfg.np());
    let tb = t * b;
    let mut rng = Stream::new(&urandom32(), "client/pcg/values", 0);
    let int8 = |s: &mut Stream, len: usize| -> Vec<i64> { (0..len).map(|_| s.below(255) as i64 - 127).collect() };
    let x = int8(&mut rng, t * cfg.k);
    let mut w = int8(&mut rng, cfg.n * cfg.k);
    if let Some(c) = zero_col {
        for o in 0..cfg.n {
            w[o * cfg.k + c] = 0;
        }
    }
    let mut yref = vec![0i64; t * cfg.n];
    for r in 0..t {
        for o in 0..cfg.n {
            yref[r * cfg.n + o] = (0..cfg.k).map(|c| x[r * cfg.k + c] * w[o * cfg.k + c]).sum();
        }
    }
    let mut ds = Stream::new(&urandom32(), "client/pcg/dealer", 0);
    let delta_sh = [ds.fp(), ds.fp(), ds.fp()];
    let delta = fp61_add(fp61_add(delta_sh[0], delta_sh[1]), delta_sh[2]);
    let ws = weight_slots(cfg, &w);
    let (w_sh, wm_sh) = auth_share(&ws, delta, &mut ds);
    let mut xb = vec![0u64; ni * tb];
    for i in 0..ni {
        for r in 0..t {
            for u in 0..b {
                if i * b + u < cfg.k {
                    xb[i * tb + r * b + u] = fp_from_i64(x[r * cfg.k + i * b + u]);
                }
            }
        }
    }
    let (x_sh, xm_sh) = auth_share(&xb, delta, &mut ds);
    let public_seed = ds.seed16();
    let pb = Public::new(p, public_seed);
    let right = sample_right(&p, ds.seed16());
    let t0 = Instant::now();
    let keys = gen3_with_right(&pb, &right, ds.seed16()).map_err(|_| "cuckoo placement failed; rerun".to_string())?;
    let key_msgs: Vec<Vec<u8>> = keys.iter().map(|k| k.to_bytes()).collect();
    let mut a = vec![0u64; ni * tb];
    for k in &keys {
        add_into(&mut a, &left_rows(&pb, &k.e_left, t));
    }
    let (_, am_sh) = auth_share(&a, delta, &mut ds);
    let alpha: Vec<u64> = ds.fps(kp);
    let beta: Vec<u64> = ds.fps(kp);
    let gamma = dot(&alpha, &beta);
    let mut tv = alpha.clone();
    tv.extend_from_slice(&beta);
    tv.push(gamma);
    let (tv_sh, tm_sh) = auth_share(&tv, delta, &mut ds);
    let tri_msgs: Vec<Vec<u64>> = (0..3)
        .map(|q| {
            let mut m = tv_sh[q][..2 * kp].to_vec();
            m.push(tv_sh[q][2 * kp]);
            m.extend_from_slice(&tm_sh[q][..2 * kp]);
            m.push(tm_sh[q][2 * kp]);
            m
        })
        .collect();
    let gen_ms = t0.elapsed().as_secs_f64() * 1e3;
    drop(keys);

    let dir = std::env::temp_dir().join(format!("pcg3p-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let errs: Vec<PathBuf> = (0..3).map(|i| dir.join(format!("custodian{i}.err"))).collect();
    let mut children: Vec<Child> = Vec::new();
    let tokens: [[u8; 32]; 3] = std::array::from_fn(|_| urandom32());
    let session: [u8; 16] = urandom32()[..16].try_into().unwrap();
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(["--dims", &cfg.spec(), "--m", &cfg.m.to_string(), "--c", &cfg.c.to_string(), "--t", &cfg.w.to_string()]);
        if let Some((class, who)) = tamper {
            if who == i {
                c.args(["--tamper", class]);
            }
        }
        if weaken.contains(&"mac") {
            c.args(["--weaken", "mac"]);
        }
        c.stderr(std::fs::File::create(&errs[i]).map_err(|e| e.to_string())?);
        c.stdin(std::process::Stdio::piped());
        let mut child = c.spawn().map_err(|e| e.to_string())?;
        // The token goes over the child's own stdin, not argv (other local processes can read argv).
        let mut stdin = child.stdin.take().ok_or("child stdin")?;
        std::io::Write::write_all(&mut stdin, &tokens[i]).map_err(|e| e.to_string())?;
        drop(stdin);
        children.push(child);
    }
    let abort = |children: &mut Vec<Child>, what: String| -> String {
        for c in children.iter_mut() {
            if c.try_wait().ok().flatten().is_none() {
                let _ = c.kill();
            }
            let _ = c.wait();
        }
        let tails: Vec<String> = errs.iter().map(|e| std::fs::read_to_string(e).unwrap_or_default().lines().filter(|l| l.contains("error")).take(2).collect::<Vec<_>>().join(" | ")).collect();
        let _ = std::fs::remove_dir_all(&dir);
        format!("CUSTODIAN_ABORT ({what}) stderr {tails:?}")
    };
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (s, _) = listener.accept().map_err(|e| e.to_string())?;
        let mut l = Link::new(s).map_err(|e| e.to_string())?;
        let hello = l.recv().map_err(|e| e.to_string())?;
        let token = l.recv().map_err(|e| e.to_string())?;
        let taken = [links[0].is_some(), links[1].is_some(), links[2].is_some()];
        match admit(&tokens, &taken, &hello, &token) {
            Ok(id) => links[id] = Some(l),
            Err(e) => return Err(abort(&mut children, format!("link refused: {e}"))),
        }
    }
    let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
    macro_rules! send_all {
        ($what:expr, $msg:expr) => {
            for (i, l) in links.iter_mut().enumerate() {
                if let Err(e) = l.send(&$msg(i)) {
                    return Err(abort(&mut children, format!("{} send: {e}", $what)));
                }
            }
        };
    }
    macro_rules! expect_all {
        ($tag:expr) => {
            for l in links.iter_mut() {
                match l.recv() {
                    Ok(m) if m == $tag => {}
                    Ok(_) => return Err(abort(&mut children, format!("expected {}", String::from_utf8_lossy($tag)))),
                    Err(e) => return Err(abort(&mut children, format!("before {}: {e}", String::from_utf8_lossy($tag)))),
                }
            }
        };
    }
    send_all!("session id", |_| session.to_vec());
    send_all!("public seed", |_| public_seed.to_vec());
    send_all!("right samples", |i: usize| sparse_to_bytes(&right[i]));
    send_all!("MAC key", |i: usize| enc_u64(&[delta_sh[i]]));
    send_all!("weight share", |i: usize| enc_u64(&w_sh[i]));
    send_all!("weight MAC", |i: usize| enc_u64(&wm_sh[i]));
    drop((w_sh, wm_sh));
    expect_all!(b"READY");
    send_all!("key", |i: usize| key_msgs[i].clone());
    send_all!("A MAC", |i: usize| enc_u64(&am_sh[i]));
    send_all!("triple", |i: usize| enc_u64(&tri_msgs[i]));
    expect_all!(b"OFFLINE");
    let t_on = Instant::now();
    send_all!("input", |i: usize| enc_u64(&x_sh[i]));
    send_all!("input MAC", |i: usize| enc_u64(&xm_sh[i]));
    let mut ysum = vec![0u64; nj * tb];
    for l in links.iter_mut() {
        let v = match l.recv() {
            Ok(m) => dec_u64(&m),
            Err(e) => return Err(abort(&mut children, format!("output: {e}"))),
        };
        if v.len() != ysum.len() || v.iter().any(|&x| x >= P61) {
            return Err(abort(&mut children, format!("malformed output share ({} elements, expected {})", v.len(), ysum.len())));
        }
        add_into(&mut ysum, &v);
    }
    // Freivalds vectors, drawn after every Y_p is in.
    let mut fs = Stream::new(&urandom32(), "client/pcg/freivalds", 0);
    let (s, r) = (fs.fps(t), fs.fps(np));
    let mut sr = s.clone();
    sr.extend_from_slice(&r);
    send_all!("Freivalds", |_| enc_u64(&sr));
    let (mut z, mut zm) = (0u64, 0u64);
    for l in links.iter_mut() {
        let v = match l.recv() {
            Ok(m) => dec_u64(&m),
            Err(e) => return Err(abort(&mut children, format!("z: {e}"))),
        };
        if v.len() != 2 || v.iter().any(|&x| x >= P61) {
            return Err(abort(&mut children, "z message is not a canonical (z, MAC)".into()));
        }
        z = fp61_add(z, v[0]);
        zm = fp61_add(zm, v[1]);
    }
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    let mut stats = Vec::new();
    for l in links.iter_mut() {
        match l.recv() {
            Ok(m) if m.starts_with(b"STATS") => stats.push(String::from_utf8_lossy(&m[5..]).to_string()),
            _ => return Err(abort(&mut children, "expected STATS".into())),
        }
    }
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            let _ = std::fs::remove_dir_all(&dir);
            return Err(format!("custodian exited with {st}"));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    // s^T Y r over the padded blocks: Y block j is T x b, entry [row][v] is output column j b + v.
    let mut syr = 0u64;
    for j in 0..nj {
        for row in 0..t {
            let yr = &ysum[j * tb + row * b..j * tb + (row + 1) * b];
            syr = fp61_add(syr, fp61_mul(s[row], dot(yr, &r[j * b..(j + 1) * b])));
        }
    }
    let z_mac_ok = zm == fp61_mul(delta, z);
    let freivalds_ok = z_mac_ok && syr == z;
    if !weaken.contains(&"freivalds") && !freivalds_ok {
        return Err(if z_mac_ok { "CLIENT_FREIVALDS_REJECT".into() } else { "CLIENT_Z_MAC_REJECT".into() });
    }
    let mut mismatches = 0;
    for row in 0..t {
        for o in 0..cfg.n {
            if fp_signed(ysum[(o / b) * tb + row * b + o % b]) != yref[row * cfg.n + o] {
                mismatches += 1;
            }
        }
    }
    Ok(Run { mismatches, freivalds_ok, z_mac_ok, gen_ms, online_ms, custodians: stats })
}

/// Deviation classes: (class, deviating custodian, what it does).
const CLASSES: [(&str, usize, &str); 5] = [
    ("d_share", 1, "adds 2^8 to its share of D[0][0] (the opening of X - A)"),
    ("eps_share", 2, "adds 2^8 to its share of (s^T X - alpha)[0] in the Freivalds inner product"),
    ("e_share", 2, "adds 2^8 to its share of E[0] (the setup opening of W - B)"),
    ("y_share", 0, "adds 2^8 to its output share Y_p[0]"),
    ("w_copy", 1, "computes D W_p with W_p[0] + 2^8"),
];

fn suite(cfg: &Cfg) -> Result<Vec<String>, String> {
    let mut rows = Vec::new();
    let mut ok = true;
    // An abort counts only if it is the check under test: the custodians' MAC check, or the client's Freivalds /
    // z-MAC test. Anything else (a spawn or socket failure) fails the row.
    let by_mac = |r: &Result<Run, String>| r.as_ref().err().is_some_and(|e| e.starts_with("CUSTODIAN_ABORT") && e.contains("MAC check failed"));
    let by_client = |r: &Result<Run, String>| r.as_ref().err().is_some_and(|e| e == "CLIENT_FREIVALDS_REJECT" || e == "CLIENT_Z_MAC_REJECT");
    for (class, who, what) in CLASSES {
        let real = run(cfg, Some((class, who)), &[], None);
        let real_ok = if class == "d_share" || class == "eps_share" { by_mac(&real) } else { by_client(&real) };
        // The weakened checker: the client's Freivalds test off for the classes it catches; for d_share the
        // custodians' MAC check off, run once with X[:, 0] ignored by W (zero column) and once not.
        let (weak_desc, weak_ok) = if class == "d_share" || class == "eps_share" {
            // Unchecked, the abort depends on W: the shift reaches Y (d_share: delta W[:, 0]) or z (eps_share:
            // delta (W r)[0]) through input column 0 of W only. A zero column completes, a nonzero one aborts.
            let w0 = run(cfg, Some((class, who)), &["mac"], Some(0));
            let w1 = run(cfg, Some((class, who)), &["mac"], None);
            let (zero_ok, nonzero_aborts) = (matches!(&w0, Ok(r) if r.mismatches == 0), by_client(&w1));
            (format!("mac check off: zero W column completes with a correct Y = {zero_ok}, nonzero column aborts = {nonzero_aborts}"), zero_ok && nonzero_aborts)
        } else {
            let wk = run(cfg, Some((class, who)), &["freivalds"], None);
            let wrong = matches!(&wk, Ok(r) if r.mismatches > 0);
            (format!("freivalds off: completes with a wrong Y = {wrong}"), wrong)
        };
        ok &= real_ok && weak_ok;
        println!("  {class} (custodian {who}: {what}): real checks abort = {real_ok}; {weak_desc}");
        rows.push(format!("{{\"class\":\"{class}\",\"custodian\":{who},\"real_aborts\":{real_ok},\"weakened\":{:?},\"weakened_shows_the_gap\":{weak_ok}}}", weak_desc));
    }
    if ok { Ok(rows) } else { Err(format!("deviation suite failed: {rows:?}")) }
}

fn bench_main(args: &[String]) -> Result<(), String> {
    let num = |k: &str, d: usize| arg(args, k).map(|s| s.parse::<usize>().expect(k)).unwrap_or(d);
    let (m, c, w) = (num("--m", 6), num("--c", 2), num("--t", 64));
    let specs = arg(args, "--configs").unwrap_or_else(|| "48,256,512".into());
    let mut rows = Vec::new();
    let mut all_ok = true;
    for spec in specs.split(';') {
        let cfg = Cfg::parse(spec, m, c, w)?;
        let r = run(&cfg, None, &[], None)?;
        all_ok &= r.mismatches == 0 && r.freivalds_ok;
        println!(
            "T {} K {} N {} (padded {} x {}), b {}, (c, t) = ({c}, {w}): dealer {:.0} ms, client-seen online {:.1} ms, mismatches {}, z MAC {}, Freivalds {}",
            cfg.t, cfg.k, cfg.n, cfg.kp(), cfg.np(), cfg.b(), r.gen_ms, r.online_ms, r.mismatches, r.z_mac_ok, r.freivalds_ok
        );
        for s in &r.custodians {
            println!("  {s}");
        }
        rows.push(format!(
            "{{\"t\":{},\"k\":{},\"n\":{},\"k_pad\":{},\"n_pad\":{},\"b\":{},\"c\":{c},\"w\":{w},\"dealer_ms\":{:.1},\"online_ms\":{:.1},\"mismatches\":{},\"freivalds_ok\":{},\"custodians\":[{}]}}",
            cfg.t, cfg.k, cfg.n, cfg.kp(), cfg.np(), cfg.b(), r.gen_ms, r.online_ms, r.mismatches, r.freivalds_ok, r.custodians.join(",")
        ));
    }
    let suite_rows = if args.iter().any(|a| a == "--suite") {
        let cfg = Cfg::parse(&arg(args, "--suite-dims").unwrap_or_else(|| "12,96,80".into()), num("--suite-m", 4), c, num("--suite-t", 16))?;
        println!("deviation suite at {} (b {}):", cfg.spec(), cfg.b());
        suite(&cfg)?
    } else {
        Vec::new()
    };
    if let Some(path) = arg(args, "--json") {
        std::fs::write(&path, format!("{{\"bench\":\"pcg_weights_3proc\",\"threads\":1,\"runs\":[{}],\"suite\":[{}]}}\n", rows.join(","), suite_rows.join(","))).map_err(|e| e.to_string())?;
        eprintln!("wrote {path}");
    }
    if all_ok { Ok(()) } else { Err("output mismatches or a failed check on an honest run".into()) }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let res = if args.iter().any(|a| a == "--custodian") { custodian_main(&args) } else { bench_main(&args) };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replayed_coin_commitment_does_not_verify_for_the_copier() {
        let (session, seed) = ([5u8; 16], [9u8; 32]);
        let honest = commit(b"pcg/coin", &session, 0, &[&seed]);
        // Custodian 1 echoes custodian 0's commitment and later its seed: checked as custodian 1's, it fails.
        assert_ne!(commit(b"pcg/coin", &session, 1, &[&seed]), honest);
        assert_eq!(commit(b"pcg/coin", &session, 0, &[&seed]), honest);
        // Nor does a commitment from another run.
        assert_ne!(commit(b"pcg/coin", &[6u8; 16], 0, &[&seed]), honest);
    }

    #[test]
    fn client_refuses_a_second_link_for_an_id_and_a_wrong_token() {
        let tokens = [[1u8; 32], [2u8; 32], [3u8; 32]];
        assert_eq!(admit(&tokens, &[false; 3], &[1], &[2u8; 32]), Ok(1));
        assert!(admit(&tokens, &[false, true, false], &[1], &[2u8; 32]).is_err());
        assert!(admit(&tokens, &[false; 3], &[2], &[2u8; 32]).is_err());
        assert!(admit(&tokens, &[false; 3], &[3], &[3u8; 32]).is_err());
        assert!(admit(&tokens, &[false; 3], &[0, 0], &[1u8; 32]).is_err());
    }
}
