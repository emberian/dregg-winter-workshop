// SPDX-License-Identifier: AGPL-3.0-or-later
//! Multi-process dealerless `(d, N)` RSS driver for collaborative `CoZoda` proving over an
//! authenticated peer channel ([`CoProverChannel`]).
//!
//! Each host runs in its own OS process starting with ONLY its own additive witness share
//! `my_matrix_share` (`XOR_p my_matrix_share_p = X`) and its own `(d, N)` RSS seeds
//! (`RssTopology::ThreeOfOne` for 3 hosts, `FiveOfTwo` for 5 hosts). All `BinExt` Beaver
//! triples, `BinExt` SPDZ MAC checks (`D = 0`, commit-before-reveal `T = 0`), and unanimous RSS
//! openings come directly from [`crate::rss_pcg`] with ZERO trusted dealer.
//!
//! In plain mode (`hiding_shape = None`), seats exchange their queried ZODA rows/columns and
//! partial evaluations to assemble the public proof; enable `hiding_shape = Some(...)` for
//! zero-knowledge hiding of opened rows/columns/partials against up to `d` colluders.
//! The emitted `(CoZodaCommitment, CoZodaProof)` is accepted by [`super::verify_co_zoda`] **unchanged**.

use std::collections::BTreeMap;

use dsig_field::keccak::TurboShake256;

use super::{
    CoSnarkError, CoZodaCommitment, CoZodaMaskLimbOpening, CoZodaProof, CoZodaStatement, SeatRng,
    absorb_co_zoda_statement_and_header, draw_unique_zoda_samples, eq_table, fold,
};
use crate::ext::{BIN_EXT_BYTES, BinExt};
use crate::gf64::GF2_64;
use crate::merkle::BIN_DIGEST_BYTES;
use crate::rss_pcg::{RssRing, RssTopology, RssVec, zero_share_vec};
use crate::transcript::BinTranscript;
use crate::zoda::{TensorEncoder, ZODA_COMMITMENT_BYTES, ZodaCommitment, ZodaError};

/// Synchronous message-exchange abstraction for one host in a multi-process collaborative prover
/// (implemented over `dark-3pc-core::net::tcp::Mesh` for cross-host runs and over `mpsc` channels
/// in unit tests).
pub trait CoProverChannel {
    /// This host's seat index `0..n_parties()`.
    fn party(&self) -> usize;
    /// Total number of collaborating hosts (`3`, `4`, or `5`).
    fn n_parties(&self) -> usize;
    /// Exchange one round of targeted point-to-point frames: send each `(peer, bytes)` in `sends`
    /// and receive one frame from each peer in `recv_from` (returning `(peer, bytes)`).
    fn exchange(
        &mut self,
        sends: &[(usize, Vec<u8>)],
        recv_from: &[usize],
    ) -> Result<Vec<(usize, Vec<u8>)>, CoSnarkError>;

    /// Broadcast `data` to all other hosts and return `[msg_0, ..., msg_{n-1}]` in seat order.
    fn broadcast(&mut self, data: &[u8]) -> Result<Vec<Vec<u8>>, CoSnarkError> {
        let me = self.party();
        let n = self.n_parties();
        let peers: Vec<usize> = (0..n).filter(|&p| p != me).collect();
        let sends: Vec<(usize, Vec<u8>)> = peers.iter().map(|&p| (p, data.to_vec())).collect();
        let recvd = self.exchange(&sends, &peers)?;
        let mut out = vec![Vec::new(); n];
        out[me] = data.to_vec();
        for (p, b) in recvd {
            if p >= n || p == me {
                return Err(CoSnarkError::Shape);
            }
            out[p] = b;
        }
        Ok(out)
    }
}

fn hash32(domain: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1f);
    ts.absorb(domain);
    for p in parts {
        ts.absorb(&(p.len() as u32).to_le_bytes()).absorb(p);
    }
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Agree per-excluded-set `256`-bit `(d, N)` RSS seeds over an already-authenticated & encrypted
/// [`CoProverChannel`] (e.g. `dark-3pc-core::net::tcp::Mesh`) with zero trusted dealer.
pub fn agree_rss_seeds_over_channel(
    topo: RssTopology,
    session_id: &[u8; 32],
    chan: &mut impl CoProverChannel,
    rng: &mut SeatRng,
) -> Result<Vec<Option<[u8; 32]>>, CoSnarkError> {
    let me = chan.party();
    let n = chan.n_parties();
    if n != topo.num_parties() || me >= n {
        return Err(CoSnarkError::InvalidPartyParams);
    }
    let m = topo.num_sets();
    // Round 1: for each held set `t`, draw a fresh 32-byte share and send ONLY to the other holders of `t`.
    let mut contribs: BTreeMap<(usize, usize), [u8; 32]> = BTreeMap::new();
    let mut by_peer: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    for t in 0..m {
        if !topo.holds(me, t) {
            continue;
        }
        let mut r = [0u8; 32];
        for chunk in 0..4 {
            r[8 * chunk..8 * (chunk + 1)].copy_from_slice(&rng.next_u64().to_le_bytes());
        }
        contribs.insert((t, me), r);
        for &h in topo.holders(t) {
            let q = h as usize;
            if q != me {
                let buf = by_peer.entry(q).or_default();
                buf.push(t as u8);
                buf.extend_from_slice(&r);
            }
        }
    }
    let peers: Vec<usize> = by_peer.keys().copied().collect();
    let sends: Vec<(usize, Vec<u8>)> = by_peer.into_iter().collect();
    let recvd = chan.exchange(&sends, &peers)?;
    for (p, buf) in recvd {
        let exp_sets: Vec<usize> = (0..m).filter(|&t| topo.holds(me, t) && topo.holds(p, t)).collect();
        if buf.len() != exp_sets.len() * 33 {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
        let mut seen = std::collections::BTreeSet::new();
        for chunk in buf.chunks_exact(33) {
            let t = chunk[0] as usize;
            if t >= m || !topo.holds(me, t) || !topo.holds(p, t) || !seen.insert(t) {
                return Err(CoSnarkError::IdentifiableAbort { culprit: p });
            }
            contribs.insert((t, p), chunk[1..33].try_into().unwrap());
        }
        if seen.len() != exp_sets.len() {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
    }

    // Derive S_t = H("seed", sid, t, r_{h0, t}, ...) and broadcast confirmation digests.
    let mut seeds: Vec<Option<[u8; 32]>> = vec![None; m];
    let mut conf_msg = Vec::new();
    for t in 0..m {
        if !topo.holds(me, t) {
            continue;
        }
        let mut ts = TurboShake256::new(0x1f);
        ts.absorb(b"dsig/cosnark-rss/seed/v1")
            .absorb(session_id)
            .absorb(&[t as u8]);
        for &h in topo.holders(t) {
            let c = contribs
                .get(&(t, h as usize))
                .ok_or(CoSnarkError::Shape)?;
            ts.absorb(c);
        }
        let mut s = [0u8; 32];
        ts.squeeze(&mut s);
        let conf = hash32(b"dsig/cosnark-rss/confirm/v1", &[session_id, &[t as u8], &s]);
        seeds[t] = Some(s);
        conf_msg.push(t as u8);
        conf_msg.extend_from_slice(&conf);
    }
    let all_conf = chan.broadcast(&conf_msg)?;
    let mut by_set: BTreeMap<usize, Vec<(usize, [u8; 32])>> = BTreeMap::new();
    for (p, buf) in all_conf.iter().enumerate() {
        if buf.len() != topo.seeds_per_party() * 33 {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
        let mut seen = std::collections::BTreeSet::new();
        for chunk in buf.chunks_exact(33) {
            let t = chunk[0] as usize;
            if t >= m || !topo.holds(p, t) || !seen.insert(t) {
                return Err(CoSnarkError::IdentifiableAbort { culprit: p });
            }
            by_set.entry(t).or_default().push((p, chunk[1..33].try_into().unwrap()));
        }
        if seen.len() != topo.seeds_per_party() {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
    }
    // Check every set has exact expected holders and unanimous confirmation; never use majority
    // voting (which `d` colluders or forged duplicates could turn against an honest holder).
    for t in 0..m {
        let vals = by_set.get(&t).ok_or(CoSnarkError::VerificationFailed)?;
        if vals.len() != topo.holders(t).len() {
            return Err(CoSnarkError::VerificationFailed);
        }
        if vals.windows(2).any(|w| w[0].1 != w[1].1) {
            return Err(CoSnarkError::VerificationFailed);
        }
    }
    Ok(seeds)
}

/// Exchange point-to-point resharing of `additive` across `chan` into a degree-1 `(d, N)` RSS vector.
fn rss_reshare_over_channel<R: RssRing>(
    topo: RssTopology,
    seeds: &[Option<[u8; 32]>],
    chan: &mut impl CoProverChannel,
    additive: &[R],
    domain: &[u8],
    counter: u64,
) -> Result<RssVec<R>, CoSnarkError> {
    let me = chan.party();
    let len = additive.len();
    let own = RssVec::reshare_prepare(topo, me, additive, seeds, domain, counter);
    let mut wire = Vec::with_capacity(len * R::BYTES);
    R::encode_slice(&own, &mut wire);
    let sends: Vec<(usize, Vec<u8>)> = topo
        .reshare_recipients(me)
        .into_iter()
        .map(|dst| (dst, wire.clone()))
        .collect();
    let senders = topo.reshare_senders_to(me);
    let recvd = chan.exchange(&sends, &senders)?;
    let mut dec = Vec::with_capacity(recvd.len());
    for (p, bytes) in recvd {
        let vals = R::decode_slice(&bytes, len).ok_or(CoSnarkError::IdentifiableAbort { culprit: p })?;
        dec.push((p, vals));
    }
    let refs: Vec<(usize, &[R])> = dec.iter().map(|(p, v)| (*p, v.as_slice())).collect();
    Ok(RssVec::reshare_combine(topo, me, len, &own, &refs, seeds, domain, counter))
}

/// Unanimous `(d, N)` RSS opening over `chan`: every party broadcasts its held components; any
/// disagreement between holders of set `t` aborts immediately with `IdentifiableAbort`.
fn rss_open_unanimous_over_channel<R: RssRing>(
    v: &RssVec<R>,
    chan: &mut impl CoProverChannel,
) -> Result<Vec<R>, CoSnarkError> {
    let topo = v.topo;
    let me = v.party;
    let m = topo.num_sets();
    let len = v.len;
    let mut my_buf = Vec::with_capacity(topo.seeds_per_party() * (1 + len * R::BYTES));
    for t in 0..m {
        if topo.holds(me, t) {
            my_buf.push(t as u8);
            R::encode_slice(v.parts[t].as_ref().unwrap(), &mut my_buf);
        }
    }
    let all = chan.broadcast(&my_buf)?;
    let stride = 1 + len * R::BYTES;
    let mut by_set: BTreeMap<usize, Vec<(usize, Vec<R>)>> = BTreeMap::new();
    for (p, buf) in all.iter().enumerate() {
        if buf.len() != topo.seeds_per_party() * stride {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
        let mut seen = std::collections::BTreeSet::new();
        for chunk in buf.chunks_exact(stride) {
            let t = chunk[0] as usize;
            if t >= m || !topo.holds(p, t) || !seen.insert(t) {
                return Err(CoSnarkError::IdentifiableAbort { culprit: p });
            }
            let vals = R::decode_slice(&chunk[1..], len)
                .ok_or(CoSnarkError::IdentifiableAbort { culprit: p })?;
            by_set.entry(t).or_default().push((p, vals));
        }
        if seen.len() != topo.seeds_per_party() {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
    }
    let mut sum = vec![R::ZERO; len];
    for t in 0..m {
        let vals = by_set.get(&t).ok_or(CoSnarkError::VerificationFailed)?;
        if vals.len() != topo.holders(t).len() {
            return Err(CoSnarkError::VerificationFailed);
        }
        if vals.windows(2).any(|w| w[0].1 != w[1].1) {
            // Disagreement proves cheating without unsafe majority accusation against honest holders.
            return Err(CoSnarkError::VerificationFailed);
        }
        let first = &vals[0].1;
        for i in 0..len {
            sum[i] = sum[i].add(first[i]);
        }
    }
    Ok(sum)
}

/// Commit-then-reveal `N`-party coin toss in `BinExt` over `chan`.
fn coin_toss_ext_over_channel(
    chan: &mut impl CoProverChannel,
    rng: &mut SeatRng,
    tag: &[u8],
) -> Result<BinExt, CoSnarkError> {
    let me = chan.party();
    let mut nonce = [0u8; 32];
    for c in 0..4 {
        nonce[8 * c..8 * (c + 1)].copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    let r = rng.next_ext();
    let r_bytes = r.to_bytes();
    let com = hash32(b"dsig/cosnark-rss/coin/v1", &[tag, &(me as u64).to_le_bytes(), &nonce, &r_bytes]);
    let all_coms = chan.broadcast(&com)?;
    let mut rev = Vec::with_capacity(32 + BIN_EXT_BYTES);
    rev.extend_from_slice(&nonce);
    rev.extend_from_slice(&r_bytes);
    let all_revs = chan.broadcast(&rev)?;
    let mut acc = BinExt::ZERO;
    for (p, rb) in all_revs.iter().enumerate() {
        if rb.len() != 32 + BIN_EXT_BYTES || all_coms[p].len() != 32 {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
        let exp = hash32(b"dsig/cosnark-rss/coin/v1", &[tag, &(p as u64).to_le_bytes(), &rb[..32], &rb[32..]]);
        if exp.as_slice() != all_coms[p].as_slice() {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
        acc ^= BinExt::from_bytes(rb[32..].try_into().unwrap());
    }
    Ok(acc)
}

/// Generate `count` actively verified dealerless `BinExt` Beaver triples `(a, b, c = a * b)` via
/// `crate::rss_pcg` (`local_mul` + 1-round reshare + `BinExt` SPDZ MAC check `D = 0` + `T = 0`).
pub fn dealerless_binext_triples(
    topo: RssTopology,
    seeds: &[Option<[u8; 32]>],
    chan: &mut impl CoProverChannel,
    rng: &mut SeatRng,
    count: usize,
    counter_base: u64,
) -> Result<(RssVec<BinExt>, RssVec<BinExt>, RssVec<BinExt>), CoSnarkError> {
    let me = chan.party();
    let delta = RssVec::<BinExt>::from_seeds(topo, me, seeds, b"cosnark/delta", counter_base, 1);
    let a = RssVec::<BinExt>::from_seeds(topo, me, seeds, b"cosnark/a", counter_base + 1, count);
    let b = RssVec::<BinExt>::from_seeds(topo, me, seeds, b"cosnark/b", counter_base + 2, count);
    let c_add = a.local_mul(&b);
    let c = rss_reshare_over_channel(topo, seeds, chan, &c_add, b"cosnark/c", counter_base + 3)?;

    // Authenticate `(a, b, c)` + 1 random mask `r_m` under `delta` and verify `D = 0`, then `T = 0`!
    let r_m = RssVec::<BinExt>::from_seeds(topo, me, seeds, b"cosnark/rm", counter_base + 4, 1);
    let mut mac_add = Vec::with_capacity(3 * count + 1);
    mac_add.extend(a.local_mul_scalar(&delta));
    mac_add.extend(b.local_mul_scalar(&delta));
    mac_add.extend(c.local_mul_scalar(&delta));
    mac_add.extend(r_m.local_mul_scalar(&delta));
    let macs = rss_reshare_over_channel(topo, seeds, chan, &mac_add, b"cosnark/macs", counter_base + 5)?;

    let chi1 = coin_toss_ext_over_channel(chan, rng, b"triples-chi1")?;
    let chi2 = coin_toss_ext_over_channel(chan, rng, b"triples-chi2")?;

    // Fold V = r_m + sum chi1^{k+1} * v_k and M_V = mr_m + sum chi1^{k+1} * mac_k locally in RSS.
    let mut v_rss = r_m.clone();
    let mut mv_rss = RssVec::<BinExt>::zeros(topo, me, 1);
    for t in 0..topo.num_sets() {
        if !topo.holds(me, t) {
            continue;
        }
        let at = a.parts[t].as_ref().unwrap();
        let bt = b.parts[t].as_ref().unwrap();
        let ct = c.parts[t].as_ref().unwrap();
        let mt = macs.parts[t].as_ref().unwrap();
        let mut vacc = v_rss.parts[t].as_ref().unwrap()[0];
        let mut mvacc = mt[3 * count];
        let mut cp = chi1;
        for i in 0..count {
            vacc ^= cp * at[i];
            mvacc ^= cp * mt[i];
            cp *= chi1;
            vacc ^= cp * bt[i];
            mvacc ^= cp * mt[count + i];
            cp *= chi1;
            vacc ^= cp * ct[i];
            mvacc ^= cp * mt[2 * count + i];
            cp *= chi1;
        }
        v_rss.parts[t].as_mut().unwrap()[0] = vacc;
        mv_rss.parts[t].as_mut().unwrap()[0] = mvacc;
    }
    let v_open = rss_open_unanimous_over_channel(&v_rss, chan)?[0];
    let d_rss = mv_rss.sub(&delta.scale_public(v_open));
    let d_open = rss_open_unanimous_over_channel(&d_rss, chan)?[0];
    if d_open != BinExt::ZERO {
        return Err(CoSnarkError::VerificationFailed);
    }

    // Step C (strictly after D == 0): commit to `t_share` BEFORE any party reveals so a rushing
    // adversary cannot observe honest T-shares and cancel the sum via `t_adv = XOR_{p != adv} t_p`!
    let mut ma = RssVec::<BinExt>::zeros(topo, me, count);
    let mut mc = RssVec::<BinExt>::zeros(topo, me, count);
    for t in 0..topo.num_sets() {
        if topo.holds(me, t) {
            let mt = macs.parts[t].as_ref().unwrap();
            ma.parts[t].as_mut().unwrap().copy_from_slice(&mt[..count]);
            mc.parts[t].as_mut().unwrap().copy_from_slice(&mt[2 * count..3 * count]);
        }
    }
    let mut t_share = zero_share_vec::<BinExt>(topo, me, seeds, b"cosnark/zt", counter_base + 6, 1)[0];
    let mut cpows = Vec::with_capacity(count);
    let mut cur = BinExt::ONE;
    for _ in 0..count {
        cpows.push(cur);
        cur *= chi2;
    }
    for t in 0..topo.num_sets() {
        if topo.holders(t)[0] as usize == me {
            let mct = mc.parts[t].as_ref().unwrap();
            for i in 0..count {
                t_share ^= cpows[i] * mct[i];
            }
        }
    }
    for (t, u) in topo.owned_pairs(me) {
        let mat = ma.parts[t].as_ref().unwrap();
        let bu = b.parts[u].as_ref().unwrap();
        for i in 0..count {
            t_share ^= cpows[i] * (mat[i] * bu[i]);
        }
    }
    let mut t_nonce = [0u8; 32];
    for c_i in 0..4 {
        t_nonce[8 * c_i..8 * (c_i + 1)].copy_from_slice(&rng.next_u64().to_le_bytes());
    }
    let t_bytes = t_share.to_bytes();
    let t_com = hash32(
        b"dsig/cosnark-rss/t-commit/v1",
        &[&(me as u64).to_le_bytes(), &t_nonce, &t_bytes],
    );
    let all_t_coms = chan.broadcast(&t_com)?;
    let mut t_rev = Vec::with_capacity(32 + BIN_EXT_BYTES);
    t_rev.extend_from_slice(&t_nonce);
    t_rev.extend_from_slice(&t_bytes);
    let all_t = chan.broadcast(&t_rev)?;
    let mut t_sum = BinExt::ZERO;
    for (p, tb) in all_t.iter().enumerate() {
        if tb.len() != 32 + BIN_EXT_BYTES || all_t_coms[p].len() != 32 {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
        let exp = hash32(
            b"dsig/cosnark-rss/t-commit/v1",
            &[&(p as u64).to_le_bytes(), &tb[..32], &tb[32..]],
        );
        if exp.as_slice() != all_t_coms[p].as_slice() {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
        t_sum ^= BinExt::from_bytes(tb[32..].try_into().unwrap());
    }
    if t_sum != BinExt::ZERO {
        return Err(CoSnarkError::VerificationFailed);
    }
    Ok((a, b, c))
}

/// Lift an `RssVec<GF2_64>` dot product with public `BinExt` weights into a scalar `RssVec<BinExt>`.
fn rss_gf64_dot_ext(mat_rss: &RssVec<GF2_64>, weights: &[BinExt]) -> RssVec<BinExt> {
    let mut out = RssVec::<BinExt>::zeros(mat_rss.topo, mat_rss.party, 1);
    for t in 0..mat_rss.topo.num_sets() {
        if mat_rss.topo.holds(mat_rss.party, t) {
            let src = mat_rss.parts[t].as_ref().unwrap();
            let mut acc = BinExt::ZERO;
            for (&g, &w) in src.iter().zip(weights) {
                if g != GF2_64::ZERO {
                    acc ^= w.mul_gf64(g);
                }
            }
            out.parts[t].as_mut().unwrap()[0] = acc;
        }
    }
    out
}

/// Lift `RssVec<GF2_64>` elementwise into `RssVec<BinExt>`.
fn rss_gf64_to_ext(src: &RssVec<GF2_64>) -> RssVec<BinExt> {
    let mut out = RssVec::<BinExt>::zeros(src.topo, src.party, src.len);
    for t in 0..src.topo.num_sets() {
        if src.topo.holds(src.party, t) {
            let s = src.parts[t].as_ref().unwrap();
            let d = out.parts[t].as_mut().unwrap();
            for i in 0..src.len {
                d[i] = BinExt::from_gf64(s[i]);
            }
        }
    }
    out
}

/// Fold variable 0 of an `RssVec<BinExt>` (`len = 2 * half -> half`) at public challenge `r`.
fn rss_fold_var0(src: &RssVec<BinExt>, r: BinExt) -> RssVec<BinExt> {
    let half = src.len / 2;
    let mut out = RssVec::<BinExt>::zeros(src.topo, src.party, half);
    for t in 0..src.topo.num_sets() {
        if src.topo.holds(src.party, t) {
            let s = src.parts[t].as_ref().unwrap();
            let d = out.parts[t].as_mut().unwrap();
            for u in 0..half {
                let a0 = s[2 * u];
                let a1 = s[2 * u + 1];
                d[u] = a0 ^ (r * (a0 ^ a1));
            }
        }
    }
    out
}

fn encode_zoda_seat_opening(
    x_rows: &[Vec<GF2_64>],
    y_cols: &[Vec<GF2_64>],
    sx: &[crate::merkle::BinDigest],
    sy: &[crate::merkle::BinDigest],
    sz: &[crate::merkle::BinDigest],
) -> Vec<u8> {
    let mut out = Vec::new();
    let push_vecs = |dst: &mut Vec<u8>, vs: &[Vec<GF2_64>]| {
        dst.extend_from_slice(&(vs.len() as u32).to_le_bytes());
        for v in vs {
            dst.extend_from_slice(&(v.len() as u32).to_le_bytes());
            for g in v {
                dst.extend_from_slice(&g.0.to_le_bytes());
            }
        }
    };
    let push_digs = |dst: &mut Vec<u8>, ds: &[crate::merkle::BinDigest]| {
        dst.extend_from_slice(&(ds.len() as u32).to_le_bytes());
        for d in ds {
            dst.extend_from_slice(d);
        }
    };
    push_vecs(&mut out, x_rows);
    push_vecs(&mut out, y_cols);
    push_digs(&mut out, sx);
    push_digs(&mut out, sy);
    push_digs(&mut out, sz);
    out
}

#[allow(clippy::type_complexity)]
fn decode_zoda_seat_opening(
    mut b: &[u8],
) -> Option<(
    Vec<Vec<GF2_64>>,
    Vec<Vec<GF2_64>>,
    Vec<crate::merkle::BinDigest>,
    Vec<crate::merkle::BinDigest>,
    Vec<crate::merkle::BinDigest>,
)> {
    let read_u32 = |s: &mut &[u8]| -> Option<u32> {
        let (c, r) = s.split_first_chunk::<4>()?;
        *s = r;
        Some(u32::from_le_bytes(*c))
    };
    let read_vecs = |s: &mut &[u8]| -> Option<Vec<Vec<GF2_64>>> {
        let n = read_u32(s)? as usize;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let l = read_u32(s)? as usize;
            let mut row = Vec::with_capacity(l);
            for _ in 0..l {
                let (c, r) = s.split_first_chunk::<8>()?;
                *s = r;
                row.push(GF2_64(u64::from_le_bytes(*c)));
            }
            out.push(row);
        }
        Some(out)
    };
    let read_digs = |s: &mut &[u8]| -> Option<Vec<crate::merkle::BinDigest>> {
        let n = read_u32(s)? as usize;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let (c, r) = s.split_first_chunk::<BIN_DIGEST_BYTES>()?;
            *s = r;
            out.push(*c);
        }
        Some(out)
    };
    let xr = read_vecs(&mut b)?;
    let yc = read_vecs(&mut b)?;
    let sx = read_digs(&mut b)?;
    let sy = read_digs(&mut b)?;
    let sz = read_digs(&mut b)?;
    if !b.is_empty() {
        return None;
    }
    Some((xr, yc, sx, sy, sz))
}

/// Multi-process dealerless `(d, N)` RSS collaborative `CoZoda` prover executed by one host.
///
/// This host holds **ONLY** its own additive share `my_matrix_share` (`nr * nc` words) and its own
/// held RSS seeds `seeds`. No host ever reconstructs the witness. Every Beaver triple and MAC check
/// is generated dealerlessly from [`crate::rss_pcg`], and the resulting `(CoZodaCommitment,
/// CoZodaProof)` is accepted by [`super::verify_co_zoda`] **unchanged**.
pub fn prove_co_zoda_seat(
    topo: RssTopology,
    seeds: &[Option<[u8; 32]>],
    stmt: &CoZodaStatement,
    my_matrix_share: &[u64],
    chan: &mut impl CoProverChannel,
    rng: &mut SeatRng,
    t: &mut BinTranscript,
) -> Result<(CoZodaCommitment, CoZodaProof, BinExt), CoSnarkError> {
    stmt.validate()?;
    let n = topo.num_parties();
    let me = chan.party();
    if chan.n_parties() != n || stmt.n_parties != n || seeds.len() != topo.num_sets() {
        return Err(CoSnarkError::InvalidPartyParams);
    }
    let plan = &stmt.plan;
    let nr = plan.rows();
    let nc = plan.cols();
    let total_words = nr * nc;
    if my_matrix_share.len() != total_words {
        return Err(CoSnarkError::Shape);
    }

    // Apply local fresh OS CSPRNG hiding rows/cols when hiding is configured.
    let mut my_mat: Vec<GF2_64> = my_matrix_share.iter().map(|&w| GF2_64(w)).collect();
    if let Some(hs) = stmt.hiding_shape {
        for r in 0..nr {
            for c in 0..nc {
                if r >= hs.data_rows || c >= hs.data_cols {
                    my_mat[r * nc + c] = rng.next_gf64();
                }
            }
        }
    }
    let (data_rows, data_cols) = match stmt.hiding_shape {
        Some(hs) => (hs.data_rows, hs.data_cols),
        None => (nr, nc),
    };

    // --------------------------------------------------------------------------------------------
    // Phase 0 (MANDATORY ePrint 2025/1026 GATE): Reshare `my_mat` into `(d, N)` RSS and verify
    // `expected_eval` + all `linear_constraints` using a dealerless `rss_pcg` `BinExt` Beaver triple
    // BEFORE committing to any ZODA matrix or releasing any sumcheck round!
    // --------------------------------------------------------------------------------------------
    let mat_rss = rss_reshare_over_channel(topo, seeds, chan, &my_mat, b"cozod/mat", 1)?;

    let g_r = eq_table(&stmt.r_col);
    let g_r_prime = eq_table(&stmt.r_row);
    let mut eval_weights = vec![BinExt::ZERO; total_words];
    for r in 0..data_rows {
        let er = g_r_prime[r];
        for c in 0..data_cols {
            eval_weights[r * nc + c] = er * g_r[c];
        }
    }

    let mut residuals: Vec<RssVec<BinExt>> = Vec::with_capacity(1 + stmt.linear_constraints.len());
    let eval_rss = rss_gf64_dot_ext(&mat_rss, &eval_weights);
    residuals.push(eval_rss.add(&RssVec::from_public(topo, me, &[stmt.expected_eval])));
    for lc in &stmt.linear_constraints {
        let mut lc_w = vec![BinExt::ZERO; total_words];
        for &(idx, coeff) in &lc.terms {
            lc_w[idx] ^= coeff;
        }
        let acc = rss_gf64_dot_ext(&mat_rss, &lc_w);
        residuals.push(acc.add(&RssVec::from_public(topo, me, &[lc.target])));
    }

    let chi = coin_toss_ext_over_channel(chan, rng, b"cozod-precheck-chi")?;
    let mut r_batch = RssVec::<BinExt>::zeros(topo, me, 1);
    let mut cp = BinExt::ONE;
    for res in &residuals {
        r_batch = r_batch.add(&res.scale_public(cp));
        cp *= chi;
    }

    // Dealerless `BinExt` Beaver triple `(a, b, c = a * b)` from `crate::rss_pcg` (`1` triple)!
    let (trip_a, trip_b, trip_c) = dealerless_binext_triples(topo, seeds, chan, rng, 1, 100)?;
    let lambda = RssVec::<BinExt>::from_seeds(topo, me, seeds, b"cozod/lambda", 10, 1);
    let d_open = rss_open_unanimous_over_channel(&lambda.add(&trip_a), chan)?[0];
    let e_open = rss_open_unanimous_over_channel(&r_batch.add(&trip_b), chan)?[0];
    let z_rss = trip_c
        .add(&trip_b.scale_public(d_open))
        .add(&trip_a.scale_public(e_open))
        .add(&RssVec::from_public(topo, me, &[d_open * e_open]));
    let z_open = rss_open_unanimous_over_channel(&z_rss, chan)?[0];
    if z_open != BinExt::ZERO {
        return Err(CoSnarkError::InvalidWitnessRelation);
    }

    // --------------------------------------------------------------------------------------------
    // Phase 1: Per-host local ZODA commitment (ONLY `my_mat`, never leaving this host!).
    // --------------------------------------------------------------------------------------------
    let encoder = TensorEncoder::new(plan)?;
    let (my_com, my_state) = encoder.commit(my_mat.into())?;

    let mut my_mask_states: Option<[crate::zoda::ZodaProverState; 5]> = None;
    let mut my_mask_rss: Option<[RssVec<GF2_64>; 5]> = None;
    let mut com_buf = my_com.to_bytes().to_vec();
    if stmt.hiding_shape.is_some() {
        let mut st_arr = Vec::with_capacity(5);
        let mut rss_arr = Vec::with_capacity(5);
        for d in 0..5usize {
            let mat_d: Vec<GF2_64> = (0..total_words).map(|_| rng.next_gf64()).collect();
            let rss_d = rss_reshare_over_channel(topo, seeds, chan, &mat_d, b"cozod/mask", 20 + d as u64)?;
            let (c_d, s_d) = encoder.commit(mat_d.into())?;
            com_buf.extend_from_slice(&c_d.to_bytes());
            st_arr.push(s_d);
            rss_arr.push(rss_d);
        }
        my_mask_states = Some(st_arr.try_into().map_err(|_| CoSnarkError::Shape)?);
        my_mask_rss = Some(rss_arr.try_into().map_err(|_| CoSnarkError::Shape)?);
    }

    let all_coms = chan.broadcast(&com_buf)?;
    let exp_com_len = if stmt.hiding_shape.is_some() {
        6 * ZODA_COMMITMENT_BYTES
    } else {
        ZODA_COMMITMENT_BYTES
    };
    let mut seat_commitments = Vec::with_capacity(n);
    let mut hiding_mask_commitments = stmt.hiding_shape.map(|_| Vec::with_capacity(n));
    for (p, cb) in all_coms.iter().enumerate() {
        if cb.len() != exp_com_len {
            return Err(CoSnarkError::IdentifiableAbort { culprit: p });
        }
        seat_commitments.push(ZodaCommitment::from_bytes(
            cb[..ZODA_COMMITMENT_BYTES].try_into().unwrap(),
        ));
        if let Some(ref mut hm) = hiding_mask_commitments {
            let arr: [ZodaCommitment; 5] = core::array::from_fn(|d| {
                let off = (1 + d) * ZODA_COMMITMENT_BYTES;
                ZodaCommitment::from_bytes(cb[off..off + ZODA_COMMITMENT_BYTES].try_into().unwrap())
            });
            hm.push(arr);
        }
    }
    let commitment = CoZodaCommitment { seat_commitments, hiding_mask_commitments };
    absorb_co_zoda_statement_and_header(stmt, &commitment, t);

    // --------------------------------------------------------------------------------------------
    // Phase 2: Collaborative relation sumcheck over `RssVec<BinExt>` with unanimous RSS openings.
    // --------------------------------------------------------------------------------------------
    let gamma = t.challenge_ext();
    let mut m_pub = eval_weights;
    let mut t_pub = stmt.expected_eval;
    let mut g_pow = gamma;
    for lc in &stmt.linear_constraints {
        for &(idx, coeff) in &lc.terms {
            m_pub[idx] ^= g_pow * coeff;
        }
        t_pub ^= g_pow * lc.target;
        g_pow *= gamma;
    }

    let mat_ext_rss = rss_gf64_to_ext(&mat_rss);
    let (mut work_rss, hiding_mask_sum, mut running_claim) = if let Some(ref masks) = my_mask_rss {
        let y_pows = [
            BinExt::ONE,
            BinExt::Y,
            BinExt::Y * BinExt::Y,
            BinExt::Y * BinExt::Y * BinExt::Y,
            BinExt::Y * BinExt::Y * BinExt::Y * BinExt::Y,
        ];
        let mut r_ext = RssVec::<BinExt>::zeros(topo, me, total_words);
        for set_t in 0..topo.num_sets() {
            if !topo.holds(me, set_t) {
                continue;
            }
            let dst = r_ext.parts[set_t].as_mut().unwrap();
            for d in 0..5 {
                let src = masks[d].parts[set_t].as_ref().unwrap();
                for i in 0..total_words {
                    if src[i] != GF2_64::ZERO {
                        dst[i] ^= y_pows[d].mul_gf64(src[i]);
                    }
                }
            }
        }
        // m_sum = dot(r_ext, m_pub)
        let mut ms_rss = RssVec::<BinExt>::zeros(topo, me, 1);
        for set_t in 0..topo.num_sets() {
            if topo.holds(me, set_t) {
                let s = r_ext.parts[set_t].as_ref().unwrap();
                let mut acc = BinExt::ZERO;
                for i in 0..total_words {
                    acc ^= s[i] * m_pub[i];
                }
                ms_rss.parts[set_t].as_mut().unwrap()[0] = acc;
            }
        }
        let m_sum = rss_open_unanimous_over_channel(&ms_rss, chan)?[0];
        t.absorb_ext(b"cozod/mask_sum", &[m_sum]);
        let rho = t.challenge_ext();
        let combined = mat_ext_rss.add(&r_ext.scale_public(rho));
        (combined, Some(m_sum), t_pub ^ (rho * m_sum))
    } else {
        (mat_ext_rss, None, t_pub)
    };

    let total_vars = plan.col_vars + plan.row_vars;
    let mut relation_sumcheck_rounds = Vec::with_capacity(total_vars);
    let mut z_star = Vec::with_capacity(total_vars);
    for _round in 0..total_vars {
        let half = m_pub.len() / 2;
        let mut c0c2_rss = RssVec::<BinExt>::zeros(topo, me, 2);
        for set_t in 0..topo.num_sets() {
            if topo.holds(me, set_t) {
                let ws = work_rss.parts[set_t].as_ref().unwrap();
                let mut c0 = BinExt::ZERO;
                let mut c2 = BinExt::ZERO;
                for u in 0..half {
                    let w0 = ws[2 * u];
                    let w1 = ws[2 * u + 1];
                    let m0 = m_pub[2 * u];
                    let m1 = m_pub[2 * u + 1];
                    c0 ^= w0 * m0;
                    c2 ^= (w0 ^ w1) * (m0 ^ m1);
                }
                let dst = c0c2_rss.parts[set_t].as_mut().unwrap();
                dst[0] = c0;
                dst[1] = c2;
            }
        }
        let opened = rss_open_unanimous_over_channel(&c0c2_rss, chan)?;
        let msg = [opened[0], opened[1]];
        relation_sumcheck_rounds.push(msg);
        let c1 = running_claim ^ msg[1];
        t.absorb_ext(b"cozod/rel_sc", &msg);
        let r_chal = t.challenge_ext();
        running_claim = msg[0] ^ (r_chal * (c1 ^ (r_chal * msg[1])));
        z_star.push(r_chal);
        m_pub = fold(&m_pub, r_chal);
        work_rss = rss_fold_var0(&work_rss, r_chal);
    }
    let (z_col, z_row) = z_star.split_at(plan.col_vars);

    // --------------------------------------------------------------------------------------------
    // Phase 3: Collaborative partial evaluations `y_r`, `w_r_prime` (unanimous RSS opening!).
    // --------------------------------------------------------------------------------------------
    let g_z_col = eq_table(z_col);
    let g_z_row = eq_table(z_row);

    let compute_partials = |rss: &RssVec<GF2_64>| -> (RssVec<BinExt>, RssVec<BinExt>) {
        let mut y_rss = RssVec::<BinExt>::zeros(topo, me, nr);
        let mut w_rss = RssVec::<BinExt>::zeros(topo, me, nc);
        for set_t in 0..topo.num_sets() {
            if !topo.holds(me, set_t) {
                continue;
            }
            let s = rss.parts[set_t].as_ref().unwrap();
            let yd = y_rss.parts[set_t].as_mut().unwrap();
            let wd = w_rss.parts[set_t].as_mut().unwrap();
            for r in 0..nr {
                let er = g_z_row[r];
                let mut yr = BinExt::ZERO;
                for c in 0..nc {
                    let g = s[r * nc + c];
                    if g != GF2_64::ZERO {
                        yr ^= g_z_col[c].mul_gf64(g);
                        wd[c] ^= er.mul_gf64(g);
                    }
                }
                yd[r] = yr;
            }
        }
        (y_rss, w_rss)
    };

    let (y_rss, w_rss) = compute_partials(&mat_rss);
    let y_r = rss_open_unanimous_over_channel(&y_rss, chan)?;
    let w_r_prime = rss_open_unanimous_over_channel(&w_rss, chan)?;
    t.absorb_ext(b"cozod/y_r", &y_r);
    t.absorb_ext(b"cozod/w_r_prime", &w_r_prime);

    let mut mask_partials: Option<Vec<(Vec<BinExt>, Vec<BinExt>)>> = None;
    if let Some(ref masks) = my_mask_rss {
        let mut mp = Vec::with_capacity(5);
        for mask_d in masks {
            let (my_r, mw_r) = compute_partials(mask_d);
            let my = rss_open_unanimous_over_channel(&my_r, chan)?;
            let mw = rss_open_unanimous_over_channel(&mw_r, chan)?;
            t.absorb_ext(b"cozod/mask_y_r", &my);
            t.absorb_ext(b"cozod/mask_w_rp", &mw);
            mp.push((my, mw));
        }
        mask_partials = Some(mp);
    }

    // PoW (computed deterministically by seat 0 and broadcast so all seats agree without redundant work).
    let pow_nonce = if plan.pow_bits > 0 {
        let my_nonce = if me == 0 {
            t.find_pow_nonce(b"cozod/pow", plan.pow_bits, None)
        } else {
            0
        };
        let all_n = chan.broadcast(&my_nonce.to_le_bytes())?;
        let nonce = u64::from_le_bytes(all_n[0].as_slice().try_into().map_err(|_| CoSnarkError::Shape)?);
        t.absorb_word(b"cozod/pow", nonce);
        let w = t.draw_word();
        if (w & ((1u64 << plan.pow_bits) - 1)) != 0 {
            return Err(ZodaError::Pow.into());
        }
        nonce
    } else {
        0
    };

    let row_indices = draw_unique_zoda_samples(plan.sample_rows, plan.row_vars + plan.log_inv_rate_r, t);
    let col_indices = draw_unique_zoda_samples(plan.sample_cols, plan.col_vars + plan.log_inv_rate_c, t);

    // Each host opens ONLY its own queried rows/cols & Merkle siblings from local `my_state`.
    let my_xr: Vec<Vec<GF2_64>> = row_indices.iter().map(|&r| my_state.x_row(r).to_vec()).collect();
    let my_yc: Vec<Vec<GF2_64>> = col_indices.iter().map(|&c| my_state.y_col(c).to_vec()).collect();
    let (my_sx, my_sy, my_sz) = my_state.sample_siblings(&row_indices, &col_indices);
    let my_open = encode_zoda_seat_opening(&my_xr, &my_yc, &my_sx, &my_sy, &my_sz);
    let all_opens = chan.broadcast(&my_open)?;

    let mut seat_x_rows = Vec::with_capacity(n);
    let mut seat_y_cols = Vec::with_capacity(n);
    let mut seat_siblings_x = Vec::with_capacity(n);
    let mut seat_siblings_y = Vec::with_capacity(n);
    let mut seat_siblings_z = Vec::with_capacity(n);
    for (p, ob) in all_opens.iter().enumerate() {
        let (xr, yc, sx, sy, sz) =
            decode_zoda_seat_opening(ob).ok_or(CoSnarkError::IdentifiableAbort { culprit: p })?;
        seat_x_rows.push(xr);
        seat_y_cols.push(yc);
        seat_siblings_x.push(sx);
        seat_siblings_y.push(sy);
        seat_siblings_z.push(sz);
    }

    let hiding_mask_openings = match (my_mask_states, mask_partials) {
        (Some(m_states), Some(m_parts)) => {
            let mut arr = Vec::with_capacity(5);
            for (d, (my, mw)) in m_parts.into_iter().enumerate() {
                let st_d = &m_states[d];
                let xr: Vec<Vec<GF2_64>> = row_indices.iter().map(|&r| st_d.x_row(r).to_vec()).collect();
                let yc: Vec<Vec<GF2_64>> = col_indices.iter().map(|&c| st_d.y_col(c).to_vec()).collect();
                let (sx, sy, sz) = st_d.sample_siblings(&row_indices, &col_indices);
                let all_d = chan.broadcast(&encode_zoda_seat_opening(&xr, &yc, &sx, &sy, &sz))?;
                let mut mx_rows = Vec::with_capacity(n);
                let mut my_cols = Vec::with_capacity(n);
                let mut msx = Vec::with_capacity(n);
                let mut msy = Vec::with_capacity(n);
                let mut msz = Vec::with_capacity(n);
                for (p, ob) in all_d.iter().enumerate() {
                    let (rxr, ryc, rsx, rsy, rsz) =
                        decode_zoda_seat_opening(ob).ok_or(CoSnarkError::IdentifiableAbort { culprit: p })?;
                    mx_rows.push(rxr);
                    my_cols.push(ryc);
                    msx.push(rsx);
                    msy.push(rsy);
                    msz.push(rsz);
                }
                arr.push(CoZodaMaskLimbOpening {
                    y_r: my,
                    w_r_prime: mw,
                    seat_x_rows: mx_rows,
                    seat_y_cols: my_cols,
                    seat_siblings_x: msx,
                    seat_siblings_y: msy,
                    seat_siblings_z: msz,
                });
            }
            Some(Box::new(arr.try_into().map_err(|_| CoSnarkError::Shape)?))
        }
        _ => None,
    };

    Ok((
        commitment,
        CoZodaProof {
            relation_sumcheck_rounds,
            hiding_mask_sum,
            y_r,
            w_r_prime,
            seat_x_rows,
            seat_y_cols,
            seat_siblings_x,
            seat_siblings_y,
            seat_siblings_z,
            hiding_mask_openings,
            pow_nonce,
        },
        stmt.expected_eval,
    ))
}

#[cfg(test)]
mod tests {
    use std::sync::mpsc;
    use std::thread;

    use super::*;
    use crate::cosnark_zoda::{
        CoZodaHidingShape, LinearWordConstraint, split_additive_binary_shares_with_rng,
        verify_co_zoda,
    };
    use crate::zoda::{TensorZodaPlan, ZodaSecurityTarget};

    struct ChanChannel {
        party: usize,
        n: usize,
        tx: Vec<Option<mpsc::Sender<Vec<u8>>>>,
        rx: Vec<Option<mpsc::Receiver<Vec<u8>>>>,
    }

    impl CoProverChannel for ChanChannel {
        fn party(&self) -> usize {
            self.party
        }
        fn n_parties(&self) -> usize {
            self.n
        }
        fn exchange(
            &mut self,
            sends: &[(usize, Vec<u8>)],
            recv_from: &[usize],
        ) -> Result<Vec<(usize, Vec<u8>)>, CoSnarkError> {
            for (peer, data) in sends {
                self.tx[*peer]
                    .as_ref()
                    .unwrap()
                    .send(data.clone())
                    .map_err(|_| CoSnarkError::Shape)?;
            }
            let mut out = Vec::with_capacity(recv_from.len());
            for &peer in recv_from {
                let data = self.rx[peer]
                    .as_ref()
                    .unwrap()
                    .recv()
                    .map_err(|_| CoSnarkError::Shape)?;
                out.push((peer, data));
            }
            Ok(out)
        }
    }

    fn make_channels(n: usize) -> Vec<ChanChannel> {
        let mut txs: Vec<Vec<Option<mpsc::Sender<Vec<u8>>>>> =
            (0..n).map(|_| (0..n).map(|_| None).collect()).collect();
        let mut rxs: Vec<Vec<Option<mpsc::Receiver<Vec<u8>>>>> =
            (0..n).map(|_| (0..n).map(|_| None).collect()).collect();
        for i in 0..n {
            for j in 0..n {
                if i != j {
                    let (tx, rx) = mpsc::channel();
                    txs[i][j] = Some(tx);
                    rxs[j][i] = Some(rx);
                }
            }
        }
        (0..n)
            .map(|p| ChanChannel {
                party: p,
                n,
                tx: core::mem::take(&mut txs[p]),
                rx: core::mem::take(&mut rxs[p]),
            })
            .collect()
    }

    #[test]
    fn dealerless_rss3_co_zoda_across_3_isolated_seats_verifies_unchanged_and_rejects_bad_witness() {
        let topo = RssTopology::ThreeOfOne;
        let plan = TensorZodaPlan::new(4, 4, 2, 2, ZodaSecurityTarget::Qrom128).unwrap();
        let nr = plan.rows();
        let nc = plan.cols();
        let mut rng = SeatRng::from_fixed_seed_for_testing([0x42; 32]);
        let witness: Vec<u64> = (0..nr * nc).map(|_| rng.next_u64()).collect();
        let shares = split_additive_binary_shares_with_rng(&witness, 3, &mut rng);

        let r_row: Vec<BinExt> = (0..plan.row_vars).map(|_| rng.next_ext()).collect();
        let r_col: Vec<BinExt> = (0..plan.col_vars).map(|_| rng.next_ext()).collect();
        let g_r = eq_table(&r_col);
        let g_rp = eq_table(&r_row);
        let mut expected_eval = BinExt::ZERO;
        for r in 0..nr {
            for c in 0..nc {
                expected_eval ^= (g_rp[r] * g_r[c]).mul_gf64(GF2_64(witness[r * nc + c]));
            }
        }
        let lc_target = BinExt::from_gf64(GF2_64(witness[0])) ^ (BinExt::Y * BinExt::from_gf64(GF2_64(witness[5])));
        let stmt = CoZodaStatement {
            plan: plan.clone(),
            n_parties: 3,
            r_row,
            r_col,
            expected_eval,
            linear_constraints: vec![LinearWordConstraint {
                terms: vec![(0, BinExt::ONE), (5, BinExt::Y)],
                target: lc_target,
            }],
            hiding_shape: None,
        };

        // 1. Run 3 isolated threads (each sees ONLY its own 1/3 share, never the combined witness!)
        let channels = make_channels(3);
        let results: Vec<_> = thread::scope(|sc| {
            let handles: Vec<_> = channels
                .into_iter()
                .zip(shares.iter())
                .map(|(mut ch, my_share)| {
                    let st = stmt.clone();
                    sc.spawn(move || {
                        let p = ch.party();
                        let mut srng = SeatRng::from_fixed_seed_for_testing([0x90 + p as u8; 32]);
                        let seeds = agree_rss_seeds_over_channel(topo, &[0xAB; 32], &mut ch, &mut srng).unwrap();
                        let mut tr = BinTranscript::new(b"test/rss3-co-zoda");
                        prove_co_zoda_seat(topo, &seeds, &st, my_share, &mut ch, &mut srng, &mut tr)
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        // Verify ALL 3 seats succeeded with identical commitments and valid unchanged-verifier proofs!
        assert_eq!(results.len(), 3);
        let unwrapped: Vec<_> = results.into_iter().map(|r| r.unwrap()).collect();
        for (com, proof, eval) in &unwrapped {
            assert_eq!(*eval, stmt.expected_eval);
            assert_eq!(*com, unwrapped[0].0);
            let mut tr_ver = BinTranscript::new(b"test/rss3-co-zoda");
            let got = verify_co_zoda(&stmt, com, proof, &mut tr_ver).unwrap();
            assert_eq!(got, stmt.expected_eval);
        }

        // 2. Invalid witness (flip 1 bit of share 0) MUST abort in Phase 0 BEFORE any commitment!
        let mut bad_shares = shares.clone();
        bad_shares[0][0] ^= 1;
        let bad_channels = make_channels(3);
        let bad_results: Vec<_> = thread::scope(|sc| {
            let handles: Vec<_> = bad_channels
                .into_iter()
                .zip(bad_shares.iter())
                .map(|(mut ch, my_share)| {
                    let st = stmt.clone();
                    sc.spawn(move || {
                        let p = ch.party();
                        let mut srng = SeatRng::from_fixed_seed_for_testing([0xA0 + p as u8; 32]);
                        let seeds = agree_rss_seeds_over_channel(topo, &[0xCD; 32], &mut ch, &mut srng).unwrap();
                        let mut tr = BinTranscript::new(b"test/rss3-co-zoda-bad");
                        prove_co_zoda_seat(topo, &seeds, &st, my_share, &mut ch, &mut srng, &mut tr)
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for r in bad_results {
            assert_eq!(r.unwrap_err(), CoSnarkError::InvalidWitnessRelation);
        }

        // 3. Hiding CoZoda over 3 isolated seats (with `CoZodaHidingShape`) also verifies unchanged!
        let h_plan = TensorZodaPlan::new(8, 8, 2, 2, ZodaSecurityTarget::Das80).unwrap();
        let hiding_rows = h_plan.sample_rows + 5;
        let hiding_cols = h_plan.sample_cols + 5;
        let hs = CoZodaHidingShape {
            data_rows: h_plan.rows() - hiding_rows,
            data_cols: h_plan.cols() - hiding_cols,
            hiding_rows,
            hiding_cols,
        };
        hs.validate(&h_plan).unwrap();
        let h_nr = h_plan.rows();
        let h_nc = h_plan.cols();
        let h_wit: Vec<u64> = (0..h_nr * h_nc).map(|_| rng.next_u64()).collect();
        let h_shares = split_additive_binary_shares_with_rng(&h_wit, 3, &mut rng);
        let hr_row: Vec<BinExt> = (0..h_plan.row_vars).map(|_| rng.next_ext()).collect();
        let hr_col: Vec<BinExt> = (0..h_plan.col_vars).map(|_| rng.next_ext()).collect();
        let hg_r = eq_table(&hr_col);
        let hg_rp = eq_table(&hr_row);
        let mut h_exp = BinExt::ZERO;
        for r in 0..hs.data_rows {
            for c in 0..hs.data_cols {
                h_exp ^= (hg_rp[r] * hg_r[c]).mul_gf64(GF2_64(h_wit[r * h_nc + c]));
            }
        }
        let h_stmt = CoZodaStatement {
            plan: h_plan,
            n_parties: 3,
            r_row: hr_row,
            r_col: hr_col,
            expected_eval: h_exp,
            linear_constraints: vec![],
            hiding_shape: Some(hs),
        };
        let h_channels = make_channels(3);
        let h_res: Vec<_> = thread::scope(|sc| {
            let handles: Vec<_> = h_channels
                .into_iter()
                .zip(h_shares.iter())
                .map(|(mut ch, my_share)| {
                    let st = h_stmt.clone();
                    sc.spawn(move || {
                        let p = ch.party();
                        let mut srng = SeatRng::from_fixed_seed_for_testing([0xB0 + p as u8; 32]);
                        let seeds = agree_rss_seeds_over_channel(topo, &[0xEF; 32], &mut ch, &mut srng).unwrap();
                        let mut tr = BinTranscript::new(b"test/rss3-co-zoda-hiding");
                        prove_co_zoda_seat(topo, &seeds, &st, my_share, &mut ch, &mut srng, &mut tr)
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert_eq!(h_res.len(), 3);
        let h_ok: Vec<_> = h_res.into_iter().map(|r| r.unwrap()).collect();
        for (h_com, h_proof, h_eval) in &h_ok {
            assert_eq!(*h_eval, h_exp);
            let mut h_ver = BinTranscript::new(b"test/rss3-co-zoda-hiding");
            assert_eq!(verify_co_zoda(&h_stmt, h_com, h_proof, &mut h_ver).unwrap(), h_exp);
        }

        // 4. Adversarial duplicate-set-ID attack in `(1, 3)` RSS MUST blame attacker (seat 0),
        //    NEVER falsely accuse honest co-holder (seat 2)!
        struct DupSetAttackChannel {
            inner: ChanChannel,
            round: usize,
        }
        impl CoProverChannel for DupSetAttackChannel {
            fn party(&self) -> usize { self.inner.party() }
            fn n_parties(&self) -> usize { self.inner.n_parties() }
            fn exchange(&mut self, sends: &[(usize, Vec<u8>)], recv_from: &[usize]) -> Result<Vec<(usize, Vec<u8>)>, CoSnarkError> {
                self.round += 1;
                if self.inner.party() == 0 && self.round == 2 {
                    // Seat 0 sends TWO copies of set 1 (fake digest) instead of {1, 2}!
                    let mut forged = Vec::with_capacity(66);
                    for _ in 0..2 {
                        forged.push(1u8);
                        forged.extend_from_slice(&[0xEE; 32]);
                    }
                    let mod_sends: Vec<(usize, Vec<u8>)> = sends.iter().map(|&(p, _)| (p, forged.clone())).collect();
                    return self.inner.exchange(&mod_sends, recv_from);
                }
                self.inner.exchange(sends, recv_from)
            }
        }
        let atk_channels = make_channels(3);
        let atk_res: Vec<_> = thread::scope(|sc| {
            let handles: Vec<_> = atk_channels
                .into_iter()
                .map(|ch| {
                    sc.spawn(move || {
                        let p = ch.party();
                        let mut wrapped = DupSetAttackChannel { inner: ch, round: 0 };
                        let mut srng = SeatRng::from_fixed_seed_for_testing([0xC0 + p as u8; 32]);
                        agree_rss_seeds_over_channel(topo, &[0x99; 32], &mut wrapped, &mut srng)
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for (p, r) in atk_res.into_iter().enumerate() {
            if p != 0 {
                let err = r.expect_err("honest seat must reject duplicate-set attack");
                assert_eq!(err, CoSnarkError::IdentifiableAbort { culprit: 0 }, "honest seat {p} must blame attacker 0, never another honest seat");
            }
        }
    }
}
