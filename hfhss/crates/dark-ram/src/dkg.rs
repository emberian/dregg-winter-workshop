//! Dealer-free preprocessing for the scan RAM: distributed generation of the DPF pairs among the three custodians.
//!
//! Every DPF pair of an access is evaluated by all three custodians (two hold one key each, the third a copy of
//! one of them), so none of them may know its point. Here the access's `A` and `B` generate each pair jointly
//! (Doerner and shelat, CCS 2017, as `dark_nonlin::dpf_dkg3` does for spline correlations) and `H` only supplies
//! input-independent commodity randomness. The keys are byte-identical to [`crate::dpf::gen`] for the same root
//! seeds, point and payload (`tests::dkg_keys_equal_dealer_keys`).
//!
//! ## Construction (per pair, payload `(1, beta_1..beta_{L-1})` over `Z_{2^64}`)
//! - **Point and payload.** `A` samples a root seed, `n` bits `a` and `beta^A`; `B` samples a root seed, `b` and
//!   `beta^B`. The point is `r = a xor b`, the payload `beta = beta^A + beta^B`.
//! - **Levels.** Each of `A`, `B` expands every node of its tree at the current level and XORs the left and the
//!   right children (`XL_P`, `XR_P`, control bits `tL_P`, `tR_P`). Off-path nodes are equal in both trees, so the
//!   aggregates differ by the on-path children only. The seed correction is
//!   `XR + r_lvl (XL xor XR) = XR_A xor XR_B xor (a xor b)(D_A xor D_B)` with `D_P = XL_P xor XR_P`; the cross terms
//!   `a D_B` and `b D_A` are one oblivious transfer each, from `H`'s random OTs. The control-bit corrections
//!   `tL_A xor tL_B xor r_lvl xor 1` and `tR_A xor tR_B xor r_lvl` are XOR-linear in the parties' values. Two
//!   rounds per level.
//! - **Leaf.** With `C_P = sum` of all leaf words and `tau_P = sum` of all leaf control bits, off-path leaves
//!   cancel: `C_A - C_B = w_A - w_B` and `tau_A - tau_B = t_A - t_B = +-1` at the point's leaf. The leaf correction
//!   is `(tau_A - tau_B)(target - C_A + C_B)`, `target[slot, m] = e_slot(r mod 8) * (1, beta)_m`, where the one-hot
//!   `e_slot` is a linear map of the monomials of the three low bits of `r`. Arithmetic shares of the bits of `r`
//!   (for `e_slot` and for the shift shares `r_A + r_B = r`) come from one bit product each:
//!   `r_i = a_i + b_i - 2 a_i b_i`.
//! - Products of shared values are Beaver multiplications with `H`'s triples. `H` sends everything it sends in
//!   the first round and never receives during generation.
//!
//! ## Security
//! Semi-honest, one corruption. `H`'s view is its pair seeds. `A`'s view is its own randomness, `H`'s OT keys and
//! triple shares, and `B`'s messages, each masked by an OT key or a triple share, plus the public correction
//! words; `B`'s view is symmetric. A malicious `H` can deal inconsistent correlations, which yields wrong keys;
//! that is not detected here.
//!
//! ## Cost
//! Each of `A`, `B` expands its whole tree once (the same AES work as a full evaluation) and keeps one level of
//! seeds at a time, `16 * 2^(n-3)` bytes per pair in flight. Rounds counted at `A` and `B`: `6 + 2 (n - 3)`, plus one when `L > 1` (the
//! payload products), plus the key-copy round of [`access_preps`]; shared by all pairs of a
//! batch.

use crate::dpf::{ctr_block, leaf_blocks, DpfKey, LEAF_BITS, LEAF_SLOTS};
use crate::rss::{PartyCtx, STREAM_TAG_BASE};
use crate::scan::{roles, AccessKind, AccessPrep, RamError};
use dark_nonlin::aes_ggm::AesGgm;
use dark_nonlin::dpf_dkg3::Chan3;

/// One pair's output at `A` or `B`.
#[derive(Clone, Debug)]
pub struct PairShare {
    pub key: DpfKey,
    /// Additive share of the point `r` (`H`'s share is `0`).
    pub r_share: u64,
    /// Additive shares of `beta_1..beta_{L-1}`.
    pub beta_share: Vec<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DkgRole {
    A,
    B,
    H,
}

const P_OT1: u64 = 1; // A receives a * D_B, B sends
const P_OT2: u64 = 2; // A sends, B receives b * D_A
const P_MUL: u64 = 3;
const P_OWN: u64 = 4;
/// Pairwise zero sharing between `B` and `H` that gives `H` a uniform share of the point and the payload masks.
const P_RERAND: u64 = 5;
/// Pairwise word between `A` and `B` that makes each one's share of the point uniform.
const P_AB: u64 = 6;

/// Masks `z` shared by `B` and `H` for batch `batch`: `H` takes `z` as its share and `B` subtracts it from its own.
///
/// The masked opening ([`PartyCtx::open_masked`]) has party `j` send `X_{j+1} - m_j`; party `j - 1` holds `X_{j+1}`
/// and so learns `m_j`. Each party must therefore not know the mask share of the party before it: `A` must not
/// know `H`'s. The generation leaves `r` and `beta` shared between `A` and `B` only, so without this step `H`'s
/// share would be the public `0` and `A` would recover `r = r_A + r_B`, and with it the index from the opened
/// shift. With it, `H`'s share `z` comes from a stream `A` does not have, and `H` does not learn `B`'s share
/// `r_B - z` because `r_B` is uniform to it.
fn rerandomizer(ctx: &PartyCtx, peer: usize, batch: u64, n: usize) -> Vec<u64> {
    let mut st = ctx.pair_stream(peer, tag(batch, P_RERAND));
    (0..n).map(|_| st.word()).collect()
}

fn tag(batch: u64, purpose: u64) -> u64 {
    assert!(batch < (1 << 58));
    STREAM_TAG_BASE | (batch << 4) | purpose
}

#[inline]
fn x16(a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
    (u128::from_ne_bytes(a) ^ u128::from_ne_bytes(b)).to_ne_bytes()
}

#[inline]
fn split_t(mut s: [u8; 16]) -> ([u8; 16], bool) {
    let t = s[0] & 1 == 1;
    s[0] &= 0xfe;
    (s, t)
}

fn put16(out: &mut Vec<u8>, b: &[u8; 16]) {
    out.extend_from_slice(b);
}

fn get16(b: &[u8], off: &mut usize) -> Result<[u8; 16], RamError> {
    let v: [u8; 16] = b.get(*off..*off + 16).ok_or(RamError::Malformed("short DKG message"))?.try_into().unwrap();
    *off += 16;
    Ok(v)
}

fn get_word(b: &[u8], off: &mut usize) -> Result<u64, RamError> {
    let v = u64::from_le_bytes(b.get(*off..*off + 8).ok_or(RamError::Malformed("short DKG message"))?.try_into().unwrap());
    *off += 8;
    Ok(v)
}

fn same_len(got: &[u8], sent: &[u8], what: &'static str) -> Result<(), RamError> {
    if got.len() == sent.len() {
        Ok(())
    } else {
        Err(RamError::Malformed(what))
    }
}

/// Number of Beaver multiplications per pair, in order: `n` bit products, `3` pairwise monomials, `1` cubic,
/// `8 (L - 1)` payload products, `2 * 8 L` sign products.
fn muls_per_pair(n: usize, l: usize) -> usize {
    n + 3 + 1 + LEAF_SLOTS * (l - 1) + 2 * LEAF_SLOTS * l
}

/// A Beaver triple share.
#[derive(Clone, Copy)]
struct Triple {
    a: u64,
    b: u64,
    c: u64,
}

/// One round of Beaver multiplications between `A` and `B` (each holds additive shares of `x`, `y`).
fn mul_round(ctx: &mut PartyCtx, chan: &mut impl Chan3, peer: usize, is_a: bool, x: &[u64], y: &[u64], tr: &[Triple]) -> Result<Vec<u64>, RamError> {
    let n = x.len();
    if n == 0 {
        // Both parties skip together: the product count is a function of the public shape.
        return Ok(Vec::new());
    }
    assert_eq!(y.len(), n);
    assert_eq!(tr.len(), n);
    let mut msg = Vec::with_capacity(16 * n);
    for i in 0..n {
        msg.extend_from_slice(&x[i].wrapping_sub(tr[i].a).to_le_bytes());
        msg.extend_from_slice(&y[i].wrapping_sub(tr[i].b).to_le_bytes());
    }
    let got = ctx.swap_with(chan, peer, msg.clone());
    same_len(&got, &msg, "peer opened a different number of products")?;
    let mut o = 0;
    (0..n)
        .map(|i| {
            let e = x[i].wrapping_sub(tr[i].a).wrapping_add(get_word(&got, &mut o)?);
            let f = y[i].wrapping_sub(tr[i].b).wrapping_add(get_word(&got, &mut o)?);
            let mut z = tr[i].c.wrapping_add(e.wrapping_mul(tr[i].b)).wrapping_add(f.wrapping_mul(tr[i].a));
            if is_a {
                z = z.wrapping_add(e.wrapping_mul(f));
            }
            Ok(z)
        })
        .collect()
}

/// Coefficients of `e_slot` over the monomials `(1, r0, r1, r2, r0 r1, r0 r2, r1 r2, r0 r1 r2)`.
fn e_slot_coeffs(slot: usize) -> [u64; 8] {
    // f_i = r_i if bit i of slot else 1 - r_i, i.e. c_i + d_i r_i.
    let cd = |i: usize| -> (u64, u64) { if (slot >> i) & 1 == 1 { (0, 1) } else { (1, u64::MAX) } };
    let (c0, d0) = cd(0);
    let (c1, d1) = cd(1);
    let (c2, d2) = cd(2);
    let m = |a: u64, b: u64, c: u64| a.wrapping_mul(b).wrapping_mul(c);
    [m(c0, c1, c2), m(d0, c1, c2), m(c0, d1, c2), m(c0, c1, d2), m(d0, d1, c2), m(d0, c1, d2), m(c0, d1, d2), m(d0, d1, d2)]
}

/// Generate `count` DPF pairs on `[0, 2^n_bits)` with payload length `l` (`(1, beta_1..beta_{l-1})`). `parties`
/// are `[A, B, H]`; `batch` must never repeat for the same pair seeds (use [`PartyCtx::next_dkg_batch`]). Returns the pairs' shares
/// at `A` and `B`, nothing at `H`.
pub fn dkg_pairs(ctx: &mut PartyCtx, chan: &mut impl Chan3, g: &AesGgm, parties: [usize; 3], n_bits: usize, l: usize, count: usize, batch: u64) -> Result<Vec<PairShare>, RamError> {
    assert!((LEAF_BITS..=crate::dpf::MAX_DOMAIN_BITS).contains(&n_bits));
    assert!(l >= 1);
    let [pa, pb, ph] = parties;
    let role = if ctx.me == pa {
        DkgRole::A
    } else if ctx.me == pb {
        DkgRole::B
    } else {
        assert_eq!(ctx.me, ph);
        DkgRole::H
    };
    let depth = n_bits - LEAF_BITS;
    let nm = muls_per_pair(n_bits, l) * count;

    if role == DkgRole::H {
        let mut ha1 = ctx.pair_stream(pa, tag(batch, P_OT1));
        let mut hb1 = ctx.pair_stream(pb, tag(batch, P_OT1));
        let mut ha2 = ctx.pair_stream(pa, tag(batch, P_OT2));
        let mut hb2 = ctx.pair_stream(pb, tag(batch, P_OT2));
        let mut ha3 = ctx.pair_stream(pa, tag(batch, P_MUL));
        let mut hb3 = ctx.pair_stream(pb, tag(batch, P_MUL));
        let (mut to_a, mut to_b) = (Vec::new(), Vec::new());
        for _ in 0..count * depth {
            // OT1: A's choice c, B's keys (k0, k1): A gets k_c.
            let c = ha1.bit();
            let (k0, k1) = (hb1.block(), hb1.block());
            put16(&mut to_a, if c { &k1 } else { &k0 });
            // OT2: A's keys, B's choice: B gets k_c.
            let (k0, k1) = (ha2.block(), ha2.block());
            let c = hb2.bit();
            put16(&mut to_b, if c { &k1 } else { &k0 });
        }
        for _ in 0..nm {
            let (aa, ba, ca) = (ha3.word(), ha3.word(), ha3.word());
            let (ab, bb) = (hb3.word(), hb3.word());
            let cb = aa.wrapping_add(ab).wrapping_mul(ba.wrapping_add(bb)).wrapping_sub(ca);
            to_b.extend_from_slice(&cb.to_le_bytes());
        }
        ctx.stats.rounds += 1;
        ctx.send_to(chan, pa, to_a);
        ctx.send_to(chan, pb, to_b);
        return Ok(Vec::new());
    }

    let is_a = role == DkgRole::A;
    let peer = if is_a { pb } else { pa };
    let mut own = ctx.own_stream(tag(batch, P_OWN));
    // Commodity streams shared with H.
    let mut s1 = ctx.pair_stream(ph, tag(batch, P_OT1));
    let mut s2 = ctx.pair_stream(ph, tag(batch, P_OT2));
    let mut s3 = ctx.pair_stream(ph, tag(batch, P_MUL));

    // Own randomness.
    let mask = if n_bits == 64 { u64::MAX } else { (1u64 << n_bits) - 1 };
    let roots: Vec<[u8; 16]> = (0..count).map(|_| split_t(own.block()).0).collect();
    let bits: Vec<u64> = (0..count).map(|_| own.word() & mask).collect();
    let betas: Vec<Vec<u64>> = (0..count).map(|_| (0..l - 1).map(|_| own.word()).collect()).collect();

    // OT material: per (pair, level), my random-OT part.
    // OT1: A is receiver (choice c from s1), B is sender (keys from s1). OT2: A sender (keys from s2), B receiver.
    let mut ot_recv_c = Vec::with_capacity(count * depth); // my choice bits as receiver
    let mut ot_send_k = Vec::with_capacity(count * depth); // my (k0, k1) as sender
    for _ in 0..count * depth {
        if is_a {
            ot_recv_c.push(s1.bit());
            ot_send_k.push((s2.block(), s2.block()));
        } else {
            ot_send_k.push((s1.block(), s1.block()));
            ot_recv_c.push(s2.bit());
        }
    }
    let triples: Vec<Triple> = (0..nm)
        .map(|_| if is_a { Triple { a: s3.word(), b: s3.word(), c: s3.word() } } else { Triple { a: s3.word(), b: s3.word(), c: 0 } })
        .collect();

    // Round 0: H's message; my receiver choice-bit corrections d = bit xor c, and the bit-product openings.
    ctx.stats.rounds += 1;
    let from_h = chan.recv(ph);
    let mut off = 0;
    let ot_recv_k: Vec<[u8; 16]> = (0..count * depth).map(|_| get16(&from_h, &mut off)).collect::<Result<_, _>>()?;
    let mut triples = triples;
    if !is_a {
        for t in triples.iter_mut() {
            t.c = get_word(&from_h, &mut off)?;
        }
    }
    if off != from_h.len() {
        return Err(RamError::Malformed("helper message length"));
    }
    let bit_at = |k: usize, lvl: usize| -> bool { (bits[k] >> (n_bits - 1 - lvl)) & 1 == 1 };
    let mut d_mine = Vec::with_capacity(count * depth);
    for k in 0..count {
        for lvl in 0..depth {
            d_mine.push((bit_at(k, lvl) ^ ot_recv_c[k * depth + lvl]) as u8);
        }
    }
    let mut tri = triples.iter().copied();
    // Bit products a_i * b_i: A's x = a_i, y-share 0; B's x-share 0, y = b_i.
    let (mut bx, mut by, mut btr) = (Vec::new(), Vec::new(), Vec::new());
    for k in 0..count {
        for i in 0..n_bits {
            let v = (bits[k] >> i) & 1;
            if is_a {
                bx.push(v);
                by.push(0);
            } else {
                bx.push(0);
                by.push(v);
            }
            btr.push(tri.next().unwrap());
        }
    }
    let mut msg0 = d_mine.clone();
    for i in 0..bx.len() {
        msg0.extend_from_slice(&bx[i].wrapping_sub(btr[i].a).to_le_bytes());
        msg0.extend_from_slice(&by[i].wrapping_sub(btr[i].b).to_le_bytes());
    }
    let got0 = ctx.swap_with(chan, peer, msg0.clone());
    same_len(&got0, &msg0, "first DKG message length")?;
    let d_peer = &got0[..count * depth];
    let mut o = count * depth;
    let prod: Vec<u64> = (0..bx.len())
        .map(|i| {
            let e = bx[i].wrapping_sub(btr[i].a).wrapping_add(get_word(&got0, &mut o)?);
            let f = by[i].wrapping_sub(btr[i].b).wrapping_add(get_word(&got0, &mut o)?);
            let mut z = btr[i].c.wrapping_add(e.wrapping_mul(btr[i].b)).wrapping_add(f.wrapping_mul(btr[i].a));
            if is_a {
                z = z.wrapping_add(e.wrapping_mul(f));
            }
            Ok(z)
        })
        .collect::<Result<_, RamError>>()?;
    // Arithmetic shares of the bits of r: my bit - 2 [a_i b_i].
    let rbit = |k: usize, i: usize| -> u64 { ((bits[k] >> i) & 1).wrapping_sub(prod[k * n_bits + i].wrapping_mul(2)) };
    // Each of A and B adds a private uniform multiple of 2^n, so the shares (and every opened i - r) are uniform over
    // Z_{2^64} while r mod 2^n, the DPF point, is unchanged.
    let mut ab = ctx.pair_stream(peer, tag(batch, P_AB));
    let r_share: Vec<u64> = (0..count)
        .map(|k| {
            let low = (0..n_bits).fold(0u64, |acc, i| acc.wrapping_add(rbit(k, i) << i));
            let high = if n_bits >= 64 { 0 } else { own.word() << n_bits };
            // A adds and B subtracts a word from their pairwise stream: the B2A share's low bits carry the party's
            // own input bit (`low mod 2` is its bit 0), and the masked opening shows A's share to H.
            let u = ab.word();
            if is_a { low.wrapping_add(high).wrapping_add(u) } else { low.wrapping_add(high).wrapping_sub(u) }
        })
        .collect();

    // Levels.
    let mut seeds: Vec<Vec<[u8; 16]>> = roots.iter().map(|r| vec![*r]).collect();
    let mut ts: Vec<Vec<bool>> = (0..count).map(|_| vec![!is_a]).collect();
    let mut s_cw: Vec<Vec<[u8; 16]>> = vec![Vec::with_capacity(depth); count];
    let mut t_cw = vec![0u64; count];
    let (mut nl, mut nr, mut tmp) = (Vec::new(), Vec::new(), Vec::new());
    let mut children: Vec<(Vec<[u8; 16]>, Vec<[u8; 16]>)> = Vec::with_capacity(count);
    for lvl in 0..depth {
        children.clear();
        let mut msg1 = Vec::with_capacity(count * 34);
        let mut mine = Vec::with_capacity(count); // (XR, D, rho, my bit)
        for k in 0..count {
            g.expand(&seeds[k], &mut nl, &mut nr, &mut tmp);
            let (mut xl, mut xr, mut tl, mut tr) = (0u128, 0u128, false, false);
            for i in 0..nl.len() {
                let (sl, bl) = split_t(nl[i]);
                let (sr, br) = split_t(nr[i]);
                xl ^= u128::from_ne_bytes(sl);
                xr ^= u128::from_ne_bytes(sr);
                tl ^= bl;
                tr ^= br;
            }
            let my_bit = bit_at(k, lvl);
            let dd = (xl ^ xr).to_ne_bytes();
            let rho = own.block();
            // As sender: m0 = rho, m1 = rho xor D; the receiver sent d = choice xor c, so send m_j xor k_{j xor d}.
            let (k0, k1) = ot_send_k[k * depth + lvl];
            let d = d_peer[k * depth + lvl] == 1;
            let (kk0, kk1) = if d { (k1, k0) } else { (k0, k1) };
            put16(&mut msg1, &x16(rho, kk0));
            put16(&mut msg1, &x16(x16(rho, dd), kk1));
            msg1.push(((tl ^ my_bit) as u8) | (((tr ^ my_bit) as u8) << 1));
            mine.push((xr, dd, rho, my_bit));
            children.push((std::mem::take(&mut nl), std::mem::take(&mut nr)));
        }
        let got1 = ctx.swap_with(chan, peer, msg1.clone());
        same_len(&got1, &msg1, "level message length")?;
        let mut msg2 = Vec::with_capacity(16 * count);
        let mut tbits = Vec::with_capacity(count);
        let mut o = 0;
        for k in 0..count {
            let (y0, y1) = (get16(&got1, &mut o)?, get16(&got1, &mut o)?);
            let pt = got1[o];
            o += 1;
            let (xr, dd, rho, my_bit) = mine[k];
            let ot_out = x16(if my_bit { y1 } else { y0 }, ot_recv_k[k * depth + lvl]);
            let mut share = x16(xr.to_ne_bytes(), x16(rho, ot_out));
            if my_bit {
                share = x16(share, dd);
            }
            put16(&mut msg2, &share);
            let my_t = msg1[k * 33 + 32];
            tbits.push((my_t, pt, share));
        }
        let got2 = ctx.swap_with(chan, peer, msg2);
        if got2.len() != 16 * count {
            return Err(RamError::Malformed("seed share message length"));
        }
        let mut o = 0;
        for k in 0..count {
            let (my_t, pt, share) = tbits[k];
            let cw = x16(share, get16(&got2, &mut o)?);
            let cwl = ((my_t ^ pt) & 1) == 0; // tL_A ^ tL_B ^ r ^ 1
            let cwr = (((my_t ^ pt) >> 1) & 1) == 1; // tR_A ^ tR_B ^ r
            s_cw[k].push(cw);
            t_cw[k] |= ((cwl as u64) << (2 * lvl)) | ((cwr as u64) << (2 * lvl + 1));
            let (cl, cr) = &children[k];
            let len = cl.len();
            let mut ns = Vec::with_capacity(2 * len);
            let mut nt = Vec::with_capacity(2 * len);
            for i in 0..len {
                let (mut sl, mut tl) = split_t(cl[i]);
                let (mut sr, mut tr) = split_t(cr[i]);
                if ts[k][i] {
                    sl = x16(sl, cw);
                    tl ^= cwl;
                    sr = x16(sr, cw);
                    tr ^= cwr;
                }
                ns.push(sl);
                nt.push(tl);
                ns.push(sr);
                nt.push(tr);
            }
            seeds[k] = ns;
            ts[k] = nt;
        }
    }

    // Leaf sums: C_P[idx] over all leaves, tau_P = number of set control bits.
    let nw = LEAF_SLOTS * l;
    let nb = leaf_blocks(l);
    let mut csum = vec![vec![0u64; nw]; count];
    let mut tau = vec![0u64; count];
    let mut blk = Vec::new();
    for k in 0..count {
        for (chunk, tchunk) in seeds[k].chunks(1 << 10).zip(ts[k].chunks(1 << 10)) {
            blk.clear();
            for s in chunk {
                blk.extend((0..nb).map(|i| ctr_block(s, i)));
            }
            g.leaf.mmo_blocks(&mut blk, &mut tmp);
            for (li, _) in chunk.iter().enumerate() {
                for idx in 0..nw {
                    let v = u128::from_le_bytes(blk[li * nb + idx / 2]);
                    let w = if idx & 1 == 0 { v as u64 } else { (v >> 64) as u64 };
                    csum[k][idx] = csum[k][idx].wrapping_add(w);
                }
            }
            tau[k] = tau[k].wrapping_add(tchunk.iter().filter(|&&t| t).count() as u64);
        }
    }
    drop(seeds);

    // Monomials of r0, r1, r2.
    let r_i = |k: usize, i: usize| rbit(k, i);
    let take = |tri: &mut dyn Iterator<Item = Triple>, n: usize| -> Vec<Triple> { (0..n).map(|_| tri.next().unwrap()).collect() };
    let (mut x, mut y) = (Vec::new(), Vec::new());
    for k in 0..count {
        x.extend([r_i(k, 0), r_i(k, 0), r_i(k, 1)]);
        y.extend([r_i(k, 1), r_i(k, 2), r_i(k, 2)]);
    }
    let tr2 = take(&mut tri, 3 * count);
    let m2 = mul_round(ctx, chan, peer, is_a, &x, &y, &tr2)?;
    let x3: Vec<u64> = (0..count).map(|k| m2[3 * k]).collect();
    let y3: Vec<u64> = (0..count).map(|k| r_i(k, 2)).collect();
    let tr3 = take(&mut tri, count);
    let m3 = mul_round(ctx, chan, peer, is_a, &x3, &y3, &tr3)?;
    // e_slot shares.
    let e: Vec<[u64; LEAF_SLOTS]> = (0..count)
        .map(|k| {
            let mono = [if is_a { 1 } else { 0 }, r_i(k, 0), r_i(k, 1), r_i(k, 2), m2[3 * k], m2[3 * k + 1], m2[3 * k + 2], m3[k]];
            std::array::from_fn(|slot| {
                let c = e_slot_coeffs(slot);
                (0..8).fold(0u64, |acc, j| acc.wrapping_add(c[j].wrapping_mul(mono[j])))
            })
        })
        .collect();
    // target[slot * l + m] = e_slot * (1, beta)_m.
    let (mut x, mut y) = (Vec::new(), Vec::new());
    for k in 0..count {
        for slot in 0..LEAF_SLOTS {
            for m in 1..l {
                x.push(e[k][slot]);
                y.push(betas[k][m - 1]);
            }
        }
    }
    let tr4 = take(&mut tri, LEAF_SLOTS * (l - 1) * count);
    let m4 = mul_round(ctx, chan, peer, is_a, &x, &y, &tr4)?;
    let target = |k: usize, idx: usize| -> u64 {
        let (slot, m) = (idx / l, idx % l);
        if m == 0 {
            e[k][slot]
        } else {
            m4[(k * LEAF_SLOTS + slot) * (l - 1) + (m - 1)]
        }
    };
    // X_A = target_A - C_A, X_B = target_B + C_B; cw = tau_A X_A - tau_B X_B + tau_A X_B - X_A tau_B.
    let xs: Vec<Vec<u64>> = (0..count).map(|k| (0..nw).map(|idx| if is_a { target(k, idx).wrapping_sub(csum[k][idx]) } else { target(k, idx).wrapping_add(csum[k][idx]) }).collect()).collect();
    let (mut x, mut y) = (Vec::new(), Vec::new());
    for k in 0..count {
        for idx in 0..nw {
            // tau_A * X_B
            x.push(if is_a { tau[k] } else { 0 });
            y.push(if is_a { 0 } else { xs[k][idx] });
            // X_A * tau_B
            x.push(if is_a { xs[k][idx] } else { 0 });
            y.push(if is_a { 0 } else { tau[k] });
        }
    }
    let tr5 = take(&mut tri, 2 * nw * count);
    let m5 = mul_round(ctx, chan, peer, is_a, &x, &y, &tr5)?;
    assert!(tri.next().is_none(), "triple count");
    let mut msg = Vec::with_capacity(8 * nw * count);
    let mut cw_mine = vec![vec![0u64; nw]; count];
    for k in 0..count {
        for idx in 0..nw {
            let local = if is_a { tau[k].wrapping_mul(xs[k][idx]) } else { tau[k].wrapping_mul(xs[k][idx]).wrapping_neg() };
            let v = local.wrapping_add(m5[2 * (k * nw + idx)]).wrapping_sub(m5[2 * (k * nw + idx) + 1]);
            cw_mine[k][idx] = v;
            msg.extend_from_slice(&v.to_le_bytes());
        }
    }
    let got = ctx.swap_with(chan, peer, msg.clone());
    same_len(&got, &msg, "leaf correction message length")?;
    let mut o = 0;
    (0..count)
        .map(|k| {
            let leaf_cw: Vec<u64> = (0..nw).map(|idx| Ok(cw_mine[k][idx].wrapping_add(get_word(&got, &mut o)?))).collect::<Result<_, RamError>>()?;
            let key = DpfKey { domain_bits: n_bits, payload_len: l, party: if is_a { 0 } else { 1 }, root_seed: roots[k], s_cw: std::mem::take(&mut s_cw[k]), t_cw: t_cw[k], leaf_cw };
            Ok(PairShare { key, r_share: r_share[k], beta_share: betas[k].clone() })
        })
        .collect()
}

/// Dealer-free preprocessing of accesses `t0 .. t0 + count` of the scan RAM, run by every party: one DKG batch
/// per role rotation (two pairs per access, `alpha` then `beta`), then `A` sends `H` its `alpha` keys and `B` its
/// `beta` keys (one more round). Returns this party's [`AccessPrep`]s in access order.
pub fn access_preps(ctx: &mut PartyCtx, chan: &mut impl Chan3, g: &AesGgm, t0: u64, count: usize, n_bits: usize, w: usize, kind: AccessKind) -> Result<Vec<AccessPrep>, RamError> {
    let l = match kind {
        AccessKind::Read => 1,
        AccessKind::Modify => 1 + w,
    };
    let mut out: Vec<Option<AccessPrep>> = (0..count).map(|_| None).collect();
    for rot in 0..3u64 {
        let ts: Vec<u64> = (0..count as u64).map(|i| t0 + i).filter(|t| t % 3 == (t0 + rot) % 3).collect();
        if ts.is_empty() {
            continue;
        }
        let parties = roles(ts[0]);
        let [pa, pb, ph] = parties;
        let batch = ctx.next_dkg_batch();
        let pairs = dkg_pairs(ctx, chan, g, parties, n_bits, l, 2 * ts.len(), batch)?;
        let bw = if kind == AccessKind::Modify { w } else { 0 };
        let per_access = 2 + 2 * bw;
        if ctx.me == ph {
            let z = rerandomizer(ctx, pb, batch, per_access * ts.len());
            ctx.stats.rounds += 1;
            let (ma, mb) = (chan.recv(pa), chan.recv(pb));
            let (mut oa, mut ob) = (0usize, 0usize);
            let klen = DpfKey::wire_bytes(n_bits, l);
            for (i, &t) in ts.iter().enumerate() {
                let zi = &z[i * per_access..(i + 1) * per_access];
                if (ma.len(), mb.len()) != (ts.len() * klen, ts.len() * klen) {
                    return Err(RamError::Malformed("key copy length"));
                }
                let ka = DpfKey::from_bytes(&ma[oa..oa + klen], n_bits, l).map_err(|_| RamError::Malformed("alpha key copy from A"))?;
                let kb = DpfKey::from_bytes(&mb[ob..ob + klen], n_bits, l).map_err(|_| RamError::Malformed("beta key copy from B"))?;
                oa += klen;
                ob += klen;
                let beta_share = [zi[2..2 + bw].to_vec(), zi[2 + bw..2 + 2 * bw].to_vec()];
                out[(t - t0) as usize] = Some(AccessPrep { t, kind, keys: [ka, kb], r_share: [zi[0], zi[1]], beta_share });
            }
        } else {
            let is_a = ctx.me == pa;
            let z = if is_a { vec![0u64; per_access * ts.len()] } else { rerandomizer(ctx, ph, batch, per_access * ts.len()) };
            let mut copy = Vec::new();
            for (i, &t) in ts.iter().enumerate() {
                let zi = &z[i * per_access..(i + 1) * per_access];
                let (pal, pbe) = (&pairs[2 * i], &pairs[2 * i + 1]);
                copy.extend(if is_a { pal.key.to_bytes() } else { pbe.key.to_bytes() });
                let sub = |v: &[u64], m: &[u64]| -> Vec<u64> { v.iter().zip(m).map(|(x, y)| x.wrapping_sub(*y)).collect() };
                let beta_share = match kind {
                    AccessKind::Read => [vec![], vec![]],
                    AccessKind::Modify => [sub(&pal.beta_share, &zi[2..2 + bw]), sub(&pbe.beta_share, &zi[2 + bw..2 + 2 * bw])],
                };
                let r_share = [pal.r_share.wrapping_sub(zi[0]), pbe.r_share.wrapping_sub(zi[1])];
                out[(t - t0) as usize] = Some(AccessPrep { t, kind, keys: [pal.key.clone(), pbe.key.clone()], r_share, beta_share });
            }
            ctx.stats.rounds += 1;
            ctx.send_to(chan, ph, copy);
        }
    }
    Ok(out.into_iter().map(|p| p.expect("every access is in exactly one rotation")).collect())
}

/// Dealer-free preprocessing of tensor reads `t0 .. t0 + count`: per role rotation, one DKG batch of row pairs and
/// one of column pairs (two of each per access, `alpha` then `beta`), then `A` sends `H` its `alpha` keys and `B`
/// its `beta` keys. Batch identifiers come from [`PartyCtx::next_dkg_batch`].
pub fn tensor_preps(ctx: &mut PartyCtx, chan: &mut impl Chan3, g: &AesGgm, t0: u64, count: usize, shape: crate::tensor::TensorShape) -> Result<Vec<crate::tensor::TensorPrep>, RamError> {
    use crate::tensor::TensorPrep;
    let mut out: Vec<Option<TensorPrep>> = (0..count).map(|_| None).collect();
    for rot in 0..3u64 {
        let ts: Vec<u64> = (0..count as u64).map(|i| t0 + i).filter(|t| t % 3 == (t0 + rot) % 3).collect();
        if ts.is_empty() {
            continue;
        }
        let parties = roles(ts[0]);
        let [pa, pb, ph] = parties;
        let rb = ctx.next_dkg_batch();
        let rows = dkg_pairs(ctx, chan, g, parties, shape.r_bits, 1, 2 * ts.len(), rb)?;
        let cb = ctx.next_dkg_batch();
        let cols = dkg_pairs(ctx, chan, g, parties, shape.c_bits, 1, 2 * ts.len(), cb)?;
        if ctx.me == ph {
            let z = rerandomizer(ctx, pb, rb, 4 * ts.len());
            ctx.stats.rounds += 1;
            let (ma, mb) = (chan.recv(pa), chan.recv(pb));
            let (lr, lc) = (DpfKey::wire_bytes(shape.r_bits, 1), DpfKey::wire_bytes(shape.c_bits, 1));
            if (ma.len(), mb.len()) != (ts.len() * (lr + lc), ts.len() * (lr + lc)) {
                return Err(RamError::Malformed("key copy length"));
            }
            let bad = |_| RamError::Malformed("key copy");
            let (mut oa, mut ob) = (0usize, 0usize);
            for (i, &t) in ts.iter().enumerate() {
                let zi = &z[4 * i..4 * i + 4];
                let ra = DpfKey::from_bytes(&ma[oa..oa + lr], shape.r_bits, 1).map_err(bad)?;
                let ca = DpfKey::from_bytes(&ma[oa + lr..oa + lr + lc], shape.c_bits, 1).map_err(bad)?;
                let rb = DpfKey::from_bytes(&mb[ob..ob + lr], shape.r_bits, 1).map_err(bad)?;
                let cb = DpfKey::from_bytes(&mb[ob + lr..ob + lr + lc], shape.c_bits, 1).map_err(bad)?;
                oa += lr + lc;
                ob += lr + lc;
                out[(t - t0) as usize] = Some(TensorPrep { t, keys: [[ra, ca], [rb, cb]], r_share: [[zi[0], zi[1]], [zi[2], zi[3]]] });
            }
        } else {
            let is_a = ctx.me == pa;
            let z = if is_a { vec![0u64; 4 * ts.len()] } else { rerandomizer(ctx, ph, rb, 4 * ts.len()) };
            let mut copy = Vec::new();
            for (i, &t) in ts.iter().enumerate() {
                let pick = if is_a { 2 * i } else { 2 * i + 1 };
                copy.extend(rows[pick].key.to_bytes());
                copy.extend(cols[pick].key.to_bytes());
                let keys = [[rows[2 * i].key.clone(), cols[2 * i].key.clone()], [rows[2 * i + 1].key.clone(), cols[2 * i + 1].key.clone()]];
                let r_share = [
                    [rows[2 * i].r_share.wrapping_sub(z[4 * i]), cols[2 * i].r_share.wrapping_sub(z[4 * i + 1])],
                    [rows[2 * i + 1].r_share.wrapping_sub(z[4 * i + 2]), cols[2 * i + 1].r_share.wrapping_sub(z[4 * i + 3])],
                ];
                out[(t - t0) as usize] = Some(TensorPrep { t, keys, r_share });
            }
            ctx.stats.rounds += 1;
            ctx.send_to(chan, ph, copy);
        }
    }
    Ok(out.into_iter().map(|p| p.expect("every access is in exactly one rotation")).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rss::{local_own_seed, local_pair_seeds};
    use dark_nonlin::dpf_dkg3::mem_mesh;

    fn run(n_bits: usize, l: usize, count: usize, parties: [usize; 3]) -> [Vec<PairShare>; 3] {
        let seeds = local_pair_seeds(31);
        let chans = mem_mesh();
        let g = AesGgm::new();
        let g = &g;
        std::thread::scope(|sc| {
            let hs: Vec<_> = chans
                .into_iter()
                .enumerate()
                .map(|(me, mut ch)| {
                    sc.spawn(move || {
                        let mut ctx = PartyCtx::new(me, seeds[me], local_own_seed(31, me));
                        dkg_pairs(&mut ctx, &mut ch, g, parties, n_bits, l, count, 5).unwrap()
                    })
                })
                .collect();
            let mut it = hs.into_iter().map(|h| h.join().unwrap());
            [it.next().unwrap(), it.next().unwrap(), it.next().unwrap()]
        })
    }

    #[test]
    fn dkg_keys_equal_dealer_keys() {
        let g = AesGgm::new();
        for &(n_bits, l, parties) in &[(3usize, 1usize, [0usize, 1, 2]), (5, 2, [1, 2, 0]), (11, 3, [2, 0, 1]), (14, 1, [0, 2, 1])] {
            let out = run(n_bits, l, 3, parties);
            let (sa, sb) = (&out[parties[0]], &out[parties[1]]);
            assert!(out[parties[2]].is_empty());
            for k in 0..3 {
                // Shares are uniform over the ring; the point is their sum mod 2^n.
                let r = sa[k].r_share.wrapping_add(sb[k].r_share) & ((1u64 << n_bits) - 1);
                let mut payload = vec![1u64];
                payload.extend((0..l - 1).map(|m| sa[k].beta_share[m].wrapping_add(sb[k].beta_share[m])));
                let (k0, k1) = crate::dpf::gen(&g, n_bits, r, &payload, sa[k].key.root_seed, sb[k].key.root_seed);
                assert_eq!(sa[k].key, k0, "n {n_bits} l {l} pair {k}");
                assert_eq!(sb[k].key, k1, "n {n_bits} l {l} pair {k}");
            }
        }
    }

    /// Preprocessing the same access numbers twice (as after an aborted access) draws fresh points: batch
    /// identifiers come from a counter, not from the access numbers.
    #[test]
    fn repeated_preprocessing_for_same_accesses_draws_fresh_points() {
        let seeds = local_pair_seeds(41);
        let chans = mem_mesh();
        let g = AesGgm::new();
        let g = &g;
        let outs: Vec<(Vec<AccessPrep>, Vec<AccessPrep>)> = std::thread::scope(|sc| {
            let hs: Vec<_> = chans
                .into_iter()
                .enumerate()
                .map(|(me, mut ch)| {
                    sc.spawn(move || {
                        let mut ctx = PartyCtx::new(me, seeds[me], local_own_seed(41, me));
                        let first = access_preps(&mut ctx, &mut ch, g, 0, 3, 12, 1, AccessKind::Read).unwrap();
                        let again = access_preps(&mut ctx, &mut ch, g, 0, 3, 12, 1, AccessKind::Read).unwrap();
                        (first, again)
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let point = |which: usize, t: usize, pair: usize| -> u64 { (0..3).fold(0u64, |acc, p| acc.wrapping_add(if which == 0 { outs[p].0[t].r_share[pair] } else { outs[p].1[t].r_share[pair] })) & 0xfff };
        let mut same = 0;
        for t in 0..3 {
            for pair in 0..2 {
                same += (point(0, t, pair) == point(1, t, pair)) as usize;
            }
        }
        assert!(same <= 1, "{same} of 6 points repeated");
    }

    /// The masked opening reveals to each party the mask share of the next one (`A` learns `r_B` from `B`'s
    /// message). The party before `H` is `A`, so `H`'s share must be unknown to `A`: `A`'s best guess of the point,
    /// `r_A + r_B`, must miss. With `H`'s share fixed at `0`, as generated before, it always hit.
    #[test]
    fn party_a_cannot_reconstruct_the_point_from_its_share_and_the_next_partys() {
        let seeds = local_pair_seeds(43);
        let chans = mem_mesh();
        let g = AesGgm::new();
        let g = &g;
        let outs: Vec<Vec<AccessPrep>> = std::thread::scope(|sc| {
            let hs: Vec<_> = chans
                .into_iter()
                .enumerate()
                .map(|(me, mut ch)| {
                    sc.spawn(move || {
                        let mut ctx = PartyCtx::new(me, seeds[me], local_own_seed(43, me));
                        access_preps(&mut ctx, &mut ch, g, 0, 6, 10, 2, AccessKind::Modify).unwrap()
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        // A's guess of a point mod 2^10 is right with probability 2^-10 by chance; before the fix it was always right.
        let mut hits = 0;
        for t in 0..6usize {
            let [a, b, _h] = roles(t as u64);
            for pair in 0..2 {
                let r = (0..3).fold(0u64, |acc, p| acc.wrapping_add(outs[p][t].r_share[pair]));
                let guess = outs[a][t].r_share[pair].wrapping_add(outs[b][t].r_share[pair]);
                hits += (guess & 1023 == r & 1023) as usize;
                for j in 0..2 {
                    let beta = (0..3).fold(0u64, |acc, p| acc.wrapping_add(outs[p][t].beta_share[pair][j]));
                    assert_ne!(outs[a][t].beta_share[pair][j].wrapping_add(outs[b][t].beta_share[pair][j]), beta, "t {t}: A recovers beta");
                }
            }
        }
        assert!(hits <= 2, "A recovered {hits} of 12 points");
    }
}

