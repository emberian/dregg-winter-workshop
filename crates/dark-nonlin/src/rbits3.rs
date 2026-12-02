//! Dealer-free random bit-decomposed values for three custodians, and the unwrap pads built from them.
//!
//! Evaluators `A`, `B` sample `x`, `y` (`nbits` bits each); the value is `w = sum_i 2^i (x_i xor y_i)`, unknown to
//! every single custodian. One commodity bit product per bit (helper `H`, as in [`crate::dpf_dkg3`]) gives
//! arithmetic shares of each bit `b_i = x_i + y_i - 2 x_i y_i` in `Z_{2^128}` and in `Fp61`, and every product is
//! sacrificed against a shadow under challenges from the `A`-`B` seed, so a cheating helper is caught. Any linear
//! function of the bits (the value mod `p61`, its low part, a truncation `floor(w / 2^s)`) follows locally.
//!
//! [`p61_pad`] gives the unwrap pad of a `Z_{p61} -> Z` conversion without a dealer: with `nbits = 61`,
//! `h = (p61 - 1) / 2 = 2^60 - 1`, the dealer's decomposition `u = r_lo + bit (h + 1)` is `bit = b_60`,
//! `r_lo = sum_{i < 60} 2^i b_i`, so no comparison is needed. The pad is uniform on `[0, 2^61)`; the dealer's
//! requires `u < p61` and `r_lo < h`, which fail only for `r_lo = 2^60 - 1` (probability `2^-60` per pad, counted
//! as a correctness error of the conversion). Moduli whose half is not a power of two (`Q5`) need a secret
//! comparison and are not covered here.

use crate::dpf_dkg3::{agree_on_frame, derive_key, pack_bits, read_u128, read_fp, unpack_bits, Chan3, DkgAbort, Seeds, Xof, ROLE_A, ROLE_B, ROLE_H};
use crate::field61::{fp61_add, fp61_mul, fp61_sub, P61};

/// One evaluator's arithmetic shares of the bits of one value.
#[derive(Clone, Debug)]
pub struct BitsShare {
    pub ring: Vec<u128>,
    pub fp: Vec<u64>,
}

#[derive(Default)]
struct SideA {
    u: Vec<bool>,
    z: Vec<u128>,
    su: Vec<u128>,
    sz: Vec<u128>,
    zf: Vec<u64>,
    suf: Vec<u64>,
    szf: Vec<u64>,
}

fn side_a(pair: &[u8; 32], base: u64, g: usize, nbits: usize) -> SideA {
    let key = derive_key(pair, "rbits/a");
    let mut x = Xof::new(&key, base + g as u64);
    let mut s = SideA::default();
    for _ in 0..nbits {
        s.u.push(x.bit());
        s.z.push(x.u128());
        s.su.push(x.u128());
        s.sz.push(x.u128());
        s.zf.push(x.fp());
        s.suf.push(x.fp());
        s.szf.push(x.fp());
    }
    s
}

fn side_b(pair: &[u8; 32], base: u64, g: usize, nbits: usize) -> Vec<bool> {
    let key = derive_key(pair, "rbits/b");
    let mut x = Xof::new(&key, base + g as u64);
    (0..nbits).map(|_| x.bit()).collect()
}

/// Bytes per value in the helper's message to `B`: four completions per bit.
pub fn helper_bytes_b(nbits: usize) -> usize {
    48 * nbits
}

/// `H`: complete B's shares of `u v` and `u' v` (both rings) for `n` values; receive nothing.
#[allow(clippy::type_complexity)]
pub fn run_helper(chan: &mut impl Chan3, base: u64, n: usize, nbits: usize, with_a: &[u8; 32], with_b: &[u8; 32], tamper: Option<&mut dyn FnMut(&mut Vec<u8>)>) {
    let mut to_b = Vec::with_capacity(helper_bytes_b(nbits) * n);
    for g in 0..n {
        let (a, v) = (side_a(with_a, base, g, nbits), side_b(with_b, base, g, nbits));
        for i in 0..nbits {
            let vv = v[i] as u128;
            to_b.extend_from_slice(&((a.u[i] as u128) * vv).wrapping_sub(a.z[i]).to_le_bytes());
            to_b.extend_from_slice(&a.su[i].wrapping_mul(vv).wrapping_sub(a.sz[i]).to_le_bytes());
            to_b.extend_from_slice(&fp61_sub((a.u[i] & v[i]) as u64, a.zf[i]).to_le_bytes());
            to_b.extend_from_slice(&fp61_sub(fp61_mul(a.suf[i], vv as u64), a.szf[i]).to_le_bytes());
        }
    }
    if let Some(f) = tamper {
        f(&mut to_b);
    }
    chan.send(ROLE_B, to_b);
}

/// `A` or `B`: `n` random `nbits`-bit values, values `base..base + n`. With `check`, every helper product is
/// sacrificed and a wrong one aborts.
pub fn run_evaluator(chan: &mut impl Chan3, base: u64, n: usize, nbits: usize, seeds: Seeds, check: bool) -> Result<Vec<BitsShare>, DkgAbort> {
    let (is_a, own, with_h, with_peer) = match seeds {
        Seeds::A { own, with_h, with_peer, .. } => (true, own, with_h, with_peer),
        Seeds::B { own, with_h, with_peer, .. } => (false, own, with_h, with_peer),
        Seeds::H { .. } => panic!("run_helper serves the helper role"),
    };
    let peer = if is_a { ROLE_B } else { ROLE_A };
    let own_key = derive_key(&own, "rbits/own");
    let mine: Vec<Vec<bool>> = (0..n).map(|g| {
        let mut x = Xof::new(&own_key, base + g as u64);
        (0..nbits).map(|_| x.bit()).collect()
    }).collect();
    // Commodity material: A's from its seed with H; B's masks from its seed with H, completions from H.
    let (sa, sbv): (Vec<SideA>, Vec<Vec<bool>>) = if is_a {
        ((0..n).map(|g| side_a(&with_h, base, g, nbits)).collect(), Vec::new())
    } else {
        (Vec::new(), (0..n).map(|g| side_b(&with_h, base, g, nbits)).collect())
    };
    // B's completions (z, sz, zf, szf) per bit.
    let mut comp: Vec<[u128; 2]> = Vec::new();
    let mut compf: Vec<[u64; 2]> = Vec::new();
    let parsed = (|| {
        if is_a { return Ok(()); }
        let m = chan.recv(ROLE_H);
        if m.len() != helper_bytes_b(nbits) * n { return Err(DkgAbort::InvalidFrame); }
        let mut off = 0;
        for _ in 0..n * nbits {
            comp.push([read_u128(&m, &mut off), read_u128(&m, &mut off)]);
            compf.push([read_fp(&m, &mut off)?, read_fp(&m, &mut off)?]);
        }
        Ok(())
    })();
    agree_on_frame(chan, peer, parsed)?;
    let mask = |g: usize, i: usize| if is_a { sa[g].u[i] } else { sbv[g][i] };
    // Challenges from the A-B seed: per bit, a challenge t and a weight w in each ring; every bit's whole residual
    // (shadow included) is weighted, so errors in different bits cannot cancel.
    let ckey = derive_key(&with_peer, "rbits/sacrifice");
    let chal: Vec<Vec<(u128, u128, u64, u64)>> = (0..n).map(|g| {
        let mut x = Xof::new(&ckey, base + g as u64);
        (0..nbits).map(|_| (x.u128(), x.u128(), x.fp(), x.fp())).collect()
    }).collect();
    // Round 1: masked bits (both), and A's sacrifice openings rho = t u - u'.
    let masked: Vec<bool> = (0..n * nbits).map(|k| mine[k / nbits][k % nbits] ^ mask(k / nbits, k % nbits)).collect();
    let mut msg = pack_bits(&masked);
    if is_a && check {
        for g in 0..n {
            for i in 0..nbits {
                let (t, _, tf, _) = chal[g][i];
                msg.extend_from_slice(&t.wrapping_mul(sa[g].u[i] as u128).wrapping_sub(sa[g].su[i]).to_le_bytes());
                msg.extend_from_slice(&fp61_sub(fp61_mul(tf, sa[g].u[i] as u64), sa[g].suf[i]).to_le_bytes());
            }
        }
    }
    let theirs = chan.swap(peer, msg);
    let pb = (n * nbits).div_ceil(8);
    if theirs.len() != pb + if check && !is_a { 24 * n * nbits } else { 0 } { return Err(DkgAbort::InvalidFrame); }
    let other = unpack_bits(&theirs[..pb], n * nbits)?;
    let (mut res_r, mut res_f) = (0u128, 0u64);
    let mut out = Vec::with_capacity(n);
    let mut off = pb;
    for g in 0..n {
        let (mut ring, mut fp) = (Vec::with_capacity(nbits), Vec::with_capacity(nbits));
        for i in 0..nbits {
            let k = g * nbits + i;
            let (z, sz, zf, szf) = if is_a { (sa[g].z[i], sa[g].sz[i], sa[g].zf[i], sa[g].szf[i]) } else { (comp[k][0], comp[k][1], compf[k][0], compf[k][1]) };
            let (t, w, tf, wf) = chal[g][i];
            if check {
                if is_a {
                    res_r = res_r.wrapping_add(w.wrapping_mul(t.wrapping_mul(z).wrapping_sub(sz)));
                    res_f = fp61_add(res_f, fp61_mul(wf, fp61_sub(fp61_mul(tf, zf), szf)));
                } else {
                    let rh = read_u128(&theirs, &mut off);
                    let rhf = read_fp(&theirs, &mut off)?;
                    let v = sbv[g][i];
                    res_r = res_r.wrapping_add(w.wrapping_mul(t.wrapping_mul(z).wrapping_sub(sz).wrapping_sub(rh.wrapping_mul(v as u128))));
                    res_f = fp61_add(res_f, fp61_mul(wf, fp61_sub(fp61_sub(fp61_mul(tf, zf), szf), fp61_mul(rhf, v as u64))));
                }
            }
            // Bit product x y from x' = x ^ u, y' = y ^ v (A knows u, B knows v): x = x' + (1 - 2x') u.
            let (me, ot) = (masked[k], other[k]);
            let (xp, yp) = if is_a { (me, ot) } else { (ot, me) };
            let (sx, sy): (i64, i64) = (if xp { -1 } else { 1 }, if yp { -1 } else { 1 });
            let mk = mask(g, i) as i64;
            let lin = if is_a { (yp as i64) * sx * mk + (xp & yp) as i64 } else { (xp as i64) * sy * mk };
            let suv = sx * sy;
            let prod_r = (lin as i128 as u128).wrapping_add((suv as i128 as u128).wrapping_mul(z));
            let lf = if lin < 0 { fp61_sub(0, (-lin) as u64) } else { lin as u64 };
            let prod_f = fp61_add(lf, if suv < 0 { fp61_sub(0, zf) } else { zf });
            let own_bit = mine[g][i];
            ring.push((own_bit as u128).wrapping_sub(prod_r.wrapping_mul(2)));
            fp.push(fp61_sub(own_bit as u64, fp61_add(prod_f, prod_f)));
        }
        out.push(BitsShare { ring, fp });
    }
    if check {
        let mut r = res_r.to_le_bytes().to_vec();
        r.extend_from_slice(&res_f.to_le_bytes());
        let t = chan.swap(peer, r);
        if t.len() != 24 { return Err(DkgAbort::InvalidFrame); }
        let mut o = 0;
        let (tr, tf) = (read_u128(&t, &mut o), read_fp(&t, &mut o)?);
        if res_r.wrapping_add(tr) != 0 || fp61_add(res_f, tf) != 0 {
            return Err(DkgAbort::SacrificeFailed);
        }
    }
    Ok(out)
}

/// One evaluator's share of a dealer-free unwrap pad for `Z_{p61} -> Z`: the pad `u` mod `p61`, and `Z_{2^128}`
/// shares of `r_lo` and the wrap bit with `u = r_lo + bit 2^60`.
#[derive(Clone, Copy, Debug)]
pub struct PadShare {
    pub u_fp: u64,
    pub r_lo: u128,
    pub bit: u128,
}

/// The unwrap pad from 61 random bits (see the module comment).
pub fn p61_pad(b: &BitsShare) -> PadShare {
    assert_eq!(b.ring.len(), 61);
    let mut u_fp = 0u64;
    let mut r_lo = 0u128;
    for i in 0..61 {
        u_fp = fp61_add(u_fp, fp61_mul(b.fp[i], 1u64 << i));
        if i < 60 {
            r_lo = r_lo.wrapping_add(b.ring[i] << i);
        }
    }
    debug_assert!(u_fp < P61);
    PadShare { u_fp, r_lo, bit: b.ring[60] }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dpf_dkg3::mem_mesh;
    use crate::turboshake::turboshake256;

    fn seed(t: u8) -> [u8; 32] {
        let mut s = [0u8; 32];
        turboshake256(&[0x7b, t], 0x1F, &mut s);
        s
    }

    #[allow(clippy::type_complexity)]
    fn run(n: usize, nbits: usize, check: bool, tamper: Option<&mut (dyn FnMut(&mut Vec<u8>) + Send)>) -> (Result<Vec<BitsShare>, DkgAbort>, Result<Vec<BitsShare>, DkgAbort>, Vec<u128>) {
        let [mut ca, mut cb, mut ch] = mem_mesh();
        let (a, b, ah, bh, ab) = (seed(1), seed(2), seed(3), seed(4), seed(5));
        // The value the evaluators' own bits define, recomputed from their own seeds.
        let truth: Vec<u128> = (0..n).map(|g| {
            let (ka, kb) = (derive_key(&a, "rbits/own"), derive_key(&b, "rbits/own"));
            let (mut xa, mut xb) = (Xof::new(&ka, g as u64), Xof::new(&kb, g as u64));
            (0..nbits).map(|i| ((xa.bit() ^ xb.bit()) as u128) << i).sum()
        }).collect();
        let (ra, rb) = std::thread::scope(|s| {
            let ta = s.spawn(move || run_evaluator(&mut ca, 0, n, nbits, Seeds::A { own: a, with_h: ah, with_peer: ab, mac_key_share: 0 }, check));
            let tb = s.spawn(move || run_evaluator(&mut cb, 0, n, nbits, Seeds::B { own: b, with_h: bh, with_peer: ab, mac_key_share: 0 }, check));
            let th = s.spawn(move || match tamper {
                Some(f) => run_helper(&mut ch, 0, n, nbits, &ah, &bh, Some(f)),
                None => run_helper(&mut ch, 0, n, nbits, &ah, &bh, None),
            });
            th.join().unwrap();
            (ta.join().unwrap(), tb.join().unwrap())
        });
        (ra, rb, truth)
    }

    #[test]
    fn bits_reconstruct_and_p61_pads_decompose() {
        let n = 64;
        let (ra, rb, truth) = run(n, 61, true, None);
        let (ra, rb) = (ra.unwrap(), rb.unwrap());
        for g in 0..n {
            for i in 0..61 {
                let br = ra[g].ring[i].wrapping_add(rb[g].ring[i]);
                let bf = fp61_add(ra[g].fp[i], rb[g].fp[i]);
                let want = (truth[g] >> i) & 1;
                assert_eq!((br, bf as u128), (want, want), "value {g} bit {i}");
            }
            let (pa, pb) = (p61_pad(&ra[g]), p61_pad(&rb[g]));
            let u = fp61_add(pa.u_fp, pb.u_fp) as u128;
            let r_lo = pa.r_lo.wrapping_add(pb.r_lo);
            let bit = pa.bit.wrapping_add(pb.bit);
            assert_eq!(u, truth[g] % P61 as u128);
            assert_eq!(r_lo + (bit << 60), truth[g]);
            assert!(bit <= 1 && r_lo < (1u128 << 60));
        }
    }

    /// Control: one wrong `Z_{2^128}` product share (value 3, bit 7) is rejected by both evaluators; with the
    /// sacrifice off, that bit's arithmetic share no longer reconstructs to a bit.
    #[test]
    fn rejects_helper_product_error_caught() {
        let n = 8;
        let off = 3 * helper_bytes_b(61) + 7 * 48;
        let mut cheat = move |m: &mut Vec<u8>| m[off] ^= 1;
        let (ra, rb, _) = run(n, 61, true, Some(&mut cheat));
        assert_eq!((ra.err(), rb.err()), (Some(DkgAbort::SacrificeFailed), Some(DkgAbort::SacrificeFailed)));
        let mut cheat = move |m: &mut Vec<u8>| m[off] ^= 1;
        let (ra, rb, truth) = run(n, 61, false, Some(&mut cheat));
        let (ra, rb) = (ra.unwrap(), rb.unwrap());
        for g in 0..n {
            for i in 0..61 {
                let br = ra[g].ring[i].wrapping_add(rb[g].ring[i]);
                assert_eq!(br == (truth[g] >> i) & 1, !(g == 3 && i == 7), "value {g} bit {i}");
            }
        }
    }

    /// Review finding: shadow errors of opposite sign in two bits must not cancel (each residual is weighted).
    #[test]
    fn rejects_shadow_errors_cannot_cancel() {
        for ring in [false, true] {
            let mut cheat = move |m: &mut Vec<u8>| {
                // Per bit: z (16), shadow z' (16), zf (8), shadow zf' (8).
                let (o0, o1) = (48 * 2, 48 * 3);
                if ring {
                    for (o, d) in [(o0 + 16, 9u128), (o1 + 16, 9u128.wrapping_neg())] {
                        let v = u128::from_le_bytes(m[o..o + 16].try_into().unwrap()).wrapping_add(d);
                        m[o..o + 16].copy_from_slice(&v.to_le_bytes());
                    }
                } else {
                    for (o, d) in [(o0 + 40, 9u64), (o1 + 40, P61 - 9)] {
                        let v = fp61_add(u64::from_le_bytes(m[o..o + 8].try_into().unwrap()), d);
                        m[o..o + 8].copy_from_slice(&v.to_le_bytes());
                    }
                }
            };
            let (ra, rb, _) = run(2, 61, true, Some(&mut cheat));
            assert_eq!((ra.err(), rb.err()), (Some(DkgAbort::SacrificeFailed), Some(DkgAbort::SacrificeFailed)), "ring = {ring}");
        }
    }

    /// The helper's message is the only one it sends, and it receives nothing.
    #[test]
    fn helper_receives_nothing() {
        let [mut ca, mut cb, mut ch] = mem_mesh();
        let (a, b, ah, bh, ab) = (seed(1), seed(2), seed(3), seed(4), seed(5));
        let trh = std::thread::scope(|s| {
            let ta = s.spawn(move || run_evaluator(&mut ca, 0, 4, 61, Seeds::A { own: a, with_h: ah, with_peer: ab, mac_key_share: 0 }, true));
            let tb = s.spawn(move || run_evaluator(&mut cb, 0, 4, 61, Seeds::B { own: b, with_h: bh, with_peer: ab, mac_key_share: 0 }, true));
            run_helper(&mut ch, 0, 4, 61, &ah, &bh, None);
            ta.join().unwrap().unwrap();
            tb.join().unwrap().unwrap();
            ch.traffic
        });
        assert_eq!(trh.recv_bytes, 0);
        assert_eq!(trh.sent_bytes, [0, 4 * helper_bytes_b(61) as u64, 0]);
    }
}
