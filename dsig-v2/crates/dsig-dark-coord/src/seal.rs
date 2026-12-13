//! Domain-separated `TurboSHAKE256` (`Keccak-p[1600, 12]`, `DOMAIN_LEAF = 0x1A`) sealing for
//! dark coordination protocols, plus replicated `Fp` MPC helpers used by the collaborative prover.
//!
//! A 50-byte (400-bit) [`Digest`] unpacks losslessly and bijectively into 13 canonical `Fp` limbs
//! (`12` `u32` limbs + `1` `u16` tail limb). Every single-block seal (`< 17` `u64` words) matches
//! `Dsig.DarkCoord.R1csBuilder.sealWordsNat` and `crate::circuit::seal` bit-for-bit.

use crate::Digest;
use crate::circuit::{Bits, Shares};
use dsig_field::keccak::hash_leaf;
use dsig_field::Ext5;
use dsig_field::Fp;

/// Number of canonical limbs encoding a 50-byte (400-bit) `TurboSHAKE256` digest (`12` `u32` + `1` `u16`).
pub(crate) const DIGEST_LIMBS: usize = 13;

/// Pack 13 canonical limbs (`12` `u32` + `1` `u16`) into a 50-byte [`Digest`].
#[cfg(test)]
pub(crate) fn pack_digest(limbs: &[Fp; DIGEST_LIMBS]) -> Option<Digest> {
    let mut d = [0u8; 50];
    for (i, x) in limbs[..12].iter().enumerate() {
        let v = x.value();
        if v >= (1u64 << 32) {
            return None;
        }
        d[4 * i..4 * (i + 1)].copy_from_slice(&(v as u32).to_le_bytes());
    }
    let tail = limbs[12].value();
    if tail >= (1u64 << 16) {
        return None;
    }
    d[48..50].copy_from_slice(&(tail as u16).to_le_bytes());
    Some(d)
}

/// Losslessly unpack any 50-byte [`Digest`] into 13 canonical `Fp` limbs (`12` `u32` + `1` `u16`).
pub(crate) fn unpack_digest(d: &Digest) -> [Fp; DIGEST_LIMBS] {
    core::array::from_fn(|i| {
        if i < 12 {
            let v = u32::from_le_bytes(d[4 * i..4 * (i + 1)].try_into().expect("4 bytes"));
            Fp::new(u64::from(v))
        } else {
            let v = u16::from_le_bytes(d[48..50].try_into().expect("2 bytes"));
            Fp::new(u64::from(v))
        }
    })
}

/// Encode the 4 public header `u64` words `(tag, epoch[0], epoch[1], slot)` into 8 `u32` `Fp` limbs.
pub(crate) fn header_limbs(header: [u64; 4]) -> [Fp; 8] {
    core::array::from_fn(|i| {
        let w = header[i / 2];
        let v = if i % 2 == 0 { w as u32 as u64 } else { w >> 32 };
        Fp::new(v)
    })
}

/// Hash `[tag, epoch[0], epoch[1], slot, body...]` into a 50-byte `TurboSHAKE256` [`Digest`].
pub(crate) fn hash_u64s(words: &[u64]) -> Digest {
    assert!(words.len() >= 4);
    let mut bytes = Vec::with_capacity(words.len() * 8);
    for &w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    hash_leaf(&bytes)
}

/// Add two replicated `Fp` shares locally.
#[inline]
pub(crate) fn add_fp(a: Shares<Fp>, b: Shares<Fp>) -> Shares<Fp> {
    Shares(core::array::from_fn(|i| a.0[i] + b.0[i]))
}

#[inline]
pub(crate) fn sub_fp(a: Shares<Fp>, b: Shares<Fp>) -> Shares<Fp> {
    Shares(core::array::from_fn(|i| a.0[i] - b.0[i]))
}

#[inline]
pub(crate) fn scale_fp(a: Shares<Fp>, k: Fp) -> Shares<Fp> {
    Shares(a.0.map(|x| x * k))
}

#[inline]
pub(crate) fn add_pub_fp(mut a: Shares<Fp>, k: Fp) -> Shares<Fp> {
    a.0[0] += k;
    a
}

/// Convert XOR-shared `u64` words known to lie in `[0, P)` into replicated `Fp` shares.
pub(crate) fn to_fp_vec(
    c: &mut impl crate::committee::Physical,
    xs: &[Shares<u64>],
) -> Result<Vec<Shares<Fp>>, crate::Error> {
    use dsig_field::fp::P;
    let masks: Vec<Shares<Fp>> = (0..xs.len()).map(|_| c.coin_fp()).collect();
    let masked_u64: Vec<Shares<u64>> = xs
        .iter()
        .zip(&masks)
        .map(|(&w, r)| {
            let v: [Shares<u64>; 3] = core::array::from_fn(|i| {
                Shares(core::array::from_fn(|j| if i == j { r.0[i].value() } else { 0 }))
            });
            let mut s = c.add(w, v[0]);
            s = c.add(s, v[1]);
            s = c.add(s, v[2]);
            for _ in 0..3 {
                let red = c.sub(s, Shares::public(P));
                s = c.select(red.shr(63), s, red);
            }
            s
        })
        .collect();
    let opened = c.reveal_vec(&masked_u64)?;
    Ok(opened
        .into_iter()
        .zip(masks)
        .map(|(m, r)| Shares([Fp::new(m % P) - r.0[0], -r.0[1], -r.0[2]]))
        .collect())
}

/// Check in MPC that every shared `Fp` error in `errs` is zero via a single batched `Ext5` random
/// linear combination masked by an independent secret uniform `Ext5` scalar `m`:
/// - Completeness: if all `errs[k] == 0`, `S = 0` and `m * S = 0`.
/// - Soundness: `errs` are fixed (and verified in `Checked`) before `chi` is opened; by
///   Schwartz–Zippel over `Ext5` (`|Ext5| = p61^5 > 2^304.9`), `Pr[m * S == 0 | errs != 0] <= n / p61^5`.
/// - Privacy: when `S != 0`, `m * S` is a single uniform `Ext5` element, leaking zero information
///   about which slot/row/limb failed.
pub(crate) fn check_all_zero_ext5_mpc(
    c: &mut impl crate::committee::Physical,
    errs: &[Shares<Fp>],
) -> Result<bool, crate::Error> {
    if errs.is_empty() {
        return Ok(true);
    }
    let chi_sh: [Shares<Fp>; 5] = core::array::from_fn(|_| c.coin_fp());
    let chi_open = c.reveal_fp_vec(&chi_sh)?;
    let chi = Ext5(chi_open.try_into().expect("5 Ext5 limbs"));

    let mut acc = [Shares::<Fp>::default(); 5];
    let mut pow = Ext5::ONE;
    for &e in errs {
        for l in 0..5 {
            let w = pow.0[l];
            for p in 0..3 {
                acc[l].0[p] += e.0[p] * w;
            }
        }
        pow *= chi;
    }

    let mask: [Shares<Fp>; 5] = core::array::from_fn(|_| c.coin_fp());
    let mut lhs = Vec::with_capacity(25);
    let mut rhs = Vec::with_capacity(25);
    for a in 0..5 {
        for b in 0..5 {
            lhs.push(mask[a]);
            rhs.push(acc[b]);
        }
    }
    let prods = c.mul_fp_vec(&lhs, &rhs);
    // Reduce degree-<= 8 polynomial modulo `X^5 - X - 5` (`X^5 = X + 5`).
    let five = Fp::new(5);
    let mut out = [Shares::<Fp>::default(); 5];
    for a in 0..5 {
        for b in 0..5 {
            let term = prods[a * 5 + b];
            let d = a + b;
            if d < 5 {
                for p in 0..3 {
                    out[d].0[p] += term.0[p];
                }
            } else {
                let lo = d - 5;
                let hi = d - 4;
                for p in 0..3 {
                    out[lo].0[p] += term.0[p] * five;
                    out[hi].0[p] += term.0[p];
                }
            }
        }
    }
    let opened = c.reveal_fp_vec(&out)?;
    Ok(opened.into_iter().all(|v| v == Fp::ZERO))
}

pub(crate) type SealItem = ([u64; 4], Vec<Shares<u64>>, Digest);

/// Batched active-MPC `TurboSHAKE256` (`Keccak-p[1600, 12]`) seal check for
/// `items = &[(header, body_u64_shares, expected_digest)]`. Opens only one aggregate boolean bit.
pub(crate) fn check_seals_mpc(
    c: &mut impl crate::committee::Physical,
    body_len: usize,
    items: &[SealItem],
) -> Result<bool, crate::Error> {
    assert!(4 + body_len < 17, "single-block TurboSHAKE256 seal requires < 17 u64 words");
    let mut bad = Shares::<u64>::default();
    let mut msg = Vec::with_capacity(4 + body_len);
    for (hdr, body, expected) in items {
        debug_assert_eq!(body.len(), body_len);
        msg.clear();
        for &h in hdr {
            msg.push(Shares::public(h));
        }
        msg.extend_from_slice(body);
        let got = crate::circuit::seal(c, &msg);
        for k in 0..7 {
            let want = if k < 6 {
                u64::from_le_bytes(expected[8 * k..8 * (k + 1)].try_into().expect("8 bytes"))
            } else {
                u64::from(u16::from_le_bytes(expected[48..50].try_into().expect("2 bytes")))
            };
            bad = c.or(bad, got[k].xor(Shares::public(want)));
        }
    }
    let ok = c.eq(bad, Shares::default());
    Ok(c.reveal(ok)? == 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn turboshake_digest_roundtrip_and_byte49_sensitivity() {
        let d = hash_u64s(&[0x46424101, 2026, 64, 0, 12345, u64::MAX, 1, 2, 3, 4]);
        let limbs = unpack_digest(&d);
        assert_eq!(pack_digest(&limbs), Some(d));
        for byte_idx in [0, 7, 24, 47, 48, 49] {
            let mut bad = d;
            bad[byte_idx] ^= 1;
            assert_ne!(unpack_digest(&bad), limbs, "missed sensitivity at byte {byte_idx}");
        }
    }

    #[test]
    fn mpc_turboshake_seal_matches_clear_and_rejects_tamper() {
        use crate::circuit::{Replicated, share_word};
        use dsig_field::rng::XofRng;

        let mut rng = XofRng::from_seed([0x5E; 32]);
        let hdr = [0x46424101u64, 2026, 64, 0];
        let body_clear = [12345u64, u64::MAX, 1, 2, 3, 4];
        let mut full = hdr.to_vec();
        full.extend_from_slice(&body_clear);
        let digest = hash_u64s(&full);

        let body_sh: Vec<_> = body_clear.iter().map(|&w| share_word(w, &mut rng)).collect();
        let mut engine = Replicated::new(&mut rng);
        assert!(check_seals_mpc(&mut engine, body_clear.len(), &[(hdr, body_sh.clone(), digest)]).unwrap());

        let mut bad_digest = digest;
        bad_digest[49] ^= 1;
        assert!(!check_seals_mpc(&mut engine, body_clear.len(), &[(hdr, body_sh, bad_digest)]).unwrap());
    }

    #[test]
    fn batched_ext5_zero_check_accepts_zero_and_rejects_any_nonzero_slot() {
        use crate::circuit::Replicated;
        use dsig_field::rng::XofRng;

        let mut rng = XofRng::from_seed([0xE5; 32]);
        let mut engine = Replicated::new(&mut rng);
        let zeros = vec![Shares::<Fp>::default(); 17];
        assert!(check_all_zero_ext5_mpc(&mut engine, &zeros).unwrap());

        for bad_idx in [0usize, 7, 16] {
            let mut errs = vec![Shares::<Fp>::default(); 17];
            errs[bad_idx].0[1] = Fp::new(12345);
            assert!(!check_all_zero_ext5_mpc(&mut engine, &errs).unwrap(), "missed error at {bad_idx}");
        }
    }
}
