//! Width-16 `Poseidon2` sponge over `F_p` (`p = 2^61 - 2^54 + 1`, `gcd(3, p - 1) = 1`, S-box `x^3`)
//! with 244-bit capacity (`rate = 12, capacity = 4`), `R_F = 8` full MDS rounds (`RF_HALF = 4`
//! initial + `4` terminal external rounds over `circ(2*M4, M4, M4, M4)`) and `R_P = 22` internal
//! partial rounds, binding 50-byte [`Digest`]s (`6` canonical `Fp` limbs + 16-bit
//! `TurboSHAKE256` tail tag over bytes `0..48`). Round constants are derived once from a
//! fixed `TurboSHAKE256` [`XofRng`] domain seed and shared across native, MPC, and R1CS paths;
//! `tests::round_constants_and_permutation_match_lean` checks them, and the permutation, against
//! the Lean permutation (`Dsig.Emit.Guardrail.permute`) through the Lean-emitted KAT.

use crate::Digest;
use dsig_field::Fp;
use dsig_field::keccak::{DOMAIN_LEAF, Sponge};
use dsig_field::rng::XofRng;
use std::sync::OnceLock;

pub(crate) const WIDTH: usize = 16;
pub(crate) const RATE: usize = 12;
pub(crate) const RF_HALF: usize = 4;
pub(crate) const RP: usize = 22;

pub(crate) struct RoundConsts {
    pub ext_init: [[Fp; WIDTH]; RF_HALF],
    pub internal: [Fp; RP],
    pub ext_term: [[Fp; WIDTH]; RF_HALF],
}

pub(crate) fn consts() -> &'static RoundConsts {
    static RC: OnceLock<RoundConsts> = OnceLock::new();
    RC.get_or_init(|| {
        let mut rng = XofRng::from_seed(*b"dsig-dark-coord/poseidon2-rc-v2!");
        RoundConsts {
            ext_init: core::array::from_fn(|_| core::array::from_fn(|_| rng.fp())),
            internal: core::array::from_fn(|_| rng.fp()),
            ext_term: core::array::from_fn(|_| core::array::from_fn(|_| rng.fp())),
        }
    })
}

/// Apply the standard `4 x 4` Poseidon2 MDS block `[[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]`.
#[inline]
pub(crate) fn mds4<T>(x: &mut [T; 4])
where
    T: Clone + core::ops::Add<Output = T>,
{
    let t0 = x[0].clone() + x[1].clone();
    let t1 = x[2].clone() + x[3].clone();
    let t2 = x[1].clone() + x[1].clone() + t1.clone();
    let t3 = x[3].clone() + x[3].clone() + t0.clone();
    let t4 = t1.clone() + t1;
    let t4 = t4.clone() + t4 + t3.clone();
    let t5 = t0.clone() + t0;
    let t5 = t5.clone() + t5 + t2.clone();
    let t6 = t3 + t5.clone();
    let t7 = t2 + t4.clone();
    x[0] = t6;
    x[1] = t5;
    x[2] = t7;
    x[3] = t4;
}

/// External `16 x 16` MDS layer `circ(2*M4, M4, M4, M4)`.
pub(crate) fn mat_external<T>(s: &mut [T; WIDTH])
where
    T: Clone + core::ops::Add<Output = T>,
{
    for chunk in s.chunks_exact_mut(4) {
        let mut b = [chunk[0].clone(), chunk[1].clone(), chunk[2].clone(), chunk[3].clone()];
        mds4(&mut b);
        chunk.clone_from_slice(&b);
    }
    let sums: [T; 4] = core::array::from_fn(|j| {
        s[j].clone() + s[4 + j].clone() + s[8 + j].clone() + s[12 + j].clone()
    });
    for i in 0..WIDTH {
        s[i] = s[i].clone() + sums[i % 4].clone();
    }
}

/// Internal `16 x 16` diffusion `M_I = 1 + diag(V)` with distinct powers of two (`det != 0 mod p`).
pub(crate) fn mat_internal_fp(s: &mut [Fp; WIDTH]) {
    let sum: Fp = s.iter().copied().sum();
    s[0] = sum - s[0] - s[0]; // diag -2: sum + (-2)*s[0]
    for (i, slot) in s.iter_mut().enumerate().skip(1) {
        *slot = sum + *slot * Fp::new(1u64 << (i - 1));
    }
}

pub(crate) fn permute_fp(s: &mut [Fp; WIDTH]) {
    let rc = consts();
    mat_external(s);
    for r in 0..RF_HALF {
        for i in 0..WIDTH {
            let x = s[i] + rc.ext_init[r][i];
            s[i] = x * x * x;
        }
        mat_external(s);
    }
    for r in 0..RP {
        let x = s[0] + rc.internal[r];
        s[0] = x * x * x;
        mat_internal_fp(s);
    }
    for r in 0..RF_HALF {
        for i in 0..WIDTH {
            let x = s[i] + rc.ext_term[r][i];
            s[i] = x * x * x;
        }
        mat_external(s);
    }
}

/// [`permute_fp`], appending every S-box output to `sboxes` in application order
/// (`4 x 16` initial, `22` internal, `4 x 16` terminal).
pub(crate) fn permute_fp_traced(s: &mut [Fp; WIDTH], sboxes: &mut Vec<Fp>) {
    let rc = consts();
    mat_external(s);
    for r in 0..RF_HALF {
        for i in 0..WIDTH {
            let x = s[i] + rc.ext_init[r][i];
            s[i] = x * x * x;
            sboxes.push(s[i]);
        }
        mat_external(s);
    }
    for r in 0..RP {
        let x = s[0] + rc.internal[r];
        s[0] = x * x * x;
        sboxes.push(s[0]);
        mat_internal_fp(s);
    }
    for r in 0..RF_HALF {
        for i in 0..WIDTH {
            let x = s[i] + rc.ext_term[r][i];
            s[i] = x * x * x;
            sboxes.push(s[i]);
        }
        mat_external(s);
    }
}

fn tail_tag(prefix48: &[u8]) -> [u8; 2] {
    let mut h = Sponge::new(12);
    h.absorb(b"dark-coord/poseidon2-tail/v1").absorb(prefix48);
    let mut out = [0u8; 2];
    h.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

pub(crate) fn pack_digest(limbs: &[Fp; 6]) -> Digest {
    let mut d = [0u8; 50];
    for (i, x) in limbs.iter().enumerate() {
        d[i * 8..(i + 1) * 8].copy_from_slice(&x.to_bytes());
    }
    let tag = tail_tag(&d[..48]);
    d[48..50].copy_from_slice(&tag);
    d
}

pub(crate) fn unpack_digest(d: &Digest) -> Option<[Fp; 6]> {
    if tail_tag(&d[..48]) != d[48..50] {
        return None;
    }
    let mut limbs = [Fp::ZERO; 6];
    for (i, slot) in limbs.iter_mut().enumerate() {
        let chunk: &[u8; 8] = d[i * 8..(i + 1) * 8].try_into().ok()?;
        *slot = Fp::from_bytes(chunk)?;
    }
    Some(limbs)
}

/// Pre-absorb the 4 public header `u64` words `(tag, epoch[0], epoch[1], slot)` and body word length.
pub(crate) fn header_state(header: [u64; 4], body_u64_len: usize) -> [Fp; WIDTH] {
    let mut s = [Fp::ZERO; WIDTH];
    for (i, w) in header.into_iter().enumerate() {
        s[2 * i] = Fp::new(w as u32 as u64);
        s[2 * i + 1] = Fp::new(w >> 32);
    }
    s[8] = Fp::new(body_u64_len as u64);
    s[WIDTH - 1] = Fp::new(0x4441_524B_5032);
    permute_fp(&mut s);
    s
}

/// Hash `[tag, epoch[0], epoch[1], slot, body...]` into a 50-byte [`Digest`].
pub(crate) fn hash_u64s(words: &[u64]) -> Digest {
    assert!(words.len() >= 4);
    let body = &words[4..];
    let mut s = header_state([words[0], words[1], words[2], words[3]], body.len());
    let mut elems = Vec::with_capacity(2 * body.len());
    for &w in body {
        elems.push(Fp::new(w as u32 as u64));
        elems.push(Fp::new(w >> 32));
    }
    for chunk in elems.chunks(RATE) {
        for (i, &x) in chunk.iter().enumerate() {
            s[i] += x;
        }
        permute_fp(&mut s);
    }
    pack_digest(&core::array::from_fn(|i| s[i]))
}

/// Add two replicated `Fp` shares locally.
#[inline]
pub(crate) fn add_fp(a: crate::circuit::Shares<Fp>, b: crate::circuit::Shares<Fp>) -> crate::circuit::Shares<Fp> {
    crate::circuit::Shares(core::array::from_fn(|i| a.0[i] + b.0[i]))
}

#[inline]
pub(crate) fn sub_fp(a: crate::circuit::Shares<Fp>, b: crate::circuit::Shares<Fp>) -> crate::circuit::Shares<Fp> {
    crate::circuit::Shares(core::array::from_fn(|i| a.0[i] - b.0[i]))
}

#[inline]
pub(crate) fn scale_fp(a: crate::circuit::Shares<Fp>, k: Fp) -> crate::circuit::Shares<Fp> {
    crate::circuit::Shares(a.0.map(|x| x * k))
}

#[inline]
pub(crate) fn add_pub_fp(mut a: crate::circuit::Shares<Fp>, k: Fp) -> crate::circuit::Shares<Fp> {
    a.0[0] += k;
    a
}

/// Convert XOR-shared `u64` words known to lie in `[0, P)` into replicated `Fp` shares.
pub(crate) fn to_fp_vec(
    c: &mut impl crate::committee::Physical,
    xs: &[crate::circuit::Shares<u64>],
) -> Result<Vec<crate::circuit::Shares<Fp>>, crate::Error> {
    use crate::circuit::{Bits, Shares};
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

fn mat_external_sh(s: &mut [crate::circuit::Shares<Fp>; WIDTH]) {
    for chunk in s.chunks_exact_mut(4) {
        let b0 = add_fp(chunk[0], chunk[1]);
        let b1 = add_fp(chunk[2], chunk[3]);
        let b2 = add_fp(add_fp(chunk[1], chunk[1]), b1);
        let b3 = add_fp(add_fp(chunk[3], chunk[3]), b0);
        let b4 = add_fp(add_fp(add_fp(b1, b1), add_fp(b1, b1)), b3);
        let b5 = add_fp(add_fp(add_fp(b0, b0), add_fp(b0, b0)), b2);
        chunk[0] = add_fp(b3, b5);
        chunk[1] = b5;
        chunk[2] = add_fp(b2, b4);
        chunk[3] = b4;
    }
    let sums: [crate::circuit::Shares<Fp>; 4] =
        core::array::from_fn(|j| add_fp(add_fp(s[j], s[4 + j]), add_fp(s[8 + j], s[12 + j])));
    for i in 0..WIDTH {
        s[i] = add_fp(s[i], sums[i % 4]);
    }
}

fn mat_internal_sh(s: &mut [crate::circuit::Shares<Fp>; WIDTH]) {
    let mut sum = s[0];
    for x in &s[1..] {
        sum = add_fp(sum, *x);
    }
    s[0] = sub_fp(sub_fp(sum, s[0]), s[0]);
    for (i, slot) in s.iter_mut().enumerate().skip(1) {
        *slot = add_fp(sum, scale_fp(*slot, Fp::new(1u64 << (i - 1))));
    }
}

fn permute_sh_batch(
    c: &mut impl crate::committee::Physical,
    states: &mut [[crate::circuit::Shares<Fp>; WIDTH]],
) {
    let rc = consts();
    for s in states.iter_mut() {
        mat_external_sh(s);
    }
    for r in 0..RF_HALF {
        let mut xs = Vec::with_capacity(states.len() * WIDTH);
        for s in states.iter() {
            for i in 0..WIDTH {
                xs.push(add_pub_fp(s[i], rc.ext_init[r][i]));
            }
        }
        let sq = c.mul_fp_vec(&xs, &xs);
        let cu = c.mul_fp_vec(&sq, &xs);
        for (s, chunk) in states.iter_mut().zip(cu.chunks_exact(WIDTH)) {
            s.copy_from_slice(chunk);
            mat_external_sh(s);
        }
    }
    for r in 0..RP {
        let xs: Vec<_> = states.iter().map(|s| add_pub_fp(s[0], rc.internal[r])).collect();
        let sq = c.mul_fp_vec(&xs, &xs);
        let cu = c.mul_fp_vec(&sq, &xs);
        for (s, y) in states.iter_mut().zip(cu) {
            s[0] = y;
            mat_internal_sh(s);
        }
    }
    for r in 0..RF_HALF {
        let mut xs = Vec::with_capacity(states.len() * WIDTH);
        for s in states.iter() {
            for i in 0..WIDTH {
                xs.push(add_pub_fp(s[i], rc.ext_term[r][i]));
            }
        }
        let sq = c.mul_fp_vec(&xs, &xs);
        let cu = c.mul_fp_vec(&sq, &xs);
        for (s, chunk) in states.iter_mut().zip(cu.chunks_exact(WIDTH)) {
            s.copy_from_slice(chunk);
            mat_external_sh(s);
        }
    }
}

pub(crate) type SealItem = ([u64; 4], Vec<crate::circuit::Shares<u64>>, Digest);

/// Batched MPC seal check for `items = &[(header, body_u64_shares, expected_digest)]`.
pub(crate) fn check_seals_mpc(
    c: &mut impl crate::committee::Physical,
    body_len: usize,
    items: &[SealItem],
) -> Result<bool, crate::Error> {
    use crate::circuit::Bits;
    let mut targets = Vec::with_capacity(items.len());
    for (_, _, d) in items {
        let Some(limbs) = unpack_digest(d) else {
            return Ok(false);
        };
        targets.push(limbs);
    }
    let mut flat_u32 = Vec::with_capacity(items.len() * 2 * body_len);
    for (_, body, _) in items {
        debug_assert_eq!(body.len(), body_len);
        for &w in body {
            flat_u32.push(w.mask(0xFFFF_FFFF));
            flat_u32.push(w.shr(32));
        }
    }
    let flat_fp = to_fp_vec(c, &flat_u32)?;
    let mut states: Vec<[crate::circuit::Shares<Fp>; WIDTH]> = items
        .iter()
        .map(|(hdr, _, _)| {
            let pre = header_state(*hdr, body_len);
            core::array::from_fn(|i| add_pub_fp(Default::default(), pre[i]))
        })
        .collect();
    let elems_per = 2 * body_len;
    let blocks = elems_per.div_ceil(RATE);
    for b in 0..blocks {
        let lo = b * RATE;
        let hi = (lo + RATE).min(elems_per);
        for (idx, s) in states.iter_mut().enumerate() {
            let base = idx * elems_per;
            for k in lo..hi {
                s[k - lo] = add_fp(s[k - lo], flat_fp[base + k]);
            }
        }
        permute_sh_batch(c, &mut states);
    }
    let mut diffs = Vec::with_capacity(states.len() * 6);
    let mut rands = Vec::with_capacity(states.len() * 6);
    for (s, want) in states.iter().zip(&targets) {
        for l in 0..6 {
            diffs.push(sub_fp(s[l], add_pub_fp(Default::default(), want[l])));
            let mut r = c.coin_fp();
            r.0[0] += Fp::ONE;
            rands.push(r);
        }
    }
    let masked = c.mul_fp_vec(&diffs, &rands);
    Ok(c.reveal_fp_vec(&masked)?.into_iter().all(|v| v == Fp::ZERO))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn poseidon2_digest_roundtrip_and_byte49_sensitivity() {
        let d = hash_u64s(&[0x46424101, 2026, 64, 0, 12345, u64::MAX, 1, 2, 3, 4]);
        let limbs = unpack_digest(&d).expect("valid digest");
        assert_eq!(pack_digest(&limbs), d);
        for byte_idx in [0, 7, 24, 47, 48, 49] {
            let mut bad = d;
            bad[byte_idx] ^= 1;
            assert!(unpack_digest(&bad).is_none() || unpack_digest(&bad) != Some(limbs));
        }
    }

    #[test]
    fn traced_permutation_matches_and_known_answer() {
        let mut a: [Fp; WIDTH] = core::array::from_fn(|i| if i < RATE { Fp::new(i as u64 + 1) } else { Fp::ZERO });
        let mut b = a;
        let mut sboxes = Vec::new();
        permute_fp(&mut a);
        permute_fp_traced(&mut b, &mut sboxes);
        assert_eq!(a, b);
        assert_eq!(sboxes.len(), 2 * RF_HALF * WIDTH + RP);
        // Shared with the Lean permutation (`permuteKatOutput`).
        let head: Vec<u64> = a[..4].iter().map(|x| x.value()).collect();
        assert_eq!(head, [906882944078304346, 485323831055847716, 2135443702795363075, 887161628451085632]);
    }

    const LEAN_KAT: &str = include_str!("../tests/kat/clearing_r1cs.kat.txt");

    fn lean_csv(s: &str) -> Vec<u64> {
        s.split(',').map(|x| x.parse().unwrap()).collect()
    }

    /// The `poseidon2_rc` and `poseidon2_perm` records were computed by Lean
    /// (`Dsig.Emit.Guardrail.roundConstants`, `permuteNat`, the permutation the guardrail
    /// descriptors' S-box gates are written against). The XOF-derived constants must be that
    /// list, in application order, and the permutation must reproduce every output limb.
    #[test]
    fn round_constants_and_permutation_match_lean() {
        let rc = consts();
        let rust: Vec<u64> =
            rc.ext_init.iter().flatten().chain(rc.internal.iter()).chain(rc.ext_term.iter().flatten()).map(|x| x.value()).collect();
        let records: Vec<&str> = LEAN_KAT.lines().filter(|l| l.starts_with("poseidon2_")).collect();
        let lean_rc: Vec<&str> = records.iter().filter_map(|l| l.strip_prefix("poseidon2_rc ")).collect();
        assert_eq!(lean_rc.len(), 1);
        assert_eq!(rust, lean_csv(lean_rc[0]));
        let mut perms = 0;
        for l in records.iter().filter_map(|l| l.strip_prefix("poseidon2_perm ")) {
            let (input, output) = l.split_once(' ').unwrap();
            let input = lean_csv(input);
            let mut s: [Fp; WIDTH] = core::array::from_fn(|i| Fp::from_canonical(input[i]).unwrap());
            permute_fp(&mut s);
            assert_eq!(s.map(|x| x.value()).to_vec(), lean_csv(output), "input {input:?}");
            perms += 1;
        }
        assert!(perms >= 4, "{perms} permutation records");
    }
}
