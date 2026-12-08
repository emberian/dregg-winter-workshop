//! RFC 9861 `TurboSHAKE128` (12-round Keccak-p[1600, 12], rate 168 bytes),
//! 4-way SIMD-vectorizable `keccak_p1600_12_x4`, and zero-alloc GGM PRG expanders.

pub use hfhss_wire::keccak::{
    keccak_p12 as keccak_p1600_12, keccak_p12_x4_portable as keccak_p1600_12_x4_portable,
    keccak_p12_x4_transposed as keccak_p1600_12_x4, turboshake128, turboshake256, RC12,
};
#[cfg(target_arch = "x86_64")]
pub use hfhss_wire::keccak::keccak_p12_x4_avx2_transposed as keccak_p1600_12_x4_avx2;
use hfhss_wire::fp61::P61;

/// Which 4-way permutation backend [`keccak_p1600_12_x4`] dispatches to on this CPU.
pub fn keccak_x4_backend() -> &'static str {
    #[cfg(target_arch = "x86_64")]
    if std::is_x86_feature_detected!("avx2") {
        return "avx2";
    }
    "portable"
}

#[inline]
pub fn prg_ggm_children(seed: &[u8; 16], domain_tag: u8) -> ([u8; 16], bool, [u8; 16], bool, u64, u64) {
    let mut st = [0u64; 25];
    st[0] = u64::from_le_bytes(seed[0..8].try_into().unwrap());
    st[1] = u64::from_le_bytes(seed[8..16].try_into().unwrap());
    st[2] = domain_tag as u64;
    st[20] = 0x8000_0000_0000_0000;
    keccak_p1600_12(&mut st);
    let mut sl = [0u8; 16];
    let mut sr = [0u8; 16];
    sl[0..8].copy_from_slice(&st[0].to_le_bytes());
    sl[8..16].copy_from_slice(&st[1].to_le_bytes());
    sr[0..8].copy_from_slice(&st[2].to_le_bytes());
    sr[8..16].copy_from_slice(&st[3].to_le_bytes());
    (sl, (st[4] & 1) != 0, sr, ((st[4] >> 1) & 1) != 0, st[5], st[6])
}

#[inline]
pub fn prg_ggm_children_x4(seeds: &[[u8; 16]; 4], domain_tag: u8) -> [([u8; 16], bool, [u8; 16], bool); 4] {
    let mut st = [[0u64; 4]; 25];
    for k in 0..4 {
        st[0][k] = u64::from_le_bytes(seeds[k][0..8].try_into().unwrap());
        st[1][k] = u64::from_le_bytes(seeds[k][8..16].try_into().unwrap());
        st[2][k] = domain_tag as u64;
        st[20][k] = 0x8000_0000_0000_0000;
    }
    keccak_p1600_12_x4(&mut st);
    std::array::from_fn(|k| {
        let mut sl = [0u8; 16];
        let mut sr = [0u8; 16];
        sl[0..8].copy_from_slice(&st[0][k].to_le_bytes());
        sl[8..16].copy_from_slice(&st[1][k].to_le_bytes());
        sr[0..8].copy_from_slice(&st[2][k].to_le_bytes());
        sr[8..16].copy_from_slice(&st[3][k].to_le_bytes());
        (sl, (st[4][k] & 1) != 0, sr, ((st[4][k] >> 1) & 1) != 0)
    })
}

#[inline]
pub fn prg_leaf_words8(seed: &[u8; 16], domain_tag: u8) -> [u128; 8] {
    let mut st = [0u64; 25];
    st[0] = u64::from_le_bytes(seed[0..8].try_into().unwrap());
    st[1] = u64::from_le_bytes(seed[8..16].try_into().unwrap());
    st[2] = domain_tag as u64;
    st[20] = 0x8000_0000_0000_0000;
    keccak_p1600_12(&mut st);
    std::array::from_fn(|i| (st[2 * i] as u128) | ((st[2 * i + 1] as u128) << 64))
}

#[inline]
pub fn prg_leaf_words8_x4(seeds: &[[u8; 16]; 4], domain_tag: u8) -> [[u128; 8]; 4] {
    let mut st = [[0u64; 4]; 25];
    for k in 0..4 {
        st[0][k] = u64::from_le_bytes(seeds[k][0..8].try_into().unwrap());
        st[1][k] = u64::from_le_bytes(seeds[k][8..16].try_into().unwrap());
        st[2][k] = domain_tag as u64;
        st[20][k] = 0x8000_0000_0000_0000;
    }
    keccak_p1600_12_x4(&mut st);
    std::array::from_fn(|k| std::array::from_fn(|i| (st[2 * i][k] as u128) | ((st[2 * i + 1][k] as u128) << 64)))
}

/// Zero-alloc single-permutation 200-byte (`25 * u64`) stream from `(seed, tag1, tag2)`.
#[inline]
pub fn prg_block25(seed: &[u8; 16], tag1: u64, tag2: u64) -> [u64; 25] {
    let mut st = [0u64; 25];
    st[0] = u64::from_le_bytes(seed[0..8].try_into().unwrap());
    st[1] = u64::from_le_bytes(seed[8..16].try_into().unwrap());
    st[2] = tag1;
    st[3] = tag2;
    st[4] = 0x1F;
    st[20] = 0x8000_0000_0000_0000;
    keccak_p1600_12(&mut st);
    st
}

/// Domain-separated `TurboSHAKE256` byte expander with injective length-prefixed `(seed, label, counter)` framing.
pub fn ts256_domain_bytes<const N: usize>(seed: &[u8], label: &[u8], counter: u64) -> [u8; N] {
    let mut inp = [0u8; 136];
    assert!(seed.len() + label.len() + 16 <= inp.len(), "seed + label exceeds inline frame");
    let mut p = 0usize;
    inp[p..p + 4].copy_from_slice(&(seed.len() as u32).to_le_bytes());
    p += 4;
    inp[p..p + seed.len()].copy_from_slice(seed);
    p += seed.len();
    inp[p..p + 4].copy_from_slice(&(label.len() as u32).to_le_bytes());
    p += 4;
    inp[p..p + label.len()].copy_from_slice(label);
    p += label.len();
    inp[p..p + 8].copy_from_slice(&counter.to_le_bytes());
    p += 8;
    let mut out = [0u8; N];
    turboshake256(&inp[..p], 0x1F, &mut out);
    out
}

/// Domain-separated zero-alloc `TurboSHAKE256` `u64` word expander (`N <= 32` independent 64-bit words).
#[inline]
pub fn ts256_domain_words<const N: usize>(seed: &[u8], label: &[u8], counter: u64) -> [u64; N] {
    assert!(N <= 32);
    let mut inp = [0u8; 136];
    assert!(seed.len() + label.len() + 16 <= inp.len(), "seed + label exceeds inline frame");
    let mut p = 0usize;
    inp[p..p + 4].copy_from_slice(&(seed.len() as u32).to_le_bytes());
    p += 4;
    inp[p..p + seed.len()].copy_from_slice(seed);
    p += seed.len();
    inp[p..p + 4].copy_from_slice(&(label.len() as u32).to_le_bytes());
    p += 4;
    inp[p..p + label.len()].copy_from_slice(label);
    p += label.len();
    inp[p..p + 8].copy_from_slice(&counter.to_le_bytes());
    p += 8;
    let mut raw = [0u8; 256];
    turboshake256(&inp[..p], 0x1F, &mut raw[..8 * N]);
    std::array::from_fn(|i| u64::from_le_bytes(raw[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Domain-separated zero-alloc `TurboSHAKE256` rejection-sampled exact uniform `Fp61` expander (`0` bias, `0` heap alloc).
#[inline]
pub fn ts256_fp61_vec<const N: usize>(seed: &[u8], label: &[u8], counter: u64) -> [u64; N] {
    const MASK61: u64 = (1u64 << 61) - 1;
    let mut pad = [0u8; 136];
    assert!(seed.len() + label.len() + 16 < 136, "seed + label exceeds single-block TurboSHAKE256 rate");
    let mut p = 0usize;
    pad[p..p + 4].copy_from_slice(&(seed.len() as u32).to_le_bytes());
    p += 4;
    pad[p..p + seed.len()].copy_from_slice(seed);
    p += seed.len();
    pad[p..p + 4].copy_from_slice(&(label.len() as u32).to_le_bytes());
    p += 4;
    pad[p..p + label.len()].copy_from_slice(label);
    p += label.len();
    pad[p..p + 8].copy_from_slice(&counter.to_le_bytes());
    p += 8;
    pad[p] ^= 0x1F;
    pad[135] ^= 0x80;

    let mut st = [0u64; 25];
    for (i, lane) in st.iter_mut().enumerate().take(17) {
        *lane = u64::from_le_bytes(pad[8 * i..8 * i + 8].try_into().unwrap());
    }
    let mut out = [0u64; N];
    let mut idx = 0usize;
    let mut lane = 17usize;
    while idx < N {
        if lane == 17 {
            keccak_p1600_12(&mut st);
            lane = 0;
        }
        let cand = st[lane] & MASK61;
        lane += 1;
        if cand < P61 {
            out[idx] = cand;
            idx += 1;
        }
    }
    out
}

#[cfg(test)]
mod x4_tests {
    use super::*;

    #[test]
    fn keccak_x4_dispatch_matches_portable_and_scalar() {
        let mut st4 = [[0u64; 4]; 25];
        for (i, lane) in st4.iter_mut().enumerate() {
            for (k, v) in lane.iter_mut().enumerate() {
                *v = (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ ((k as u64) << 59);
            }
        }
        let mut a = st4;
        let mut b = st4;
        keccak_p1600_12_x4(&mut a);
        keccak_p1600_12_x4_portable(&mut b);
        assert_eq!(a, b, "backend {}", keccak_x4_backend());
        for k in 0..4 {
            let mut s1: [u64; 25] = std::array::from_fn(|i| st4[i][k]);
            keccak_p1600_12(&mut s1);
            assert!((0..25).all(|i| s1[i] == a[i][k]));
        }
    }
}
