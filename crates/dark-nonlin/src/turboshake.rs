//! RFC 9861 `TurboSHAKE128` (12-round Keccak-p[1600, 12], rate 168 bytes),
//! 4-way SIMD-vectorizable `keccak_p1600_12_x4`, and zero-alloc GGM PRG expanders.

const RC12: [u64; 12] = [
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];
const RHO: [u32; 24] = [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44];
const PI: [usize; 24] = [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1];

#[inline]
pub fn keccak_p1600_12(st: &mut [u64; 25]) {
    for &rc in &RC12 {
        let c: [u64; 5] = std::array::from_fn(|x| st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20]);
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 { st[x + 5 * y] ^= d; }
        }
        let mut cur = st[1];
        for t in 0..24 {
            let idx = PI[t];
            let tmp = st[idx];
            st[idx] = cur.rotate_left(RHO[t]);
            cur = tmp;
        }
        for y in (0..25).step_by(5) {
            let row = [st[y], st[y + 1], st[y + 2], st[y + 3], st[y + 4]];
            for x in 0..5 { st[y + x] = row[x] ^ ((!row[(x + 1) % 5]) & row[(x + 2) % 5]); }
        }
        st[0] ^= rc;
    }
}

/// 4-way lane-parallel `Keccak-p[1600, 12]` (LLVM auto-vectorizes `[u64; 4]` to AVX2 YMM / NEONx2).
#[inline]
pub fn keccak_p1600_12_x4(st: &mut [[u64; 4]; 25]) {
    for &rc in &RC12 {
        let mut c = [[0u64; 4]; 5];
        for x in 0..5 {
            for k in 0..4 { c[x][k] = st[x][k] ^ st[x + 5][k] ^ st[x + 10][k] ^ st[x + 15][k] ^ st[x + 20][k]; }
        }
        for x in 0..5 {
            let d: [u64; 4] = std::array::from_fn(|k| c[(x + 4) % 5][k] ^ c[(x + 1) % 5][k].rotate_left(1));
            for y in 0..5 { for k in 0..4 { st[x + 5 * y][k] ^= d[k]; } }
        }
        let mut cur = st[1];
        for t in 0..24 {
            let idx = PI[t];
            let tmp = st[idx];
            let r = RHO[t];
            st[idx] = std::array::from_fn(|k| cur[k].rotate_left(r));
            cur = tmp;
        }
        for y in (0..25).step_by(5) {
            let row = [st[y], st[y + 1], st[y + 2], st[y + 3], st[y + 4]];
            for x in 0..5 {
                let (a, b, g) = (row[x], row[(x + 1) % 5], row[(x + 2) % 5]);
                st[y + x] = std::array::from_fn(|k| a[k] ^ ((!b[k]) & g[k]));
            }
        }
        for lane in &mut st[0] { *lane ^= rc; }
    }
}

pub fn turboshake128(input: &[u8], domain: u8, out: &mut [u8]) {
    const RATE: usize = 168;
    let mut st = [0u64; 25];
    let mut off = 0usize;
    while off + RATE <= input.len() {
        for (i, lane) in st.iter_mut().enumerate().take(21) {
            *lane ^= u64::from_le_bytes(input[off + 8 * i..off + 8 * i + 8].try_into().unwrap());
        }
        keccak_p1600_12(&mut st);
        off += RATE;
    }
    let mut pad = [0u8; RATE];
    let rem = input.len() - off;
    pad[..rem].copy_from_slice(&input[off..]);
    pad[rem] ^= domain;
    pad[RATE - 1] ^= 0x80;
    for (i, lane) in st.iter_mut().enumerate().take(21) {
        *lane ^= u64::from_le_bytes(pad[8 * i..8 * i + 8].try_into().unwrap());
    }
    let mut written = 0usize;
    while written < out.len() {
        keccak_p1600_12(&mut st);
        let take = (out.len() - written).min(RATE);
        for i in 0..take { out[written + i] = (st[i / 8] >> (8 * (i % 8))) as u8; }
        written += take;
    }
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

/// RFC 9861 `TurboSHAKE256` (`Keccak-p[1600, 12]`, rate `136` bytes = `17` lanes, 256-bit security).
pub fn turboshake256(input: &[u8], domain: u8, out: &mut [u8]) {
    const RATE: usize = 136;
    let mut st = [0u64; 25];
    let mut off = 0usize;
    while off + RATE <= input.len() {
        for (i, lane) in st.iter_mut().enumerate().take(17) {
            *lane ^= u64::from_le_bytes(input[off + 8 * i..off + 8 * i + 8].try_into().unwrap());
        }
        keccak_p1600_12(&mut st);
        off += RATE;
    }
    let mut pad = [0u8; RATE];
    let rem = input.len() - off;
    pad[..rem].copy_from_slice(&input[off..]);
    pad[rem] ^= domain;
    pad[RATE - 1] ^= 0x80;
    for (i, lane) in st.iter_mut().enumerate().take(17) {
        *lane ^= u64::from_le_bytes(pad[8 * i..8 * i + 8].try_into().unwrap());
    }
    let mut written = 0usize;
    while written < out.len() {
        keccak_p1600_12(&mut st);
        let take = (out.len() - written).min(RATE);
        for i in 0..take {
            out[written + i] = (st[i / 8] >> (8 * (i % 8))) as u8;
        }
        written += take;
    }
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
    const P61: u64 = (1u64 << 61) - (1u64 << 54) + 1;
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
