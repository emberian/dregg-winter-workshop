//! Compile-time generator for static `.rodata` `GF(2^16)` Wiedemann-tower `LOG16` / `EXP16`
//! lookup tables (`T_0 -> T_1 -> T_2 -> T_3 -> T_4`), tuned for zero-branch, zero-modulo,
//! zero-mask `SBPFv3` field multiplication and squaring.
//!
//! * Primitive generator `g = 0x0555` satisfies `g^255 == X_3` (`LOG_X3 = 255`), so multiplying
//!   any product/square by `X_3` or `X_3^2` is a single immediate-offset `ldxh [r + 510]` /
//!   `ldxh [r + 1020]` load on `SBPFv3`.
//! * `LOG16: [u32; 65536]` (`256 KiB`) stores pre-shifted even byte offsets `2 * log_g(a)` for
//!   `a != 0` and sentinel `2 * 131_600 = 263_200` for `a == 0`.
//! * `EXP16: [u16; 263_712]` (`515 KiB`) maps `0..131_600` to `g^(i mod 65535)` and
//!   `131_600..263_712` to `0`, handling `a == 0`, `b == 0`, and `a == b == 0` with zero branches.

use std::env;
use std::fs;
use std::path::Path;

const LOG_X3_TARGET: usize = 255;
const ZERO_LOG_IDX: usize = 131_600;
const EXP_LEN: usize = 2 * ZERO_LOG_IDX + 2 * LOG_X3_TARGET + 2; // 263_712 u16s

const fn mul_t1(a: u16, b: u16) -> u16 {
    let (a0, a1) = (a & 1, (a >> 1) & 1);
    let (b0, b1) = (b & 1, (b >> 1) & 1);
    let p0 = a0 & b0;
    let p1 = a1 & b1;
    let pm = (a0 ^ a1) & (b0 ^ b1);
    (p0 ^ p1) | ((pm ^ p0) << 1)
}

const fn mul_t2(a: u16, b: u16) -> u16 {
    let (a0, a1) = (a & 3, (a >> 2) & 3);
    let (b0, b1) = (b & 3, (b >> 2) & 3);
    let p0 = mul_t1(a0, b0);
    let p1 = mul_t1(a1, b1);
    let pm = mul_t1(a0 ^ a1, b0 ^ b1);
    let p1_x0 = mul_t1(p1, 2);
    (p0 ^ p1) | ((pm ^ p0 ^ p1 ^ p1_x0) << 2)
}

const fn mul_t3(a: u16, b: u16) -> u16 {
    let (a0, a1) = (a & 15, (a >> 4) & 15);
    let (b0, b1) = (b & 15, (b >> 4) & 15);
    let p0 = mul_t2(a0, b0);
    let p1 = mul_t2(a1, b1);
    let pm = mul_t2(a0 ^ a1, b0 ^ b1);
    let p1_x1 = mul_t2(p1, 4);
    (p0 ^ p1) | ((pm ^ p0 ^ p1 ^ p1_x1) << 4)
}

const fn mul_t4(a: u16, b: u16) -> u16 {
    let (a0, a1) = (a & 255, (a >> 8) & 255);
    let (b0, b1) = (b & 255, (b >> 8) & 255);
    let p0 = mul_t3(a0, b0);
    let p1 = mul_t3(a1, b1);
    let pm = mul_t3(a0 ^ a1, b0 ^ b1);
    let p1_x2 = mul_t3(p1, 16);
    (p0 ^ p1) | ((pm ^ p0 ^ p1 ^ p1_x2) << 8)
}

const fn pow_t4(mut base: u16, mut exp: u32) -> u16 {
    let mut acc = 1u16;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = mul_t4(acc, base);
        }
        base = mul_t4(base, base);
        exp >>= 1;
    }
    acc
}

fn find_primitive_t4_for_x3() -> u16 {
    const FACTORS: [u32; 4] = [3, 5, 17, 257];
    for cand in 2u16..=u16::MAX {
        if pow_t4(cand, LOG_X3_TARGET as u32) != 0x0100 {
            continue;
        }
        if pow_t4(cand, 65535) != 1 {
            continue;
        }
        if FACTORS.iter().all(|&f| pow_t4(cand, 65535 / f) != 1) {
            return cand;
        }
    }
    panic!("no primitive generator with g^255 == X_3 found for T_4");
}

// The disjoint domains through d=20 live in T_5. Linearized reductions
// preserve that subfield. Generate one maximal domain, including e_20, so
// smaller domains select their own shift e_d in the same window table.
fn coset_windows() -> [[u32; 80]; 20] {
    fn mul(a: u32, b: u32) -> u32 {
        let (a0, a1) = (a as u16, (a >> 16) as u16);
        let (b0, b1) = (b as u16, (b >> 16) as u16);
        let lo = mul_t4(a0, b0) ^ mul_t4(a1, b1);
        let hi = mul_t4(a0 ^ a1, b0 ^ b1) ^ lo ^ mul_t4(mul_t4(a1, b1), 0x100);
        (lo as u32) | ((hi as u32) << 16)
    }
    let mut basis: [u32; 21] = core::array::from_fn(|i| 1 << i);
    let mut windows = [[0; 80]; 20];
    for (step, row) in windows.iter_mut().enumerate() {
        let mut inv = 1;
        for _ in 0..31 {
            inv = mul(inv, basis[0]);
            inv = mul(inv, inv);
        }
        assert_eq!(mul(inv, basis[0]), 1);
        for i in 0..20 - step {
            let w = mul(basis[i + 1], inv);
            basis[i] = mul(w, w) ^ w;
            for mask in 0..16 {
                if mask & (1 << (i % 4)) != 0 {
                    row[16 * (i / 4) + mask] ^= w;
                }
            }
        }
    }
    windows
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let out_dir = env::var("OUT_DIR").expect("OUT_DIR set");
    let out_path = Path::new(&out_dir);

    fs::write(
        out_path.join("coset_windows.rs"),
        format!("static COSET_WINDOWS: [[u32; 80]; 20] = {:?};", coset_windows()),
    ).expect("write coset_windows.rs");
    let generator = find_primitive_t4_for_x3();
    let mut base_exp = [0u16; 65535];
    let mut log16 = vec![0u32; 65536];

    let mut cur = 1u16;
    for e in 0..65535usize {
        base_exp[e] = cur;
        // Pre-shifted even byte offset into `EXP16`!
        log16[cur as usize] = (e * 2) as u32;
        cur = mul_t4(cur, generator);
    }
    assert_eq!(cur, 1);
    assert_eq!(log16[0x0100], (LOG_X3_TARGET * 2) as u32);
    // Zero sentinel: byte offset `2 * 131_600 = 263_200`.
    log16[0] = (ZERO_LOG_IDX * 2) as u32;

    let mut exp16 = vec![0u16; EXP_LEN];
    for i in 0..ZERO_LOG_IDX {
        exp16[i] = base_exp[i % 65535];
    }
    // `exp16[ZERO_LOG_IDX..EXP_LEN]` remain 0.

    let mut log_bytes = Vec::with_capacity(65536 * 4);
    for &v in &log16 {
        log_bytes.extend_from_slice(&v.to_le_bytes());
    }
    let mut exp_bytes = Vec::with_capacity(EXP_LEN * 2);
    for &v in &exp16 {
        exp_bytes.extend_from_slice(&v.to_le_bytes());
    }
    fs::write(out_path.join("log16.bin"), &log_bytes).expect("write log16.bin");
    fs::write(out_path.join("exp16.bin"), &exp_bytes).expect("write exp16.bin");

    // Compute exact T_4 log byte-offsets of `c5 = X_5^(2^16)` and `c45 = (X_4 * X_5)^(2^16)` limbs
    // for 4x-faster Frobenius-2^16 Ring-Switching!
    let c5_limbs: [u16; 4] = [0x6f04, 0x146f, 0x1000, 0x0100];
    let c45_limbs: [u16; 4] = [0xf600, 0x6f04, 0x4010, 0x1000];
    let c5_offs: [usize; 4] = c5_limbs.map(|v| log16[v as usize] as usize);
    let c45_offs: [usize; 4] = c45_limbs.map(|v| log16[v as usize] as usize);

    // The isomorphism from `F_2[X]/(X^64 + X^4 + X^3 + X + 1)` (`dsig-binfield`'s `GF(2^64)`) to the tower, `X` to the
    // root `0x9b3d015ea4f228d4` (Lean `Dreggference.Evm.KeccakSlabField.alpha`), and its inverse: eight tables of the
    // images of a byte each.
    let mul = |a: u64, b: u64| tower_mul(6, a, b, &|x, y| base_exp_mul(&log16, &exp16, x, y));
    let mut image = [0u64; 64];
    image[0] = 1;
    for i in 1..64 {
        image[i] = mul(image[i - 1], 0x9b3d_015e_a4f2_28d4);
    }
    assert_eq!(mul(image[63], image[1]), image[4] ^ image[3] ^ image[1] ^ image[0], "the root is a root");
    // Gauss-Jordan on (image, identity).
    let mut rows: Vec<(u64, u64)> = image.iter().enumerate().map(|(i, x)| (*x, 1u64 << i)).collect();
    for b in 0..64 {
        let p = (b..64).find(|i| rows[*i].0 >> b & 1 == 1).expect("an isomorphism");
        rows.swap(b, p);
        let (x, y) = rows[b];
        for (i, r) in rows.iter_mut().enumerate() {
            if i != b && r.0 >> b & 1 == 1 {
                *r = (r.0 ^ x, r.1 ^ y);
            }
        }
    }
    let inverse: Vec<u64> = rows.iter().map(|r| r.1).collect();
    for (name, map) in [("to_tower.bin", &image[..]), ("from_tower.bin", &inverse[..])] {
        let mut bytes = Vec::with_capacity(8 * 256 * 8);
        for byte in 0..8 {
            for v in 0..256usize {
                let x = (0..8).filter(|b| v >> b & 1 == 1).fold(0, |x, b| x ^ map[8 * byte + b]);
                bytes.extend_from_slice(&x.to_le_bytes());
            }
        }
        fs::write(out_path.join(name), &bytes).expect("write the isomorphism");
    }

    let meta = format!(
        "pub const GEN16: u16 = {generator};\n\
         pub const LOG_X3_BYTES: usize = {};\n\
         pub const LOG_X3_SQ_BYTES: usize = {};\n\
         pub const ZERO_LOG_IDX: usize = {ZERO_LOG_IDX};\n\
         pub const EXP16_LEN: usize = {EXP_LEN};\n\
         pub const FROB16_C5_OFFS: [usize; 4] = {:?};\n\
         pub const FROB16_C45_OFFS: [usize; 4] = {:?};\n",
        LOG_X3_TARGET * 2,
        LOG_X3_TARGET * 4,
        c5_offs,
        c45_offs,
    );
    fs::write(out_path.join("gf16_meta.rs"), meta).expect("write gf16_meta.rs");
}

fn base_exp_mul(log16: &[u32], exp16: &[u16], a: u16, b: u16) -> u16 {
    exp16[(log16[a as usize] + log16[b as usize]) as usize / 2]
}

/// The product in `T_level` (`2^level` bits), by `X_(k)^2 = X_(k-1) X_k + 1` down to `GF(2^16)`.
fn tower_mul(level: u32, a: u64, b: u64, base: &impl Fn(u16, u16) -> u16) -> u64 {
    if level == 4 {
        return base(a as u16, b as u16) as u64;
    }
    let half = 1 << (level - 1);
    let mask = (1u64 << half) - 1;
    let (a0, a1, b0, b1) = (a & mask, a >> half, b & mask, b >> half);
    let mul = |a, b| tower_mul(level - 1, a, b, base);
    let (p, q) = (mul(a0, b0), mul(a1, b1));
    // The generator of the level below.
    let x = 1u64 << (half / 2);
    (p ^ q) | (mul(a0, b1) ^ mul(a1, b0) ^ mul(q, x)) << half
}
