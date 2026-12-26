//! Generates the tables of `GF(2^16)` (the Wiedemann tower's `T_4`) that every product above it reads, and the maps between
//! the two bases of `GF(2^64)`.
//!
//! * `LOG16: [u16; 65536]`: `log_g a` for `a != 0`, with `g = 0x0555`, for which `g^255 = X_3`. The entry of zero is not a logarithm:
//!   readers test for zero.
//! * `EXP16: [u16; 131581]`: `g^i`, two periods for a sum of two logarithms, and the tail that lets `X_3` and `X_3^2` times a value
//!   be a load at a constant offset.
//!
//! The deployed programs pay rent for these bytes, 385 KiB. Measured on `GF(2^192)` products of the `SemVm` check: 32-bit logarithms
//! and a half of `EXP16` that is zero, which test for nothing (771 KiB), take 1,109 compute units a product; these tables 1,241; one
//! period, with a reduction of the sum (257 KiB), 1,398.

use std::env;
use std::fs;
use std::path::Path;

const LOG_X3_TARGET: usize = 255;
const ORDER: usize = 65535;
const EXP_LEN: usize = 2 * ORDER + 2 * LOG_X3_TARGET + 1;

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

/// A digest of what the programs on Solana and their clients are both made of: the lines of this crate and of the programs, without those that are comments or empty, by the files' names. It is
/// FNV-1a and tells accidents apart, and nobody who wants two sources to look alike.
fn sources() -> u128 {
    // What a host alone has.
    const HOST: [&str; 3] = ["prover", "prover.rs", "packets.rs"];
    fn files(dir: &Path, all: &mut Vec<std::path::PathBuf>) {
        let Ok(there) = fs::read_dir(dir) else { return };
        for e in there.map(|e| e.expect("an entry of a directory").path()) {
            let name = e.file_name().and_then(|n| n.to_str()).unwrap_or_default();
            if HOST.contains(&name) || name.ends_with("tests.rs") {
                continue;
            }
            if e.is_dir() { files(&e, all) } else if name.ends_with(".rs") { all.push(e) }
        }
    }
    let mut h: u128 = 0x6c62272e07bb014262b821756295c58d;
    for of in ["dsig-solana-wire", "dsig-solana-accounts", "dsig-solana-sbf", "solana-squared-sbf"] {
        let dir = Path::new("..").join(of).join("src");
        println!("cargo:rerun-if-changed={}", dir.display());
        let mut all = vec![];
        files(&dir, &mut all);
        all.sort();
        for f in all {
            let text = fs::read_to_string(&f).expect("a source");
            let lines = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with("//"));
            for l in std::iter::once(f.to_str().expect("a name")).chain(lines) {
                for b in l.bytes().chain([b'\n']) {
                    h = (h ^ u128::from(b)).wrapping_mul(0x0000000001000000000000000000013B);
                }
            }
        }
    }
    h
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let out_dir = env::var("OUT_DIR").expect("OUT_DIR set");
    let out_path = Path::new(&out_dir);

    fs::write(
        out_path.join("coset_windows.rs"),
        format!("static COSET_WINDOWS: [[u32; 80]; 20] = {:?};", coset_windows()),
    ).expect("write coset_windows.rs");
    let marked: Vec<u8> = b"SSQ/1 SOURCES OF".iter().copied().chain(sources().to_be_bytes()).collect();
    fs::write(out_path.join("sources.rs"), format!("/// See [`sources_in`].\npub static SOURCES: [u8; 32] = {marked:?};\n")).expect("write sources.rs");
    let generator = find_primitive_t4_for_x3();
    let mut base_exp = [0u16; ORDER];
    let mut log16 = vec![0u16; 65536];
    let mut cur = 1u16;
    for (e, x) in base_exp.iter_mut().enumerate() {
        *x = cur;
        log16[cur as usize] = e as u16;
        cur = mul_t4(cur, generator);
    }
    assert_eq!(cur, 1);
    assert_eq!(log16[0x0100] as usize, LOG_X3_TARGET);
    let exp16: Vec<u16> = (0..EXP_LEN).map(|i| base_exp[i % ORDER]).collect();
    let bytes = |t: &[u16]| t.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<u8>>();
    let (log_bytes, exp_bytes) = (bytes(&log16), bytes(&exp16));
    fs::write(out_path.join("log16.bin"), &log_bytes).expect("write log16.bin");
    fs::write(out_path.join("exp16.bin"), &exp_bytes).expect("write exp16.bin");

    // The logarithms of the limbs of `X_5^(2^16)` and `(X_4 X_5)^(2^16)`.
    let c5_logs = [0x6f04, 0x146f, 0x1000, 0x0100].map(|v: usize| log16[v]);
    let c45_logs = [0xf600, 0x6f04, 0x4010, 0x1000].map(|v: usize| log16[v]);

    // The isomorphism from `F_2[X]/(X^64 + X^4 + X^3 + X + 1)` (`dsig-binfield`'s `GF(2^64)`) to the tower, `X` to the
    // root `0x9b3d015ea4f228d4` (Lean `Dreggference.Evm.KeccakSlabField.alpha`), and its inverse: eight tables of the
    // images of a byte each.
    let mul = |a: u64, b: u64| tower_mul(6, a, b, &mul_t4);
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

    let times: [u16; 16] = std::array::from_fn(|b| mul_t4(1 << b, generator));
    let meta = format!(
        "pub const LOG_X3: usize = {LOG_X3_TARGET};\n\
         pub const LOG_X3_SQ: usize = {};\n\
         pub const EXP16_LEN: usize = {EXP_LEN};\n\
         #[cfg(any(test, all(feature = \"tables-at-start\", target_arch = \"wasm32\")))]\n\
         const GENERATOR_TIMES: [u16; 16] = {times:?};\n\
         const FROB16_C5_LOGS: [usize; 4] = {c5_logs:?};\n\
         const FROB16_C45_LOGS: [usize; 4] = {c45_logs:?};\n",
        2 * LOG_X3_TARGET,
    );
    fs::write(out_path.join("gf16_meta.rs"), meta).expect("write gf16_meta.rs");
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
