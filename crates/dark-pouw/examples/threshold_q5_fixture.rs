// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Test dealer for the settled Q5 threshold service.
//!
//! It draws the three pair keys itself, so it can form the full key `S` and encrypt a chosen input. That
//! is exactly what no deployed process may do: use it for tests and measurements only. It writes a
//! registered `PTQ1_0` weight, the pair keys by custodian, one job with its honest product, and the
//! expected cleartext `X W`.
//!
//! ```sh
//! threshold_q5_fixture OUT_DIR ROWS K N [SEED]
//! ```

use dark_pouw::bonsai_ternary_pouw::{lift_quotient, IntWeight, D_LWE5, H5, Q5};
use dark_pouw::coheld5::fp::key_component;
use dark_pouw::par::par_map;
use dark_pouw::threshold_decrypt::ThresholdDecryptParams;
use dark_pouw::threshold_service::{encode_weight_file, Q5Job, Q5Product};
use dark_pouw::vulkan_miner::Ptq1Weight;
use dark_pouw::xof::Digest;

pub const DELTA_BITS: u32 = 18;
pub const M_BIAS: u64 = 500_000;

struct SplitMix(u64);

impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn digest(&mut self) -> Digest {
        let mut out = [0u8; 32];
        for chunk in out.chunks_mut(8) {
            chunk.copy_from_slice(&self.next().to_le_bytes());
        }
        out
    }

    /// Uniform in `[-bound, bound]`.
    fn centered(&mut self, bound: u64) -> i64 {
        (self.next() % (2 * bound + 1)) as i64 - bound as i64
    }
}

fn center(v: i128) -> i64 {
    let r = v.rem_euclid(Q5 as i128);
    (if r > H5 as i128 { r - Q5 as i128 } else { r }) as i64
}

/// `rows x cols` product of a row-major `rows x inner` matrix with a row-major `inner x cols` one.
fn matmul<T: Copy + Into<i64> + Sync>(a: &[i64], rows: usize, inner: usize, b: &[T], cols: usize) -> Vec<i128> {
    par_map(rows, |row| {
        let mut acc = vec![0i128; cols];
        for (i, &x) in a[row * inner..(row + 1) * inner].iter().enumerate() {
            for (dst, &y) in acc.iter_mut().zip(&b[i * cols..(i + 1) * cols]) {
                *dst += x as i128 * y.into() as i128;
            }
        }
        acc
    })
    .concat()
}

/// The registered weight and all three pair keys.
pub struct Dealer {
    pub key_id: Digest,
    /// `pair_keys[i][j]` is the key custodians `i` and `j` share; the diagonal is zero.
    pub pair_keys: [[Digest; 3]; 3],
    pub weight: IntWeight,
    pub weight_file: Vec<u8>,
    /// The full key `S` (`D_LWE5 x k`).
    secret: Vec<i8>,
}

pub struct Batch {
    pub job: Q5Job,
    pub product: Q5Product,
    /// The cleartext `X W` (`rows x n`).
    pub expected: Vec<i64>,
}

impl Dealer {
    /// A dense ternary `k x n` weight with one scale per 128-row group, as `PTQ1_0` stores it.
    pub fn new(k: usize, n: usize, seed: u64) -> Self {
        let mut rng = SplitMix(seed);
        let key_id = rng.digest();
        let mut pair_keys = [[[0u8; 32]; 3]; 3];
        for (i, j) in [(0, 1), (0, 2), (1, 2)] {
            pair_keys[i][j] = rng.digest();
            pair_keys[j][i] = pair_keys[i][j];
        }
        let codes: Vec<i8> = (0..n * k).map(|_| (rng.next() % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * (k / 128)).map(|_| 0.25 + (rng.next() % 96) as f32 / 64.0).collect();
        let weight = IntWeight::from_ternary("threshold-fixture", &codes, &scales, n, k, 4);
        let packed = Ptq1Weight::from_int_weight(&weight.w, k, n).expect("ternary groups share one scale");
        let mut secret = vec![0i8; D_LWE5 * k];
        for (i, j) in [(0, 1), (0, 2), (1, 2)] {
            for owner in [i, j] {
                for (dst, c) in secret.iter_mut().zip(key_component(&pair_keys[i][j], owner, &key_id, k)) {
                    *dst += c;
                }
            }
        }
        Self { key_id, pair_keys, weight_file: encode_weight_file(&packed), weight, secret }
    }

    /// Encrypt a random `rows x k` input as `B_c = A S + Delta X + E` and multiply it as the miner does.
    pub fn encrypt(&self, rows: usize, seed: u64, job: Digest, nonce: Digest) -> Batch {
        let (k, n) = (self.weight.k, self.weight.n);
        let params = ThresholdDecryptParams::q5(DELTA_BITS, M_BIAS).expect("fixture scale");
        let mut rng = SplitMix(seed);
        let a_pub: Vec<i64> = (0..rows * D_LWE5).map(|_| rng.centered(H5)).collect();
        let x: Vec<i64> = (0..rows * k).map(|_| rng.centered(8)).collect();
        let e: Vec<i64> = (0..rows * k).map(|_| rng.centered(2)).collect();
        let mask = matmul(&a_pub, rows, D_LWE5, &self.secret, k);
        let bc: Vec<i64> = (0..rows * k).map(|i| center(mask[i] + ((x[i] as i128) << DELTA_BITS) + e[i] as i128)).collect();
        let y: Vec<i64> = matmul(&bc, rows, k, &self.weight.w, n).into_iter().map(center).collect();
        let z = lift_quotient(&bc, rows, &self.weight, &y);
        let expected: Vec<i64> = matmul(&x, rows, k, &self.weight.w, n).into_iter().map(|v| v as i64).collect();
        let noise = matmul(&e, rows, k, &self.weight.w, n);
        assert!(noise.iter().all(|v| v.unsigned_abs() <= params.max_exact_noise() as u128), "noise within a quarter of the scale");
        assert!(expected.iter().all(|&m| (params.msg_min()..=params.msg_max()).contains(&m)), "message within the window");
        Batch {
            job: Q5Job { job, key_id: self.key_id, nonce, rows, k, n, delta_bits: DELTA_BITS, m_bias: M_BIAS, a_pub, bc },
            product: Q5Product { y, z },
            expected,
        }
    }
}

#[allow(dead_code)]
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: threshold_q5_fixture OUT_DIR ROWS K N [SEED]";
    let number = |i: usize| -> usize { args.get(i).and_then(|v| v.parse().ok()).expect(usage) };
    let out = std::path::PathBuf::from(args.get(1).expect(usage));
    let (rows, k, n) = (number(2), number(3), number(4));
    let seed = args.get(5).map_or(0x5120_1740, |v| v.parse().expect(usage));
    let dealer = Dealer::new(k, n, seed);
    let batch = dealer.encrypt(rows, seed ^ 0xB0A5, [3; 32], [1; 32]);
    let write = |name: &str, bytes: Vec<u8>| std::fs::write(out.join(name), bytes).expect("write fixture file");
    write("weights.q5w", dealer.weight_file.clone());
    write("job.q5j", batch.job.encode().expect("job encodes"));
    write("product.q5p", batch.product.encode().expect("product encodes"));
    write("expected.json", serde_json::to_vec(&batch.expected).unwrap());
    write("key_id.json", serde_json::to_vec(&dealer.key_id).unwrap());
    write("pair_keys.json", serde_json::to_vec(&dealer.pair_keys).unwrap());
}
