//! Release benchmark of the batched Keccak GKR alone (no commitment), and of the challenge
//! field's arithmetic.
//!
//! `cargo run --release -p dsig-keccak-gkr --example gkr_bench -- [variant] [log2 instances...] [reps]`
//! with `variant` one of `keccak24`, `checkpointed`, `turboshake12` (default `keccak24 12 14 17 3`).
//! Thread count from `DSIG_THREADS`. `gkr_bench field` times the field instead, and
//! `gkr_bench committed [e80|classical|qrom] [log2 instances, or a count above 40...] [reps]` the whole committed proof of
//! `Keccak24` ([`prove_committed`]: trace, commitment of `Input || Output`, GKR, `BinPcs` opening).
//!
//! The test binary (`cargo test --example gkr_bench`, as the integrator builds it) takes the same
//! words in `GKR_BENCH`.
//!
//! Prints, per size, the minimum over `reps` runs of the prover and verifier times, permutations
//! per second, and the proof bytes.

use std::hint::black_box;
use std::time::Instant;

use dsig_binfield::{BinExt, BinTarget, BinTranscript, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::{State, Variant, WORDS_PER_STATE, instance_blocks, prove, prove_committed, verify, verify_committed_with_target};

fn states(count: usize, seed: u64) -> Vec<State> {
    let mut rng = SplitMix64::new(seed);
    (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect()
}

fn ext(rng: &mut SplitMix64) -> BinExt {
    let mut b = [0u8; 40];
    rng.fill(&mut b);
    BinExt::from_bytes(&b)
}

fn field() {
    const N: usize = 1 << 12;
    const REPS: usize = 2000;
    let mut rng = SplitMix64::new(7);
    let a: Vec<BinExt> = (0..N).map(|_| ext(&mut rng)).collect();
    let b: Vec<BinExt> = (0..N).map(|_| ext(&mut rng)).collect();
    let g: Vec<GF2_64> = (0..N).map(|_| GF2_64(rng.next_u64())).collect();
    let mut out = vec![BinExt::ZERO; N];
    let time = |label: &str, ops: usize, f: &mut dyn FnMut()| {
        let mut best = f64::MAX;
        for _ in 0..5 {
            let t = Instant::now();
            for _ in 0..REPS {
                f();
            }
            best = best.min(t.elapsed().as_secs_f64());
        }
        println!("field {label:<28} {:8.2} ns/op", best * 1e9 / (REPS * ops) as f64);
    };
    // Independent products, each reduced (throughput of a reduced multiplication).
    time("mul (reduced, independent)", N, &mut || {
        dsig_binfield::ext::mul_slice(black_box(&a), black_box(&b), &mut out);
    });
    // A dot product: products accumulated unreduced, one reduction at the end.
    time("dot (lazy reduction)", N, &mut || {
        black_box(dsig_binfield::ext::dot(black_box(&a), black_box(&b)));
    });
    time("dot_gf64 (E x GF(2^64))", N, &mut || {
        black_box(dsig_binfield::ext::dot_gf64(black_box(&a), black_box(&g)));
    });
    // A dependent chain: latency of one reduced multiplication.
    time("mul (latency chain)", N, &mut || {
        let mut x = a[0];
        for y in &b {
            x = x * *y;
        }
        black_box(x);
    });
    time("xor (accumulate)", N, &mut || {
        let mut x = BinExt::ZERO;
        for y in black_box(&a) {
            x ^= *y;
        }
        black_box(x);
    });
}

/// The whole committed proof of `Keccak24` at `target`, of `2^n` permutations for each size
/// `n <= 40` and of `n` permutations for a larger one (its GKR blocks: [`instance_blocks`]).
fn committed(target: BinTarget, sizes: &[usize], reps: usize) {
    println!("committed Keccak24, {target:?}, threads {}, reps {reps} (min)", dsig_field::par::threads());
    for &n in sizes {
        let count = if n <= 40 { 1usize << n } else { n };
        let inputs = states(count, count as u64);
        let (mut prove_s, mut verify_s, mut bytes) = (f64::MAX, f64::MAX, 0);
        for _ in 0..reps {
            let t = Instant::now();
            let (_, proof) = prove_committed(Variant::Keccak24, &inputs, target, dsig_binfield::Destination::Offchain, &mut BinTranscript::new(b"gkr-bench")).expect("prove");
            prove_s = prove_s.min(t.elapsed().as_secs_f64());
            bytes = proof.to_bytes().len();
            let t = Instant::now();
            verify_committed_with_target(Variant::Keccak24, count, target, dsig_binfield::Destination::Offchain, &proof.commitment, &proof, &mut BinTranscript::new(b"gkr-bench"))
                .expect("verifies");
            verify_s = verify_s.min(t.elapsed().as_secs_f64());
        }
        println!(
            "{count} perms (blocks {:?}): prove {:9.2} ms ({:10.0} perm/s, {:7.2} us/perm), verify {:7.2} ms, proof {bytes} B, committed {} bits/perm",
            instance_blocks(count).iter().map(|&(_, v)| v).collect::<Vec<_>>(),
            prove_s * 1e3,
            count as f64 / prove_s,
            prove_s * 1e6 / count as f64,
            verify_s * 1e3,
            2 * 64 * WORDS_PER_STATE,
        );
    }
}

fn main() {
    run(std::env::args().skip(1).collect());
}

#[test]
fn from_env() {
    if let Ok(words) = std::env::var("GKR_BENCH") {
        run(words.split_whitespace().map(String::from).collect());
    }
}

fn run(args: Vec<String>) {
    if args.first().map(String::as_str) == Some("field") {
        field();
        return;
    }
    if args.first().map(String::as_str) == Some("committed") {
        let target = match args.get(1).map(String::as_str) {
            Some("qrom") => BinTarget::Qrom128,
            Some("classical") => BinTarget::Classical128,
            _ => BinTarget::Everyday80,
        };
        let nums: Vec<usize> = args.iter().skip(2).map(|s| s.parse().expect("integer")).collect();
        let (logs, reps) = match nums.len() {
            0 => (vec![12, 14, 17], 3),
            1 => (nums.clone(), 3),
            n => (nums[..n - 1].to_vec(), nums[n - 1]),
        };
        committed(target, &logs, reps);
        return;
    }
    let variant = match args.first().map(String::as_str) {
        None | Some("keccak24") => Variant::Keccak24,
        Some("checkpointed") => Variant::Keccak24Checkpointed,
        Some("turboshake12") => Variant::TurboShake12,
        Some(v) => panic!("unknown variant {v}"),
    };
    let nums: Vec<usize> = args.iter().skip(1).map(|s| s.parse().expect("integer")).collect();
    let (logs, reps) = match nums.len() {
        0 => (vec![12, 14, 17], 3),
        1 => (nums.clone(), 3),
        n => (nums[..n - 1].to_vec(), nums[n - 1]),
    };
    let threads = dsig_field::par::threads();
    println!("variant {variant:?}, threads {threads}, reps {reps} (min)");
    for log in logs {
        let count = 1usize << log;
        let inputs = states(count, log as u64);
        let (mut prove_s, mut verify_s) = (f64::MAX, f64::MAX);
        let mut bytes = 0;
        for _ in 0..reps {
            let t = Instant::now();
            let (_, proof) = prove(variant, b"bench", &inputs, &mut BinTranscript::new(b"gkr-bench"));
            prove_s = prove_s.min(t.elapsed().as_secs_f64());
            bytes = proof.proof_size_bytes();
            let t = Instant::now();
            let claims = verify(variant, count, b"bench", &proof, &mut BinTranscript::new(b"gkr-bench")).expect("verifies");
            verify_s = verify_s.min(t.elapsed().as_secs_f64());
            black_box(claims);
        }
        println!(
            "2^{log:<2} perms: prove {:9.2} ms ({:10.0} perm/s, {:7.2} us/perm), verify {:7.2} ms, proof {bytes} B",
            prove_s * 1e3,
            count as f64 / prove_s,
            prove_s * 1e6 / count as f64,
            verify_s * 1e3,
        );
    }
}
