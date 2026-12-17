//! Measurements and searches of the sidecar prover, run by the integrator on hbox
//! (`--ignored --nocapture --test-threads=1`).
//!
//! * `measure_circle_p256`: standalone and passkey-linked P-256 ECDSA proof sizes and latencies at
//!   both profiles. Every iteration re-seeds the prover RNG, so the printed proof digest is a
//!   byte-exact reproducibility check across runs, thread counts and builds; `BENCH_ITERS`
//!   (default 9) sets the iteration count; latencies are medians.
//! * `measure_ed25519_batch`: `n` Ed25519 signatures in one sidecar proof over `GF(2^255 - 19)`
//!   (the three real vectors of `circuits/ed25519_vectors.wit`, repeated), for each `n` in
//!   `ED25519_N` (default `1,16,64,256`) and both profiles: prove, verify (with the verifier's
//!   multiplications and Keccak-p permutations under `--features op-count`), proof bytes, `log_deg`.
//! * `measure_secp256k1_batch`: the same for secp256k1 ECDSA key recovery over secp256k1's base
//!   field (EIP-155's example transaction repeated), sizes from `SECP256K1_N`.
//! * `measure_bls12381_aggregate`, `measure_alpenglow_certificate`: BLS12-381 aggregate
//!   verification as a key batch and a pairing proof, at `BLS_N` keys and at the shape of one
//!   Alpenglow certificate; `measure_ecfft_bls381_commit_parts`: the multiplication rate, domain
//!   construction and encoding behind a BLS commitment, with CPU seconds beside wall time.
//! * `ecfft_search_*`: find an elliptic-curve FFT tree over each prime (a Legendre curve
//!   `y^2 = x (x - 1) (x - lambda)`, `lambda = 1 - k^2`, with a point of order `2^K`, `K` from
//!   `ECFFT_TARGET`, default 22: a tree of order `2^22` carries codewords of `2^22` coefficients at
//!   any rate, since larger domains are unions of cosets), print the `EcfftRaw` constant to pin in `src/fields.rs`, and build a `2^20` domain from it.

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

use dsig_sidecar::ecfft::{Found, ecfft_domain, try_lambda};
use dsig_sidecar::field::{MontFp, MontParams};
use dsig_sidecar::fields::{P25519, PBls381, PSecp256k1};
use dsig_sidecar::CircleP256Profile;
use dsig_sidecar::p256::{self, P256Linked};
use dsig_field::keccak::keccak256;
use dsig_field::rng::XofRng;

fn hex32(h: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap();
    }
    out
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn short_digest(bytes: &[u8]) -> String {
    keccak256(bytes)[..8].iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
#[ignore = "measurement"]
fn measure_circle_p256() {
    let qx = hex32("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    let qy = hex32("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    let e = hex32("af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf");
    let r = hex32("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = hex32("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    let masks = [
        0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128,
        0xaaaa_bbbb_cccc_dddd_1111_2222_3333_4444,
        0x5555_6666_7777_8888_9999_0000_eeee_ffff,
    ];
    let ext = b"panzk-passkey-binary-spine-root-bench";
    let iters: usize = std::env::var("BENCH_ITERS").ok().and_then(|s| s.parse().ok()).unwrap_or(9).max(1);
    let seed = [0x42; 32];

    for profile in [CircleP256Profile::Everyday80, CircleP256Profile::Standard128] {
        let mut rng = XofRng::from_seed(seed);
        let _ = p256::prove(&qx, &qy, &e, &r, &s, profile, &mut rng).unwrap();
        let _ = P256Linked::prove(&qx, &qy, &e, &r, &s, &masks, ext, profile, &mut rng).unwrap();
    }

    for profile in [CircleP256Profile::Everyday80, CircleP256Profile::Standard128] {
        let (mut pt, mut vt, mut lpt, mut lvt) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (mut digest, mut ldigest, mut len, mut llen) = (String::new(), String::new(), 0, 0);
        for it in 0..iters {
            let mut rng = XofRng::from_seed(seed);
            let t0 = Instant::now();
            let proof = p256::prove(&qx, &qy, &e, &r, &s, profile, &mut rng).unwrap();
            pt.push(t0.elapsed().as_secs_f64() * 1e3);
            let t1 = Instant::now();
            p256::verify(&qx, &qy, &e, profile, &proof).unwrap();
            vt.push(t1.elapsed().as_secs_f64() * 1e3);
            let bytes = proof.to_bytes();
            let d = short_digest(&bytes);
            assert!(it == 0 || d == digest, "standalone proof bytes differ across identically seeded runs");
            (digest, len) = (d, bytes.len());

            let mut rng = XofRng::from_seed(seed);
            let t0 = Instant::now();
            let (lproof, macs, ch) =
                P256Linked::prove(&qx, &qy, &e, &r, &s, &masks, ext, profile, &mut rng).unwrap();
            lpt.push(t0.elapsed().as_secs_f64() * 1e3);
            let t1 = Instant::now();
            let ch_v = P256Linked::verify(ext, &macs, profile, &lproof).unwrap();
            lvt.push(t1.elapsed().as_secs_f64() * 1e3);
            assert_eq!(ch_v, ch);
            let lbytes = lproof.to_bytes();
            let d = short_digest(&lbytes);
            assert!(it == 0 || d == ldigest, "linked proof bytes differ across identically seeded runs");
            (ldigest, llen) = (d, lbytes.len());
        }
        println!(
            "standalone {:12}: {:7} B ({:5.1} KiB) | prove {:7.2} ms | verify {:6.2} ms | keccak256 {digest}",
            profile.name(),
            len,
            len as f64 / 1024.0,
            median(pt),
            median(vt),
        );
        println!(
            "linked     {:12}: {:7} B ({:5.1} KiB) | prove {:7.2} ms | verify {:6.2} ms | keccak256 {ldigest}",
            profile.name(),
            llen,
            llen as f64 / 1024.0,
            median(lpt),
            median(lvt),
        );
    }
}

/// One batch of `n` copies (the real witnesses repeated) at `profile`: setup, prove, verify, the
/// verifier's multiplications and permutations (with `--features op-count`), proof bytes.
fn run_batch<B: dsig_sidecar::PrimeField, S: dsig_sidecar::Scalar<Base = B>>(
    label: &str,
    new: impl Fn(usize, CircleP256Profile) -> dsig_sidecar::sidecar::Sidecar<B>,
    real: &[Vec<B>],
    n: usize,
    profile: CircleP256Profile,
) {
    let copies: Vec<Vec<B>> = (0..n).map(|i| real[i % real.len()].clone()).collect();
    let t0 = Instant::now();
    let sc = new(n, profile);
    let setup = t0.elapsed().as_secs_f64() * 1e3;
    let mut rng = XofRng::from_seed([0x42; 32]);
    // Warm the domain cache once.
    let _ = sc.prove::<S>(&copies, &mut rng).unwrap();
    let mut rng = XofRng::from_seed([0x42; 32]);
    let t1 = Instant::now();
    let (pubs, proof) = sc.prove::<S>(&copies, &mut rng).unwrap();
    let prove = t1.elapsed().as_secs_f64() * 1e3;
    let _ = dsig_sidecar::op_count::take();
    let t2 = Instant::now();
    sc.verify(&pubs, &proof).unwrap();
    let verify = t2.elapsed().as_secs_f64() * 1e3;
    // Base-field multiplications and Keccak-p permutations of the verifier (zero unless built
    // with `--features op-count`).
    let (muls, perms) = dsig_sidecar::op_count::take();
    let bytes = proof.byte_len(&sc.params);
    println!(
        "{label} sidecar {:12} n={n:5}: log_deg {:2} | setup {setup:9.1} ms | prove {prove:9.1} ms ({:7.2} ms/sig) | verify {verify:8.1} ms ({muls} mul, {perms} perm) | {bytes:9} B ({:7.1} B/sig)",
        profile.name(),
        sc.params.log_deg,
        prove / n as f64,
        bytes as f64 / n as f64,
    );
}

fn batch_sizes(var: &str) -> Vec<usize> {
    std::env::var(var)
        .ok()
        .map(|s| s.split(',').filter_map(|x| x.trim().parse().ok()).collect())
        .unwrap_or_else(|| vec![1, 16, 64, 256])
}

#[test]
#[ignore = "measurement"]
fn measure_ed25519_batch() {
    use dsig_sidecar::ed25519::{batch, parse_witnesses};
    use dsig_sidecar::fields::{Fp25519, Fp25519Ext2};

    let real = parse_witnesses(include_bytes!("../circuits/ed25519_vectors.wit")).unwrap();
    for n in batch_sizes("ED25519_N") {
        run_batch::<Fp25519, Fp25519>("ed25519", |n, p| batch::<Fp25519>(n, p).unwrap(), &real, n, CircleP256Profile::Everyday80);
        run_batch::<Fp25519, Fp25519Ext2>("ed25519", |n, p| batch::<Fp25519Ext2>(n, p).unwrap(), &real, n, CircleP256Profile::Standard128);
    }
}

#[test]
#[ignore = "measurement"]
fn measure_secp256k1_batch() {
    use dsig_sidecar::fields::{FpSecp256k1, FpSecp256k1Ext2};
    use dsig_sidecar::secp256k1::{batch, parse_witnesses};

    let real = parse_witnesses(include_bytes!("../circuits/secp256k1_eip155.wit")).unwrap();
    for n in batch_sizes("SECP256K1_N") {
        run_batch::<FpSecp256k1, FpSecp256k1>("secp256k1", |n, p| batch::<FpSecp256k1>(n, p).unwrap(), &real, n, CircleP256Profile::Everyday80);
        run_batch::<FpSecp256k1, FpSecp256k1Ext2>(
            "secp256k1",
            |n, p| batch::<FpSecp256k1Ext2>(n, p).unwrap(),
            &real,
            n,
            CircleP256Profile::Standard128,
        );
    }
}

/// The process's peak resident set so far (`VmHWM`, Linux), for the BLS measurement's lines.
fn peak_rss() -> String {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM:")).map(|l| l["VmHWM:".len()..].trim().to_string()))
        .unwrap_or_else(|| "n/a".into())
}

/// Prove and verify one (chained) sidecar batch, print its line, return the prove and verify
/// milliseconds and the proof bytes.
fn timed<B: dsig_sidecar::PrimeField, S: dsig_sidecar::Scalar<Base = B>>(
    label: &str,
    sc: &dsig_sidecar::sidecar::Sidecar<B>,
    copies: &[Vec<B>],
    fin: &[B],
) -> (f64, f64, usize) {
    let mut rng = XofRng::from_seed([0x42; 32]);
    let t1 = Instant::now();
    let (pubs, proof) = sc.prove_chained::<S>(copies, fin, &mut rng).unwrap();
    let prove = t1.elapsed().as_secs_f64() * 1e3;
    let t2 = Instant::now();
    sc.verify_chained(&pubs, fin, &proof).unwrap();
    let verify = t2.elapsed().as_secs_f64() * 1e3;
    let bytes = proof.byte_len(&sc.params);
    println!(
        "bls12381 {label:8} {:12} n={:5}: log_deg {:2} | prove {prove:9.1} ms | verify {verify:8.1} ms | {bytes:9} B | peak RSS {}",
        sc.params.profile.name(),
        copies.len(),
        sc.params.log_deg,
        peak_rss(),
    );
    (prove, verify, bytes)
}

/// BLS12-381 aggregate verification (`dsig_sidecar::bls12381`): the key batch at each `n` in
/// `BLS_N` (default `512,1000`; 512 reads `circuits/bls_keys_sepolia.wit`, the Sepolia committee
/// with its participation bits, 1000 reads `circuits/bls_keys_1000.wit`, both written by
/// `lake exe sidecar-emit` and not committed), chained to the last copy's sum; the pairing proof
/// of the Sepolia aggregate; and at 512 both together through `BlsAggregate`, the pairing's `apk`
/// the key chain's end. Prove and verify times, proof bytes, the peak resident set so far.
#[test]
#[ignore = "measurement"]
fn measure_bls12381_aggregate() {
    use dsig_sidecar::bls12381::{BlsAggregate, CHAIN_OUTS, key_batch, pairing, parse_witnesses};
    use dsig_sidecar::fields::{FpBls381, FpBls381Ext2};

    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("circuits");
    let pairing_wit = include_bytes!("../circuits/bls_pairing_sepolia.wit");

    fn run<S: dsig_sidecar::Scalar<Base = FpBls381>>(
        profile: CircleP256Profile,
        dir: &std::path::Path,
        pairing_wit: &[u8],
    ) {
        let psc = pairing::<S>(profile).unwrap();
        let pcopies = parse_witnesses(pairing_wit, psc.circuit.in_size).unwrap();
        timed::<FpBls381, S>("pairing", &psc, &pcopies, &[]);
        for n in batch_sizes("BLS_N") {
            let file = match n {
                512 => "bls_keys_sepolia.wit",
                1000 => "bls_keys_1000.wit",
                _ => {
                    println!("bls12381 keys n={n}: no input vector (512 and 1000 are emitted), skipped");
                    continue;
                }
            };
            let Ok(bytes) = std::fs::read(dir.join(file)) else {
                println!("bls12381 keys n={n}: circuits/{file} is absent (lake exe sidecar-emit writes it), skipped");
                continue;
            };
            let sc = key_batch::<S>(n, profile).unwrap();
            let copies = parse_witnesses(&bytes, sc.circuit.in_size).unwrap();
            assert_eq!(copies.len(), n);
            let fin: Vec<FpBls381> = CHAIN_OUTS.iter().map(|&s| copies[n - 1][s - 1]).collect();
            timed::<FpBls381, S>("keys", &sc, &copies, &fin);
            if n == 512 {
                let agg = BlsAggregate { keys: sc, pairing: pairing::<S>(profile).unwrap() };
                let mut rng = XofRng::from_seed([0x42; 32]);
                let t1 = Instant::now();
                let (public, proof) = agg.prove::<S>(&copies, &pcopies[0], &mut rng).unwrap();
                let prove = t1.elapsed().as_secs_f64() * 1e3;
                let t2 = Instant::now();
                agg.verify(&public, &proof).unwrap();
                let verify = t2.elapsed().as_secs_f64() * 1e3;
                let bytes = proof.keys.byte_len(&agg.keys.params) + proof.pairing.byte_len(&agg.pairing.params);
                println!(
                    "bls12381 both     {:12} n={n:5}: prove {prove:9.1} ms | verify {verify:8.1} ms | {bytes:9} B | peak RSS {}",
                    profile.name(),
                    peak_rss(),
                );
            }
        }
    }

    run::<FpBls381>(CircleP256Profile::Everyday80, &dir, pairing_wit);
    run::<FpBls381Ext2>(CircleP256Profile::Standard128, &dir, pairing_wit);
}

/// One Alpenglow certificate (`Solana.Votor.Certificate`, received by `Votor.receive` with
/// `Consensus.circuitChecks`): each aggregate is one key batch over the whole ranked voter table
/// (one copy per voter, its inclusion bit the certificate's bitmap bit) and one pairing proof of
/// the vote's wire payload (a notarize vote is 43 bytes, a finalize vote 11; `H` is computed by
/// the receiver). A fast certificate carries one aggregate (notarize, 80% of stake), a slow one two
/// (notarize and finalize, 60% each). `ALPENGLOW_N` voters (default 680, the mainnet table of
/// epoch 1117 in `consensus/helius/mainnet/voters-epoch1117.json`), read from the first copies
/// of `circuits/bls_keys_1000.wit` (the cost does not depend on which keys); each aggregate's
/// key batch and pairing are proved twice, the first time with the domains still to build.
#[test]
#[ignore = "measurement"]
fn measure_alpenglow_certificate() {
    use dsig_sidecar::bls12381::{CHAIN_OUTS, key_batch, pairing, parse_witnesses};
    use dsig_sidecar::fields::{FpBls381, FpBls381Ext2};

    fn run<S: dsig_sidecar::Scalar<Base = FpBls381>>(profile: CircleP256Profile, n: usize) {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("circuits");
        let Ok(bytes) = std::fs::read(dir.join("bls_keys_1000.wit")) else {
            println!("alpenglow: circuits/bls_keys_1000.wit is absent (lake exe sidecar-emit writes it), skipped");
            return;
        };
        let sc = key_batch::<S>(n, profile).unwrap();
        let mut copies = parse_witnesses(&bytes, sc.circuit.in_size).unwrap();
        copies.truncate(n);
        let fin: Vec<FpBls381> = CHAIN_OUTS.iter().map(|&s| copies[n - 1][s - 1]).collect();
        let psc = pairing::<S>(profile).unwrap();
        let pcopies = parse_witnesses(include_bytes!("../circuits/bls_pairing_sepolia.wit"), psc.circuit.in_size).unwrap();
        let mut agg = (0.0, 0.0, 0);
        for round in ["cold", "warm"] {
            let k = timed::<FpBls381, S>("keys", &sc, &copies, &fin);
            let p = timed::<FpBls381, S>("pairing", &psc, &pcopies, &[]);
            agg = (k.0 + p.0, k.1 + p.1, k.2 + p.2);
            println!(
                "alpenglow aggregate {round} {:12} n={n}: prove {:9.1} ms | verify {:8.1} ms | {:9} B",
                profile.name(),
                agg.0,
                agg.1,
                agg.2
            );
        }
        println!(
            "alpenglow certificate {:12} n={n}: fast (1 aggregate) prove {:.1} ms, verify {:.1} ms, {} B | slow (2 aggregates) prove {:.1} ms, verify {:.1} ms, {} B",
            profile.name(),
            agg.0,
            agg.1,
            agg.2,
            2.0 * agg.0,
            2.0 * agg.1,
            2 * agg.2
        );
    }

    let n: usize = std::env::var("ALPENGLOW_N").ok().and_then(|s| s.parse().ok()).unwrap_or(680);
    run::<FpBls381>(CircleP256Profile::Everyday80, n);
    run::<FpBls381Ext2>(CircleP256Profile::Standard128, n);
}

/// CPU seconds of `/proc/<which>/stat` (`self` for the process, `thread-self` for this thread):
/// user plus system, at the kernel's 100 ticks per second (Linux; 0 elsewhere).
fn cpu_s(which: &str) -> f64 {
    std::fs::read_to_string(format!("/proc/{which}/stat"))
        .ok()
        .and_then(|s| {
            let rest = &s[s.rfind(')')? + 2..];
            let f: Vec<u64> = rest.split(' ').skip(11).take(2).filter_map(|x| x.parse().ok()).collect();
            Some((f.first()? + f.get(1)?) as f64 / 100.0)
        })
        .unwrap_or(0.0)
}

/// The parts of a BLS12-381 batch commitment at domain size `2^ECFFT_LOG` (default 24, the
/// domain of `log_deg = 20` at rate `1/16`): the base-field multiplication rate on one thread,
/// the elliptic-curve FFT domain's construction (its phases with `SIDECAR_TRACE`), and the
/// encoding of `2^(ECFFT_LOG - 4)` coefficients on it.
#[test]
#[ignore = "measurement"]
fn measure_ecfft_bls381_commit_parts() {
    use dsig_sidecar::PrimeField;
    use dsig_sidecar::fields::FpBls381;
    let m: usize = std::env::var("ECFFT_LOG").ok().and_then(|s| s.parse().ok()).unwrap_or(24);
    let mut rng = XofRng::from_seed([0x5e; 32]);
    let a: Vec<FpBls381> = (0..1 << 12).map(|_| <FpBls381 as PrimeField>::sample_rng(&mut rng)).collect();
    let mut acc = a.clone();
    let rounds = 4096;
    let (t, c) = (Instant::now(), cpu_s("thread-self"));
    for _ in 0..rounds {
        for (x, y) in acc.iter_mut().zip(&a) {
            *x *= *y;
        }
    }
    let per = 1e9 / (rounds * a.len()) as f64;
    println!(
        "bls381 mul: {:.1} ns wall, {:.1} ns CPU per independent multiplication on one thread ({:?})",
        t.elapsed().as_secs_f64() * per,
        (cpu_s("thread-self") - c) * per,
        acc[0] == a[0]
    );
    let (t, c) = (Instant::now(), cpu_s("self"));
    let dom = ecfft_domain(&FpBls381::ecfft_params(), m);
    println!(
        "bls381 ecfft domain 2^{m}: {:.1} ms wall, {:.1} s CPU | peak RSS {}",
        t.elapsed().as_secs_f64() * 1e3,
        cpu_s("self") - c,
        peak_rss()
    );
    let coeffs: Vec<FpBls381> = (0..1usize << (m - 4)).map(|_| <FpBls381 as PrimeField>::sample_rng(&mut rng)).collect();
    for _ in 0..2 {
        let (t, c) = (Instant::now(), cpu_s("self"));
        let code = dom.fft_base(&coeffs);
        println!(
            "bls381 encode 2^{} -> 2^{m}: {:.1} ms wall, {:.1} s CPU ({} points) | peak RSS {}",
            m - 4,
            t.elapsed().as_secs_f64() * 1e3,
            cpu_s("self") - c,
            code.len(),
            peak_rss()
        );
    }
}

fn limbs<const N: usize>(name: &str, l: [u64; N]) -> String {
    let parts: Vec<String> = l.iter().map(|x| format!("0x{x:016x}")).collect();
    format!("        {name}: [{}],\n", parts.join(", "))
}

fn search<const N: usize, P: MontParams<N>>() {
    let target: usize = std::env::var("ECFFT_TARGET").ok().and_then(|s| s.parse().ok()).unwrap_or(22);
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let t0 = Instant::now();
    let done = AtomicBool::new(false);
    let tried = AtomicU64::new(0);
    let found: Mutex<Option<Found<N, P>>> = Mutex::new(None);
    std::thread::scope(|sc| {
        for w in 0..threads {
            let (done, tried, found) = (&done, &tried, &found);
            sc.spawn(move || {
                let mut k = 2 + w as u64;
                while !done.load(Ordering::Relaxed) {
                    // `lambda = 1 - k^2` makes `1 - lambda` a square, so the 2-torsion point
                    // `(1, 0)` is halvable on every curve tried (`1 - 0` is a square too).
                    let kk = MontFp::<N, P>::from_u64_const(k);
                    if let Some(f) = try_lambda(MontFp::<N, P>::ONE - kk * kk, target) {
                        let mut slot = found.lock().unwrap();
                        let better = slot.is_none();
                        if better {
                            *slot = Some(f);
                        }
                        done.store(true, Ordering::Relaxed);
                    }
                    let n = tried.fetch_add(1, Ordering::Relaxed) + 1;
                    if n % 1_000_000 == 0 {
                        eprintln!("{}: {n} curves tried, {:.1} s", P::NAME, t0.elapsed().as_secs_f64());
                    }
                    k += threads as u64;
                }
            });
        }
    });
    let f = found.into_inner().unwrap().expect("the search ends only on a find");
    let p = &f.params;
    println!(
        "// {}: lambda = {:?}; a point of order 2^{target} after {} curves on {threads} threads in {:.1} s",
        P::NAME,
        f.lambda,
        tried.load(Ordering::Relaxed),
        t0.elapsed().as_secs_f64()
    );
    let mut out = format!("    const ECFFT: Option<EcfftRaw<{N}>> = Some(EcfftRaw {{\n");
    out += &limbs("a2", p.curve.a2.to_canonical());
    out += &limbs("a4", p.curve.a4.to_canonical());
    out += &limbs("a6", p.curve.a6.to_canonical());
    out += &limbs("gx", p.g.0.to_canonical());
    out += &limbs("gy", p.g.1.to_canonical());
    out += &limbs("px", p.p.0.to_canonical());
    out += &limbs("py", p.p.1.to_canonical());
    out += &format!("        log_order: {target},\n    }});");
    println!("{out}");
    let t1 = Instant::now();
    let dom = ecfft_domain(p, target.min(20));
    println!("// domain 2^{} built and checked in {:.2} s", dom.log_size, t1.elapsed().as_secs_f64());
}

#[test]
#[ignore = "one-off search"]
fn ecfft_search_25519() {
    search::<4, P25519>();
}

#[test]
#[ignore = "one-off search"]
fn ecfft_search_secp256k1() {
    search::<4, PSecp256k1>();
}

#[test]
#[ignore = "one-off search"]
fn ecfft_search_bls381() {
    search::<6, PBls381>();
}
