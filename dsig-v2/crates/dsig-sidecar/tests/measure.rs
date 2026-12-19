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
//!   verification as an epoch's key batch (once per key table) and a certificate's batch and
//!   pairing proof on the epoch's table, at `BLS_N` keys and at the shape of one Alpenglow
//!   certificate; `measure_ecfft_bls381_commit_parts`: the multiplication rate, domain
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
    // The first proof also builds the domain cache (cold); the timed one reuses it (warm).
    let t0 = Instant::now();
    let _ = sc.prove::<S>(&copies, &mut rng).unwrap();
    let cold = t0.elapsed().as_secs_f64() * 1e3;
    let mut rng = XofRng::from_seed([0x42; 32]);
    let t1 = Instant::now();
    let (pubs, proof) = sc.prove::<S>(&copies, &mut rng).unwrap();
    let prove = t1.elapsed().as_secs_f64() * 1e3;
    let _ = dsig_sidecar::op_count::take();
    let _ = dsig_sidecar::op_count::take_split();
    let t2 = Instant::now();
    sc.verify(&pubs, &proof).unwrap();
    let verify = t2.elapsed().as_secs_f64() * 1e3;
    // Base-field multiplications and Keccak-p permutations of the verifier (zero unless built
    // with `--features op-count`).
    let (muls, perms) = dsig_sidecar::op_count::take();
    print_split(label, n, &dsig_sidecar::op_count::take_split(), &proof);
    let bytes = proof.byte_len(&sc);
    // The commitment, GKR and opening bytes (a table opening's are left out), for comparing builds.
    let mut wire = proof.commitment.root.clone();
    wire.extend(proof.gkr.to_bytes());
    wire.extend(proof.basefold.to_bytes(&sc.params));
    println!(
        "{label} sidecar {:12} n={n:5}: log_deg {:2} | setup {setup:9.1} ms | prove cold {cold:9.1} ms, warm {prove:9.1} ms ({:7.2} ms/sig) | verify {verify:8.1} ms ({muls} mul, {perms} perm) | {bytes:9} B ({:7.1} B/sig) | keccak256 {} | peak RSS {}",
        profile.name(),
        sc.params.log_deg,
        prove / n as f64,
        bytes as f64 / n as f64,
        short_digest(&wire),
        peak_rss(),
    );
}

/// The verifier's work by purpose ([`dsig_sidecar::op_count::take_split`], all zero without
/// `--features op-count`): multiplications, Keccak-p[1600, 12] permutations and challenges drawn
/// per region, each marked `pub` when its products read only the circuit, the public input and the
/// challenges; then the field elements the verifier reads from the proof, by part. One line each,
/// prefixed `split`, for a log to keep.
fn print_split<S: dsig_sidecar::Scalar>(
    label: &str,
    n: usize,
    split: &[(dsig_sidecar::op_count::Purpose, dsig_sidecar::op_count::Counts)],
    proof: &dsig_sidecar::sidecar::SidecarProof<S>,
) {
    if !print_counts(label, n, split) {
        return;
    }
    print_elements(label, n, proof);
}

/// The per-purpose lines of [`print_split`]; false when nothing was counted (no `op-count`).
fn print_counts(label: &str, n: usize, split: &[(dsig_sidecar::op_count::Purpose, dsig_sidecar::op_count::Counts)]) -> bool {
    if split.iter().all(|(_, c)| c.muls == 0 && c.perms == 0) {
        return false;
    }
    let (mut pm, mut qm, mut perms, mut ch) = (0u64, 0u64, 0u64, 0u64);
    for (p, c) in split {
        println!(
            "split {label} n={n} | {:13} | {:3} | mul {:9} | perm {:6} | challenges {:5}",
            p.name(),
            if p.public_only() { "pub" } else { "prf" },
            c.muls,
            c.perms,
            c.challenges
        );
        if p.public_only() { pm += c.muls } else { qm += c.muls }
        perms += c.perms;
        ch += c.challenges;
    }
    println!("split {label} n={n} | total | mul {} (pub {pm}, prf {qm}) | perm {perms} | challenges {ch}", pm + qm);
    true
}

/// The field elements a proof's verifier reads, by part, and the `VerifierArith` shape.
fn print_elements<S: dsig_sidecar::Scalar>(label: &str, n: usize, proof: &dsig_sidecar::sidecar::SidecarProof<S>) {
    let phase = |ph: &dsig_sidecar::quad_gkr::PhaseSumcheckProof<S>| 2 * ph.deg2_rounds.len() + ph.last_cubic.is_some() as usize;
    let gkr: usize = proof.gkr.layers.iter().map(|l| 4 + phase(&l.phase1) + phase(&l.phase2)).sum();
    let bf = &proof.basefold;
    let rounds_sc: usize = bf.rounds.iter().map(|r| 2 * r.sumcheck.len()).sum();
    let rounds_open: usize = bf.rounds.iter().map(|r| r.opened.len()).sum();
    let digests: usize = bf.merkle_siblings.len() + bf.rounds.iter().map(|r| r.merkle_siblings.len()).sum::<usize>();
    println!(
        "split {label} n={n} | proof elements | gkr {gkr} ({} layers) | fold sumcheck {} | mask claim 1 | round sumchecks {rounds_sc} | final poly {} | opened fibers {} | opened r {} | round fibers {rounds_open} | total {} | digest bytes {digests} | salt bytes {}",
        proof.gkr.layers.len(),
        2 * bf.fold_sumcheck.len(),
        bf.final_poly.len(),
        bf.opened_fibers.len(),
        bf.opened_r.len(),
        gkr + 2 * bf.fold_sumcheck.len() + 1 + rounds_sc + bf.final_poly.len() + bf.opened_fibers.len() + bf.opened_r.len() + rounds_open,
        bf.opened_salts.len(),
    );
    // The shape `Dsig.Sidecar.VerifierArith.circuit` is emitted for: rounds a phase and whether the
    // last round is cubic, layer by layer; the opening's `fold0` rounds, later rounds, final length.
    let layers: Vec<String> =
        proof.gkr.layers.iter().map(|l| format!("{}{}", l.phase1.deg2_rounds.len(), if l.phase1.last_cubic.is_some() { "c" } else { "" })).collect();
    println!(
        "split {label} n={n} | arith shape | layers {} | fold0 {} | rounds {} | final {}",
        layers.join(","),
        bf.fold_sumcheck.len(),
        bf.rounds.iter().map(|r| r.sumcheck.len()).sum::<usize>(),
        bf.final_poly.len(),
    );
}

/// The batch rate a measurement proves at: `SIDECAR_RATE` (`4`, `8` or `16`), or the off-chain rate
/// (`1/4`, `Destination::Offchain`) when it is unset.
fn env_rate() -> (dsig_sidecar::BatchRate, usize) {
    use dsig_sidecar::{BatchRate, Destination};
    match std::env::var("SIDECAR_RATE") {
        Ok(r) => {
            let inv: usize = r.parse().expect("SIDECAR_RATE");
            (BatchRate::from_inverse(inv).expect("SIDECAR_RATE is 4, 8 or 16"), inv)
        }
        Err(_) => (BatchRate::for_destination(Destination::Offchain), 4),
    }
}

fn batch_sizes(var: &str) -> Vec<usize> {
    std::env::var(var)
        .ok()
        .map(|s| s.split(',').filter_map(|x| x.trim().parse().ok()).collect())
        .unwrap_or_else(|| vec![1, 16, 64, 256])
}

/// Ed25519 batches (`ED25519_N`, both profiles, or `ED25519_PROFILE` = `everyday80` |
/// `standard128` for one profile per process, so the peak resident set is that profile's), at the
/// batch opening's rate `SIDECAR_RATE` (`4`, `8` or `16`; unset, off chain's `1/4`). The witnesses are
/// `ed25519_vectors.wit` repeated, or with `ED25519_SLOT=<slot>` the signatures of a captured
/// mainnet slot (`consensus/solcap/mainnet/block-<slot>.wire`, each vector computed by
/// `ed25519::witness`), `ED25519_N` defaulting to all of them. `ED25519_LINKED=1` proves in
/// linked mode instead: `A_enc`, `R_enc`
/// and `k` (the circuit's `linkRange`) tied to the binary side by the parity link, `S` pinned.
#[test]
#[ignore = "measurement"]
fn measure_ed25519_batch() {
    use dsig_sidecar::ed25519::{self, ED25519_QCIR, parse_witnesses};
    use dsig_sidecar::fields::{Fp25519, Fp25519Ext2};
    use dsig_sidecar::basefold::BatchRate;
    use dsig_sidecar::sidecar::{Opening, Sidecar};

    let (label, real) = match std::env::var("ED25519_SLOT") {
        Ok(slot) => {
            let path = format!("{}/../../../consensus/solcap/mainnet/block-{slot}.wire", env!("CARGO_MANIFEST_DIR"));
            let wire = std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
            let sigs = ed25519::wire_signatures(&wire).unwrap_or_else(|| panic!("{path}: not an SVMWIRE1 block"));
            (format!("ed25519 slot {slot}"), sigs.iter().map(|(key, sig, msg)| ed25519::witness(key, sig, msg)).collect())
        }
        Err(_) => ("ed25519".to_string(), parse_witnesses(include_bytes!("../circuits/ed25519_vectors.wit")).unwrap()),
    };
    let sizes = if std::env::var("ED25519_SLOT").is_ok() && std::env::var("ED25519_N").is_err() {
        vec![real.len()]
    } else {
        batch_sizes("ED25519_N")
    };
    let (rate, inv) = env_rate();
    let label = format!("{label} rate 1/{inv}");
    let only = std::env::var("ED25519_PROFILE").ok();
    let linked = std::env::var("ED25519_LINKED").is_ok_and(|v| v == "1");

    fn linked_run<S: dsig_sidecar::Scalar<Base = Fp25519>>(label: &str, real: &[Vec<Fp25519>], n: usize, profile: CircleP256Profile, rate: BatchRate) {
        let copies: Vec<Vec<Fp25519>> = (0..n).map(|i| real[i % real.len()].clone()).collect();
        let sc = Sidecar::new_linked::<S>(ED25519_QCIR, n, profile, Opening::Batch(rate)).unwrap();
        let run = || {
            let mut rng = XofRng::from_seed([0x42; 32]);
            let t = Instant::now();
            let p2 = sc.commit_linked::<S>(&copies, &[], &mut rng).unwrap().draw_phase2(b"binary root").unwrap();
            let (macs, pubs) = (p2.macs().to_vec(), p2.public_bits().to_vec());
            let proof = p2.finish().unwrap();
            (t.elapsed().as_secs_f64() * 1e3, macs, pubs, proof)
        };
        let (cold, ..) = run();
        let (warm, macs, pubs, proof) = run();
        let t = Instant::now();
        sc.verify_linked(&pubs, b"binary root", &macs, &proof).unwrap();
        let verify = t.elapsed().as_secs_f64() * 1e3;
        let bytes = sc.linked_proof_bytes(&proof).len();
        println!(
            "{label} linked {:12} n={n:5}: log_deg {:2} | prove cold {cold:9.1} ms, warm {warm:9.1} ms ({:7.2} ms/sig) | verify {verify:8.1} ms | {bytes:9} B ({:7.1} B/sig) | peak RSS {}",
            profile.name(),
            sc.params.log_deg,
            warm / n as f64,
            bytes as f64 / n as f64,
            peak_rss(),
        );
    }

    for n in sizes {
        if only.as_deref() != Some("standard128") {
            if linked {
                linked_run::<Fp25519>(&label, &real, n, CircleP256Profile::Everyday80, rate);
            } else {
                run_batch::<Fp25519, Fp25519>(&label, |n, p| Sidecar::new::<Fp25519>(ED25519_QCIR, n, p, rate).unwrap(), &real, n, CircleP256Profile::Everyday80);
            }
        }
        if only.as_deref() != Some("everyday80") {
            if linked {
                linked_run::<Fp25519Ext2>(&label, &real, n, CircleP256Profile::Standard128, rate);
            } else {
                run_batch::<Fp25519, Fp25519Ext2>(&label, |n, p| Sidecar::new::<Fp25519Ext2>(ED25519_QCIR, n, p, rate).unwrap(), &real, n, CircleP256Profile::Standard128);
            }
        }
    }
}

#[test]
#[ignore = "measurement"]
fn measure_secp256k1_batch() {
    use dsig_sidecar::fields::{FpSecp256k1, FpSecp256k1Ext2};
    use dsig_sidecar::secp256k1::{batch, parse_witnesses};

    let real = parse_witnesses(include_bytes!("../circuits/secp256k1_eip155.wit")).unwrap();
    for n in batch_sizes("SECP256K1_N") {
        run_batch::<FpSecp256k1, FpSecp256k1>("secp256k1", |n, p| batch::<FpSecp256k1>(n, p, env_rate().0).unwrap(), &real, n, CircleP256Profile::Everyday80);
        run_batch::<FpSecp256k1, FpSecp256k1Ext2>(
            "secp256k1",
            |n, p| batch::<FpSecp256k1Ext2>(n, p, env_rate().0).unwrap(),
            &real,
            n,
            CircleP256Profile::Standard128,
        );
    }
}

/// `n` secp256k1 copies in linked mode (`SECP256K1_N`, both profiles): every copy's 1,281 public
/// bits tied to the binary side by the parity link (`dsig_sidecar::parity_link`, `2^(7 + k)`
/// positions). Prove (commit, MACs and `V_aux`, GKR and link, openings; cold, then warm) and
/// verify times, proof bytes, peak RSS.
#[test]
#[ignore = "measurement"]
fn measure_secp256k1_linked() {
    use dsig_sidecar::fields::{FpSecp256k1, FpSecp256k1Ext2};
    use dsig_sidecar::secp256k1::{linked, parse_witnesses};

    fn one<S: dsig_sidecar::Scalar<Base = FpSecp256k1>>(real: &[Vec<FpSecp256k1>], n: usize, profile: CircleP256Profile) {
        let copies: Vec<Vec<FpSecp256k1>> = (0..n).map(|i| real[i % real.len()].clone()).collect();
        let sc = linked::<S>(n, profile, env_rate().0).unwrap();
        let run = || {
            let mut rng = XofRng::from_seed([0x42; 32]);
            let t = Instant::now();
            let p2 = sc.commit_linked::<S>(&copies, &[], &mut rng).unwrap().draw_phase2(b"binary root").unwrap();
            let (macs, pubs) = (p2.macs().to_vec(), p2.public_bits().to_vec());
            let proof = p2.finish().unwrap();
            (t.elapsed().as_secs_f64() * 1e3, macs, pubs, proof)
        };
        let (cold, ..) = run();
        let (warm, macs, pubs, proof) = run();
        let t = Instant::now();
        sc.verify_linked(&pubs, b"binary root", &macs, &proof).unwrap();
        let verify = t.elapsed().as_secs_f64() * 1e3;
        let bytes = sc.linked_proof_bytes(&proof).len();
        println!(
            "secp256k1 linked {:12} n={n:5}: log_deg {:2} k {:2} | prove cold {cold:9.1} ms, warm {warm:9.1} ms ({:7.2} ms/sig) | verify {verify:8.1} ms | {bytes:9} B | peak RSS {}",
            profile.name(),
            sc.params.log_deg,
            match sc.link() {
                Some(dsig_sidecar::linked::LinkedSlots::Parity { shape, .. }) => shape.k,
                _ => unreachable!("a batch links by parity"),
            },
            warm / n as f64,
            peak_rss(),
        );
    }
    let real = parse_witnesses(include_bytes!("../circuits/secp256k1_eip155.wit")).unwrap();
    for n in batch_sizes("SECP256K1_N") {
        one::<FpSecp256k1>(&real, n, CircleP256Profile::Everyday80);
        one::<FpSecp256k1Ext2>(&real, n, CircleP256Profile::Standard128);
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
    let _ = dsig_sidecar::op_count::take_split();
    sc.verify_chained(&pubs, fin, &proof).unwrap();
    let verify = t2.elapsed().as_secs_f64() * 1e3;
    print_counts(label, copies.len(), &dsig_sidecar::op_count::take_split());
    let bytes = proof.byte_len(sc);
    print_timed(label, sc, copies.len(), prove, verify, bytes);
    (prove, verify, bytes)
}

fn print_timed<B: dsig_sidecar::PrimeField>(
    label: &str,
    sc: &dsig_sidecar::sidecar::Sidecar<B>,
    n: usize,
    prove: f64,
    verify: f64,
    bytes: usize,
) {
    println!(
        "bls12381 {label:8} {:12} n={n:5}: log_deg {:2} | prove {prove:9.1} ms | verify {verify:8.1} ms | {bytes:9} B | peak RSS {}",
        sc.params.profile.name(),
        sc.params.log_deg,
        peak_rss(),
    );
}

/// Prove and verify an epoch's key batch, committing its table; print its line; return the prove
/// and verify milliseconds, the proof bytes and the committed table.
fn timed_epoch<S: dsig_sidecar::Scalar<Base = dsig_sidecar::fields::FpBls381>>(
    sc: &dsig_sidecar::sidecar::Sidecar<dsig_sidecar::fields::FpBls381>,
    copies: &[Vec<dsig_sidecar::fields::FpBls381>],
) -> (f64, f64, usize, dsig_sidecar::sidecar::TableState<S>) {
    let mut rng = XofRng::from_seed([0x42; 32]);
    let t1 = Instant::now();
    let (pubs, proof, table) = sc.prove_committing_table::<S>(copies, &[], &mut rng).unwrap();
    let prove = t1.elapsed().as_secs_f64() * 1e3;
    let t2 = Instant::now();
    let _ = dsig_sidecar::op_count::take_split();
    let tc = sc.verify_committing_table(&pubs, &[], &proof).unwrap();
    let verify = t2.elapsed().as_secs_f64() * 1e3;
    print_counts("bls epoch", copies.len(), &dsig_sidecar::op_count::take_split());
    assert_eq!(tc, table.commitment);
    let bytes = proof.byte_len(sc);
    print_timed("epoch", sc, copies.len(), prove, verify, bytes);
    (prove, verify, bytes, table)
}

/// Prove and verify a certificate's batch on an epoch's table; print its line; return the prove
/// and verify milliseconds and the proof bytes.
fn timed_cert<S: dsig_sidecar::Scalar<Base = dsig_sidecar::fields::FpBls381>>(
    sc: &dsig_sidecar::sidecar::Sidecar<dsig_sidecar::fields::FpBls381>,
    copies: &[Vec<dsig_sidecar::fields::FpBls381>],
    table: &dsig_sidecar::sidecar::TableState<S>,
) -> (f64, f64, usize) {
    use dsig_sidecar::bls12381::CHAIN_OUTS;
    let n = copies.len();
    let fin: Vec<dsig_sidecar::fields::FpBls381> = CHAIN_OUTS.iter().map(|&s| copies[n - 1][s - 1]).collect();
    let mut rng = XofRng::from_seed([0x43; 32]);
    let t1 = Instant::now();
    let (pubs, proof) = sc.prove_on_table::<S>(copies, &fin, table, &mut rng).unwrap();
    let prove = t1.elapsed().as_secs_f64() * 1e3;
    let t2 = Instant::now();
    let _ = dsig_sidecar::op_count::take_split();
    sc.verify_on_table(&pubs, &fin, &table.commitment, &proof).unwrap();
    let verify = t2.elapsed().as_secs_f64() * 1e3;
    print_counts("bls cert", n, &dsig_sidecar::op_count::take_split());
    let bytes = proof.byte_len(sc);
    print_timed("cert", sc, n, prove, verify, bytes);
    (prove, verify, bytes)
}

/// The epoch's and the certificate's witnesses of a BLS workload: `n` copies of the emitted key
/// and certificate files, or `None` when they are absent.
fn bls_workload(keys: &str, cert: &str, n: usize) -> Option<(Vec<Vec<dsig_sidecar::fields::FpBls381>>, Vec<Vec<dsig_sidecar::fields::FpBls381>>)> {
    use dsig_sidecar::bls12381::{BLS_CERT_QCIR, BLS_KEY_QCIR, parse_witnesses};
    use dsig_sidecar::qcir::QCircuit;
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("circuits");
    let read = |name: &str, qcir: &[u8]| {
        let Ok(bytes) = std::fs::read(dir.join(name)) else {
            println!("bls12381: circuits/{name} is absent (lake exe sidecar-emit writes it), skipped");
            return None;
        };
        let in_size = QCircuit::<dsig_sidecar::fields::FpBls381>::from_bytes(qcir).unwrap().in_size;
        let mut copies = parse_witnesses(&bytes, in_size).unwrap();
        copies.truncate(n);
        assert_eq!(copies.len(), n);
        Some(copies)
    };
    Some((read(keys, BLS_KEY_QCIR)?, read(cert, BLS_CERT_QCIR)?))
}

/// BLS12-381 aggregate verification (`dsig_sidecar::bls12381`) at each `n` in `BLS_N` (default
/// `512,1000`; 512 reads `circuits/bls_keys_sepolia.wit` and `bls_cert_sepolia.wit`, the Sepolia
/// committee with its participation bits, 1000 reads `circuits/bls_keys_1000.wit` and
/// `bls_cert_1000.wit`, every row included, all written by `lake exe sidecar-emit` and not
/// committed): the epoch's key batch, committing the decoded table, and the certificate's batch on
/// that table, chained to the last copy's sum; and the pairing proof of the Sepolia aggregate. A
/// certificate is its batch and a pairing proof. Prove and verify times, proof bytes, the peak
/// resident set so far.
#[test]
#[ignore = "measurement"]
fn measure_bls12381_aggregate() {
    use dsig_sidecar::bls12381::{cert_batch, epoch_batch, pairing, parse_witnesses};
    use dsig_sidecar::fields::{FpBls381, FpBls381Ext2};

    fn run<S: dsig_sidecar::Scalar<Base = FpBls381>>(profile: CircleP256Profile) {
        let psc = pairing::<S>(profile, env_rate().0).unwrap();
        let pcopies = parse_witnesses(include_bytes!("../circuits/bls_pairing_sepolia.wit"), psc.circuit.in_size).unwrap();
        let p = timed::<FpBls381, S>("pairing", &psc, &pcopies, &[]);
        for n in batch_sizes("BLS_N") {
            let (keys, cert) = match n {
                512 => ("bls_keys_sepolia.wit", "bls_cert_sepolia.wit"),
                1000 => ("bls_keys_1000.wit", "bls_cert_1000.wit"),
                _ => {
                    println!("bls12381 n={n}: no input vector (512 and 1000 are emitted), skipped");
                    continue;
                }
            };
            let Some((kcopies, ccopies)) = bls_workload(keys, cert, n) else { continue };
            let (_, _, _, table) = timed_epoch::<S>(&epoch_batch::<S>(n, profile, env_rate().0).unwrap(), &kcopies);
            let c = timed_cert::<S>(&cert_batch::<S>(n, profile, env_rate().0).unwrap(), &ccopies, &table);
            println!(
                "bls12381 certificate {:12} n={n:5}: prove {:9.1} ms | verify {:8.1} ms | {:9} B | peak RSS {}",
                profile.name(),
                c.0 + p.0,
                c.1 + p.1,
                c.2 + p.2 + 96,
                peak_rss(),
            );
        }
    }

    run::<FpBls381>(CircleP256Profile::Everyday80);
    run::<FpBls381Ext2>(CircleP256Profile::Standard128);
}

/// The BLS12-381 aggregate at one batch rate, for comparing rates (`dsig_sidecar::BatchRate`):
/// `SIDECAR_RATE` (`16`, `8` or `4`, required), `BLS_PROFILE` (`everyday80` or `standard128`) and
/// `BLS_WORKLOAD`: `aggregate512` (the Sepolia committee's 512-key epoch and certificate and the
/// pairing proof of its aggregate) or `alpenglow644` (an epoch of the first 644 keys of the
/// 1,000-key batch, the size of epoch 1117's rank map, a certificate on it with every row
/// included, and the same pairing proof: the shape of one Alpenglow aggregate). One rate and
/// profile per process, so the peak resident set is that rate's: the epoch, the certificate and
/// the pairing are proved twice (`cold`, with the domains still to build, then `warm`) and
/// verified, each round printing prove and verify times, bytes, and the peak resident set;
/// `SIDECAR_TRACE=1` adds the phase times (`encode` among them).
#[test]
#[ignore = "measurement"]
fn measure_bls_rate() {
    use dsig_sidecar::bls12381::{cert_batch, epoch_batch, pairing, parse_witnesses};
    use dsig_sidecar::fields::{FpBls381, FpBls381Ext2};
    use dsig_sidecar::BatchRate;

    let inv: usize = std::env::var("SIDECAR_RATE").expect("SIDECAR_RATE=16|8|4").parse().expect("SIDECAR_RATE");
    let rate = BatchRate::from_inverse(inv).expect("SIDECAR_RATE is 16, 8 or 4");
    let workload = std::env::var("BLS_WORKLOAD").unwrap_or_else(|_| "aggregate512".into());

    fn run<S: dsig_sidecar::Scalar<Base = FpBls381>>(profile: CircleP256Profile, rate: BatchRate, inv: usize, workload: &str) {
        let (keys, cert, n) = match workload {
            "aggregate512" => ("bls_keys_sepolia.wit", "bls_cert_sepolia.wit", 512),
            "alpenglow644" => ("bls_keys_1000.wit", "bls_cert_1000.wit", 644),
            other => panic!("BLS_WORKLOAD {other}: aggregate512 or alpenglow644"),
        };
        let (kcopies, ccopies) = bls_workload(keys, cert, n).expect("lake exe sidecar-emit writes the witnesses");
        let esc = epoch_batch::<S>(n, profile, rate).unwrap();
        let csc = cert_batch::<S>(n, profile, rate).unwrap();
        let psc = pairing::<S>(profile, rate).unwrap();
        let pcopies = parse_witnesses(include_bytes!("../circuits/bls_pairing_sepolia.wit"), psc.circuit.in_size).unwrap();
        for round in ["cold", "warm"] {
            let (ep, ev, eb, table) = timed_epoch::<S>(&esc, &kcopies);
            let c = timed_cert::<S>(&csc, &ccopies, &table);
            let p = timed::<FpBls381, S>("pairing", &psc, &pcopies, &[]);
            println!(
                "bls-rate {workload} {:12} rate=1/{inv} queries={} m={} epoch_log_deg={} {round}: epoch prove {ep:9.1} ms | verify {ev:8.1} ms | {eb:9} B; certificate prove {:9.1} ms | verify {:8.1} ms | {:9} B | peak RSS {}",
                profile.name(),
                esc.params.queries,
                esc.params.list_m,
                esc.params.log_deg,
                c.0 + p.0,
                c.1 + p.1,
                c.2 + p.2,
                peak_rss(),
            );
        }
    }

    match std::env::var("BLS_PROFILE").as_deref() {
        Ok("standard128") => run::<FpBls381Ext2>(CircleP256Profile::Standard128, rate, inv, &workload),
        Ok("everyday80") | Err(_) => run::<FpBls381>(CircleP256Profile::Everyday80, rate, inv, &workload),
        Ok(other) => panic!("BLS_PROFILE {other}: everyday80 or standard128"),
    }
}

/// One Alpenglow certificate (`Solana.Votor.Certificate`, received by `Votor.receive` with
/// `Consensus.circuitChecks`) over an epoch's ranked voter table: the epoch's key batch (one copy
/// per voter, once per epoch) and, per aggregate, a certificate batch on its table (one copy per
/// voter, its inclusion bit the certificate's bitmap bit) and one pairing proof of the vote's wire
/// payload (a notarize vote is 43 bytes, a finalize vote 11; `H` is computed by the receiver). A
/// fast certificate carries one aggregate (notarize, 80% of stake), a slow one two (notarize and
/// finalize, 60% each). `ALPENGLOW_N` voters (default 644, epoch 1117's rank map: the snapshot's
/// epoch stakes in `consensus/helius/mainnet/block-482658310.footer.solcap`; the real certificate is
/// `bls12381::tests::bls_receivers_check_mainnet_alpenglow_certificates_on_one_epoch`), read from the first copies of
/// `circuits/bls_keys_1000.wit` and `bls_cert_1000.wit` (the cost does not depend on which keys or
/// bits); each proof is proved twice, the first time with the domains still to build.
#[test]
#[ignore = "measurement"]
fn measure_alpenglow_certificate() {
    use dsig_sidecar::bls12381::{cert_batch, epoch_batch, pairing, parse_witnesses};
    use dsig_sidecar::fields::{FpBls381, FpBls381Ext2};

    fn run<S: dsig_sidecar::Scalar<Base = FpBls381>>(profile: CircleP256Profile, n: usize) {
        let Some((kcopies, ccopies)) = bls_workload("bls_keys_1000.wit", "bls_cert_1000.wit", n) else { return };
        let esc = epoch_batch::<S>(n, profile, env_rate().0).unwrap();
        let csc = cert_batch::<S>(n, profile, env_rate().0).unwrap();
        let psc = pairing::<S>(profile, env_rate().0).unwrap();
        let pcopies = parse_witnesses(include_bytes!("../circuits/bls_pairing_sepolia.wit"), psc.circuit.in_size).unwrap();
        let mut agg = (0.0, 0.0, 0);
        let mut epoch = (0.0, 0.0, 0);
        for round in ["cold", "warm"] {
            let (ep, ev, eb, table) = timed_epoch::<S>(&esc, &kcopies);
            epoch = (ep, ev, eb);
            let c = timed_cert::<S>(&csc, &ccopies, &table);
            let p = timed::<FpBls381, S>("pairing", &psc, &pcopies, &[]);
            agg = (c.0 + p.0, c.1 + p.1, c.2 + p.2 + 96);
            println!(
                "alpenglow aggregate {round} {:12} n={n}: prove {:9.1} ms | verify {:8.1} ms | {:9} B",
                profile.name(),
                agg.0,
                agg.1,
                agg.2
            );
        }
        println!(
            "alpenglow {:12} n={n}: epoch (once per epoch) prove {:.1} ms, verify {:.1} ms, {} B | fast certificate (1 aggregate) prove {:.1} ms, verify {:.1} ms, {} B | slow (2 aggregates) prove {:.1} ms, verify {:.1} ms, {} B",
            profile.name(),
            epoch.0,
            epoch.1,
            epoch.2,
            agg.0,
            agg.1,
            agg.2,
            2.0 * agg.0,
            2.0 * agg.1,
            2 * agg.2
        );
    }

    let n: usize = std::env::var("ALPENGLOW_N").ok().and_then(|s| s.parse().ok()).unwrap_or(644);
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
